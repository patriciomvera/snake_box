import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 125356808634426) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 7305658327697637818380) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327)) (node (node (lf 1269899) (lf 15301959780) (lf 1269899) (lf 1269899)) (node (lf 1450153) (lf 15301804132) (lf 1450153) (lf 1450153)) (node (lf 112713499443340) (lf 972874286601994262) (lf 112713499443340) (lf 112713499443340)) (lf 16577650871)) (node (node (lf 1543675923) (lf 85769960865820) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 9371999951612480929882) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650685304852) (lf 7453376409769309945894) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3522845)) (node (node (lf 50031738724379) (lf 12080431156) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 972865489569316872) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818512) (lf 1071965570348073030) (lf 193520556818512) (lf 193520556818512)) (lf 3211601))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1080966173204283450) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 7453376395475658784780) (lf 963883583311200390) (lf 963883583311200390)) (lf 1144046262788145326)) (node (node (lf 139275) (lf 112159515000908) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 1053958868151468104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 972865490777276442) (lf 13893198023) (lf 13893198023)) (lf 140204243271870)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 1144042956669255786) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 972886382572257322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 8412679166894570913844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 7674638242969750470664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789603) (lf 3473755))) (node (node (node (lf 4630683653) (lf 92368305848360) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631073954) (lf 139651667968076) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 99740291179273090748661770) (lf 7453205263087864905748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974899)) (node (node (lf 1433739) (lf 128652189565034) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 981896877006602316) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 118757591334938) (lf 132505178595533) (lf 132505178595533)) (lf 3227913)) (node (node (lf 7822230220957683957892) (lf 8633886968994110799916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7986405415) (lf 909818392448942118) (lf 7986405415) (lf 7986405415)) (node (lf 15101272279) (lf 972888581998198832) (lf 15101272279) (lf 15101272279)) (lf 3359035)) (node (node (lf 10537361557) (lf 116560447045686) (lf 10537361557) (lf 10537361557)) (node (lf 1144019320927797406) (lf 972888579313844232) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 13208400242012121219110) (lf 3506533))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1237127) (lf 1237127)) (node (lf 6715398561535624495238) (lf 14362280022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 972888580119150612) (lf 1679437) (lf 1679437)) (lf 958565)) (node (node (lf 5435957257) (lf 119857237147676) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 981902374564741206) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8781559994178788212768) (lf 6107619411) (lf 6107619411)) (lf 3227925)) (node (node (lf 10134659209) (lf 8634103141776224976940) (lf 10134659209) (lf 10134659209)) (node (lf 8120623157) (lf 1071971068778758224) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034775) (lf 8781560010671462629438) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 10805829787) (lf 954863184614424630) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7674512144379207122956) (lf 14161633475) (lf 14161633475)) (lf 13355992207350703931434) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 102262635036730) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276495052932) (lf 7453250294686092181516) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110621361578709332567638062)) (node (node (lf 42334217805837) (lf 15704580202) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 983142) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 972881983183503382) (lf 5436465223) (lf 5436465223)) (lf 1007723)) (node (node (lf 10134659219) (lf 1144000075715772444) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 123153356210272) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530389) (lf 7674755353052736733222) (lf 119311307530389) (lf 119311307530389)) (lf 3277089)) (node (node (lf 85232590831888008332066826) (lf 139650057355316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532077) (lf 7305658325498614562824) (lf 1532077) (lf 1532077)) (node (lf 123709622460577) (lf 130856380121182) (lf 123709622460577) (lf 123709622460577)) (lf 3391829))) (node (node (node (lf 1335435) (lf 10470121500) (lf 1335435) (lf 1335435)) (node (lf 15369314467) (lf 14630469704) (lf 15369314467) (lf 15369314467)) (node (lf 963883583311200390) (lf 909804096851623948) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723713616)) (node (node (lf 253963) (lf 1026938372113596502) (lf 253963) (lf 253963)) (node (lf 164929965760554) (lf 119854821228616) (lf 164929965760554) (lf 164929965760554)) (node (lf 53331750412365) (lf 972870988335497242) (lf 53331750412365) (lf 53331750412365)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 131952670539816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6863008549520194945170) (lf 666609718919331852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 8781559999676346351658) (lf 119311441748119) (lf 119311441748119)) (lf 3522861)) (node (node (lf 18143888236565) (lf 8634103146174271488052) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 7305766411889671651336) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1876069) (lf 3277151))) (node (node (node (lf 13221568645) (lf 12080701492) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073924) (lf 125358553464916) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 129206509478091) (lf 7453232284685629177876) (lf 129206509478091) (lf 129206509478091)) (lf 811091)) (node (node (lf 1695879) (lf 92369446043676) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1053954471044661324) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 7453277327278972731424) (lf 132505178579089) (lf 132505178579089)) (lf 3178765)) (node (node (lf 10256777044239291965446) (lf 125355869110316) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 909823889604427824) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 118759067729968) (lf 52232909905995) (lf 52232909905995)) (lf 3506491)) (node (node (lf 720662262378037388) (lf 125356540198966) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 118756383375368) (lf 5033730115) (lf 5033730115)) (lf 16175112361) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 13691347020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 128657491050586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 972862191973908502) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079)) (node (node (lf 9731940489) (lf 10469965852) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1026938370838528086) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 7453277330577507614758) (lf 14698586323) (lf 14698586323)) (lf 3277079)) (node (node (lf 14563860617) (lf 1144008871808794668) (lf 14563860617) (lf 14563860617)) (node (lf 171531867439156) (lf 7453115184498247565320) (lf 171531867439156) (lf 171531867439156)) (node (lf 69825498701911) (lf 1071961172301561918) (lf 69825498701911) (lf 69825498701911)) (lf 3408201)) (node (node (lf 12819095707) (lf 1008906380142968886) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128323) (lf 7453160222693544607756) (lf 46734412128323) (lf 46734412128323)) (lf 129207851638955) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8634058113476532584506) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 972874285930905612) (lf 56630151028807) (lf 56630151028807)) (lf 132507192090799)) (node (node (lf 112710479126669) (lf 1106040) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 16107110512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 972886381230080022) (lf 6375989323) (lf 6375989323)) (lf 2089087)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1144037459111116896) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 972891879862042662) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227943)) (node (node (lf 120407194837147) (lf 1053941275965325364) (lf 120407194837147) (lf 120407194837147)) (node (lf 1417373) (lf 8781397851398063046664) (lf 1417373) (lf 1417373)) (lf 123709555343520) (lf 3539285))) (node (node (node (lf 1597603) (lf 1053928084040663068) (lf 1597603) (lf 1597603)) (node (lf 15369347241) (lf 15704342600) (lf 15369347241) (lf 15369347241)) (node (lf 44535120437257) (lf 7453160227091591118868) (lf 44535120437257) (lf 44535120437257)) (lf 16175194289)) (node (node (lf 647215) (lf 119856096395354) (lf 647215) (lf 647215)) (node (lf 1417387) (lf 128650914381896) (lf 1417387) (lf 1417387)) (node (lf 53331750395977) (lf 972881983451938842) (lf 53331750395977) (lf 53331750395977)) (lf 3252619)) (node (node (lf 117110136283283) (lf 918826691014000680) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482931) (lf 936825696562053132) (lf 1482931) (lf 1482931)) (node (lf 135804116066455) (lf 972881984928333872) (lf 135804116066455) (lf 135804116066455)) (lf 3260721)) (node (node (lf 1279039888305635348) (lf 98964100399156) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 855758702299824136) (lf 140200551866543) (lf 140200551866543)) (lf 1876195) (lf 3408225))) (node (node (node (lf 1220741) (lf 98965375615028) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 14228062292) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461699) (lf 7305703368091958116372) (lf 129206509461699) (lf 129206509461699)) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 810733702887145500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 963886876543598676) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360118928) (lf 972881983854592032) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162383)) (node (node (lf 14429642899) (lf 139649520484396) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 909831586185822270) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002650) (lf 7674728344649111994430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244351)) (node (node (lf 4228128799) (lf 12214796342) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 5903624713299868942348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1966248) (lf 3391851))) (node (node (node (lf 9740205152083120300038) (lf 14228217940) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2751782921) (lf 125359358771296) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 7010510428015306260502) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8523800679)) (node (node (lf 10805715081) (lf 918820093944234012) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 1053959968602800214) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 7305766428382346068006) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 14563942537) (lf 837768494790950964) (lf 14563942537) (lf 14563942537)) (node (lf 32439015923739) (lf 6124994647185017716744) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 972891881875308612) (lf 69825364451415) (lf 69825364451415)) (lf 3244363)) (node (node (lf 53328528793629) (lf 1053942376416755766) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042086981) (lf 7305604284502109274124) (lf 55531042086981) (lf 55531042086981)) (lf 129207784521898) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1859747) (lf 1026922977675739194) (lf 1859747) (lf 1859747)) (node (lf 98530627489893313900199942) (lf 7305793435686459179020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773485231)) (node (node (lf 7526974222789667537028) (lf 17046790270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 1053954470104891464) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 118757322899478) (lf 7449862223) (lf 7449862223)) (lf 14093884496544902529086)) (node (node (lf 14161240211) (lf 112161460944936) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1080989262948466788) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 7453340383171314171946) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 120409073901723) (lf 8412634130898297126964) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 7010555456314998652936) (lf 34638576148511) (lf 34638576148511)) (lf 7181492323) (lf 3490135))) (node (node (node (lf 1409359877) (lf 11274616843) (lf 1409359877) (lf 1409359877)) (node (lf 15369412781) (lf 125358016593996) (lf 15369412781) (lf 15369412781)) (node (lf 58829174317131) (lf 7453178241490100633620) (lf 58829174317131) (lf 58829174317131)) (lf 958547)) (node (node (lf 1302673) (lf 128652189450342) (lf 1302673) (lf 1302673)) (node (lf 11879686285) (lf 8634031101774372962380) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 891797394923503642) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3482023)) (node (node (lf 14295408773) (lf 92367030632488) (lf 14295408773) (lf 14295408773)) (node (lf 3691405335) (lf 909815093511405600) (lf 3691405335) (lf 3691405335)) (node (lf 1108004270018969750) (lf 7674737344151785357360) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3506485)) (node (node (lf 88521223397525) (lf 102266795671606) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 7453376393276635529224) (lf 860289795624386718) (lf 860289795624386718)) (lf 56631493189671) (lf 3375461))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 125358687682646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 7453367392674450538516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859763)) (node (node (lf 3288473613) (lf 10469572636) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 116556286443604) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8781541979780278698016) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 118209782145171) (lf 954857687056285740) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 118760410144836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14698561690) (lf 891817186132803646) (lf 14698561690) (lf 14698561690)) (lf 3547567)) (node (node (lf 6375596059) (lf 918834387595395126) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (lf 58830516477995) (lf 3162479))) (node (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 1384615) (lf 139653010145376) (lf 1384615) (lf 1384615)) (node (lf 114912724033677) (lf 747680007824130070) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647)) (node (node (lf 14027071633) (lf 8634058096983858167836) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 1026940569861783642) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 7305793449980110340134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3391773)) (node (node (lf 118757994446984) (lf 117659824472116) (lf 118757994446984) (lf 118757994446984)) (node (lf 12819325099) (lf 972859992011096072) (lf 12819325099) (lf 12819325099)) (node (lf 105785658228184424395685918) (lf 909835982688829510) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440973)) (node (node (lf 1297089471455674396) (lf 116560715481146) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125908377182403) (lf 7305631306099873546252) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574827) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 12483084346) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276964839618) (lf 7453232280287582666764) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438324303)) (node (node (lf 1400971) (lf 1106022) (lf 1400971) (lf 1400971)) (node (lf 1384585) (lf 139653278580836) (lf 1384585) (lf 1384585)) (node (lf 114362968211596) (lf 7305766419586253045782) (lf 114362968211596) (lf 114362968211596)) (lf 139654554370230)) (node (node (lf 1812111379) (lf 1053928082765594652) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 1080983765390327898) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308434414017740820) (lf 7674737338654227218470) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785)) (node (node (lf 32437673615379) (lf 128654940913716) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911211163) (lf 6272640657369000624136) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 972891882277961802) (lf 193520556818464) (lf 193520556818464)) (lf 3244369))) (node (node (node (lf 1335431) (lf 9060286475) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1144016568390189114) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 891789698342109196) (lf 113263053914246) (lf 113263053914246)) (lf 1144045712696787118)) (node (node (lf 253969) (lf 112159515148364) (lf 253969) (lf 253969)) (node (lf 8633913991695749628042) (lf 116556286296136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 7453232287984164061210) (lf 16040714443) (lf 16040714443)) (lf 17114775742)) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 909801899371872264) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 7674755355251759988778) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375405)) (node (node (lf 8043618171440365453450) (lf 963869284357554228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732696719070832541726) (lf 972874285662470152) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 15772442819) (lf 3490139))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284316078212) (lf 117661971955796) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 99740291233317385855918090) (lf 972865490374623252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1007715)) (node (node (lf 1695883) (lf 131950724448368) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1008918474770874444) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 7453232291282698944544) (lf 132506252353743) (lf 132506252353743)) (lf 3260681)) (node (node (lf 1237015) (lf 810742498980167724) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 936839990213214246) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272277) (lf 909823888060923952) (lf 15101272277) (lf 15101272277)) (lf 3391803)) (node (node (lf 88521223348365) (lf 117659958689846) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371806279240076607646) (lf 909801897828368392) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13208400238163494748198) (lf 3539301))) (node (node (node (lf 1368199) (lf 102263910498362) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 139652339056726) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921925) (lf 909808494898135060) (lf 44535388921925) (lf 44535388921925)) (lf 958549)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1008923972329013334) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 6494019617145101828134) (lf 5839151123) (lf 5839151123)) (lf 3162391)) (node (node (lf 14563860629) (lf 1026915281094344748) (lf 14563860629) (lf 14563860629)) (node (lf 8120623145) (lf 130856380227694) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034767) (lf 972891881472655422) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)) (node (node (lf 10805829783) (lf 9371900852629469298742) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 972858892767887372) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 918836586618650682) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276964839556) (lf 972870987395973132) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110621361574202983892762670)) (node (node (lf 80999653353768227677749252) (lf 15704612970) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 17046683750) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8781505945485701529622) (lf 6376005711) (lf 6376005711)) (lf 1007707)) (node (node (lf 10403094675) (lf 94569274638376) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 1144037459110969440) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 972888581327110182) (lf 119311307415701) (lf 119311307415701)) (lf 3293473)) (node (node (lf 85232590957989897477251082) (lf 918833285130944564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1532061) (lf 7453232278088559411208) (lf 1532061) (lf 1532061)) (lf 15101264080) (lf 3424597))) (node (node (node (lf 1597579) (lf 963856091493089308) (lf 1597579) (lf 1597579)) (node (lf 15369347235) (lf 15033172040) (lf 15369347235) (lf 15369347235)) (node (lf 44535120453701) (lf 8781559983183671934988) (lf 44535120453701) (lf 44535120453701)) (lf 202317723713584)) (node (node (lf 385035) (lf 117656804851798) (lf 385035) (lf 385035)) (node (lf 164929764409356) (lf 123153356161096) (lf 164929764409356) (lf 164929764409356)) (node (lf 62127843434573) (lf 7453277323980437848090) (lf 62127843434573) (lf 62127843434573)) (lf 3187075)) (node (node (lf 12147925139) (lf 11275272232) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 855760903269236748) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 118758665076778) (lf 135804250415303) (lf 135804250415303)) (lf 3178801)) (node (node (lf 18143888236557) (lf 1026919679140855860) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 7453340364479616499720) (lf 105015911309487) (lf 105015911309487)) (lf 1603345245797105732) (lf 3318163))) (node (node (node (lf 10000375941) (lf 12080021515) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 14227914836) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8781397857995132813332) (lf 120410282221763) (lf 120410282221763)) (lf 811059)) (node (node (lf 1433759) (lf 756690507358601244) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1080976068808933452) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 972874287273082912) (lf 132506252353681) (lf 132506252353681)) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 11543560236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 909823890007081008) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1071975470382039088) (lf 52232909905947) (lf 52232909905947)) (lf 3522875)) (node (node (lf 1302559) (lf 12214648886) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1071975467697684488) (lf 5033746499) (lf 5033746499)) (lf 1966308) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 14227767303) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1384489) (lf 131956025983066) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 7453205264187376533526) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147495)) (node (node (lf 10805715085) (lf 139648446742556) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 1053959967663243350) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 972874287675736102) (lf 14295916739) (lf 14295916739)) (lf 3293463)) (node (node (lf 10805747849) (lf 100067638165556) (lf 10805747849) (lf 10805747849)) (node (lf 171531867439144) (lf 7231790284410349322248) (lf 171531867439144) (lf 171531867439144)) (node (lf 53332690001951) (lf 972886384317087812) (lf 53332690001951) (lf 53332690001951)) (lf 3457353)) (node (node (lf 12819095703) (lf 1026920778652483638) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 972859992279531532) (lf 46734412161093) (lf 46734412161093)) (lf 130857656139978) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 1368227) (lf 981886981401952314) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 7231979437793722482700) (lf 56630687899719) (lf 56630687899719)) (lf 140203907735759)) (node (node (lf 112711552868493) (lf 983051) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 139654083887216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 891795195900248086) (lf 7449731147) (lf 7449731147)) (lf 69826975227999)) (node (node (lf 12013723795) (lf 819747499211669544) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 125352379465828) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 118758396641318) (lf 117112082825364) (lf 117112082825364)) (lf 3260711)) (node (node (lf 120407060603027) (lf 98964100153396) (lf 120407060603027) (lf 120407060603027)) (node (lf 102266662387868) (lf 6494019600652427411464) (lf 102266662387868) (lf 102266662387868)) (lf 1859683) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 85771236081692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148088965) (lf 983112) (lf 12148088965) (lf 12148088965)) (node (lf 1477224663142154308) (lf 972859992816402452) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 132507191877809)) (node (node (lf 81605370723245044590002182) (lf 119856096542810) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234445) (lf 1144042956669141064) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 7453367395972985421850) (lf 62127843418185) (lf 62127843418185)) (lf 3260675)) (node (node (lf 12147990677) (lf 954855488033030184) (lf 12147990677) (lf 12147990677)) (node (lf 1482901) (lf 891795197846405142) (lf 1482901) (lf 1482901)) (node (lf 1108004270019068102) (lf 7453367408067613327408) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309873)) (node (node (lf 1279039888305635340) (lf 1053941276905127988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866527) (lf 7453367386077380771848) (lf 140200551866527) (lf 140200551866527)) (lf 15369789637) (lf 3440993))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 139652204838996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 7453277320681902964756) (lf 129207314800843) (lf 129207314800843)) (lf 2023635)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 981901275053113428) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 7453367399271520305184) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211535)) (node (node (lf 12282224791) (lf 1080958476085690412) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 909831586588475454) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844702937114) (lf 972885284402790462) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277119)) (node (node (lf 6375612447) (lf 139650191573046) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 6124985642184786214924) (lf 13356277955) (lf 13356277955)) (lf 16107995304) (lf 3441003))) (node (node (node (lf 11342585993) (lf 14362402902) (lf 11342585993) (lf 11342585993)) (node (lf 3288670217) (lf 15033221216) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 7305658333195195957270) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663)) (node (node (lf 11879456905) (lf 954848890963263516) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 1080981566367072342) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 7453340380972290916390) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 87970997764232) (lf 12080185396) (lf 87970997764232) (lf 87970997764232)) (node (lf 11585104751532957909034) (lf 6493929528659879837704) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 118760409907268) (lf 69825364451407) (lf 69825364451407)) (lf 3260747)) (node (node (lf 53328528777233) (lf 1080963974181027894) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 7453178237092054122508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071985919098699946) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 102262635282490) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7453367388276404027404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144046262788374734)) (node (node (lf 7527046280383705464964) (lf 128652189450312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 112158239719496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 7010483408616565243930) (lf 14027448523) (lf 14027448523)) (lf 14093884496544902398014)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 128650914381926) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 7305793452179133595690) (lf 65427317907527) (lf 65427317907527)) (lf 3195179)) (node (node (lf 120409073868947) (lf 8633995059783214399540) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 7231916385199915925512) (lf 69823216705591) (lf 69823216705591)) (lf 6913024067) (lf 3359067))) (node (node (node (lf 4630585349) (lf 11275427880) (lf 4630585349) (lf 4630585349)) (node (lf 15369347205) (lf 13691043916) (lf 15369347205) (lf 15369347205)) (node (lf 58829979623499) (lf 972862191839690772) (lf 58829979623499) (lf 58829979623499)) (lf 1007735)) (node (node (lf 1433745) (lf 131950724382822) (lf 1433745) (lf 1433745)) (node (lf 1417357) (lf 954875279242330188) (lf 1417357) (lf 1417357)) (node (lf 101553901283135817486237712) (lf 7674755346455666966554) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3514795)) (node (node (lf 14295670933) (lf 1053934679835361320) (lf 14295670933) (lf 14295670933)) (node (lf 4228309031) (lf 909815093914058784) (lf 4228309031) (lf 4228309031)) (node (lf 1108003719927611542) (lf 972886382974910512) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522869)) (node (node (lf 88521223397517) (lf 8633913996089433210934) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019321196298414) (lf 972886380290555912) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 61029808136231) (lf 3391845))) (node (node (node (lf 319495) (lf 100064618807350) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 14362132566) (lf 96218610196643) (lf 96218610196643)) (node (lf 8634058124478226456714) (lf 972885281584218132) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1728691)) (node (node (lf 5435957261) (lf 112160655638556) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1053958869091172436) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 7674755349754201849888) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 118209782210711) (lf 963864886311043116) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 936857582399258694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698496154) (lf 7674755366246876266558) (lf 14698496154) (lf 14698496154)) (lf 3457347)) (node (node (lf 4228112407) (lf 9371864823832450269238) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (lf 13355992209000575549514) (lf 3244399))) (node (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 11879653543) (lf 15301656676) (lf 11879653543) (lf 11879653543)) (node (lf 114362968260804) (lf 7453250300183650320406) (lf 114362968260804) (lf 114362968260804)) (lf 7986667575)) (node (node (lf 14027202705) (lf 981870488727535644) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 119854821326938) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 7453367402570055188518) (lf 1744981) (lf 1744981)) (lf 3440925)) (node (node (lf 118757994430600) (lf 119858847760436) (lf 118757994430600) (lf 118757994430600)) (node (lf 12819325083) (lf 7453178234893030866952) (lf 12819325083) (lf 12819325083)) (node (lf 105785658223678075989245982) (lf 8781560015069509140550) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457357)) (node (node (lf 1297089471455674384) (lf 117660227125306) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125908377247941) (lf 7453205258689818394636) (lf 125908377247941) (lf 125908377247941)) (lf 69826572574823) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 128655343566906) (lf 10805813393) (lf 10805813393)) (node (lf 954875284410613892) (lf 972868788372684812) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438291535)) (node (node (lf 1663115) (lf 835595) (lf 1663115) (lf 1663115)) (node (lf 11879653513) (lf 15704342630) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 7453340372176197894166) (lf 1695823) (lf 1695823)) (lf 206716307161204)) (node (node (lf 1812127763) (lf 9371999917527620468764) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1144034160576233562) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287650685190164) (lf 972886382303821862) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211553)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 7010510420318724866056) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 118760812560458) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673))) (node (node (node (lf 1597575) (lf 756690508633669660) (lf 1597575) (lf 1597575)) (node (lf 11611218083) (lf 14227767368) (lf 11611218083) (lf 11611218083)) (node (lf 117661100425350) (lf 7674755338759085572108) (lf 117661100425350) (lf 117661100425350)) (lf 1974385)) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 117654589980744) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 972868789312208922) (lf 16040714439) (lf 16040714439)) (lf 17114710206)) (node (node (lf 46732801122309) (lf 11275124776) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 909801899774525448) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248573974) (lf 972888581595545642) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3440941)) (node (node (lf 8043618172539877081226) (lf 8412697181293080428596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719070832476190) (lf 8781442887394336833544) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15772442787) (lf 3162463))) (node (node (node (lf 10000343173) (lf 11543863340) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682362589316) (lf 119860995244116) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 99740291233317385788735498) (lf 7231871355800711905300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007699)) (node (node (lf 1302663) (lf 1144046256076603504) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1026932873280389196) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 972868789714862112) (lf 132506252353741) (lf 132506252353741)) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 9371783753541599313964) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 118758396878886) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687700) (lf 8781560002974881234992) (lf 123159866687700) (lf 123159866687700)) (lf 3440955)) (node (node (lf 10805813389) (lf 119858981978166) (lf 10805813389) (lf 10805813389)) (node (lf 1597507) (lf 8781559980984648679432) (lf 1597507) (lf 1597507)) (lf 13208400242012120989734) (lf 3359079))) (node (node (node (lf 1630343) (lf 1105992) (lf 1630343) (lf 1630343)) (node (lf 819747502366670982) (lf 125358956118106) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 118757188681748) (lf 44535388921869) (lf 44535388921869)) (lf 958517)) (node (node (lf 5436088337) (lf 10469818396) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 1026938369630568534) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 7453250308979743342630) (lf 6107586627) (lf 6107586627)) (lf 3211543)) (node (node (lf 10805764233) (lf 94566053888044) (lf 10805764233) (lf 10805764233)) (node (lf 8120606761) (lf 5460866824533992112136) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 936853182406590526) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 12819112095) (lf 963870383869182006) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 666609716973174796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411962027) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 9371864826031473524794) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 7305703363693911605260) (lf 1630279) (lf 1630279)) (lf 140203907735787)) (node (node (lf 81000833945388945089052676) (lf 16107233392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 15704457322) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 7453367393773962166294) (lf 7449747535) (lf 7449747535)) (lf 1007675)) (node (node (lf 12013707411) (lf 774711502937882664) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1053965466160939104) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761551708356) (lf 909818390502785062) (lf 118761551708356) (lf 118761551708356)) (lf 3162407)) (node (node (lf 85232590957988797898440714) (lf 963869282075738164) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482925) (lf 7674593206973476683784) (lf 1482925) (lf 1482925)) (lf 15101264032) (lf 3473749))) (node (node (node (lf 1335443) (lf 981870490002604060) (lf 1335443) (lf 1335443)) (node (lf 15369412771) (lf 15301640264) (lf 15369412771) (lf 15369412771)) (node (lf 40136939708425) (lf 118756651810828) (lf 40136939708425) (lf 40136939708425)) (lf 202317723467824)) (node (node (lf 385055) (lf 117657073287254) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 125352379449416) (lf 11879686315) (lf 11879686315)) (node (lf 62127843434569) (lf 972874286870429722) (lf 62127843434569) (lf 62127843434569)) (lf 3195139)) (node (node (lf 14295408787) (lf 139649252048936) (lf 14295408787) (lf 14295408787)) (node (lf 3557187605) (lf 909804098395127820) (lf 3557187605) (lf 3557187605)) (node (lf 119311441649815) (lf 7231979457584931782704) (lf 119311441649815) (lf 119311441649815)) (lf 3211569)) (node (node (lf 15944730714125) (lf 9371972909123995729972) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309471) (lf 7674701293364533772296) (lf 105015911309471) (lf 105015911309471)) (lf 195720855199842) (lf 3342687))) (node (node (node (lf 1155205) (lf 12080734260) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 128657088397396) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243971) (lf 7453250299084138692628) (lf 129206375243971) (lf 129206375243971)) (lf 679987)) (node (node (lf 1695903) (lf 774704905868115996) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1144026463994839116) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670284) (lf 7231979448788838760480) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244301)) (node (node (lf 10671546515) (lf 128654404042796) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 936845487368699952) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 7305793463174249873470) (lf 52232909840411) (lf 52232909840411)) (lf 3162431)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 5534689831825006821388) (lf 5570617411) (lf 5570617411)) (lf 16107995304) (lf 3506535))) (node (node (node (lf 79791760605864921497911300) (lf 14228185172) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 14630715482) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 6272640665065582018582) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147479)) (node (node (lf 11879456909) (lf 1080949679992668188) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 117655798071382) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 8781442903887011250214) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 14563942549) (lf 819754096281436212) (lf 14563942549) (lf 14563942549)) (node (lf 1531963) (lf 7305577260705321746440) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 891820484667686980) (lf 69825498701903) (lf 69825498701903)) (lf 3490121)) (node (node (lf 855771900802187414) (lf 100063612026934) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505183301) (lf 6272586616372495335436) (lf 55530505183301) (lf 55530505183301)) (lf 130857656139946) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 9371927876426256826426) (lf 1400995) (lf 1400995)) (node (lf 56630151012419) (lf 7453340366678639755276) (lf 56630151012419) (lf 56630151012419)) (lf 140203907735727)) (node (node (lf 112711552966797) (lf 1138808) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 17046683768) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 7674755344256643710998) (lf 6375989319) (lf 6375989319)) (lf 69826438225983)) (node (node (lf 14161207443) (lf 102265856147496) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1053967665184194660) (lf 3959857203) (lf 3959857203)) (node (lf 118761551593620) (lf 1071975469710950438) (lf 118761551593620) (lf 118761551593620)) (lf 3309863)) (node (node (lf 120409073885339) (lf 7896125296833490157620) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 7453250292487068925960) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3408215))) (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (node (lf 15369412777) (lf 17046683720) (lf 15369412777) (lf 15369412777)) (node (lf 1477224663142137864) (lf 7010456383720266088468) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16174948529)) (node (node (lf 1187979) (lf 123154631278688) (lf 1187979) (lf 1187979)) (node (lf 1450157) (lf 131949449314376) (lf 1450157) (lf 1450157)) (node (lf 62128917192781) (lf 972885281986871322) (lf 62128917192781) (lf 62128917192781)) (lf 3293443)) (node (node (lf 14295474325) (lf 963862687287787560) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 909811794976522266) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 7674728336952530599984) (lf 972895731106496662) (lf 972895731106496662)) (lf 3424565)) (node (node (lf 1279038238836817932) (lf 9371999930721760002100) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833775) (lf 972885280778911752) (lf 140200551833775) (lf 140200551833775)) (lf 1876165) (lf 3490145))) (node (node (node (lf 1613957) (lf 12214919222) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 119861129461846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 7453340371076686266388) (lf 129207314768067) (lf 129207314768067)) (lf 2023603)) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1026937271326900308) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670224) (lf 7453376406470775062560) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3244303)) (node (node (lf 14429708439) (lf 94566053642284) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220161190) (lf 936853183950094398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696388194831515674) (lf 7674737351848366751806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309887)) (node (node (lf 2080595991) (lf 954863182198407222) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 6272559594774731063308) (lf 13624713411) (lf 13624713411)) (lf 1925227) (lf 3457387))) (node (node (node (lf 756683911430455428) (lf 14362435670) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653543) (lf 128657893703776) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 7453232285785140805654) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631)) (node (node (lf 14026940553) (lf 8412679153700431380508) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 1144031961552978006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 972881984257245222) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 118757994446996) (lf 112162266251316) (lf 118757994446996) (lf 118757994446996)) (node (lf 11585104751532957909018) (lf 7010438362724686807048) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 1071964470836445252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 1297054836638056464) (lf 1144014369366933558) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 117111747289283) (lf 972862191302819852) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1053944575440011322) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 972885281047347212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1144046262788374702)) (node (node (lf 7527046286980976582794) (lf 9060679752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 1026937269984591944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 7305631313796454940698) (lf 14027448519) (lf 14027448519)) (lf 140204310388927)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 139646433427558) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 972885283060613162) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 918833288083767348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705583) (lf 7305703361494888349704) (lf 69823216705583) (lf 69823216705583)) (lf 15772459235) (lf 3391835))) (node (node (node (lf 1409392645) (lf 92368305700904) (lf 1409392645) (lf 1409392645)) (node (lf 15369412741) (lf 128656551526476) (lf 15369412741) (lf 15369412741)) (node (lf 58829979639883) (lf 7010483405318030360596) (lf 58829979639883) (lf 58829979639883)) (lf 974947)) (node (node (lf 1695889) (lf 9329115238) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 963882477289128012) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 972888580521803802) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178761)) (node (node (lf 117108525670533) (lf 1144006672785539112) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 891803993939427366) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 891809489551409200) (lf 123709622509781) (lf 123709622509781)) (lf 3178809)) (node (node (lf 10805813403) (lf 12214403126) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298398) (lf 891787499318853640) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 65427854647335) (lf 3424613))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 128657222615126) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634058123378647646346) (lf 891794096388620308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 135255098540210)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1080980466855444564) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 972888580924456992) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 7896026205551422750854) (lf 981879284820557868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 118760544362566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 972888582937722942) (lf 120410617757850) (lf 120410617757850)) (lf 3227973)) (node (node (lf 6375596055) (lf 7896161326730020814902) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 7305577262904345001996) (lf 14161600707) (lf 14161600707)) (lf 13355992209000575549482) (lf 3260783))) (node (node (node (lf 614411) (lf 15033524320) (lf 614411) (lf 614411)) (node (lf 11342766217) (lf 128658162139236) (lf 11342766217) (lf 11342766217)) (node (lf 936861435992506508) (lf 972870988067061782) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114783959)) (node (node (lf 7674638256168252833928) (lf 8634085118581622439964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849705) (lf 1144034160576086106) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 7674728331454972461094) (lf 46734814781461) (lf 46734814781461)) (lf 3473693)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 972862191034384392) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 972891882009526342) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1297089471455658000) (lf 119859250413626) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117111747289221) (lf 972865489837752332) (lf 117111747289221) (lf 117111747289221)) (lf 62129856897103) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 12483231802) (lf 15100813469) (lf 15100813469)) (node (lf 1026932878448541828) (lf 7305676342096147333132) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 110620845065368920025317422)) (node (node (lf 1155085) (lf 1138790) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 16107044966) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7674701301061115166742) (lf 5436465227) (lf 5436465227)) (lf 1040507)) (node (node (lf 5570256915) (lf 1080949680529866780) (lf 5570256915) (lf 5570256915)) (node (lf 1080961229026328744) (lf 1026943868396666976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307530437) (lf 891803991993270310) (lf 119311307530437) (lf 119311307530437)) (lf 3244321)) (node (node (lf 85231410240267290920763402) (lf 12080578612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532085) (lf 7231871349203642138632) (lf 1532085) (lf 1532085)) (node (lf 193520556703776) (lf 1071975472126869578) (lf 193520556703776) (lf 193520556703776)) (lf 3375445))) (node (node (node (lf 1204363) (lf 10470088732) (lf 1204363) (lf 1204363)) (node (lf 12148088995) (lf 14362001480) (lf 12148088995) (lf 12148088995)) (node (lf 117661570228358) (lf 972888579582279692) (lf 117661570228358) (lf 117661570228358)) (lf 62129856716849)) (node (node (lf 647185) (lf 116557293224020) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 117655797940296) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7453250302382673575962) (lf 1712209) (lf 1712209)) (lf 140204243271870)) (node (node (lf 10182836931262867980292) (lf 128654135607336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 666609718516678668) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 909820589526040618) (lf 119311441748167) (lf 119311441748167)) (lf 3457325)) (node (node (lf 1286173) (lf 8412724202890844700724) (lf 1286173) (lf 1286173)) (node (lf 11732696719070564040734) (lf 7231979435594699227144) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1053967672365564066) (lf 3211615))) (node (node (node (lf 1122437) (lf 94567329103916) (lf 1122437) (lf 1122437)) (node (lf 1026919682631024772) (lf 123159530176596) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 120410416455883) (lf 7305658332095684329492) (lf 120410416455883) (lf 120410416455883)) (lf 1007667)) (node (node (lf 1433735) (lf 139647037456504) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 112158239932492) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7453250305681208459296) (lf 123709085556881) (lf 123709085556881)) (lf 3326217)) (node (node (lf 10256777031044682629126) (lf 112161729380396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 909820591069544490) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 972891880533131312) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 10537312397) (lf 123157516910646) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 972891877848776712) (lf 4765294659) (lf 4765294659)) (lf 108203214782563297027211302) (lf 3408231))) (node (node (node (lf 1122313) (lf 1138760) (lf 1122313) (lf 1122313)) (node (lf 819750800968704134) (lf 14630568026) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 42336231399437) (lf 7453178242589612261398) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 5436219409) (lf 128653330300956) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8634103164865969160278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 7010555472807673069606) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 14563942551) (lf 9371999926323713490988) (lf 14563942551) (lf 14563942551)) (node (lf 171527438237736) (lf 7305541231908302716936) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332690001999) (lf 118760007254078) (lf 53332690001999) (lf 53332690001999)) (lf 3342663)) (node (node (lf 10671579287) (lf 981884782378696758) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 8781316788803793485836) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 954865383637680186) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 7453277316283856453644) (lf 56629748359235) (lf 56629748359235)) (lf 132507192090831)) (node (node (lf 112709673787525) (lf 983047) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 139653681234026) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 7453376400973216923670) (lf 5302214727) (lf 5302214727)) (lf 25502367860)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 1080987063925211232) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761551708308) (lf 8781559997477323096102) (lf 118761551708308) (lf 118761551708308)) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1026919677798449204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1482909) (lf 972868788104249352) (lf 1482909) (lf 1482909)) (lf 15101198496) (lf 3490133))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 1597587) (lf 1597587)) (node (lf 11611218053) (lf 835656) (lf 11611218053) (lf 11611218053)) (node (lf 44535120453641) (lf 1071975467966119948) (lf 44535120453641) (lf 44535120453641)) (lf 16175194321)) (node (node (lf 647199) (lf 1144031961552699403) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 8053899336) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192783) (lf 7453340374375221149722) (lf 62128917192783) (lf 62128917192783)) (lf 3227907)) (node (node (lf 117108525670547) (lf 92367030386728) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703188) (lf 909804098797781004) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135804250415255) (lf 7453340386469849055280) (lf 135804250415255) (lf 135804250415255)) (lf 3244337)) (node (node (lf 18143888187405) (lf 1053941275965571124) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 972881982243979272) (lf 140200551866551) (lf 140200551866551)) (lf 195720855199812) (lf 3375457))) (node (node (node (lf 13221601413) (lf 981883684142137396) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 131955623329876) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314784459) (lf 7231916391796985692180) (lf 129207314784459) (lf 129207314784459)) (lf 111830139851395718072385586)) (node (node (lf 1695919) (lf 98966515908636) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 963886875335639124) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 7453340377673756033056) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293453)) (node (node (lf 12282159251) (lf 11543707692) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 936845487771353136) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002698) (lf 7453367415764194721854) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211583)) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 5682263784414951669772) (lf 6644359235) (lf 6644359235)) (lf 1867944) (lf 3359083))) (node (node (node (lf 9740205152082650513412) (lf 14227767307) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 139652607492186) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 6494001593950499291158) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147447)) (node (node (lf 14026940557) (lf 85769960620060) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1144031961552830550) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 7231979452087373643814) (lf 14698602707) (lf 14698602707)) (lf 3162395)) (node (node (lf 14563844233) (lf 102266661453876) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 7453151213295266594824) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 8781541999571487998020) (lf 52232909938767) (lf 52232909938767)) (lf 3195211)) (node (node (lf 1318945) (lf 1144014369366786102) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 7010456379322219577356) (lf 55531042054213) (lf 55531042054213)) (lf 130857655943338) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 8634103149472806371386) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 972881982512414732) (lf 56630687948871) (lf 56630687948871)) (lf 140203773485263)) (node (node (lf 6346382602072256233604) (lf 17046757502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 981896874993221704) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 972888580253368342) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902529118)) (node (node (lf 12013756563) (lf 11274879016) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 9371999957110039068772) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 7453277332776530870314) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 120407194820755) (lf 8043699249423435006004) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 972870987127537672) (lf 34638576148527) (lf 34638576148527)) (lf 7181475939) (lf 3424599))) (node (node (node (lf 872488965) (lf 11275395112) (lf 872488965) (lf 872488965)) (node (lf 15369314437) (lf 119860458373196) (lf 15369314437) (lf 15369314437)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 132507124760752)) (node (node (lf 1187975) (lf 123154631426144) (lf 1187975) (lf 1187975)) (node (lf 11879686285) (lf 139646433427528) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192777) (lf 7453376403172240179226) (lf 62128917192777) (lf 62128917192777)) (lf 3318163)) (node (node (lf 12147925125) (lf 981877085797302312) (lf 12147925125) (lf 12147925125)) (node (lf 3691405351) (lf 909811795379175450) (lf 3691405351) (lf 3691405351)) (node (lf 1108004270019068054) (lf 7453376415266868084784) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3473717)) (node (node (lf 1279039888305586188) (lf 1144013269855305780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551833759) (lf 882780300064096264) (lf 140200551833759) (lf 140200551833759)) (lf 61029808365607) (lf 3514795))) (node (node (node (lf 73735) (lf 12214255627) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 123159664394326) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 972881983049285652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859795)) (node (node (lf 2214731789) (lf 9371783744745506291740) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1053958868151615572) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898653840) (lf 891800693458386976) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3260687)) (node (node (lf 14429905047) (lf 8633995055385167888428) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 891820486613844036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698561738) (lf 972886383914434622) (lf 14698561738) (lf 14698561738)) (lf 3350935)) (node (node (lf 4228112411) (lf 100063611781174) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 6493920523659648335884) (lf 14161584323) (lf 14161584323)) (lf 61030076604459) (lf 3506539))) (node (node (node (lf 106507) (lf 14630838362) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 15033368672) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 972868789043773462) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679)) (node (node (lf 11879587985) (lf 963856090218020892) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 1008926171352268890) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569875) (lf 855775194974240806) (lf 14698569875) (lf 14698569875)) (lf 3293467)) (node (node (lf 118757323341960) (lf 116560312827956) (lf 118757323341960) (lf 118757323341960)) (node (lf 11585104749883086422042) (lf 7453160220494521352200) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 972888583474593862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391821)) (node (node (lf 10625756950164884652048) (lf 12482838586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 7010483400919983849484) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929895) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 9371999934020294885434) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 8781532961585907662860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913600174)) (node (node (lf 7527046286980775231620) (lf 9329115208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 116555078336584) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 7453205266386399789082) (lf 16040730831) (lf 16040730831)) (lf 17114775790)) (node (node (lf 29139004465171) (lf 119858042454056) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 1080992561483350122) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672326) (lf 7453376411968333201450) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260715)) (node (node (lf 8043492070650799079562) (lf 954862085102796852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705567) (lf 7453277314084833198088) (lf 69823216705567) (lf 69823216705567)) (lf 15369789635) (lf 3440987))) (node (node (node (lf 4630618117) (lf 1053934681110429736) (lf 4630618117) (lf 4630618117)) (node (lf 810742502202294404) (lf 13691191372) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 99739700883462732043010058) (lf 7305631310497920057364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974931)) (node (node (lf 1302667) (lf 139647305891942) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 963882478497087564) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 8781559990880253329434) (lf 123709085573325) (lf 123709085573325)) (lf 3211529)) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691307031) (lf 909818392046288934) (lf 3691307031) (lf 3691307031)) (node (lf 14564384981) (lf 7674755358550294872112) (lf 14564384981) (lf 14564384981)) (lf 3227961)) (node (node (lf 86322065875085) (lf 112162400469046) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019321196232862) (lf 7674755336560062316552) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 13208400242012121219142) (lf 3457381))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 131955757547606) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 7674755343157132083220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 991349)) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1144030862041350228) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 909815091967901728) (lf 5704933443) (lf 5704933443)) (lf 3195157)) (node (node (lf 10805764245) (lf 1008900882584829996) (lf 10805764245) (lf 10805764245)) (node (lf 3691421737) (lf 118761215451216) (lf 3691421737) (lf 3691421737)) (node (lf 120410617757850) (lf 909831584642318398) (lf 120410617757850) (lf 120410617757850)) (lf 3162439)) (node (node (lf 6375858207) (lf 954863183406465078) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 7453151215494289850380) (lf 15235342531) (lf 15235342531)) (lf 13355992209000575352874) (lf 3285391))) (node (node (node (lf 1155211) (lf 15301927012) (lf 1155211) (lf 1155211)) (node (lf 11879653513) (lf 131956697071716) (lf 11879653513) (lf 11879653513)) (node (lf 114362968260748) (lf 7453277321781414592534) (lf 114362968260748) (lf 114362968260748)) (lf 17114783927)) (node (node (lf 1204243) (lf 1026906483793362972) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1053962167626055770) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685304900) (lf 882796792738512934) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3490077)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 7453205256490795139080) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 118760544124998) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 10805829789) (lf 123157785346106) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311429) (lf 7231871351402665394188) (lf 125907840311429) (lf 125907840311429)) (lf 62129856897071) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p29129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c13f4f0583c60342781c14f02353c0610982429c7738ec1494da581063692776c05b1dd91b5e36b80b29d83016c7604eff81f61274068451b8a36146628c8da69dfb1d7c35e4ee180ae3b8277dc063084d3be675281fa9def0f2c76b4ef580ae09c4034800504a5393e72780b29de70b1c7104ef181f63bba3b7c8070edd3bbe04182d301a1116e042845a9ddb0cec12c430186020342728c6950af51d860598e51028d1b5605986d10daa20143fb86bd0ec201ac003841888bf021422f4eeb80c60b540684ee583ae01e47724ee986763882773c3450e293b9608283451cf93b8e149800f030d3b8613782f71bb6388276ec48700ae0f2c76e4edf80ae3b76217841a9db702cc36a8e7f00d91b6e36d80b29db3015c0a34ed78bae11126dfc57f1b7d3b5636880b29c47388c12a4ec99d9202ca3f7c80d0fde193a769c63506193b461b783a09d9f39fc3974ecd81ba09bc1608714897b15fc25e4e318c4a0c3238ac0571cc21eac38a8253001e00147184e6180ae1b143758e609c9f393c12b4ecb81660e9c764c6d70ea71f7c3a94ec7856e3b1631a83089c6702cc71981fa9d870a941824ec1820a075403d836f068a061c7558e550de53afe3d587209d77075c03c8eba8ebb1fdc3ae47678eae1d9a75ec63106193aee1d081870eaa1eac37b4eb9809a0acc75bc215047d1b4e36980b29b7f02cc25e8dbf0da13ad674081f49d670144109823e9d5f015c06a8eae9d6302e41824eaf811601ac756ce7f0d993aae08281449d5313842b085508e8720343a14ea780ae03740e781f5028a3a9672a87069d471f7c38f4ea1851e3a7e04587210f561b3a74ec0ed056e0c1274dc12314993a6603f80ed056e39c274bc68f0ff6203440546bb8d761e3a3cec80d0f393a5672a871c8ffb1ffc3fe46d98db202ca3c4c80d0f11376638c8dd905e13a4e12f83549d23131431b469b8ce615a434d4e8f862e0e6c1ba47e781d61f9a746c49f01a13a2e07486b69d13016c36b87130166181412c4e3b816638ec38d4e87900a1c62742c2110b760962741c7f70e213a063838e7f8fee1b0273cc05b04de39e273ec059016639440a54e7b8e560bda3a0c8190e8139e601c80689cef201c36542f39c3a0bca6d3c64f0d1e369c3f64e758d36205e3478da7102d38a63278e290f7139ce0778e71809a025a737c07b00b60844732828f0e1e39b6403871a9c9f393c3884e4980b6399235bc07f0086025a355c70d0e2a1aac35b86bd0eca3922735c6d501653926724806c9cd31fdc3b04e678e2a1eac3b24e6584220952731c3cb0a3a107a358c05901be09cc05986d10daa1aac35886bd0dce398603480030289397e0238dc09cbb022c17886cb0e5b201c3964e5b810a396624d80d09caf39440594e4d9c9a02ca72ac7f70dcd394e0718e1e9ca31b9c727c7f70da9393636b8e4b9baa0512399c6b70e653926003841a8fcf01fc0e187e68dc720143714e4780d2386e0598e1b0d7939163ef86f49c5b38b43864e4383aa0512720c8050e1938fe40386f08ebf20143af4e3d81661bc471dc8070da538e603d82bf01c638d271bc05b04da094c0fa870d100a1c0a71ac1f5016638ce70d8702834302040d046e98dd21f7c3894e31828a01a4717c6e31c5b201435e4e2b900e1b7a714c8190fd9092604182489c4f1adc38a4e2590361f4640687d09c471c5405986b70db1092616e829e8483090400e82489c4308441294e1f85e23876059872b1c37201436847e78096025a315c62b0d731ae43f34e198cd21a6470bcd990d09385600f8031047d384e0248db4877b129c23d41a5810206921ddc3bd01960eea708c4b71bc9383e10e821f0cb91aee35d88029c1b055c1ac4e0b8cd61a12704c6691bf537de6fb87409c0f03e41064e018cee104c28f45858d1e1614700880a9c0b19d434d4e038b021e24700c80d0f6137fe273853f1bfb04d42874dfb8d0e1a6a3f8c7f10c9d1bee37d878b8ffe1e2a3a4c7a30f6e1d223cdc8190f3537e63cd8df790321fe26fac0f7060937ce28f87870f2720643c947358ffe1cd26f8c02d005e169a6f7c2dd053537b616d829c9bd70fec23d4de9889e11ea6f3c6870d2e18a440b88190fc937963428de38b02135e3fe87ff0f65133626680bd09ad378633184db09fd377e00d802f0809377610a82b10535376e3868dd9900a1caa3a6c8050e99375e3b18dd58fbe1ba26e9c0c3019200ca6e8c6610b5e373e34787bd0ffe203a10cc2170432197229ac5351b9b019425084228843019425084209b97194432b85369b932c4433e8ae28f4b20143d24dc7816e03141064dc5929e0e245034dc38196083213fc05f01e609fc03a4dc180be0a0c03a4dbf900a1dfa6dec2d90c4114e629c86530a6936ee6dc85349b6302141ea8db09b7312746dbc06507a6108a6dac05f01ea01d26d9c05f093a108a6d8c4730936115a6d7c49d084136b611e822d006536ae2a78da98d1e1e6c6d3c8191011369616f829e9b47086c14d45df8d1610ec2ef4da18ff61eee40687ba9b3f1a2c15487278d1e1c9c3f488109b3b196c32981e703d20d5a6cdc68b087615526ccc7f91b2f206440b4d958232067a6b4c4eb09da00ca67bcd691ab216ec67b4d9384360b6c1344d918d161584270854e9b1f12c46c546858cbe1a126c6c4b3096e2b0a6c5c4130865) (ReplayFast.packedGroup 6 0x9a6031826884cb018c132426380c6098a133c06304cd0a8e04182a28537020c14d429d81060a7214fc083053d1c660418da28543020c150442380ca108a0aec06102b9026603f8098812f01fc04b409d80fe0272386c0811b29067e040819e833b02040ce41a38102068a212c0650849109e032842688430f6c21046f781ea397a36fc0631b251ade1728e8c8167392c0598cf31a5e32bc68c82c100f2084436f8ccf01c61adc60a82a704da376235bcd2f0dbe333c6578d1916a62d4435b8bab0d821bbe62a81631ab91b0613780e3039a084403c82c100b6040c0d480391cf21af440286a90dde1c3400a86c11e651ade69786df199e038c65781cd1a32084403c82c101d2010c0b08c5504da06a40fa87090fbe1c7c14782a50d6e09061c78283048208fc49385a10be11b7e68c8211195e01e469782c102be315436f8c1501b20a9c01e81ad1d411b7e657815f18aa040c68c821100f234bc160805b16a62d4403f80eb02ca2eac06f826f007239e435e86bf100a201c354870d0e321b7c00a8e651c420a3c2cd8679066e0a940268097034e1b2e09484df1b4d1b060c48e651c42166c27283710cf2369a059ce4b0dee38b479b82c301661b046518b7b17e6329c64f826f00ee0a9c108828f0e5a3c6a360c1d70d82016c3658b951812331c06f826f006e06ac368ceb500d11b2e03c82c306de084414986cb04de3ba2365c2c316fe1c845b446c180f20b0c6728b8b1986300c1b780df035600dc1538e9e81673cd46538c0902be31340d68ce5172a09bc06f805b03ae01e401c82c31cf21af435f86c1100a201c3fb86d10d961cbc059808d05ee1184242862509563c7c6914f35858601ec79a8ca316f62fcc10880df04de0a9c6eccdd9051d3cd603d815f0586075c1b78f4504220a4c38e87f71e693d1e5b781ad16d13d1603d8c0318920a9c08181ad05221bd40c34e2d8dee38b479bccab19d21c4668b807906de0b3410887109e6701e408181a9030d38b637b8e4b1c5a329c6728b9503ae3ccc6638f371e8731347a0c1631a493cfe2f88f3d8b4600ca79dc47909a13cde06f81a91d6a39e2799cce504de037c161807f01d6057c6268e790d821fdc39782f1054a01340e280969c5b1bdc7258e2d1e663cdc5bd8c9f1ce630e479cc16319793cde108807b05860dbc388c2930e3a1fdc3884f3385862e2c6518cc301be075c1b78ed11892058c6854e7383a209bc06f821100b601ec161807f1cf21af436088050fee1b4438c87070e5e02cc14781fb03ea0bdc15284af034e39cc65d4ed183523b22716c07b05861bdc7258ed10422057c79a87f70e3a0a4c1b78b7b18723cc47168f329e6b0b0c388c7111e67016c19d8f131c413cc606f8e789da303ac03d82c30dee392c5c58ca300ae037c0eb836f02be31241398039020601a435e88050dde1c640c381a71ce11c6e075807f0576025a37bc6f7195633a468b82cd00f208441b782930e36201c3a781d706763b4237bce4b0dee0cec136828312211c8606c82a703561c82794cf29035606a45ef4f2997f606b4620472180f60dbc14987210f561b3c771800301153c6e1618f1a9e471c443fb8f2a9dd31c743fb871100b60b0c7744f1b81c60bc278ac33b1e293b8e03d81d706de3c8c0c346f785863394651807b03ae0dbc0b28cc301c63a9460182a703560a4439087ab0d9e1bdc7994ea581c60dbc0eb82c301d23a9415286b7034e3b2637881f49d5715fc68646f180f61c2438287df100e1c7c3788ee29d4b0b0c1b780e303ae01ec148871b100e1c140b081f503523122396c72d0e353a7e74f82909c973b247528cf31a5e34646428caf020a0754160805b067e09b47108e4b0e253a967528cab19d2345c63f807903ae0dbc1668211068a3ca2752cf2f1e623aac6538c7b1812036478d8cc70356075c3798ea503e93c6e0788e5e9d570b0c03d82111d563c6c6334f338116000c0c34eab842201ec02d82c3068a3ccc1a2821100f6016c161836f1d560a4a799cbf3054e0a3c755ceab0e393cc61618ce5194631d4601807b03ae0dbc08282a705221c843d586f7030e06ac0d68cc302d63122797c0e91cbd3cb617882a5050608fa755c7f70e223aaa795c07b01d21c1c38e81f5051e069c15286b69e370dbc149871d0fee1c4402d82c31e1e3aae1368e208de7075c02d83451d551b9e6518c7500b2075c672836f01d20b0c37981a71ce21b9c38e46f398ea041402c81d706de01ec0c386f30dcf1fdc3738f0f1d553b267648f1b195d3c9e018802f048e37ac0a04f0d804200bc2114ec99e1a33a46728b8b194631d47878e609ce301ec03f8291054a39c2730c1d71cc115be2b8856f1d920ea2786cf0f059a3c9c5bd8cab18ce037c1378f0c9e4f0b3403c81d71e4e0dbc1088f2985261c6c403874f1da13c9e7938d16885301942144f27859a075c63d8b951e3b09bc78e4f259caa1d42791c6f505253c86277855c9d47183435246f59d461bd278fc0f909a13986161827301be3b4473087558f561d5278ec0df0e293c56166805b03ae3b4478a8e209e2709b47894f1b99e634bc5d58c850582037c1378f1983aa3c5e19f87149e2b1c443fb87509e2709c45cf4f119e1e156c4e24f0f86760cf463a4f0d83b61c523bac7570ee93c2e40286ee9e1304040a24f0781e601d602f807484ff)) (q (ReplayFast.packedGroup 6 0x16c1ad84ab1a5e32ac68b8b491696303c164836f03ae01e410882930e3a1c7c7368e831c8a1d4c12c83a90ce2386c66481ab01ae062c36985730c0a392e40b86969c3734bc108871118a60b241b7833505261c74741825302d63c4a388c1ad1cc112ae1ad8367016612ac3888ca71a32302466381d703560d4c1368e1b172a00dc3684e1b84da30246638ca7035605840e482831191347e40584ad8f6a1602255c36704da02cc1b38711194e0d6c604835301b234640eb80790582016c0b28b95006e12ac3878e271c8239dc36286d90e5601b424282f71ce212b40468d251a46118468f80f9099d12ae68c8c0906a62e54160833504a6095c0078e711c9603640eb80790582016c2558e1b1e6139c60d68e4b82be31326f3c77d10152d4e26e83eb09fd12ae01b80d90582075c5a986bd0d7e1b14785874d1cee1ccc0c483a7011a0bdc33886050ae612ac6f34b5380da2d4c692471186ce0b041ad80b3066a08443888bf3054e392c147471184220b043888e4b8e3a3a0c13682528e9f3a0c6f6471185260a3c1b782a718290d6e1b3835b0e9e34bc3888caa8e9f0d6c1b380b3066a1d3c6538b951c96331c4028e679bde3d0c63d4e4b81be09bc68c81d700f20b0403f805b066a0d4c030814f02be313479886bd0d8a39043a687b70e66094c12b83a7090a0bdc10786910c0a1894694804d1e7e186a38dc04d038a1c6a68fc5891a4e122c6914b53890a104468f852d084d1d3e1b3835b01660cd4725874f17562d445a98caf199e201436086ef8dde32123a7c21105820cd4733826f16f60dbc71082931cda1d3a733c21105820cd46f6870f1cda0a4c1b78b7b193e39cc4028c391e72319a725c21105820cd47258bab04de37b43878e271cda1b1414782a50fce3cc462a4e4b866a3c4c10882c11bda1c3c7138e6d0d8a0a4c147836f054a2dec3f38f3118710d6e1b380b3066a0d6c6978cab1a2e0b241b781d704221d46742829286b70d6c1b380b3066a392c3a88cc704da038c65381cd0582010c0b08c4d0352040c71b81f5041e0014383870b0dc21ccc093832b1e591d4616082110ea232bc64f81d101c609b47918dec8ea309b43a84e618206390a3a8c211058237b43878e6d05260a3c1b782a5199e3a2c0e681a71c6d0d6e059816506a70d4c32a835a8dcf399c20d436781660cd46518cf319ca33a41b782c906ce300c15382910e3e1d4c7104367994633cc0eb8ce505920dbc67480b3066a01fc3738b8b01be398463a80611d12330c1d08e790ea21d3c624873f1cda012c08482930522083c00782a500663aec0d38e71013e03bc73a832b04e60d9a744cca31cc231d406f81d705920dbc0af8c4904e600e41d080691cfe1d42742c71f0ea60e82373cca319e6339467486e71d4a05946614e79839a3b422b7c1df0add38de0718e369bb30afc6ec4e75803e3c9a72ec0771cb9388e02d8e229c9f016c7274e6f8d0e39d2732c2cf1d11398e06e8ef49ca30b0477046ab80ba1aaa6e6c3db1b99390e1648ee2897b122c25e4e2d85860bda70cc07d1dad381603e8ef6903312647284815859a3b92409c05d1d0920462488e62901f01dc757480d839e3c22404c0651dfd201e0e78ed8900b073c76647ff89123b7a3fbc2c71cdd1fc63468e8e8fd31a1c70c47e38d0e3812036c05700d901a602b806880df015c037406b80ae01aa038c05700e1178634485e08bbb1a242ee45db8d12176a2a9c68b0aa5153e345854e830f01e40c3425380b6094a147c07b051d062603c8188831f01e40c7441b80ba106a045c0770115110603e84408833017420c441f80ba107a20ec05d0839062e03c818a84b3016c12c425580b6095212bc05b04ad052e02c814a828f01640a3414980b205220a2c059028910fe03e843e888701f4221408d80ee02323f0c4b508d50cbe332832e8a0b198c28245038cc6140a280c6630a010a4e03d8292888b01f422246978d0e1a5a1b9c68d06e5155634585548aa31a2c2a843778d1a0dda1bac68d06e913fe33184fe8d331a1c34c429180f60a420c6c079031916be33085ae8b5719842d545ad8cc216b23efc7ff0fe11f263ff87c88f2f1ffc3cb47bd8ffe1ef23ecc80d10111dde40687768df3203437c46af8fee1aba39fc7f70e7d1b863fb86e08f6f201476a46a9900a1aa23acc8050fb11d2e3ac874a8e771d6439d47298eb21ca2380c7590e011ed63db87b48f471edc3d147998f6e1e623c7c7b70f1d1df63db877c8edb1edc3b646ff8f6e1bfa1e8c7e907a11f563f487d48f971fa43e5477b8fd21dea3b5c7e90ed51efe3f487be8d6b206435a47cf90321f3a3e2c8190f891d5e3ab87e28f5b1d5c3d647858eae1e123d5c7ab0fc11ea63ef87a88e131f7c38446ad900e1ab2347c8150d1d202e409868e9013202c34747f590121a3a3f9c8110d1d1fb6407868e8c9f1fd4327475b8fe6193a35ac7ed0c9d0f463ad83d0802b1ad400a46b38d660052357c6af00291ab635680148d531aa400a46d181ba015c3684e2186de075c16483a09bdf015c0e680df04de00e40d486d09bdb016c7794ddd820a01647214dc1893a3bea6d7c68b1d511a6e343869a9b47020c6f64d95810637ba6c9c0831bb91cb602a8dc08e4301946d74457810a115a04fc07f013d026e03f809a84c3018c1304459810a116222ec08508b9) (ReplayFast.packedGroup 6 0xb041368b2d1e6631ec0b48d24965f3c6c1b94b2d839a038c37586e30e661c0c17881f5054a069c0d58e8b1811090600a824101ce037c69186f7172909063668015194e09041368b9505823c6463d81671a491b861e8875a8d8316742f842418d9a005465382c10d821b840ea82408dc305ac626810300f2016c5968e6b1caa1b82596cd270dee348a370c14504811b0619f824182ca31ea00ac6cd0422005415380d900f609b46ec40158d9a00541368bf3042202cc36080e30dc2073c633824116f63ce4136821105820e5461c8f310d7a39047438ded05260cdc1ba8741166e2cd43fa424180f637641528e8b009a0902370c0e304da0134108807b1bb20a943708b7b165a30e459d80bb017203bc65d8c6300d201c465e803b085e32cc7478cb6965b038c160805b00723cc436886bd0d861b140d387b70e121ccc04b81fb05ee03bc2578cba8dc309b410880e300f63764152807f0582016c02f80e91d163cac0d38e831c7238dc0fa8e49090a0cfc3858c670e6607ac17b80d10bfa0b9465f46c1802a2fcc38d8c9e802b1b3405980150dc209b45978b2d1dc231645b486c1191b2f7c0b18c2698b309b477081eb039a07bc62c81611e51316613680e30582016c71c81f50e0e1c2c3818e830e66392417b85fd18560b9463046e1802a1b3405986e11e6e09bc0e680e3042201ec62c804b1bde37641528b3b017602e40778c9518c63b8c0348071007610bc64681631b0932366468c8f1d1e325a64acc9502c6360a59dc04b167537be1378e7098c70b0466e4c5984de0734071821100f6016c6f78dd9054a013462c80ef18be318c771c0e30afe3b8a62cc0970136069c71c86d11dd200ec23c8c589e6f09b40e68e7116ee01840f58f3703522dbc0b18bc09dc73b8c0fd4f3784da01fc07182c100b638e40fa84850e0e1c2c74187331c920bdc2fe8bc505ca03440778bc309162efa79acd8709323612799c33f1bb91b8607486cd04da1b82797c5b10cb93cb618a83729e4f18942e646cd99461b346724f2381de0b1c108805b006a00ec699847901360a9414787f70e3a39b473f86d31b7201c42088d369e3f00e40e6807901c20b1c02d80690d7a3bdc3db4f1b8e821fd2784c031080d3bee3db86db0d7a1d9c77d4eff8432090a77dc06d000e106277bc48b1a853bd628e814a9de703441728d449a4f122c693470585ca1882370c0150d9a1bdc10880430e0a0a94370809a8e0b038c3824ee998be122c6314ee589162f0a771c0b901760afc630870296730cd41dc4417882e0ee2365c5f10b3a169412340158d9a09b400a44ab87a610a200ac6cd04220afc00a80df16721b2c2558bfa99bb1af4630c2111dc51b2e59c801501be1b3410882bf0d96057c77084ab854e00dc25546cb9672005406f86cd0422016c15f807b1ce231841538b2d165e2f7c08180391e621af435f8e7f1c823a1c3548e2b04a63924149859b06820cdc36583c5090a10542118c208d9739ac0bf86ca98c3084415f828f0e3a39fc6304b398e361b3466e8b389dc739047438e7984a639e41494cdd9ce231ac0b18cdc9dbf0a9459dc1c7012d1bd60c386f505252ce638d8015009a2cec59c80df0d9a084402d82bf00f631040818f3100721af435f8e411d0e1aa471582531c920a3c149859b0cf20a941b886cb034e05fc04b87b701de336c2458cde9db308641234ed79cfe01b2630cf3118c2059c6184c619e623182768c74f0e392ece1dd83b90cfa105e172869e802b1b3400a80d9082e2fec5b481651dc11b3e0af8bde882f0054073871b16fe1bdc66d403f8c122f1200ac6cd04220afc768801517f62dfc153828f1d7e1b3c76b8bfb1e523b6462040158422016c15f807b1dbe2da415387f7051e1c7475f8e550d9e3b8c0af8b7703aa04140a386d90a2e105c2428bb908520f141e98015007e2eca771cb691e8e3b645b74edf82d6059477082a71dbd3b867388be89dbf084415f828f1d7e1b3c7388c3117d200f40d6808a9db300f40454ed782c23b3276ac15f1ce22dda768c71b16fe010c15d82411d153b367388c6a9d77071404b4eaf9b9e16aa738c33f1cbb37b43748ddc8e0b01ec6ec46cd8d9a330c72e87051ce13aa63cc864e8e0b09ac02380e3039a0afc7428c03035607d43828e771cda0a9c0458005051d3a1607480749cf30cd41b683b89cbb1b3466180e31cf22e2c72e805701c6073415f807b009a3a946248ea9054a3abc01d8cfb1d0a069c04b80ef1a123a7c03886bd0d861b143db87090e6607ec25782f69d0b015c07182bf1c7207d424287070e161ccc17b86251d0a3ad673f80709d0b013474f8e849d5f015c07182bf00f601a436886bd0d861b140d387b70e121ccc04b81fb05ee03bc2578d089d530afc03d82f11bb21cbc00283669d4b07340d480390da13a8623c809a9d3f10bc6858d011d1f142c744c5b507a61022742cd0901de3cea73cc6cd1986038c7978e5d980606ac15382bf00f639740028dd89ceb0a94396c09b0dee1b86396847a8d9b1c6c60182a701b239d4738816b189206b4081803d01161b343708e5502ca31d46ee835f024d39d660180d9054e0afc7398c49035a00f472e4e7382da342a738c27317150f5e1ec83d70cb9386e24c8d0c9a5f01a47178ddc89570a3c38e83679cfe01a21adc67d0d3d02ce059833506ce))) (q (q (ReplayFast.packedGroup 6 0x6ac7948b7f199e0dbc149871d1caa1bcc0b08c6a879b08442b183cd17561c447608b3e879b0f340238165101d0f3610887111d820f322b1c087058e08440d6856317563d1c1b782930e3a3954379815f16ed158e2b1816b18a9158e163821106de0a4c38e8e550de60f360b2816b18610be608382c7042201ec02d82f90dba1d441e6818b97562dfc1b786f1052607dc38f8e6d1c8a1b4c0c5856317850f366148c15079a2fea614c0150086300e1428074901f203c64246dd85f2041c10886dd1756390c7608103167f2ddc0af8b6e8dbb0be40838b3f182a3b0436e4b3f838a2cfa407ce71074b09ac03a42f9802a041c163821100f6016c17c8c030ea2203c5d5836f05261c7c73687530da612145e1848b09322efc5e286330c421a441d2480f858e084440781a7058e084474582a5051e1c7472a8c29199e06a462a81610add30a60d38e8b054a010c03a8211058e0a3c38e8e8304d6303e19d8dec98070be40d38107058e084403d805b167e2eac5b4836f03ae01fc149871d1cda395436986f3090a2ddc5a0c0611e092cfe08382c70422005474c8c1506de0a4c38e8e550de61b760b28be88adf3ccc64242f9834e041c00a856f05f22da415c86dc85f30b1c10882f9101f3054794836f05261c7472a86f302c22fa217cc1a705f11d460eb81cd199d1b760d38e8b012e2dfc02581a916dd15be00a82d9058e084403d805b0ade2eac5e28bc306de075c24c8e3a8adf005416c82c700f6016c0b2835305f230546158c2917d20dbc7878f11093215bc40a42f99d16010c17c807485130dbc0eb833b0ea1041e00a8b3f19462d046728b9f17163164601803701aa1b7416b8cc9181e330c0e68c7518fe02f407d8d0919f601ac40786bd0d860a247858709030e062c0fb81070afe36aa67dc431085e33ec6db8d0098ff0b2c68781cd01aa00dc5a08b3f18fe1af435f86c31e1639dc384808b03ee0a94144830b030e062c3fa8633020e1e6c684857f0a9d31d600a8ca3173e2e2c62c8c03181e330c0e68cc901aa00dc02b80791a1a03ec6848c7500d61af435f86c30f6e39dc384808d095207da63ac0d5006e015c218842f19f6340402a85b507a631d420386c908c20232686c01519462e7c5c58c5918061b7466480d5181e330c0e6803700ae01e468686bd0d7e1b0c3db8e770e12121404681f708c215f425484cf1a1134360e68cc905ae035401b805700f201a463f826b1a1e0c14152808b0d92386c3db4c0f802a2e7c62c8c03181e1b7263fc06904d63af2607cca3181e2e2a63ac0790f6e122c6864c0f81ee332416b80d5006e303c35f8e77011631261528c74981f03dc034826b18fd1b765cf8b8b18b2300c06a803719ca328c00a8cf305920dbc0eb8d1718c6325437886c90d7a09ac045808d00d60a9423086dd1892349c6848c0f01f6330c0fb857d060a033c2674d2780a210c474f8cfa981f328c6728c5918062e7c5c5803719e6345c06a8c9504d6318c364808d0d7a01ac04582a5181e1b7663186dd02061c440938129041e0cac1f5823f00aa33ea68bcca318b2300c664c1ab035a303c6614c7f856a0c1263ac2810609316600a8c7504d6316416b8e9c98b3328c6728c7f198633cc62c8b9f171603741e64c7f838a3a6400a4c75802a03b403f8b9f1716328c672871b1986037463f8c9519e60b5c63a8039189232ae0e38e9898eb03740e6805700f201a435e86c31cfe1b8c785870903ee32ac63a8105100e06242b08d0c995701840f580d1090a39ac1658d0f0d6e3aac6844c9598c61af40348003000a390a631c36f05923c2c7438c63001e0a4a63fc0ed034e06a4624804b0572025a631c36f03ae061a62cc01518a7069c74c4c0f9ce631221e6c2c906de0f325cfc27f002920fe0148825107e04cc36082449697071c74546cd8e3e05843a98f0f1c410f360e68ec88213183c06840b385721f9a00ac015195601e468b8ce9058e016c05986cd173e3c4c7388c7f03d60f3466481cd01ba04246078037035601a435e86bf0d861edc73b870918c2121404681f7017611842be84a9099e34fa084c10901de34fc78f8c5302c63502084c07f01ba07340f5806100f20b1c02d81091a6e31643db86bd00d201c4791842f1a7d042603f80dd039a01e4163805b021234fc79186b700d2351435e8c630f6d042606e81cd03d601e4163805b1e3e3bdc62986d90212389c6f683351a4e05725a4c10902b90f3668b8e7118fe084403c82c700b62d2c5a48c9501a6029c07080d51a7e303c03f86b71a8a34cc69b85bb0fee3924152870f0e2e1f9c736875718a60a4c303860b020600e41b886ad079e0f346a1862d0d26360e35c875a9a6712742138d278a5a350264ac21100f2016c64a8c0f006e01a435e86bf1cee38ac0af8c53020606b43548129011a0f1427d846107d234cc691c055080932560f5806104220b1c02d8d4301d601fc03c81d9192a121424c8ef2992b1b4c3db8e6d0d7a0a3c03482a500721f9c6294c638932350a35bc1eb00c21ada366c01519d2345c1638cab0d9a332437b8d3f1dee03940e6807900b639ac72a8f3318fe05a46a04c59890a125c77946cd81e21b341358b2d808e01d2366c0151a2e33a46558e7102ca31fa120c3d7081100563668015194e09046638b2d172a0b0413680e31e32399a596cca7198e) (ReplayFast.packedGroup 6 0x294069807f041e2c8c5928b6f02061c6c0948b7f0dea03941b88bbf07d239c45bb81eb0d6e20245e28bc3177216ec724870f0e2e38fc3b387570312182c2b8854b0d26107c1e78da687d309ac763403f814e0294069871d0fb60a3c152830b0c4a18cc01f42898fbe1e7c2a7420f8086034c601418d807a041c0c68289041e0fa42548b6901ae2dfa107c18d020e084401e80a5041e012c06984a9074a39c40b08c8489530844052836f0d9a0a4a144c18d020e084401e80a502d6083e1448baa831b041c108803d014a00540c6827f041d0fa660a80d7199d0e661088186841f2eac7308b6e831b069c0c68e991e5106360d38563031a3a640b28b68831b084474c8c1517d20dbc3798e950525061e1b7833b1da20a4a094cb6f03522dfa093c3451cb90236309869e807b00f400a8107011a083c0938c4d194e09c40948c09006e01a435e86e31e663d0463d4129824e32ac626412784e20e5465382e9020600e403486bd0d7e3c2c73b8e2b0732049c094832d07d2302404582a90e461d043cd8373030e06340ec84dd0a9d0fa66538271007201a435e86e31e6631ec0f58e7f05ae01e402d807f01da3a6415b871b0316331c24281cd1cd60b3c18583a70c2634a21ccc1a7035a3a64604420f811a00f46538b47020e00541748d19059a075c138833b1e3231ec1408399059a09c419d81d7168e0ba4081803900d21af435f8f0b1c8239dc129820f07d230240d684a887d309c401c80690d7e38ac081804d056e3a6411f81a70656049a1cccc4d0732302401b80690d7a1afc7858e411cee094c00783e90953022c6cf818887d306ac0af8cc687330b34138833b056e3a643f381a7198e1b440fa80050e0e3a0c1294183894a108a046c03d002a09fc5ca403d820e005401e808d0732060c5f9827107d1105607d8ed287d300dc59b8b35072a0b1c10880690d7a39047438ded05260f3618b8f1b06e90e6613883cd03b207341cc8cde879b09c40c182d7079a02e420a83e9006e00e464643e9858e0fa220ac2c71dc200dc1f4ccdd00d10f3610882c70b360a3c16b8c488733060c16b82c703ca318435e8069006e00e43678ee0831701840f580d083070b5c1408e9c811b00f40468015020e060c657827117e600dc03486bd1c82303a0c1ccaf030609c40e88c9f03161af4034803903ef3a640e18c3883170b1c1088e411d0e37b41cc8292830732bc0c18c9f04e203b41638211067637b438787131c4e39b438486c5051e07d403482a5034e00d404b4183995e0b1c1088271067637b43878e271cda1b141478069054a00e43f38c3882ff19f4351408d807a041c00a808d01da03dc0bf8ccf04e239c475286ee82ff1d44163821106de0a4c138859a811b00f40838271007a041c163821100f6016c00a818b03ee075c3a883cd182a00dc03486bd0d7e3a1c73b8e2b052605fc0c1815f011a1aa462a8461078a04a427d83e91a46353a1e6c71b0ea107de00a8107007a062c163821100f6016c20a859b05261a341b7837116a2305401b80690d7a1afc3618e410f6e39dc71587091bda39242428679079a31540af8ccf035602340fb84610afa12a46ad863509a50f3678583cc8b370b1c03d805b0e3a39b473f8e830da601a40388e49090a00ec01b8411183636dc6104415802a041c01e818b082a0adc2cd8ccf1d4a2cec62a459b80fe0184163807b00b6078c3f38c55007201a435e87b7090a034416c8d610932357a20acc5319290f3608181ad0d52062404681290b36105427283e90dc1062e1638211079a32141b78c950526069c38e8e7f00d200dc0c543cd858e3c6201ec107002a00f41e686b384fe2dea1e8c6170d3d0f3616b82c7042201ec02d83cd017203cc07b80fb16fe2efc0e683d104d63b9436986d91cda1eac149828f06da0a941df83070d221894318803e87a3073477282f8879b0b5c163821100f6016c13f86f116fe07341e6826b060a0c3415286310c6a0a3c5e28bbf1cda123436943cd84fe1bc45bf81cd0dba2ddc0f5806105ae0f445b481ab079a006414086b287a307341e846f184fe1b745bb816717811b7616b82c7042201ec02d81d51e6639c43728dd504d639b436b828f054a0c243188635178a12345df46c9803201d2359c825107e072226fc60d0bdd0f4603f83cd81a2121417c43a787160efa17cc2c7042201ec02d8e6b0db23a0c75f8e7883173a645f4403d820e0b1c108807b00b6005401e80f301da03dc07d8b7b17562dfc5b48751177e0dbc0d586f10dea0a4c63181f7000639b436486d30952023201ec107058e084403d805b002a062c6578b7b05f2327c0e883cd17e600f463383d1067607d438587030e121d543db83a7090a1a447328cbf0c6236f21e8c1af02c230e201ec3cd17e60be464f81d1166e2cd4163821100f6016c1a286dd187200f40d7880d02021b943758dd50d6639dc7158e270dae0234094825907d2137c2cd841507a21fca36ec16f19790f3602182b70e590be636e82f9079a010c19d81c318720b1c10881db020205143728e6d1cea0a3a36ece9905f32fcc17c83cd82ca319a17cc34503b60be40b58c3885f30b1c108807b00b600f408081450dca1bac6ea86ad1c4e1b5c1e28259090a10542118cb68317041c163821100f6016c00a82f9079a1d4436e827f03151b7604382c70422)) (q (ReplayFast.packedGroup 6 0x175c6764d238cf216646d34d19872a315a68bc4b30c51343e2ca86611b4d343625a8d1e9a132fec2c14ce5810a020c360807f005600646724d018c9e33ee3c784fe8d3317d434c4cf38bea0e543504ce58812120239bc7bf0e6d14f629e880c8d531aa473d471d8e3a1a3a670c08500fe131423f4cdf8b2e16b266ec0850102156a66dc43b0bb5335614585dc99a710ec2a74ccf89ba1402663c0850102331a664c73b0f21331e274855c9987139c29f850e997f00dc0344cbd8fe61ae431447478faa1d1a315c62b0fe532ce3df85aa8dc31b842ee4caf902e1a62654c5410b19326e1458ca8992b021404184de98af1a345974bef97ee2fba44cccaf10be02fc060807f0102315c0b18167192a0ee444c882903022fba44cc85910be02fc013815d18ae03041dc852f07361a8c44c4c95804e02fc0ae8cb310f1315e05f802702ba32cc64d8878987b315c0d68c1697ef325461e81ad17ed326e05f8caf10be03041dc8859105202040c08cbd19612fbe5f78c9a997b03040148081067609a46524cbb8aca154265bccb119a206ac60b4cb3810a02047904caf912a0e3c42c8361109932ae35d8500994f021403f847e994713743f34c9f8ea213fa61ac65f0d0a1fec3dd87d90c8616b25f7cc35035e2fba64ac1a903562f625fec1ad17f9323e16d821b04c532367178144990b0b54109827584ea098a63fc04f013531ee0ab84e70a6d315634386010fb2206c62a4b2f85162cba110c2210446197263ac21304f2098a635c5bb0839319e082876098c72d4422f4c6180fa12443db4c5983d20e0c0ce4c558ce21a62629c0f7189b07940684c4b894a109a624c635093a1342620c2d3055a30e610a829a984b01846124c318b2e16aa232c46508c62f6a615c6b9100130a63c587d2879f0f3c20c4c2580ca14e260dc0f901d62f8260ac2c1058a312a601cead01152fee3da880a97e7020c16e80d097d304040828bce8ec301643b04bc580aa00ca5e1c62705ed2efe0f3811102b92ee60e78e5702912eae0f4838305ba0ee25cfc08908e21ace35981b4972b1e8c41087a10faa17e42ed863d0d2d0c3e076809a860f0c3c05d830696ff36646fd4b7b89a2163a5bbc33d18ed2dbe2ca85ac96d3136c280481d89b61a6c280878b10392d4627785589697042c0ce4b4789d2143259fc2df1b25102e3de87d28807100c00f840a96771fcc35c862c966f03bc04d4b3589d2143a592c4e90a252c8e274883f87f6144a412c1570d0214ea408c3190fed203e34083568e4f1c9c155480d89ce143a404c44f0ab91fde340815706ad1f9e28087518f1e202a396c59d0bd51c8e22785568e3f1ec42c0471d8e0206d2388c2dd077d1c2e25a846c8dfb16842cf80328deb13a42ab43018ca6155a17dc2fb06011bce100858e8de3185430980d10402132c2c742098c2a0342100c20904020342377c1e90d451b863ea87f28dbb1fd418a874106ed1b4674b86848d9f0c541bb41f783ee3c3c19f8cf28bc3165c2f046cd8946187a35fc4dd0aa91ace3bd86fc8d5b016c3b28e691c4e39ac00582548d5301f424987b68d2701fc07580d08c67006c11f459b8f961d6a2b7c04f01310ea61b783a88ac7116c22f83d50905152e20d8efd00d9134e02c851d1022375c0a544a985860e82207c03b085a106c1e7cefd00d50e66021809885730b64319820f893e187a0fbcf0f190906360f381110339061e1408ec4824f03cc0248c02820f13bc2ab40db821607840dc819c816706740d081190aad02862d28f3c80df19fc34f403f87be0f7432e403d8ece106201cc07b05920dbc71d4015807a00545cf8b9501ba0354663871b1811005601e80a3014a041c00a803f01ba038406a80a1193e32ec5f981f704e201fc01c80b305ae07944048c61196e1af4037842d196632f431a84790b121332059ccaf0166319c0b38cbc81670d140808ded0dd20512050c03d007e035407080dd014a041c00a80a117f630940598c1505ae0f3c7708167184d02ce1388398814300f401f80e101ba034c083801500fe0284025827101b60b5c0598cdb1d9a07ac35b880919c20ae466a40db814200f401f80dd020e084405280db030e333a06dc2110fce0a94147871d1caa3a0c6f6815f1e1e15ba050c03d007e041c00a80db04e20b5c03f80e101ba084405080a501a6016c38d8c4119b6040c01c8ecd03d61adc4048ce119aa16ec72487f70e1e0a9435683c719a6013c75040db807a00fc06e81070422028c052801501b6333c620836f0206314c37a40db807e041c138803d007e038405080a5020e036c093839902ce3572093c127020600e40c68e7119090636108805b06de0a4c38e8e7f1caa3a0c357806f0de639241e2840f191e04a624e8422824f31540938c3081b708440c38d5a807f0054359803d020e00540c682d7007e04a41078b6901b62efc1e7803f0252083c5b480d71daa2dfa107c16b041d0fa6273850c825300fc16b80d3025212a41f48bbf01ca1c6c5bf44a9809601fc16b80d31ce22ddc0f5815f16fe03945df86b710122f145dc82b98b763b7c3fb412985722d2a01fc2d70422028c052812904fe2dbc7a38b690206036c06b86f5177e2dfc1b681e507720efc19a8691007e3a0c6f683cf84d61052107c6f7041e035c0728c24841f2fec06d8cda82530b5c10880a70146) (ReplayFast.packedGroup 6 0x3f2c237832f0ef6191c3f9496187c238ea4abc66312ae28f40448a8f0d0e202c3be846f07e229f24abc1230cc6255c4b0896707e21a1c3a849918cc610dc78c899b12820224405877d08de0fac4c8471d87123fa438e4feb8fe61f544cc471d9fd60e2438e494782fa156238ec9470246198c344880b0f1e3fb451c80890e3a3fbe0be855909b214027f6c6631f7d251e331894712920fc44c74feb8712262c7f4cfdd1fce11627eec031003e3f727f3c0cf017a3dbc2e483049333166430085da931f165c3448eae927f266449f808910161df423783eb131d262e4bf898b1fcb0fc42cb86890cc63aba7f1c7bd0b55262e344897f0cc61fb43de8d9f13153f8625180d09fbf1df42374fdd8b9208fa7cdca511f3625da39bc737065d3f5e7eb832e9fb70d944904fd98c0226027ebc64d0a053f563c785049fa719b453143e387c6169a7e8c363121d24661b289189edf126c7b74fcf89ee066c2ac4fcd893611627e5c7390e761e3c34786450a053f261d78fc78cfe1a8a3a8c7510a093f162b48d089f87238c1f788d89f83294c7af8a509f7f1a242cb8fbd9b9e16b27ddc2e50c6d3ee64c48f5f130d37be34485971bdd3ede317869e9f6b19f432e4fb3817a117a7d8c49b0b153ebe33688de9f5b1ef46184fab88be126c2414fa9825a3c0a26bc4d70d093e9e32f866113553e9606d858c9f4722441b088548e931d241bb4fa183d20efa38fc79d0e3d3e7e1b2891e9f3b0d944964f9b86c227027ccc3611389032601280c89f2f13c40194f95846217427c9c1ff01a13e4631e86848193032422f4f8f875e39c27c6c78f0f813e2e2fd87e89f13079c088819e9f0f19342804f8581f21352559c3ef15653e0e61485009c87390c22f4f818b2a3aba7bfc4b717f53df61d683569ef70b3477b4f7989ba34ca7bbc4dd1a6637e66fc8d449eeb13fc28f842b0b013dce01983271ee313cc32e4f6f894618da79bcf3702f13db620985be9ed70fbc6f04f6987ce129c2414f678f1e200c6a24f658fbe1f4a7b1c65f0cc6267a7b0c1e101a12ee602c8bb89ebf1a1c3ec8f5d8ff635127adc365124d3d665408f5786c227227aac21b05b60a8a7a9c1e104191b7634686dc8e3b198c091871c9ea32a3478ec36113993c663438689136900e60eb80389e2f09c478c4e9d81c23a7274ac2c31d293bde1388f169787039c5e14c7b8a7e31ea269c1dd09a50ea616483a89dcb0b0478e4e5181be39425cac66d1dc917e62fc8b949ccb07647324c6b892e31aa624c0fb1891314e16b8c52830f03ec0c344bd81ca12f2716c0e31c5938662498e189c0b123c702481983be2062409c2cb1025090e02a82429d0b0b7477b404380863a1238cc2db0e313d3e02682469e9b116c22c84e907aa144a7a5c5bb0a953d260ca855a9e8f12d42c04f458cca1a343f94f43832a3c8a7a0c31f06a91b5636a8001001a0f3a75dc0eb1d753cfe10982649e7b200c7054f3b86a6216a79cc65b06b13cde5a4817a9e6303bc04e46ab89460b7c2f3861e8a97152c3554e39842238e2795c05102813b9626d8522987b30f46584bfd9dca2ff46504f298cee19b43398b1c98072b641f88ac6873300dc60140e981d20e62121c281055a16d410a82429e4713a42ac4e178cd2385c34b4da38436368a601c0d5180601a2790c0dd00d13c7e1df806f07713c462d1844d0bd5187610982688c37186c067861c9e1f194432b827b1c1e3c2e16a82629e0b013c04b4e7b8b7639ea77ec4dd09fd3ba63fd84dd1dd12fee5fd85869def0de46c94ef3866a2eaa774c78909fd3b9e27c865c9dcb06bc0d48bf486bb1a041ae4ee3818a00840de837b03393b8627385129dbf031c05b830b855e0c2a76bc5750f5a1bb235dc6bb0d093b5606f826f05821edc3b086bd000601a2769c2111c4539261638e4898f71a0463d4ea98cfe3aa23b1c7631cd237547358009028d3b462ca85aa9d9b0b347734c9d806e391a5f8cbf1193a06b45fc4bf1835e06a45f84ec98dc60512763c6690d2d3b1622785ea9d830d141668bb898cf0754633454b802600142a54ead823a07bc0b9440f878e103a755c05f1791052e12c86e90295324e1a98359063e0efa410c06500c60184649833f1a0d12b66fd84ad10413aa60318061075e0c7c1ae4ea580c6018418c8358848b09141c682429d4319dc7548e009d3f136c70085810f261eba74ec6c30ec610bc20c8e97800e01aa254c1d109513a5613682f69d1f0b0471146ab8d560952743c2a307120a7273dc2cf04a939e676b87828ebb1d743b84e759ba6108a739c3d508ad38d60e88e348207040c0d681889ce319fc3504e678716025a732c54d031d39860ea81050295395e02c81dd0db1390e2788e3b87c6197271cc2c704b138de02984069c5707045a54e258a82162a70dc4a30bc60f8c22c4def8fe61f542ed47a18faa1e826ecc56308fd00a603182630052034237dc0890df5375e2738dbd8d0219726cfc3ef186136660ab86811ac313bc2ab8d5f9b9a14ea6adc3ed0b55353e0f28bf2972b15945ca86490c7e176c7128696972b15945ca8d329a8b19a434244fd8c9213f42d54b3f8b3a1b0459f85ea9a87113c2404d3f8efa1f0214ac59d052a17b269bc0890fe61dec23845338d0214ca699c5650a9d34a66f387e09a4f17dc2cc85da8df706dc37d850299db)))) (q (q (q (ReplayFast.packedGroup 6 0xb4c14e4fd787ca00ca7eac3d508b13f2e19285a10cb917e621d85f89f87158438f8d909f8337fc5704fb98ad229527c3c49f09a93dde2fd8628938f29dc1b089c69eeb086411f4f658d16269a236c4b5011211b222ec3d508b9147e28f87970f3d369e33586d08097012c04b45c7898a328a064c0c90b8e032454789830cca3d7c54649dd89c2153a064cda7130e03246d3838913ba1c745404f5181da18da7a1c04b01da025a79bc5710aca2b8a71bc6890da1369e6d3865f01921a2421b8f370712277471b897e9e6f369c32f8fe29bc712c42c04da19b421a12368c65f0da1369e6d38de29c6f1fb46f787fd0bea1a7c33386849bc703241c48de31f9227747ab4de393ba367e4938a8299f71fb44d6c7350f7a0cbc4d685aa876713a467d40c99b3e0ecc6f189870192378c6cf843707f613a42898665023a2a242cc8e371f963f242fa89d10bb60c4c4c587d29c6f1a247f58a949bc7367c0648de31e861a2432f87ed0ffa38dc70588e49c6f021434484471e6e197c40586ff0fda1ff41fd84e90a2604742ac819902fa06d404384830992249c71b8fcb1f9218547d180d09e6f197c7ba4951948202244a84e379c162a2a6f1c3b31b3f367c4c3871d1502367e6cf8da78cbe3efa6cfc6890cbe1fb43fe8e0b14f533ee2868b3507aa38da651c5430b1526b61f3811d0a251f263e987c90b812506274893f80aa06c60288512819303240d88941019206c43328fc091fb378c6a24779863e0e120d8c97701931de42e381b1135a06c4064899b0ef20e242c788fd127d2c5e1f78d9f160333ec3e048fd9f92198c47e8fbf1eb123f6344866311f92a6626e8a2589b62b8247ec08d0cce1f643fd8685130d032606481b113590ece1c48fe881933ee40d8877911fa0e24064808d0cfa2892064cfc90cc610dc06485f51fb1032622f83d50192021435283b107660344264863701da120a512cfc9019e02f40668f6f060a0e2c142820d0a8a3cda47ec1b10ef2116c22e802f003e3dbc7e480cd011a19f40ae80bd019e0e2418282850a8a05dc1c5814091f30fc41f78a988ef306c44d68779144a23e40d88a8f133629a447e8903120b081c2c748fd89ba266c2c78d450ff61e2427f82071f8523e65128779036210dc1c588fd11f224147bb890295670fc464f4a3d87de13fa512c1b1135a1de47c3499b8936266a4efc3ef193d24fe22f893f0ac526b61c489dc8d2f18043388696934f137464f432d8fda1ef419684fd1b4d26861f78a328ef306c41c489dd0ef1192e3f687350f7a0cbc32585ac9337131422d47798ef206c44cd812313421a1c3318a3d19462bfa4d0c66316022c5c34587ed0e6a1e2c5598fd68ef30e240d889dd13421de4091866303623efc344866319462be24d2c0eb012d26860d883891fda27743318f5f150524fe00f8eba8ef31a2433187790d12198c0d88437127e0e243fa879b13ba26944d684dd1ef2153c4d38571098a38944d049dd9fba3f9c22f493f8d12198c21b845d07123f7449f49d58f7a2dba1a1cfd50f8106c60d88fcb0bea0d0c7f28a4d1f9210dc4ea8a4b144a290c2cc86791ea1275621b89df13ba27542cc86771ea3104c2ed87d30f9216fa46fc199076615643efc6530d450d0e0d883430b8f3d444c143439fca198c7e585f507163f2421b86890686171c46f88e511a6136c33d85991ec9171e7f28fcb0bea3f2409185c70fbe0d8454447df86261a2433185990cf2176c3e987df06c23e0e26d8a608b8f272c4e1859909b63e0a1a1cfe51f9617d47e484370d12198c4c0896b12f225cc2cc867909b6104c2ed87d30f2e1f243ef85230686171a7f7c8010f9616fa7f2c67d16a20dec3514f519f923d427b2c3131eca176a7c1cf830bb51ad618986790d693f666f78f589f971a9434f865306f615627dcc6890cc6261c7bac9810fb21fec70549578b3218047b641b18362294452989278cbe3d7a38ec6651f7d06c61c581b10cc610dc47388eb0d121fcc3ea89568e031ed43cc878f0ce6136c2b48f7483631c7438084c50b1e162c2238fcb010a080c0b381ef1f72048c0d88889151a03441b28f1d124e0eac12f83529f73198c7dc4fcb817603dc4c8c6230c6d1c064c88a95086e1a1c3318a8d0fe61f544cc8a888363198c344868f10161c043c78fef036126467f281231322198c547868910160d843c789d316d2298c7e58fd89fcb198c7f1cf5f13113f662778dcd0a653f2e6cc8544993f198c64f4f879fda0e2c4714a3d93222a3a4dacf87065d26ce27789af8d02055c29b49a9898a163a4cdc9b3136a26463318f5e92cf13142c5494986060bf406848db9fb226223bcc7ed0f7a367c4b9471d87121c747f4877911b625067e489c106c2294246dc3891fd225dc3bcc38b0ef2239c1c588e31fca236a3bcc3890ef225040918437147a253453e808912cd25061c4871d0ef23f2421b89411291262e39a832e92931a24331880b0efa25247f28a3e929328e44a4808908de0fac51649419fda3d5a3bcc4371316266c4a089a9135e0fc4044859508de3f8c3bc471d8e3a29341c48fe90e3a264278cc4a70bea18da71dc04d013d264671d899f0cca264271dc65f13233efc524471d87161c74473838b0e3a1a2433184370fe61f5447589579332239238ec3891fd20e2438e8991086e255a4b3c66307e2) (ReplayFast.packedGroup 6 0x1fcc3ea8a89129e281c300859919a9379e8468a511fb616845198a3f20de0e2c6f384372111425e11f9095842640a27cfcf9f12f542461f58a26a11b3e747afc5a11ebd422e3088f630c6d0aa614582a8a10f38347b7506f94a228cc1f58a3e943f1a343448a1e942b1a2c3468a14a0c30fe42758512a00319041ba48178d0e2a345288a890d2e198c40b4de78962400423586451bcd415e530856914ed0f8604283e0a0831cb4317847ea03302d406083048327064c8234dbd89de36f27e0cfdd08b138360678e0c9ec70b4c16c85ec9e530b4c14d4ee985160dca267c0b9099d3ac60658eb09d730b5c1824e0d817a0c126fdc21505412f2e2ce8b2f8c6217b24fdc1e9034918ce016863287c30f54019428f87d62aaa0e3c5d7051d07161f0845682b70e3c1c5815b0b6a07140e383a78a8614520e2c35f19be056c2da807f009a3ae40e2859d072242242f6823f1fba183c308821704262cbc22b81c70122144c068865302a60d620e2c15b0b6a04d4289865b009a0d7c66f8f9d1fb6056c2da807f0a26194c27384e91ad208ac10981c506b20d540a98395074e0b5c31b84a7179627ec1ae84ac979719a46fd4b2f89d23fa24fdcf371f8215a457b41c5a0e2423404d415b8716056a0ddcee91ee240620adc15b038a0e4402681bb0b1d16863328f6286bb3ca482041bb898a2cda0adc38f20ae0e44021807f06be337c2d0859d009a422411f8eb920da084c2f6860f0c2206ec845809101a2071c38d906f0d02056c1ac41bb889e026c83c835506ba194c0dd494d82ae40a440788db85c2098a2d0c35f19be415c1c8807f0c4a013411f8eb920da00b42d0821311b625346de8f9d1fb615147dc90871a56253c8488a8c929b0d7c3298e0d09f1236e026823f04263ae41af804311b608643408545037706ec2ac48db86be0cd47ce86871fb6194c277835506b215141ca81eb077e0b5c1728bcb1a72236c830894d0ad219944fd8b2f14b92f2e3f48d4b1a2a2f2c137892aa1270b9431150918516281a847c51d18cd4236317902308f5422e04d80bd08ad42262ce872d0be2085483b5057872200c400f838f047d3ba618c8dbc9ca311543964d39979234ac6a48e511a2534d682b8ee897432e8469a842d1a7140c627b85570ab211640c98dd2944b40c45128ad2a10f351470b87f911b6365c7ad83650d2e2492842c15303d907de21d81f6a1070c7432e4e7587a639d2835d06b122142064bc907f86ca24727fbcff712ed37ee34287f91b2e3ee46fd507d86b241ee08a865ca0f302ec05c83be8ea3198c3a8435d86ba15127b8c6811ee141de2f88611053541d62a18590863b0c6c18e803296ff19a46a2839516fd41b6190906c99bf018c06390488a5f41c431b45298a5e14a432e494d99be2532839c15102e541c605d80bd0c4541be2a2817aa0db0c8c019506b873624520dfc2e304c506ee0dd81bf02f53b5602d8ed4a0d3281c1cd89d0a0c70d648318354a0cf12c42c350658ad22b82830c8db062a4182831c2dd03d60efa830ca050c02280a46dc8db1305417e50e860114353f6e7ed897ca0bb053c1a94f9d93123e7454a505b8d0213cc191865ca0b313842b88e009c07380c53b44f182ae26bc29c84f10845415e51a8a4107d6294a82ac15706a5414e32d83548dbb199436e504f93de1a12701d04f1c053ba654a8a8b14a629bc7748e0a8dab017436a505193f20e6c4e0504f94da159453b410d821a043c32e4f9382220d4a102c2051f2541360f283be9c0728fc5368a511c0628ca825c36512513f6e7ed8a768073084401c4ff989623fe25a6cb4d1675412603080c5077e0d4a823c4f70ab10d7e7e8835e9ff30fac6b8435f86be261a7e8cff91fa1411627a8458a08735147e98684a08319c4576503f87a6109281ec5970bb53c7678e8982a077104c29150338cda1b4252ac4dd09b629521f8c3f1206540e62a09037840e16327b6c5f71ed9404e80987f4a06b38a45b7503387de2a6a378c6f10d3d40c626e84e115a1366e26384bf01a11e863d08d9a9eaf3d5c4bf4cfb8cc233ea817c3f50a2519363268550a05b089c1198032a05726241b089d2a0531a047064f999f3225ea327c67b0626193a813c4a708fd40963b687c097f712d45fd4fb98aca3ee266fc60112951f0e2cb85dc8e530aac66f87290f85408e251896108bd408635f87a10bb5407e01f84289f7f19847df501d87e23bf47c685aea03712cc23544cf819a133a80cc4f11b591fae3f58580a02f13c47da43bd886e0ef238fc71f0a9d4056278865ca0271e6c2a84e0387d612c47018efc8f3f1e7c808c78b1df91fae3da87eaa01f0fac64f500d8b821f963e287e4a0171a1c3448b208d7719b435d8de0a0130fac6f050078d121f627bbcf771856382a802c5f50d3d3f6610a8fd8a007137421d900187d612c427f846b1fff1dec3c6435d82ae0d72202c01d0062101251bca2907d628da7fec63f193d32ee26e8cba9e7b1e3c79e4fd19fa225aa6ddc15f1b753fee7fc835f93a20d7c4954ff986ca0d844884ff786ca246a7fac4db193d3fce264847e9fe3018402f817693df19a4337866b13dd3fb62cc85f70bb93fae33786d09fd304d4289432780e605ca192c325064e00ca7f3c66f0cda270a7f2c3950d453f8e345868915fd29a6345868914d13eae7d584809fb3)) (q (ReplayFast.packedGroup 6 0x832430c68d0d12218243cc4b50b0d217e5c88657211120a6414888b10f221a442f88bf8516021403f8083010202246048bed0876060443048bb97fa30ea45cc3fb211922d63308dee9163022423848a197e230da2fcc8bb116a22e445f88b10bf22282878c08301020ebc3bc4b91810a020c2f84b839706175c5c850ef806200bc19450ed89ea155a875c3f508961202874c083010a1b0277cc33f1df1439e22485eaa0ff41fc5304ecf9d9e0bda872c4711a7e16ba714ce290b5515be35e806888f311e42b750e382462672870c2030b19437626590dca1bf132420150dd8416164270ec0e71c39436e18a8f0985160dda110c2210539007600e8f08a1b30fec2865065a0ca00ca86bc4ef03892a163b48efc9297252c542828b1405435602b80df057e1b5a7d4c4e9063e066c7d44ec789ce14ca6f2c5651d8d1d7633685611bc90fce1e484410eba0fca869c04d166d4346029850c9be7378426d8df299a7138466950cf82ae05da866c6310d55432e085810f0ab14326262847aa13b020c16f909ca0a7194c82950c79516280c1cd89ca9e97125c7a550c585be0a8a861c49d084d310e2c580f90b1930fe33187d8986f30dc5ee4c3b97c630ec0d58c42986f30fc0d58c369137175c44d47318e121cc2208c05d08221eda860c02b080d42fe0828146a17b088414d50bb83d20e0c05950b987b2101a85bc069216b3b3c17850b38172033426850b1822a05727eac49b1fa942be21b8556a14f0674824c01b2091425618b83749c3b0b1470e8bc2a09300bc2034fb1806200bc19483d69df3073c77c814499e30cfc678430d85aa0c327b3c00d0026388a79dc499091a160277ac4990c153b6e7d88556937f26fc1b089749d57055c0bc4e5d890e12ea72cc055048d368626d8f670a01253618c9095129930d63308c350c7a18ec7de45378cb6195429b4d2f87de344e6d085ae8b37166c2df4caf8d0e32ba649c48309aa1124240460f9ede183c2f5481f8f96207a63cc8a70ab12ede22a8556918f01541f048ab83c2020407c8e58914f07840ce489d80ae3b6a43dce0f04c908fe11f83871b290a7e24783cb0831088e14f829b044617aa410c1dd1de90266077849b08ea026400f8456903b16742f641c39122070c424887316fe21ec03180610cda0d8442a8ea906a6429c1ac885d072a196c432881d111a1a1425b87fb10021d0c3ce86b91d023cb40be8287113a2084444489d8c5217dc44148218be210dc6c88820903b2dfc0e1884906c2018c030885506b23aa442e831106a60e548538665018e008c40e839110860a6c42d8c571111216e30685ec903b21ec5bf81c3109221cc1b0836500c6018442a83590cb621941a983951d5221740628021033a20742b088218ab221da40ec8370cda1724342887f11061fec40087f9082616543a187cb0f2614942e18e811cba3cb23b4c7890ed1160e06f806c8387070c5bf8849018e018c030836110aa34bc82441c390e6070c0628b7f10f6031c03180610b0622ac40e8c9310b520764638673023a017c410881d114e142c44e8c79095a10bc2158bb6903b231c63c881c9157344c43d458390f6018c030805f02e607bc46388ab0b061ebc6cb869b072a31e479d4d2f863e0d62689c569112d070e030805f02ee225c43d8021002e42bc0a088730ad23aac0308c9900c6344c02f817904e20cfc0dc81c3198230b406a80371a5d42be06280b700c2017c09a820d02f12dfe448884916fe21ec85788730ad2225c33f8fa2a15f1a047d14b7f80c60184424836110aa19fc1a98b7f112d42b621b85eaa15706046d74e81862a0dd2678c33d19e1322e06e81f51d0201aa638c06500c601846458c710b76320a455c8c70ad222aa63cc06300c20cf419d8c78a153048c28250a780c6018432c865106b142960b9813b0a89428e1c78dc6995732ac3424fa78a3a0f3a4cdc60d0e59158e4cd856297870b145e143a983ae0ea2772c33f1dc9025604a8480942b1a1c50a4a1f8d0e287a760c6651f4d348e3448d229d3b016c7604e4d80b239323b1c0590ec51b9e2dd86e71cf5201e218803b00d50f3e74e842f1baa201c0088003079d319e03c8c66a14319843ec509f8cda1a1284ec0f91d19426e2a1850e8413184c1045099888e155a3f1c5650fc5423603f80850901422604080850ab941be7d08356a0cb41b47b85063829e0d62820c89506c2216281bc157135e196c407415b8b92056a4e3c9c712f9405632c865106ad3f7610381c902f605cc2a08bbe86bb19a41ae450389ba140a7bcc5991511056e1c8815a9ed313a427681a49e6f3cdc8328af68f3f07940e4471f8d0240520adc38f0e3e056c1af879f07f63f747f483fb0906194c32b865b09d23eac317838b0bda323c831479f8e3e379c38f8f9d0f3e37fc7ed8687130e28cc51f8a610cca12c47afc5691a3d1e7e3cf8fdb1bcf081c66ac5430b191e7e6ff8cd50f3e351425888030f6a16042b490808e3f0e3c38f4cd592e60d9448b471f8e3e3354262890499ab1c7c7ce8f5f14a2081c81b854114662a248378a611bc21e343b58d8b102f129c2c7479f923225d238fc35f1f3a056c7ed908d14a2335438f879f14da205c2b48d9914c11e7e2b288168e3f410421b844f14da13742b2879f1ed21c7a3cfc79f1ef133568468f9d0d0e16846f3838b151a) (ReplayFast.packedGroup 6 0x72c5a08bd300b607ac5ec82cd0f6e1dfc5f2857f1d6a2d9421784b908c20e8431286d70f52033406586210d2215dc2e885470a9a09ac5ef889d1ce600ec5ed4eb5a23a0f3e31583ce902b09fc5b243cf8f022f8440a8bd1091203941e78b65110b02e472f48158f022f842448b4117a644240f081e516ca2f3c5f28bd901c2147440a47818f021bdc5b2478196822f4c3c08bd903d607a45e68bcf110a375479948858f022f645f281e903ca2f4406e888517ba3a3c5e7807916822f4c02d81cb0dae2d045e980cb058e0b0475a48858f022f640f48bcf00f207945e880dd17ca07ac5e68b4117a6072c06584950a3a3b548478bd7058e061c5ea478196822f4c0e580cd01720b344428bcd03ce078c5e78be517a201e406e878117ae18d4885870303f615f426a510b96822f4c02d81cb221538b61ed81828f0322145e681e317a203740f38bcf00f22f945a08bd30396033405c826f221e07ec2be84d516822f4c166805b039618943178e2d17ce1e04395510f910a2f340f18bd101ba079c5e7807917ca2d045e982cd00b6072c381910b8f6e441624a8e8f17b922165a08bd3068a0b340e59105110a2f4406e8ef6a20b2d045e986eb1c4e09c45a08bd3068a072c0658ecd1bda037c75acbd517ae061e15681869c5f38bc0384e8f89221b8a730c0e301be38d68858bd0910b078c0f088849c4307ac0f48885910a2f326eec42717b936fe1098262991712645f24b41819631d2442cddd179d0c261568308903307bc0a181728f4b01d45b24785894a10a23acc0f716811d3619e8bcc8e0b0b6475e46e39b9a2f7a12cc1db00b20d140a58e6b1cfa3a0c007825882970024005814a8d8f09643748e608c5714745f244bd89162f921d1c5170a3a44620a4c6e30dbe0cd41a5814917990e862458dbe8593175415140f380be03cc06842458d220cd41b683af07462f620b4c16917ca2f8c0b38bd103a6390488f833500ae034c1228bd906962f4c13880710d8e1e1416487b70016094a164c0bd017202dc5938b2905823bc41678be10c5612f2122c1d30e9a447c0a7833500ae034c05c83a1048a1edc5eb82cd05a203ec5e98be717c20b242bf8bdf03f630543838e211d690e8603c80ab00022f3c1d08c8b06da069c0ce41698e0a2f8c0b38bd11c82447c02b80d3085e104c5f080fb17ae09cc0b48bd9110a0912382cbe5223e015c06987051c6a10bc5f08c1b01f62f443ac8bd703a62f7c03e8c61048a0b048928bd88e0b2f943d2875f0afa082c5e881d30aea15e42a386910e0a106414f83c717be2f6c6d8858e8e0b082c5e881d300ae034c05e842d085e2f6c5f080fb1b62132c5eb8bdf00fa318412282c517b21c145f347598eb21e9488f80bd1c6a10b42178bdb17c20f5407d8db108e613343178bd70a8e11643128be70baa20641628bd90c0e0d2c2dd8bd29c6b055c5134e2184d601542da910e982b03ec5f080f717a2034c5ed8465100e10c43638785097215fc5f24169866a0d2c0b48bd3182a095a122c1d105861eda01acbd704e6034c7908035000a44042da8e8f17a6084c13c824485930d2c5ec82e3223e053c0a98061066a021425180d101a62f8c0b38bd1059244145ea42c983a201ec16486d71c6a1d4c0d38e2107422f3c1b6819ca24f01ec1648e6aa23f055c89381572186398e8948bdc82d30d2c5e9815702a601840b3816917a22d945f28e63092a124488f4e6397ca074c13880dd093e3bc419a8e6322562f7a778c2c1058e2f5c7788bd49cc701f40e980dd00b6318436c86bd1c4e398a895c49f05ca18bc355861f17aa175417c5129892a2f92390c03f0e41449e5f08489090e447e5ee8f0188422f7a5e2c3d717890bd60318069006a084c01d803307ae2f6a093c05d090e01f4072911f08562f6c5f18049024e2f5c88a91270f6e1c0c39581fb096e0bdc17a826d054a2f4c2da8f00a24f073c0b48bcca23f039402e848700fa09fc5eb9115223e39ac0e7911ca24b0d2c5e9511f9cd20a7c88f8be4a24701f42158bdb024e2f5c88a910d17a20394244805d03a61edc8915115857a0afc1608bd517a6086c88a5123a21a2f442bf81d301ca448638181faa23f147488ece791799446e0b38be2a23305745e651178426445613b8262a2270db41e1511181c201b2887c21304894436217910b96ca44260b88be2a20b179c882510782a60d5a882cda307123d52881c3c917da2f6a769c07b1da544060e98be48adf095c7278e41000215ba87fc26f16ca43f66ed86f717c1376e13690fb16ca0b3c2dd8be302d22f3419f8bc31bb6095a87dc0e7059e09bc87cc42f1e953f562398fd4a1ef077c5f24ee59dca2f32780c2771e0143d65eb82c501ce09ac2178f4b04f22f4a879cb651cf305a45f14e5d8a5a2f8a6f7c3790722365262fc50f1bfa2d2a5e3c08d01a12ed65e38bb5085e35c25e3c42b085a2f1a233c68908cd28064e4839b140130ee29585270cb930de8348a94981316542e14a1194a223a4091898688d314c432e44678d161a34508446388c6317c2338be088c711a42318bde97e3038473c8bf09807300c5894101820239325fec1570a891e0624c87b68883118c5f885d70f021dbc220405380a605025f8c4631cb92fb602480748ec70f5420440118ec21d8c0088418908b045c0ce482990522112445c0bf016a))) (q (q (ReplayFast.packedGroup 6 0x29c0138021015603443638bd308d2034c01c8bd900b62f3c03c80a501fe0be432e8be503b21b5c36d8e450f521dd41658bdf069f178c38942f98d3a0d3c1e042cb83b22c9c59483cb0a9a399422283710baa176484986910a3615ea053c03917b21b1c5e9805b02222f3c03c80a501fe009c5938b29017a121416580a717aa0be43038bdd08862f9c35b84a317c22f945ef81d9059a0f2c36b8e6b1c8a39a47328531053e0dc42dc85bd0a31181e17c826b0d8e2f4c16580a717aa121405e805b02222f3c03c80a5094212945f28bdf17ce07642a686db0eea3864881860384e22d9217cc6c717a60b2c0538bd5090a00e45ec8111179e02ac3018bdd094212945f28bdf17ce07642eb82f88c07181c5f086c717a60b2c0538bd50422121402d8111179e01e405280ff164e2ca43018be709462f945ef81d9059a1b5c7358e231c8a39a42dc85bd1cca0a7c1b885188c0712140888bcf014a180a303c2cb014e2f5424280bd00722f643638bd302222f3c0528027093a1adc5ee8be70c072f942dd81d91da50b2e1658b6501ba078a165c0e117c244245e880e305962f5a221d0ff17ae09c440a40a782222f3c05381d917c9029e24280bd00722f643638bd300b604445e78079014a1b5c36c8e6b0db6391471387ab1cd21dd40538be70886128424d8bdd17c216ec29880131cf609ac87f8bd70c06175471886068c0700b42bbc379054514c63ff90f2888704445e78079014a12143638bd300b61b5c72286db0eea029c07f802d17be110c151836d1cca2f92221cbdf090a01e4052805b0db61dd42ea872d088615345f24443890a00bc00d844508860f24230840717b5029e24280ff005a12942518bdd17ca2f7c2a68e6507961e0201cc6c717a6016c0888bcf00f2029407f802d03ae029c1d486031c8a00e424284a509461b6c5ee8be517be1dd42a68e6507960dbc2bb84448073029c1d48111179e01e405281d70d8e2f4c02d802f0226045423486db0eea180c72280ff005a2f9401c8bdf0a9a39941b78bd51d0e17942ea865d088a0f2c5ee85310f0900e65e780390e27156422f403980b617542f3803917a911a65f2849509222f745ef821f8f0a087c2344603814e0ea40888bcf03ae1b1c5e9805b00f2029401786d717ca12540c18bdc8753008401380ab01a60384068849f17c1029e0888bcf03ae1b1c5e980a501fe0084013802d01562f9c1d480d301c203445f0849d09362f745f28bdf0b761a542a68be3014e1f743b98ef51c0a15de2ea8e8717a9029e0708be117ca126c5ef854d014e39143d481890aee07cc0b38bd087532f9c0888bcf03ae1b1c5e9805b00f2029464586d91cd6389c73483a90a2e39745ee85bb083e004c77643a982222f3c03c80a503ae1b1c5e9805b19161b643d58e27005e2f941d485bb084a2f721d4c6950d8e2f4c052802d1dea17547438bd51c720cd40888bcf0d8e2f4c08980a5005a3a1c5ea833b03ae0e5402d8079050e0dbc71c838513761c4c74187531cd6180c1d446c7829e1b1a3c0c44505930db416440a5814a0af463a477f84ea2f5a363c02d04d10b36217912316c902c61c48da3070902965e982cd058e2f645ea837917a60b045eb80ab004e0af43bf80f316ca0b345ec802118a62f443638be1058e2f541678be701620294017802d054617941dc871106463dc42c18be5022a1e145e68fa717b91dfe5e982cd17b20af4055877f077e0b1c5ea82cd06f22f623bfc2cf17ce0b1c5ea82c117ae0af40168617055a0a72363c2cf17ce02ac24f8ef08b071a742f2865c843f128c2f18c62843b160c10e821f18762f8a2c1c0310849122e167851d0b761b1a20dc05b01c209c419d8ded1d0643dc89343cf8b76106a0c3c2d3030d0e86137858285970a1431a85d084b30b6474641eba24e2f520e3c1c703cf07740e98bcd03c7446c5e841c7838e16ec0e5cc8517a5071e03d82cb092e017407086db0ece1edc35e842f1d2e1ffa0aac2cb038d02ae5f2878117c202ac5b2910917a215fc24580e116822f4c02d81cb02aa2f340f581e717b22f3c16680791c6505563c08be1091602ac5b2910917a203841d08bdd16822f4c066815503d22f641668345084e373428b8bdf00fa2ee20aacb4117a602ac5b28bcf0f022f848848bd10afe122c1d08bdd0396033479986ed0f5a109c6e6851717be15342ba40ab81561e045f083a117ba03342188db717b502ae3c08be1097a1e045f080e103c62f440558bd903d62f345f2857f03d22fa45a08ef917a502ae3c08be101c2055405581e317a22d045e9805b03960b3436b870904a32f942bf81fa81571e045f080e107422f745a08bd3019a01f403c80ab17be2f3c1ed81e703d22f345ec82590a2e10a2126c52d1799078e3c08be101c22d045e981cb2212078c0f28b65179a3dec5ec40e181c2039471a4155849a2d948848bd107422f743c08be116822f4c0668423084e37341e983dd0a2e2f7c23e807d08ca05545e68e9d17b207a45e7855f17ca153454b424d87422f745a08bd30396033412684231b9a0f4c5ef8bdb00fa00ec138889c849b2d045e982cd04a209345ec8e2f1c410e865a08bd3079e2f340f58bd9059a1e045f081e317a2039475a8b65085e122425c85bb07422f9a25cc2710a950e863c08be1079e2f340f18bd101ca12240f38bcf00f2) (ReplayFast.packedGroup 6 0x37d208ac27b043a098a088cdef18b103fe07d8258814b20645e84013824e2f748948be50222004c19a802d022a2f4c1708268802704545e9811105c2004c5e681dd024e2f7428e8293179e046408b80a501fe00b40a58e7d00f601f45ea8bdf07063d5413485e9069a19720a5c02d1cc21dfa088c11517a600b413a8bd9024e2f7407f8013179a04444108e55022a2f4c0ee851d05262f3c08b8059014a00b473e912717aa0b6c1b8826917ce0d5c407867f0d2a22ba08ac2c905f22f5c0938bdd070a2f9c2dd811500262f340ee851d014a03fc1a7814b1cf904560938bdd00262f3407f82d305ae2f545ec8345022a20821c2c2f917ae004c5e681dd024e2f7428e80a501fe0b641d4876106e30a4c5e7802f005a01ec03e8bd506e22f7a17cc013179a07740938bdd0a3a029407f8e6105f22d948848bd1074a2f9c3b0802d00f601f45ea8bdf070a179c86243a59cc2004c5e681dd024e2f7428e80a5074316ec87f82ca870b0a4c5e7812717ba004c5e680ff06da0e0c5ec834510423c9425442f99cc20be21b8c4a30bce0a8c0cd845e85f3004c5e680a503ba3bda165c6ad1ece107a149c12717ba004c5e680a500f20a4c5eb8e6117ca1254847429385262f9c1658bd300262f340ea80a5004e02ac16c83a905f203cc77b8b6485f30a4c5f38013179a075403c812717ba016405284850946127c36d8bdf17ca2f843b383cb0a3a0b3420c429385962f4c0098bcd03aa049c5ee80a50b76125c1b8838517ae398487e82f916ca0d141498bd8870b0dc40938bdd05962f4c0098bcd05a60b5c5ea8bd904220d142458be486e3049c5ee82cb17a616ec0098bcd06e20cfc1a7437180262f341658bd3067e0be21a7c12717ba004c5e680ff0042009c05580d301c203445f0849b17ca134c5ef42cb805a0b2c13ace6117ae0b5413a42cb869e004c5e6837105c22f6419e82ca86e301e40098bcd03aa029402c834f0dae37540938bdd01fe00b4134833510422f921a7c1271cc50be60938bdd092e0b2e0098bcd00f2075407f80a51c990b26009833f17990a4e16b82dd17ae2f54730826f1da5049e0178423024e0cd40098bcd005a033c134821f867e2f4a093cf0d17ca004c5e6848503ba12745f080e101fe02942508bdf00fa3932036c12700d9078e13783a1024f001412941158dd238e2088c0130e99029e2508be50a9a2f7a009c0a501fe00bc0888113022a2f3c03c8013014e049c5f382d905ca0b7c1718bd717b22f545e98e6106de016c0f18bdd17ca087c5ef8e65092238f20f1c013024e2f9c16c8bd705c62f4c13682e517b20b7c5ea8c0f0026049c5f382e317a6016c0888bcf05ca2f6416f8bd506de084416c8bd71cc2029c0678079014a03fc017870f1d0639b471f8e6b0526063c24785d50591049e165870f0026078c5eb82d517a60b5c5ec82d317aa049c5ee833b10250b2e0888bcf0026078c5eb82d717b20b4c5ea836f05aa2f4c10880a7019e029407f802f1cda38fc149818f0baa175c164c54708be2f7a0f1c1e317a609e40888bcf0026078c5e982e117b20b6c5ea836f05922d940898273070a2452164c111179e004c0f18bd305c22f6416d8bd506de044c1c280bb00360e9413b891483c7004c05d801b03c609ac13787a483c7398400980cf005e2f9424c81e316ca43f416541e3814e016c0888bcf00f2029436c8e27024e2f7473d80051c8d049e00980cf1e19029e0888039979e07340f14013814e004c7868bdc80270b245ef82f917ce049c01380210156029c06880d300722f643638bd300b604445e78079022a029407f802f0b76125c1e18bd1039a1b5c36c8e4f0d5a388c72287ab17ca1c4c19a80130baa107c30585710d22444c0c742c985f22f9c0938027004202ac05380d101a61b1c5e9805b02222f3c03c80a501fe00b4249834f0d220dc45ee85bb07862f440e686d70db23b4c72287ab17ca2f5473282c90c150f0e0699109183644347a58b6486e3029c0178429069e1a4417c8be70926009c01080ab014e034406986c717a6016c0888bcf00f2029428b8be503b2153436b87a90af50d3e17c8be70926009c01080ab014e0344069803917b21b1c5e9805b02222f3c03c80a501fe0d3c0ac83c317ca0db40ec8e3d1cc90d3e1a78bdd014e00bc214434f85f22f9c3638bd30b76110a17cc127004e008405580a701a2034c01c8bd90d8e2f4c02d8111179e01e408a8113014a00bc1a784450baa14645ef82f908d219742f283c117aa0cd40ac82111bda1c3c7418e6d0ede39ac149818506e10be6055803905f22f6228cc5e305f21972222c34f014e00e48498bd88887049c01380210156029c06880d300722f643638bd302222f3c05280ff091e2f9402d807903b2393c36b83351c8a0f0c1b68e64869f049c01380210156029c06880d300722f643638bd300b604445e78079022a044c05280ff005e00b4348869d0cba2f940ec834f17be12442a686d70db21b6c72287a91c4e1dd4732857b06da145c1b882a317aa2ce46f643718baa11143c283cb17b9049e053802f024e0b2e2118bdc824f009c05580a70d8e2f4c0938be721fe2f5c0798602824f1b1c5e980a700722f641658bd506e2188431186310c5e179c5eb8be117be09bc5b29109024e2f421b8c113022a00b42c18576859700bc0888113022a)) (q (ReplayFast.packedGroup 6 0x2bc5ef8be7015601940e3811917e62f540098e190a8e2f940e981d917a22f3c0de819e838f038407f8bd3058239840578bdf00fa00445b2805700ba00e45ee826f1b722f6c01d8e46823343dc5ec40af807237345ee405d80722f747478be48073004c0558039015e017408c8517223e057201cc039030f2f8c8808bd102ce2f340aac1dd17c900e607f8bd300722f840a580e1058200445b2826f1cc2004c055805d0232145c0ae83350add052e2dd8114823344a401c8be101c203fc5e982c11cc20e8408ac0f317cd017607080ff17a600440a54039881a038407f8bd3058200445b2826f1cc202ac87d805d085e12245f3803917aa020c16f80d100c22f3408a8823023104560ed818717b100e607f8bd300222d94070826f21f62f9c206805d022a2f641728155030e2f340c580810071061e17280ab03aa073c5e78bd101023b8c068415581fe2f4c03d848900222d9421780e1058209bc730811980ae046208ac0ff17a6084408a41198f6e046208ac01116ca10bc07080ff17a60b041378e61022a094c72081198d7a01c208ac0ff06762f4a07fc01116ca038463a82e317ce03fc5f0815517ba0ba487a811517b600ec139801102322d920aac0ff17c231d416d8bd505c62f9c06780e11cc200445b28db717b637345ef827903cd046610f86c50e662f0a07fcc7505b62f5403d82e117b20b8c5f382bd01c200445b280ff17ba37040948dcd07be2f7c24982791e7e0cd438f8349179a076c35840ff84f203fc08ac5b50b9d03fe13c801116ca2f6c21680e104e6245a070cbd701c203fc08a8bd281ff00445b2827101fe2f845eb80e100ca04640088b650156071c5ea8e490e1e39b40aa818717be021406882d905ae2f9c5ec848d0835061e0e38bd517ae0464724870f1cda05540c380ff17c20384032801116ca02ac243841b17b20b5c41e80d082ab08440c38bd701c2033c25084a517be2f9c7618154838f061c07f8be117ae0384032801116ca02ac7778259048612843128bdb17be00ec2188bf0830f0a045eb40ff97ae0a0405580e1093a03fc5e980651dde2f54108863501e62f9c08c8307054a061c3878e6d02aa1b8a0c3c01104ea2d9207fc27b05aa00a2070c0e10c6a03fc5e9827b061903fe0708635038e2f740088b6501fe2f7c1288bdb085a2f740e380e10c6a03fc5ef825117b60f1c0798be7049a061a128c47309a103fe0708635038e00445b280ff01ba09445e84187892e1b9c108818717a9094626a858917c503fe03e80e101e62f9c1678bdd092e18d40e38119002602ac12684d517c616245f28bd103a6393c1658335074503865ee811900222d945f080e1085e12241288bdf1dba39a43c180ff17aa0a1431284bb0486119207fc28704a22f7c5ee801116ca2f8421781c701560a4c5e9827b1e1e03fc77585f311362f9a149c11900222d9476e87651c4e09d61388e4884a32f745f0848900222d9421780e1038e046405580851dd62f4c128828504ea2f52142c2d3061509d616384b884cf449c7418e3884b30b4c1844251838e02ac0428eeb17a62f845ee801116ca18c45f382cf04e200445b280e121f109360088602838f2f741408e0d0502033c0088b650e0a10545f38be1055e071c5ea421f885e444208cc28102322f4c3828be70b762f746e6821f17c231246dc8480843f087c16982af0609087e070870517ce04645e985bb17ba37345ef849300fa0b3c0088b6517aa08440f38bdb07a636dc2128e0d17ca0a940aa8ebf17c6395c12641e78bae129c249803b0862118c1e483f3088216a4793411984f60b5408c827b191e2f540f38be7022a2f740088b65038f071c5f241e784f60b5475e411585aa04520a3ce0f04c5049e093819c80b338745f3401185061bdc5f080e122122f4473c8bcd039e016413f8bd7222a00445ee8dcd17be2f94630857f2241004673c8bcd0c5644245e88e79179a1bdc5f080e104fe2f5c88a8489039e051c0088bb908560cd45ed8bed0176099c10f41479cf22f3437b8be122122f440e780e10012051c72a870704a101b672e8bdc80bb2f745e982c100ba038424280bd002602ac6ed8be709462f7c5f2807d07960b340f386d90f6e39ac71386bd1cd210641d1833500da397c5b2424583a62f42093c36d095103fe171802881e703cc5eb862f093e129c07f80b5016e02ec60d80f517a22d940938bd317c609d45ea821d22020b041398e610bea2c9c594824517b600ec79086c50e6632f417b42458582398410a827300ae004c02a83e100662f7c1e9807d17ba123c70f86d9054a1d543108245053508765eb8bd116ca2f4c10e8bcd0582398400980ab02ba2f9428b852d220a074c5ee86d5085a096213ac0f317ae129c07f8c1b17a203d45b2862f024e2f4c160827300ae398403d8be5220a074c723803b04b32f6c2da85ca843b0cfc4024127817631d207fcbe30c5e127c26a8bd71cc202ac2c48be517a244140e980ff17a6016c136821d024e0b9416f8bd917aa0cec3a79126824f187c09380d0843b017c030814b9dca2d9207fc0ab05c609e401440f38156127c07d82d9043a2f4c15c862f17c613542c48be517a2074c0798b6502962f3403080fe843b09ec01440f381e60a14364414b8156037477b8ef1058e3b7c5ea40ff81fe049e87485ca823310545f0411785ae) (ReplayFast.packedGroup 6 0x73e02b826f0582391a0e5c28b1fd9071e0878f96833f104c7f78e0a831f04ec28784eb09da40b20c3c5dd0e8e0dca0b4c10b033d055601f8424829713dc27a8dac82933cdc588414580620a6c15082df1e21049e22784de8233169400941158c1a1a82088c153063e3df2084c611021103fe1fe851281f70144023817681e70e1c1df40e1863240a2069c4b3197902be3358a66815b021403182e31fc102ae6d8858a8153194c32d8356814f104c2e240a5933216643e4406d976a10c45dd406b8e5a42e42f54069811a4374068403980c600e202ec4e721b101660448726807b17dc31440358066169414c8013889e17c2008c097017603bc6f4829c801f11ec240800d81de025a005c6590ca20d52004c2e51899001e0f4879e800b186c31084a30be1000e23b8c7e800300440018001001600245eb80fd058a0452001c001001603dc5eb82c117a6000c000800b01ee2f5c1618bd9057e2f541608bd3015a001c5e6800517ba003435e862b029100360058c1b00222d9407b8bd7000a2f7421780d300e1001600082c317b20afc5ea82c117a602b400580d3017a02d40088b6500261b7c1a3834d203e145c17a81490d7900060058001000a12f460d4005800e2f3400880a48007002c05d821304d6098a000c01116ca00145e9800104d609cc5eb82131e1500060c38001000a2f4c0068007179a002c069801116ca015c72380031c9a0cd401a400d802601ec03c8bd5179e086c0884005849a00040038bcd001e05540068bd7049a001c5e6800b01a602f40088b6500ae1edc7358e471daa1af474180050a2e01c412a84131bb9003e0038bcd0016034c0088b6500f601e40548bd5179e3bcc38a400d800e2f3400580d300222d9407b8bd1039e3bda000c007179a002c06980bd00222d9402b8bd903b600045eb80fb17c200f45e98345001d0006000801116ca0164137800d04262f4a02cc00b01a600445b28007179a2f640ed803d1d9a2f4a01ec0010069003600580bb00222d94135826f04c22f4a000cbd9001602dc009800d17a600f403d807d17aa2f7c10d8001118e2f6a004c0070016004407b8172800300f40048001066a001c5e681db0016034c0088b6500b22f5c07d8be1086232340354059807a01e45e78009066a001c5e681db001600445b280130156016460d8bd1028a3a9c37581a70eaa049a02cc335000e2f34764801116ca1af413980f2807b001c5e681db00222d9419a8c850d622f5a01cc2131789003e00787b71c9a1af4001880700d62f6c2178db717b9003e00580fb17c2001c5e680d300222d9403d800917aa05141218dd517b61b0c403400d800e092c1a94007800e072c005800701ee003c0088039001a1d7c005800701ee2f4407d8be1001e145c069801116ca10bc2448c6b053e2f9c5ef90cd17aa0b1c88086d4807305ec2968bdc801b001c0e586bd00222d94138800b000e03ec5f0800f01a600445b28be30a5a2f742178070800f003c0368be3000e1af45eb803917a60b04008800f0a2e002c5f2800d0296059c07e400780222d945eb803917a609bc007800b01a6001c0348071007610bc5ed8be118362f8c10e85b50a7e437a003cbd700722f4c0078517066a2f94160801116ca09bc005849500b2074c5e88c1b221a087c0f18007007a1c5a02cc00b01a600445b280570596052c5f0842f1df6000410f4039801e055c01a400d892a1d7c00580d300222d9402b841d083e10bc0068c1b048a1eda01ac00b01761872007c00b01a602d40088b65002602ac0ae800f17ba00e45eb803517a60d441a4827300b20bd201ac039001e2f740058011006a052c88d80fc806b00e45eb82c100222d94137800f17ba004c055815d223e0cd400580d3081e152c12b856f17b610bc72080a918361af401a8bd08073003c5ee80130156057400580d300222d9407d8be1085e00e45ec834b17a609c4038805982d21af201cc00b01ee2f4407d8be1001e2f7400980ab02ba447c19a80d300222d9402b81d1190a2f4c01c85bb17ce18c4140805917b630544038bdf1cfe1aac0f540598b6a173201cc00b01a600445b280f717a2074402b840f17b6090c1338bd4801f004c055815d223e002c05e801116ca2f8c0b384ab218603f460a8f008017061c0578be100ba00e45ee806501c203fc5e982c100222d941378e61015601645ea800f17b600ec21880f3113a1af403e800b1c822f7c12984a117e60cec5ec400f80ba00e45ee80e101fe2f4c160801116ca398402b83d3001e39ac01c8bdd00fa2f7c2508db6801f00e45ee84231d0600e45ee842500222d9402b80e11cc2017407f8bd3058200e45ee84a117be01f43698e3f04de033c02c8bd5015604645ec81c70d220f04388833506da0e0c1298bcf001e029c0c741c781c203fc5e982c11cc200445b2805700ba00e45ee84a117be01f436d875704de02bc5f084a517ce189c17982a5019e01645ea860917c61754293852b0441046607080ff17a60b04730801116ca015c01c8bdd09422f7c5f28c610e5602bc5f084a517ce189c74a4059815e2f8402e803917ba038407f8bd3058200445b2826f1cc2015c03d8e6b1cfe03cc5ed83d303060162079c03b08624442057c0f300722f740088b6501c203fc5e9826f1cc236e45ed803b015e0d9c3b840af80722f7424e8423078a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a61b088ce813306040f5407980aa3a2202bc41f11a900562a0858b056a005412b838907860e4403c81a10a82015c1c8838d01321bdc5be409982ae019c0bb8f2b00f713cc4d740578a820e2403c80150afa2ecc0bf838907860e440d08cad19620b0c1c6805706be0d2406a826b19620a9403d8ca102ca3304634857301320aec5fa409980ee036417887331cad01ee0e8846280af0e341c483c3072206841af826b195a0a945be80df00ae0af415d8bf5216a32fa02bc38907220a9415d805680f31504870405783420ee46568bf516fa32c413980d9006e0b0c85b40158a820f0c1c8838d1886163461290e1002a01ec0bf807902ae059407482b51a9234c46a08ba303be026472d835f0692035460882bd04d6015a074c54100f2055c00a83c3071a0ad40eb8d4880f300542a0857d0a2e14e409482b500f101ee00a8541184a1634621857d0a2e0e2407485391b9612740948d4f0be201e41c182b906b501e66a48d410732320200ac54121c230942c68c4302fa095c2be8517071201e407485370a72372c03d849d0252361464b8d4f03b20d1c69286eb0dda389c3d68bb3066a1c7c08183bf05c20b9468580151e6a361c71c86010af1040e0c1835a81d3055c44c86b706b60eea03dcc250786145c1c685370a7212746a7841101d232640ec854d09220f143d387a91c7e01ec5bc816b18660f6c081902917d60b8434940e98a2e309429c849d1a9e104415f8dcb086e17c41e18391071a0a940ea83470dca1bb473687ad078a03a40828c6701b20aec6164105892610f46c4829101f2060441840e9868e1b9471f81d5020a062407484931b1203e400c8027114a213c0a0812318c903a61a386e50ede37540ea82bf18ce01ec06c8bc9185a03a41b384611ae60f2421f44119a5631f41ccc1d9073101e615d8078873315342488ed7068d01e62a0858d02fa15f428b82a500f2359c0ec8399191214e41a381290dda35743d683c58a9a12442ba4399982e057c0b28c3d175e09cc1cc407982fe1504870858d18860f0c28b838d054a11a406c903700f210441ed815f02ca0f141a482730a9a0e640d68c6488230b0c1a386eb0e660d7c13582f087b7075c64c43c59792075e2a6834880f3150406c82c303ae163403c83c30a2e0e341c482a507b6054444c816508ee373424583c506be03541a490c704d60bc4397872b1cd239fc65f8bc9177615cc208841889171504612838d06be11e6112822f006511de6c28bc101aa0d2413980578ae6015a1edc5410786145c1c685390252325c06a834918ce15cc6c2412987b604a2234cc2d184a40dc1af80d5069209ac34a854d185e309c84e80ad18163c54602446381c60bc439881fa883f107c47540539bbe014a20fc39b11a50f0e20f85410712107c1c88b51031a041c1e1858b0a720f6c6d98176883f11a427d838907220f042318681077613bc1c680d5138e0d7c343853f198614342ab813907aa10dc20f842908ee197c76090690b9228cc26684b116a911de1c6842907ce0d7c694827b0b92101a234c4630d02199c1c4839107820e3415285a101aa1a1c3fa874108ee2d440be846908f212164b787f112d511e61b08e81137111a63fa874108d23a046e24477871a0e2406a86870da241a2231c4ef08c61562234c96d136e25c478d87f088cb28cc1b089bc883f0e3420f8f9a88c713bc1c483910aae06346af444596122c3434b8b10888725d448c8a3e88831fc43a18f5c886b1724540441f87220e241d1853f083d10a64df8a3e883f13bc5a8818d0a6909a636f826905c6207220ecedb0525106e70d8556882f3324197441587d612c421a90670a0a019c756440f91c6048c52443cb94022a0a1e1cfa516a10f065a8867d031a35821dec60d06b50ea6270851f19a50e9679b8b04858f04b409c803281f303e416343a3889643b21d0c66b181101ee03d90d4803700b400d43858a7e3b1a1c1c2d720990d76348835c86e319f4046436781de11e21a7c6631a010d36191907c8037006c818434b8cd23f4a1a4cf9914d90d1e0ea90be868b194c79c406d976a01b46b543298276330a186c65f0fda1b443de863d1ab50c2e3df88031f2216aa184cffd0da10c162c083bd0a9d0be68128d8e85b715a416d42f582fa1572179c6630fcd0ba68588b490a1d0b6e1cd8e6e85b3150c6fe42d586aa0d5c169cf8901610b360c0901284af150c12b42cb968e3f5437a42c983d20682163c49f00110a860bf800906b5095e29e84e704ae143214fc6610b2a373c6ad40eb93521314101820b04121a7c35286370cfe0b5c07583b8809f013c75d40eb935213141c480c9219211fc02780eb1ccd0a762ca85be80db01b46be4293988613442c54285951a3d6c4c1427b930a09d64e78361152103568158a9480af01dc02b80d51939099e529812311d5098633086631539044e089832884b317c42f582df0c41095e2c58dbb0b19095618a832e828f0d5c1ac82e1028d094e21d87a10bb506ee18c81ba81f7055c70a80fb20da425a128c68d062e1fba126c4ef0e4509162c9863d0d3217b2121c0130cae2022110c1c907163da210fc0a10be1087609e850b1fad086e2b08d1e842313a439140118b3a004c6a18215009a0acc00841eb9c12079e40d87430f3a19341ba41e38d1a1f620eec0df1d9e3c820edc4170d45) (ReplayFast.packedGroup 6 0x21b408e8cce802f224401188491f4601840318353072a005c44688971f16220a032c06100c60d140328824804b008c4248fa300c2018c1a28065104a070a011c0170ba208d443f806100be008c0b98ff1214621942a0854310e62244436866d1a5d008e11a887f10ca047409d886d07de0d0c2d74017818e0314032806100be2194441833710aa3e8c424838710ba0ee401188970736005c5ba8c8318e218bc2178c86802f22444328883066e3e8c424885506c620dc1c3885d0046225c1cd80c5018e0ee4032806300be009400b8cf1067e104c5c288730b9210b467a8cef0a7e1022011c33710aa220c7d18849070e217418b80c5018e0ee405b806300c2008c35081150bea22241518599071a210c1458187067a0cec6364337816e031c062806300c20d641a9831f077e1a7c0318061016e0d6418f885d0d1a031c1a980c5077e3a94424839506220d1444888830cd6219432f80650bea1834444853b0b3221cc20985bf0b361f1c270874310ee251c74040b791060cdc5bf8339018a02dc030805f071e0834852817886732244333867d112e1a1c3684337866e21cc2a08c24866f2244328806300c20cdc33f8353112e337c1ca87e90bea180444483790bd90cde43284131122199c032806300c221541b18837066e341459e8c730b92150c19c84a0866f22441b1883710ca104c0328061067e0cdc5998c910b92150c250c87f10da165424ec3ef092b136c1a7448f9d8a195c391448b89d21c32242c3ed011212c487244778bd617c416f90bc88d303c40b88bed0a2905fe1db817e88c70ebc08a440b9862102c81e443f9f723e7213bc0811ec1011e023827700ea02ec88b443da152048c20b441f92e6245c1b28a3281e702fc07944198cc2198c56a44159ad2144a208c71f20c9103e4e18a6106c624721edc1a102350f4e2708a44879319741e2c4f709ea00ca1e1c9c915020d8c49143999192234c1b188e887070d8c4e7410f821e3caa1c0c59d04b103e6351858d01f2162a1bbc0cd08ad03f6039820b01f90dd6265863686ab02e405d8f1f0d490d1e343868d14450c2e20988a085e31c64124835485c313dc08d42c383d20e0442242bf8b46169416342b988fe3c1423d429d89c2094e0c08252852337843b48432851b16641a742578b2a356a0f5c4e10ac23a820a0c4130cee1ee43e087c50eda0a7478c8d8a823f0c8c78140218f1e333a00ac021002a29dc1e1802114da00840f58a9104ae1724010811f14a2050463d8ffa84af00845408021023e29443458021151216542738141054a371418a8cfa83d7008408f8a5109ce2a2434581410cca07ac5408f8107ce14fc28641eb8722008447482a51b8a0604544868b0282199451984b70dba32f414385f50bee2074546411f828200841c8838d054a047a0ebc59507de0d3a08fc4fb0cca3714508811e836719840f141a38cc2263a0a0c38d0042261a08fc4dd0d1a1f9a02ec53f00b9026625b8cbc80430f0c1c880990042047c47088e51c161fec1b0878911a631ec66788dc823f0f0c08f868d028206046d38a668283047c1e1814114ce1a346d341418042026408f8361062a197c0f187fb0d0a351470586671516272c0a0874b1fca0dd20a0c791199e31ec525411f8712280c1c483c30132047c4fc89fd1e7a333a08fc38900420d8463d89b881d3139c661853f070a0b1c1e9850c804300541c68391004221340744021802e008402f80611b8e05cc0bc853f028103a61c6838912de03a400a83c3071a02640d989c7069206040d18f9b199e1e1c3cd811f197619f406a41a381d20e341e181b3069206041c8838909ce330c096853f0a1a068c4b589811c161fec3a19095090a0cec06a8ca50cfa383c7d882c6836731ec1e1838d12f6005434080e90132060408fc38d12fa25dc66787870f1e1e6c3a0880319762624351839520021a12074c38d0722233a04cc391071a047c46780e9035207bc04c868103b200541e1838d023e04744be897b12ee055c0b981b3131237e465d41b3871a25cc426884912fa260470587fb1002200c3c4879d0ed61ed477e86bf082a0f9c21b897508f61a8c34f80f5076e08247c340e9823e0e341e1897b002a25f4074818103b225dc4b981d70ff6200c37c879d0f6a06cc35f90670b0e021c21b902712e9077e0788b2c813302641c6811f12d5076608e8cc282430064860411f823a330c074801507860e440ec81df148e291446e8121023e095c146863f01322704340829103021a3432f8e81072a07ac6d48552851b139431f839111ba0604435886f062a1a3432f84370a920ae4526843d05223a041bb828d1a121abc0f881f3224d0ae636082870d9e0a466fb868484af0e440ef809913821a0407483c3148a23740c08015148e095c3fd8e0b1495095e3a1879d1d0215441ca81eb8aca1a8c52941df872207640918365046223220ecc3c30722076427d8123081e238426e812311b228f41f7878d0f1e0c2a0ecc11d198630d452441d58c1a1a7a074c38907220e34074409987120e341c8809901d3047446a896f0246330c4fc4099802a0f0c1c8838d03aa03a419a812312fa25ec0ec80d50736159404c41d9830205fc1ca90950e8a1ff40ebce0b1301075619a811d071a330c7cd418983ca076a094c3bf05ae3eea082c49d0b15040e4e983631259)) (q (ReplayFast.packedGroup 6 0xe0c49443a98ac20ea2371c12316d11b6e4e5836113011b5e10580d08837194420d46d589da13920dac17d03690b0e16186a28ae715cc0c881da8da7191427f43a1862e0e82364c38707751b1e356867f0be6150c034441b8cae106c34f46bf876e441a35bc81d0d82185c22b46b1919224540c0891e8d5f1a343448a048d5b0ed430a8e708d5713b434cc237045200ca334c4d30cd11a5685789988d2705ec70985908cd30b1c84d464d8b3a416a0dfcc8f037e17b20acc159028d0a5613181bf052918ae82683528c4f05d40bb80731ea5133e2678e068c3b3ee4539460b82ee077c0ba46098906181e26484c101a1180e05e80cd041917ce33f83b70d4517a626d8ab28bcb1a3464f45e182460bca2eecdf120b5138e2718e4c8bb72cd479190cb031a229c0bc454f8d1a153a111c2230bdd17660b98bed0a25173659290a71e451716274865c8b0b161401943ad82ce0d621d5c15306a504fe1d583ad01a104c609f81308b7b16bc287850d07ea0b1a2d7c4eb09a60b1c1fe85148b0b4344287455589d215522bbc20b001104c609880328acb0c8c831455592823b622a8c12f002d153e3448a16882f136c09184170a0115364de8363122d079e1cd87e30aca06040f344419466098451a854d137a27dc2a78440831f150c0c7454f82fa00d446c8181145240cc5a88a268a9b0e3c2bb440d8aca39ba1d0c28b07410bd621b82f4874310ec27081810e9215521c2c25f05cd0ce632f8035067109865168a330cc2098401a838512e60d843ec89bd0ff60c7c1d787f70a9d0e161c38261945a19844fb855111b2153413080351466161451581b310161fd43e387fb0f461d042d7897306c226f41c28a291366153a1c2c18121563a045138395070a4154206824b074228ba2d7c661006a202c3d1813b166a28a48558329144d1616516866113ee154446c854d04c200d42c28a2903021fd43a085af12e615dc740867f1fc916be09d85150b4b0f9c6e840f981f21a7a2c2c4e9166a3e942ac454d84c200d429f854d1465160e14585e08b03163c85981da8aff02ec6e145798d4a079478f45778aa628ca2bac543041915ce4fd86a28adf15842c24553937a0d844b94551945a09846ff8a33006a153c85087fa8a9f1a143368a268a9b40cc51343b387661bd2124cda504921a9a20ac0ed0139005e00b841484ef005c13b43c9802e0f221e2c017078903e600b80f88823005c20842bf802e0afa074c01701d111e600b8478858f005c16342a1802e0a8207dc01701f503ae00b80ea8a97005c4a4421f802e087a10ec0170439063e00b818e8297005c0a541c7802e071a2a4c0170de514e600b908280d3005c0344109802e042229bc0171cb514d600b8bc48013005c0044531802e2f1a296c0170df914ae00b8f728a4f005c4554209802e0822102c01704090f8600b83e08377005c0dd451d802e1bc218ec0170639146e00b8d9a8a33005c8364517802e40b2282c01717e50bee00b82fa89f7005c3494201802e0802272c0171b59034600b80d08067005c01944d3802e35a2268c2810c6d12f62d1901689770c7c1d787f689731564822855a824f183422781271d8a088c32882dd022912ae33f834289533cc47a8809c86030c0434f44a5802e19fc35183b70de1125e306869f06f23a8c329867f10b62eac2ac446f8b2a19dc81a441d8166156a1e7cb010b550986130803514660ce63f687fd06710f1e16e86a08673382c51743058fea202c7b2879b0f6a0f9c18243378876102a16cc65307a20712167c1231e56000214cc08f08fd06c620081b0806b00d43438a3483fb113c00990bb0ab500d63448a3108de167401a86890c761a1c14c81fd0c1a216c1de872d0a8a10845b18b5d0b92125c6478b45059e16ec3058aaf154a2a7c3ed86851cd21fec1e78789078e37820fec2d908de07f47e790e90ba208a411b84a08533005c23790e90b3a00d416c81fd066e0a641c588df1f923f3c20e8f2b0a82057419c86a50c32185c068820b064e17421f8caa307e22ab2250c017078a2edc019446f85b207f41bc82990b9510761a186530e4610721bcc6570ca2155c2f1869e85331834352806b86f2216a01ac2d909d212942898cc703fa128414c846f00d6005c2038809033600d2035c2d909d2129428984a108de0a641fa83d50b961834035446f92820b62192c0a10cb90a6614c863b0d0a28ca14cc4a505b213a484d8a2b002e1fec3bb82d9198e13a42528513080207f483084a1064a0a647e78032864b005c0fe82d9198e1294250906109d2144c200859d064a197433f838707160fec1f386c110b610dc1c484290fc211bc4a9808911d9028600b80a0894b005c16c8cc709420afc27481fd094a15741be85f0894b005c0fe82d9198e128415f8455058e0a6442d85cb04521742250c68914610d0e00b8cdd01f21a7a19cc1fd075e26f45198361070e25ca19bc38703f90b663458a2885470ec430c86a083fb1a344fb41f98d1636aa0e1c3f50a19031e3428c2b1a2d03162168cfc816f16647b640a38c761914655406589b60bca031c1fd014607e2030cf8d0b55017e30f869e804b1a2c3f640238b2a32ca00bc0231092018c030805f11223e8c1a98345072a009403288730cda1a143fd87430f12005c754885d1d0205f42ac88770302209c10382d902e6) (ReplayFast.packedGroup 6 0xde1c3838f071a208400e831d083211041dd8403013e1fc401b87110f7900de1c7838707760e34410801d009e0c742208403013e1fc43128423085a10ac2c484c3099618bc31a8333046605cc44c815101a20af41e58c13174e3334696803703b90f2e39587e682a3032c0a68d930ecd013e00e8821071a0e1c2e4844108320c740278387071e0e34410801d0666172418e844107960eec211822704660cc42e6908d0ffe0034240844d00660a0c216854502a213cc839811b0afe149a18ec31d0881013e3878a1f009d0f2e1418387071e0e3441083330b920074220831d08060eec1e5841502f605dc21686030afe133c3ac8423132110561c7838d070e0eec410801d066617242018441063a027c1e58545082a108c21584cf02e641cc1198331014214a2211cdcd084600c43e4441587761fc420c870f009f1ef43248818803b208400e804f063733840c7404f85060e1c410813b0b92110400e812107ce142466183bb071a0e3c81f868307961ba418d850f0cba089c28b85930b4e1fac3918415085e059c027811b1fe63d4a217ca1502e606341f38279085e129c1b3862f17de178c8278901029233da2f1c7fb10021eec3b585ab086623d420988fe885f10bc0a48da70749105623985e309a10f2e44c888b02e5048684683ca803b208409d85c919860e3c1c38415024200748248683066214d220ac13b0796145405a80bf113215d41418172830713148648dcd0855027e20a8f31013e18dc215801f0305008e3f9802310251f8e289822704661f8a082c105084d10b62168d528b9b0904411840287971ba4289431d87960c7461b85cd07de18ec6894831831a1562413ca190516258a411c4090ca22022217c283085d208611a85ca900f101c82483e10b46201a2e6c5cd07951e7e05d8c928b9b192418e445d88ba17347a6415d82ba05ca3bfc79f0efd00fe01f8dd3203d206656d8adf18aa2b6240ad05f1445204e0d18b1a8eab2b6c3aa8a0e8cb3196c32c44fd8fe61d4464f87bf09f9203e2d18809828a1e92403c259019e0012310c0bb017a1882402c3471ba22a023e4c5a30f911fae1e587eb186d1ffe141842a8fd727bc689406d850601b2039c073041605e230ec6871c950e9630e83a48fd311541f2442f976235642178d648fcf1fa43f58ad48f7b1c3c61b87e68bd31fb47d685e88e2319843f68fbf1ba21ef447c87108bd32b6c56485e915e11f9e50c89eb162a0c5c3f347f78fd22dbc6188b1a8fe31a1c3468b2b11ae283404489448fdf17c43ba85ea8fd70fac1f78ac48fd30fb41f78aba8fcf286462b89628fc7195c5c884d28fc32c74584856915d91f766b18baf085e355a3edc6611f79108e21181831b9a033c11147c9a0ee17aa216cbaf085a355a179ca9905e51f1622a86f487a319f41e847b98d161a3450947ad961a15a457847a98746337401940058536001214ec8f315a6283c55d829d15a11e9622685f08f4312d459d461d8c3a2bf42b08aee874b187458541499e6e05241d2856115e91d9633a824f0149175e2eb87648e57197c395479f9b1a2b2c2588b0e8f230b940c54785921a2e7c49847838cf2093c3c1475f8ebe24ea218c1ad196910ae3c2842b085a10c46aa47859aa22e9c2178d4c8f0710ec052478185ce03423bfcab5153612d4555442b975210ac5d647698842312c39640c5818a09b43b48b9d174210ac5cd47779b1a2b2c56e8ff9161d001600285ec8eeb0b7c14d47678bda17bc04280a08baf09b413885d68ecb1d9413987668ee71dcc136827117451dce5c7827319d51dc63b8833f067632223b8cb7719e91db662583e4818b03143b642ad855a3f623b7c5990bee166a3b6cb8d170e10ac5c445d79e262e942eb8b928ed309c4062c0c5086210bc67c40c5818a340a3b3cce319da33a23b2cb8317151d86266806c8cb319641f2475f926210ec49b47578f8a1e1a3aac28b12b118b63f5862c8ea70fac69b46498cc61fcc3df83ef0b56192464f474f89661d1a3a6c4b30e930fac148474787d6104c148474391720fec8308fab009a005c1158097017a03bc22f8dea8e6317cc33f8fc90d3e1074251845909721cbe017819c8e4f19ac3368a5a833f19b40cf470f8e1e1c9c4e6472b8fb21fec82745739f8212e42ab86530ae51c9e38786890da219ac4e546d5917204ec36a470f8e1e19bc1c386938d5e1b4229ec53d0d251c7e1f580348e1f1c3c78e47178476005a1f4c53f07d119562a086548e2b0bec31b47138a9618da2d7c8b9045616bc86c419f8b32067a349c5430a2a1c4c2348692861f295418747138a86143c0bd817709da080c0ae46d587f6142436a8512827b04f4097852c8e232b5c55c8257154100f625b803c8e1f1a247f546558cfa03e2161c65505851c362628482803700bc00d44198cbe1062284c4eb205d0876284821c859b1a3416646e18d121b82382c68b0435073e06f81ce814b1804052423f842a08fa0eec27303b91bf67b48c5e8df319ac2e146b58cca1ad2379c6db151102de33b80b68de329345b48a5c8ddb1bd422c80cd16963c8a161c65b05861562375d0b30b1d173606685cc8dd313b42758516863b414452940f3818203ca18dc65b205e0c6c09880ff06390f4e7f386d0861f0f4c521418983121a8a15bc2b7061d1b9e270857105991b9601784588707))) (q (q (ReplayFast.packedGroup 6 0xf8666384d10bea184c79186f5032e10dc2a58a810816141a0c7c0af009e1b54410813b0dd61ee409083e70ddd00de0278821098a33840c785c90b1e082c119871b006d0f6620880330f7a0f8c1ec800e863b0fbc13042498d1a281a070c4190f722a046e78b6f1511027e0ea8248809f0e3c1c380af013e013c11a83470c91013e070809f02760c7411a804e83bb2b4456c84131545038604f801d0ece03840ee435d8632089c11a82330b2507762c0809f015e08d43888a81142a19843bb87d906ba1f1c0ee83ed158e2b244ab8abe83bb0d740ee83e08eef2b3455b829f16391d9e2c0809f046a02bc3b3871107e31f9c1f84767813e1604057838d0f7608d41198227002e0f9c388ca150ddf1d645404581813e02bc11a8581142a28cc54087e71ba1192620c87f3100a1efc6018b6f150117a63308eae8b03027c09d831c87c32ab455b8aa7155219841bcc5710c390c761c68235044e08cc3f183e1100d0bc64798f6511f5027e04f80af078208d413087b915022a2414f8a3e813f027c41080af0b92098454085e30c91027e1c682f1026e17a41bc85e9092e17a4178813b015e0c7411a809e863b0c742ac86530b0117a611a85e90cfe1c422f4c2f1026e04ac11a85cb03aa183432885eb0ece0b7435242f1815e0e343f58777063219fc1788233046a1bbc027867f0832178c130815504821f9c2f487fe8ddf1fac3bb83190cfe08cc11387f7071a08d417880af02aa090413084670fce1bbc3ff40fd8cfe17cc046854b01a2132c07e47f7846a0e3405787bb0b251dde3f58777046a013c20c80af0bc60e3413084030fce1fdc2a28dfb1a3a1d5427e882716291fde3f58777046a02bc02782610fce100c410838d19ba089c1198dfb078a155c21b84210ffe1fdc3e0877d147e11ac253858f09a2082c10182088fff2c5450c896315d22c4c14584131a35013e274804f16491fc6251869e853b2b642cc829c8eef1fac3bb4379892e0de23f5c7eb0cfe075441047638ec600ca04fc40304c21514266809e8fd720841c686ea8fd317c42f5861918711f260f4862f0d491eee460883310c6211c45188bf11651dde1c680af07411d6633080228b0306242c0471183aa172a377c6610bd11b9637288a68743253c47489d1147e29845038a6d07422a32324c6610fe61efc51f8d5b04ae165c58d45e38d1a1a2450e453b9f6e163a283cb1b15e20504768445183ca1a8a1ebc9fb0d490dde37781a085bb365416e83b900620dda057c38d015d071e22886170bd5038609580e104ba071a057c235015d0f4e1e586d0861b0f5c77340af870e0c3419480ae823700643ef40af861a046c1e9853b07a60c6408d80af061a038412e864904661a042e5837102fe390c12087df04be181c23d430d8b9602bc186831b061a02bc08d83df0276142408d83d3044e169c0908233071e0c6432f867f0b2619742d6808100fe030c44585071bb222ec253882f10561c1441642bd89e600dc18182bc89e7025c07682bc88bb3384262867f0d5a17cc04680d10883082c2c7430d82360c341efca1f06961b42186c261061a11043fd430d8d0a382c31f866d15d62b3c58b8ae4815f046c1ef80af02360e3c1e0846704c21b4422e86d1061a19ac51d40af87a602bc08d8319027619fc11385ad0466164c23386d10c7a19b43ed88a8815f046c0578a1f09e514ee113881101c2055c12f8047209a05cc2ee81c689e71b4431e866b0fb629ea057c38f015e046c1e084670da21c4422e40af871e0f4c08d873109e619b433580af159e2af480e8ae489e7119c368442f894610721efca1f085d071e3408319046620440ab80f30822071c01983df0a7513c62a084f085930b241a94407821217b208dc3d30eb2046c2f143e1880e41241f087c882370c6440880e102ae1eec12f812b09e6046c1c38fa08ec70f143f445e38eb20d2c1e985cb070e1fac30882790eee08cc113885f078a1d8c82e85e28fd70f4c11982790fd61d9c2f686510ac91fae1e98233070e09e43ac834b044e020c6ca8353029e178c3bb47df8056102484647bd8142202401947bb84660c6440880e101e6097405084108eef285436847639f42156210fc03308aa087a3acc5cb07a60c641c3867f192a089c11985cd04f215921e9c3d30b9600741de870e8e570ef400e46eb803a089c374c60d03aa194442d8d950d490f4e2e5801d0e1e0e1c24b83cb07a51b362d38dd682631f1409846498746169c6de46038cfe0ed474945e3844e0f145db85168b9b028401989610bd617c430c829a885f10bc36845938dd2005c2c9865c8b5b331c2e28b250b2737c429a454f8cfe134c00b8535029e3c0c1ab83b7034114a6336866b15c9133e39386d088bb19ac53d442f924e19ac54543f3896e0fca1bcc379085d110632f87bb0fb2190c2d6854e885f3f1c2f9806f076a1b3420e4415844e08cc1e2872286f319fc18c8cdd06f2089c1e443cb8d161a344fe431d9696036c37541fd86f21c8c0fe87de857b41c41ba42818d0e1a2c58241dd9562180455741838cc23e020a8cab1153610ec554409f8eee1f9c6b8404f88ba155a00ec8210b92007201bc4c509061d8c15c401d850620840278387071e0e3400e831d08820eec01b84c5013e060c140863720e20ae41ea82330811027e1c68387084610ac11983310b99) (ReplayFast.packedGroup 6 0x3c442268c4b0cb10ace33c83f5089a0acc24047778d5e1f621d5c3b707551d9e1d78f408ebf1a1c3458a6e813f194c32b809e8d97091c10a86ca8eb3064c2504743819e11241118449093e11ea394c28b0e511cbe24d8f848e57113c0c8855a813f027c42d41038206007406a471386ee439a388c1750c6d0c6e18d827a8de313842cd44019bca1004699413182622c9216cc65705b11bbe2b48de314591bae12e90288dc3009c37046e98d161b42370c92714811b4e2098d6a8d9b25e41b089c28d7f1a1c3f644d78cbe2fec43c863b09ad168e2a183b2859b138416641c78b46071a349c5c91f2919e62d187a4838713ac0e1443f887e3f6a144c68b05110b6e3308e2881d73384075421d8ce60b6a097c12f0439024e0498ed888df198423741eb8d1607aa324c67d1ac1128666e84a08703033c1c0446982d611a2052c6710149189e3978fcc85ab0c7c1d7838b0b8a0b52310c3eb0a2d17761c58692876b0ed412f9054841f1a7c107858e8baf01bc7e3858f076a083a2e6c02514d516ce68b901b080317d485642d38cfe0c7c1d790f11e820d5c20082d28b5b24941b289808b271c9c2c0c6d1124e1a24547454f909a0d9441d4401863e13a47d485c51f9611cc2cf84010a770b1c5924533a0962612296ce370509145e32f830b0ff61a1431d8ffc86171e2418544df8bea3e3a268c67f03a9099e133898889571b4434286890ff6260c3c488e71d361bc2254ca690da10b6616c85ea88bb0a5c203413d8cae04f4289445987f214321e0c10d1e5505ee0bd8bfd02e501260ab81770a66012473a43598c1a2072186c2030b1d05d6101820b021103c65f680f102e909662278ec504b2188424f82b886171b4c3ec42f19c1a18da04ec09d20e212a20cbcf291795048655d808912b101a648d8363138100fe185892a804f0e3c1c38121004e00744a64027871a08d409080e10d5a19fc00e8dbf0aca009c09083190cfe08f41168473010a049c20e4027804e048418c80e1045a08f433f801d0d5a36fc2b28459007e0d64093869f0bea408c03484ab061a0ccc0ce801d07823a2c0b284811d1622ec22e82f111de065c1f588f0878336fc0bd8df50e3612043b9845d078112ae116823d003a04ec28784d3016a222c596817a80d3048433f8319047a1594116845906b2058c2a28319045a08f436a88290a9d009e19981210632038433f86ad024e134426f80690956009c7974507935212e226fc121003a03843568dbf09bd13e61f58df289bf19fc18c83ad0a7513462a185b50a29133e36a88288833106436844738a5a0f22233ca8d0bae210222ec467099d0c362d9830c88b343a42e6443199c220a2049c01d1dfd00ae0498530804f009c01584f8883319b45214415a1d20dda205c51b08130ed435143e3919624c4044890c82430e1c090430b86162a421f0cac515f210ec58a43d9889203421e0c75f126a24e449784131aed0e861f5841318310e0e51f8a8d087629b21bbc6190c2e03421aec3171e110ade62b8cf30dc1060602682b682430e3c1ae8121065219f41c6870f14a206044a78a0713a2198c18b837705163de437043778bea3464350435d81c20ef4090431b803a0e0a185c2ed129d0b8614384370d81094e2cc825282430e34090423f847e279433b89ec847f19e433d8aec844f2c8c3a141818e1e2a32090c333046a08fc00e822d047a038411381210a8a182c44c818d03020f142ac42dd80863aec0bd41818a8a37ec00e83990e1e29b44a78a07151a060464d422781c208f411686d505ba089c17042dd992a16d400b423f846a038411f829d898a0b742c7423f803a08fc66e814b092e15642ab8bbf053a00bc453819d110a05ca11fc23f05c31c3c1d042dd8e3616d4241423f803a08f4306881d047e3a8a15ec60d09be17ac328809e853b421c22c424183aa194442d85eb05ba3a8a11ac01d0b9d08ce2278b3e844f16d45924197853a2b6a090c22d0dd1038600e85d0815f3654350401d870e0072027c51b08fd00de2778fb4803b0e3c0278037003a0e3418c8821024202bc07085c9044e08cc2ee87df07b102be19980e10242013c4108037003a0e3418c80af068e1724113823308321f7c15e81970f520f1441882e10a8a189a0cbc7f51b2e05242228d1f094e134483880970572128c6ec40e186660382090c13b024103861c6804f044e038422787ef0cae422420a40e1824202bc11a80e0824300dc0278121046a0f9c0578804806f0e3401b41558c1a32543038712806f0ccc01b41278cfe1afa01bc0370632180c33f804f104217241138233024e05540bf81970bba0f6401586cd0fbd065e3068c950c0e1342093c127074616b42d387df0791055601b8233044e20842e4867f0632013c1bb86e9032e0c2c2a2824104c20554036800d1f562584240430b88ba013a0cbc5c90cfe0c64057826102aa065c1ae807f115a20cc45e888b0615065e18d804e806f208401b83c10e56065c05785c9150229443dc826107de1d620cbc329006d063e0cb9046806f02bc01b818f1042013c1f081270b92294420c8a810746151413083ef046637ec20485e31a3a13f43aa43e1831e208405785c914a202bc54c8a810f72277c13042f198b6307421882f0831f013c41080af0daa04ec130850902420f9c0c78127198e145c1f084730de9)) (q (ReplayFast.packedGroup 6 0x2cec3a582ef140e223c4498a6d0d9e3cb40c28eca865b17dc54643118046092c26f8cbd0c52190c31d900c85f3167433f881d1ca21c641a6869885db001454042cd859a0b563328986859b2a2454a84b703410b260e186ab21b10afe25b82bf14c61c1453742bf896e1a1c0d083a51a3d0a7e3168d1f05da199448741bf842606fa14bc3f707fe146212fc9a908ad001600287a484bb256409188cc845f1a3448a42218e6e2dba108c447083907e605e8449097e0ae2093c67306f102460488dd882230fb417c8256800b001461a889481df19fc2f986ad011a03f406880ef09f6163a07fc4db162d01863438f5e809313342018545009100163b68005022201842d48261097630d41de83ef0fcd0186088801d186a1984030859501fe0fbc01a8993156e19c434787ed0e761e2c4da8661065903fe61a80610b2a198407f80351d5d03fe61a80610b2a03fa030c661155e0fbc0934005986a00144d08110800b30d40028a51151229842ca80611bc103fe6e880ff0b5504460028110815302a401e41a5809a00320d0c6870bf632f20bbc4db0cee0d3a093c4fd0c8619141e74111986a294207fc64502ee1f02054c7e5016d023e26d85691c0101261f8877f1ae1008e33f8766800b00143b685c7004500e62618ca2804700143b68c350b521b1c2d187e2800f0f5423b4005800e008c002876d00721ab4192825d0b7a142c15d84830be6181a01cc023000e001401c8c7b025a04e461a80490292402c3308a8d15121fd46cb86971529012611287a8807331ec15f804909d60fd2002cc7b004600143b68007186a02a401c83890b520984330811101520e242f1867f09d2155c37689610622007408e86610fda1cd41978986807331ec61a83890cc20074805880b0f6a1fb439a811d130e00e42748557086e023c45a8255102902a602484d118f60e243e28038809304b423c4007804600142d480070cfe1db41c480490a1208bc0ea83250a3209742d385c507b50126011876d009200140038389186a16a41308661015203fc592811182220fb43f34111957e2b0c4788a0b1582158416640ff87ce1f9a054c6ad0cfe045430683b71e3d001e01180070a1202a41f38c3501fe068c54640ff800e008c00280ff07fa0e2411280490a12084401984d3023e097c13e81a0800f008c0248005186a001c59283890073198401c82810cc21fd43cd8221053e2a9c55b88ef15521b9c504400787ce001a07fc5090153144c2768478800f19841c4834710163e043da80071611023e56487ad14ea378c5584023800a16a405480230eda19fc00e8393063e0ebc08a8f4106ae0b5412e85bd0b4e058c2844023811e047461a802305020074093408f986a00740478a8d0e3a261a047cc350eda02a463d802302920a0400e86610b52069404780ff09b21b2c21b81f90fb6165457d40ff8046144c1f38c3505023742047c3fd01fe194c32b8111052e13240478482852f101c084829707b217aa0d2c0050349047e0a782c9023d008e0548c35004608441a2404b809612021a2c01d20160474093402389d202a461a8661164a0f9c391900b0045069600e8392815330d40d280a884432afc5618a0b11e242ac56041a5803a1db433f87df0fd61ee42318fe282a72afc2098ac6824f19843f987bf16de192c4d840a9800a30d43ef8687006a24245888969090a2b32024c32109ce14fc770807b0091021e33087f30f7e2dba01ccaaf00722c22002c391000900e657d8ac715da12c43824007958e1f846f18aae800b007461a86610b52001433f8261000e257c01c855512b900e66ff895b0d1613842b087ed0f2e38044b24007871600142d481350f7a19fc61a80070cb6180c09384d9003a15542848dff0f7202a40a98515007209741a283ad0286088404381a514ee3efc4c186610fda1c743ed879715e218f42b08520834b284c3948afe82a730d42d4801d0aaa1ee42d240a99872195c09a87e90bda11241bb820501220882003c0ff012500161c58c350f7a1eec3f78a15003a04d42848dff0cc216a40a48005000e00e412e9053068a054c1df80cf08be11ec2538d1f1f7e29d201ccf4f1f55001e50a85a4800b195c00e80390e86001412e821520a61e441a240058e8604d428a84ed0cae00747a78483000a132400381a5080e14140548220800f07fc0038d9d210900163cf8004807313b432d86570ca60ff472c80390d960854829834508921e462f690790f211fbe50a81350b4a144a3ddc135186a1eea3d6c7ad16411ef661a87bd07161ee43ef47bd8f7a19fc00e87eb8b5215523f3c5e31ba11ef661a87bd0fc70a043efc6610fe61efc6e88b6f155e0fb456347bd826a1eee59283e707160d1c6e846eb8d5e40ca028c051048d02a60b681670a120d4c054825f04ba03fc08f8dd301a1088e22482228c971984325432186421baa3d2c5a90b9d1db62d485ca8e273f241c9465980862cb407a848282ef1e3c51e40f181e205da205c5f30cfe102a23ec47d10d1188e38980d08a630edc30343db8066134c191814f025a049c1ed444d8196033431143258d5a19fc0ea83ab0aca14c43038225045e0aec01980bd21d637620d0c4d3064a19441a883f500660b1c08f817303c21c8c0d043f587ea3c44226876c864b134c1928323029e04b4837811e864b134c019832507ea) (ReplayFast.packedGroup 6 0x28e2e58013006a028c39385dd045208dc3ac40a38e4e1d7c36840358b96004c00380f9046e08a409380a30cfe051c0b4817f006a1b4433689950c42263201ac68b006a18844cb417f8a2e295451b868b0da217847d74169948a1a2c20c414788360b0c1e440a3a0861fec32f89270fb2294c13380a2824f150c33484d308b103e62e580130e4e1c4c2c086d1028e1d7a074c543059102b66f386211491004e0098007015a03a42f9867f0a3a1742074c01305da02b40ad85d0816304d41fd83a6815b001c05685f30cfe02c4356808d01a2132c22040b180261742056c007002602b42a080fa815b004c0038a6111d2253c05685d1083e02c425384c50886335452883eb20123ffc45840b194c226a483a844314a2136c7ce8687201d02b6009800705da3e7434388e9129e174405684a7098a110c20f80b10b421d4c52840b18416080c26180d10b120e4c18f813f01d20b2c07c80b106a6414c0af909a81f3122c0b4909a81d3167422e40ad800e004c2e8894f015a110c47481ef14c2107c6518a5107d6284426d86fa815b082c10180ad1c1a3ae477580e8815b082c15c82030c6e3dbc00480ad01d30d4c0b3858a8027001c00980d38a8201ec19080e90a820a0c8678eab040e3caa009c2ed0b92261c07c80070026034c5798ab515ba136c389838b14421a340bf82cc81a7004c07c8007024e05fc528838b01a62abc5768ac71436136c1f585e481a7034c530417f88162412093c7130025034e519874f147d004e07c800705da2a445448a610b42004c0694063884210941ee8556802715f42d0817f040e00840d3826b066a28cc1b58a9508261cfc2fd8707024e018c5368cd90026186a0bfca51152a23a426d86870bc1004e2ce844f00260e047a48c3880431084861802081f30bb42e48987000e05fc33f854301f1008e011839282ff001c176854305921994069ca3315122a545488a3f0d0e034a0bdc40b0b1d034e2fd80d2828f167412c41158f26148a053c68b0ac23432036c59d089e1fa2006c561053d001e0068007067100365198007801a078c0a380070a6616b433584d10a59001e05385c9014e051c00681e3000e01b40ab8649095219ac543406d864212ec1da829b0c9a1b041e88dcd0622435c412400783c60034053814714be19b4036800707160b4c2554007828e19fc03683af063e0d5c0a181e3001a297c33686850ff21e4c3fe80a7000e293c5ca8413150d01b600681e314be1bac00681e314be19b434287fb0f121ff405381470b3a1da40038545149e1aec5b483e7023a0a0c3f4806d0e5e05ea003c65f000e1732053c147001a001405384bb14f619ac0bf40a7800a078c0068a7f028e19fc2948a7b0d0a20043e5817f075e008c7388115049617d405385c10b322b9a0bfc00d0d0a1fec00281e314fe051c32f84d10eed051e0a3817f1f39051e0a385c903c62a4c0bfc92700190526491836512fd051e00680051b3d008681f847a801b29dc4c3800d1b3209240f1802105da19fc006826b15221ab40468427129e41fc5448413028e151463a8023140e30e41ac8d2105160a120a3c67f04d607d2010c021130d0246339809080430034124826b05d60bb40ad80210d0213bc0ab8147063e0e4a010c24905d60bb40ad826b11d20cd454486651f3a41fc33986871126104c01040918d2e207c4ab40218ad21f64684861d1cde1e540f981f105a2181470084e30a4900364c381e304920034176826b15221ab45368a89029205fc1b884bb01a2281c63d8a5100420ef414290030886132404840219422095401087388293199483f856109c238043ca879d1b5e27740be84370292281c18a81eb0b32266c14241498cfe0c7c1d78023022a02c2006c98705d60bb40ad8281001a29b44748a5109ba1782026c04d1349003663d82eb05da056c124866504d605247ce907f05f2110c1fd86591c2a2a242128413001a2ef42ce81bf04e2341a006c26b1c2a0fec32c82271f5604e47598f43001a03120d8c4cd1af9001e274867f0b3a08642e281b10ed20c8c18f8519000e1d8a17cc4b100c10bbe22680ac85d7078c54842cda01e2b2a14fc4dd0d160c12124c92b03c62a4402ec0050869005e02e801683c7078c13586250ba107d627481f4845f2d3c5a641e383c608bc1248a730cd6249c53c84bb13fe1a34368424994ae19b436889270d0a190c3468a79100227fc3e5802314e6092c20986f8802f16741fd8229046e134c00b83f5058d08be0f18a7683eb25047ba41e384920b340f190811216249c7ce84bb045e197c25b8b3b053e32f43688f7f05d60bbc4878839106a126431f81d30f6e31ec3818ff70bc207d20f1c65f096e19b470886850ad21fec4008f9d0d72078c31484df12290b36495824984920afc33f865f096e0b3417c863b0c8219ac393868f197a12ec1da83210e9617d4501829b0d4e20741ca894b06e50be625b868510021ae431485f51f1e1b4435782f907950b3631285ca857f00146cf82bf124e2a2c33586d11b321d7a15fc65f096e18941a5904310021ae431485f5057e249c36885811516298c3b4848f082613345ad424984920b32188c80f0d3109264c38a890cca12dc17683110cca12dc12485e3065a32f2124c665096e253c1a2824919790d1634883350bea17fc2fe881d050e0be433287b90d1e)))) (q (q (q (ReplayFast.packedGroup 6 0x23e10b811280e303740384083804e19fc1af407f8dee09fc31b407b8b9201d6002806d804e0d7a02fc0050d05014e57d89e7049e24da026c0050e1d00e600286f2806b0e2c227809500d900ae05d80b9077100a63fd87f90f3a365c200400ba0d624b2003c7210b1d0016003802b000a204401380f2800b00ac00e8007016a0e1c1c78005001622041c690e9004e03cc06180c1017e0214040802920a6157421880e0803302140418466801700ac0138007018602fc01580f3071e007406080b5010a020400283350052414c005855f172200741c690190186030405f80b5005200640418075007215142e88625006900e6440838d070e133a015c02b0072001c06184f0807300e402680068073001c63d8005110243a406180b509aa00e4878886100a6219c438808500fe0c2431083e708f9014e44a80068073001c44a887d10ce0afc49388c48057001c0028881007217240158053000e2254042807f0e4e219c43a88710d0a1fec40087890ed640244348ca70902129c1f38d8b110d014e00380051102150c45c800701860a4a015c0070056013601c8007000a172444040398a9e2252015c04d000e00ac87480c3016a021403f84d50072219c43a88710d760f9c1f5847c809b001c06180c1005643a445c804d0cfe017a01cc039117901360038cc70bf2164c01cc8c1115a230c45b80a9113d00ae00380051101001e01c800700560c6400e822d047a034c2084039800e0e3c01c8333000d011e47981dd0eaa04846034039800e00ac0138039008e0134116823d024e00741c6838700f6014c71d85b5124e294c5458a6311d628d44a883a1148101ee0938a5100bb28cc331834710161e3c51f900914c1014e861842718960bc2026c23d070e0e342da90c90e1a13cc026823303f2203c12f404781c2001a01cc047000e00ac0138039047a0e341c3801d066a0b74305814f031a139402e865306a215642e8807b00a6189432c8483028a18d401a407b804e0fdc029405d800e0c6400e860b029e139411e838d05ba009c01c822d0a6a11cc4b0848100a734d44938e02808f001c01580270a8a00e611e822d070e007426990610a1e02440a784e4806b1dcc69c8047124100ae11a8007800e0e440158035007215040ab8c7b00f63cac305403981fa00d4015803902d2051c0518677083e104c00380530cfe17cc04684d10d5a0bec068828504160dd42cc89a90bea110c2df87572011014e07e802b006a107c051803902d2051c20980070712014c4d4844307d6205c14840538056082c10180351f3a051c33b841300a6110c1f5900905221e3425387cb0252162c4ab8167050a40541a98c8f080d014e01589670056080c0038035098a04a41058f9d028e19dc0b3901506a6323c203828512ae1f343cc905902b2107410882ef0e2900e60158035000e150c2e886c7071216342e88543028e04142a182030dfa11a420f80a3082600e42a185da80733e7405181590ae200e417d8d3d177a32e413986b0808f3ee4496402b800e0e44003801500ba001c11580fd006a0174051841f008e051c047867f0cee104c0b485451fb6001c029802b088612c43a4402b8d5a098c1d5867f0055014e26d83e701de3784029878702860452047c16909b63f6c7ce808f0e021e5440187891c162844280404780ba001c115803501fa001c02383890d5a19fc02e841f01463f6c131856507560674078844309621344142868920663c8c0ac83831f8503c61fd802a808f0174003822b006a01747ed80a31f3a15a40a38677083e104c00380470b5e110c2588de3095a1ecc3d783950f2e365c292869702860a1414a835281474204530402b80561822048c0fb01f1011e003838900ba00d47ed841f028e3e7400380f10b6a16c411d84430962028c07d8047023e0a141ef80910ad2298208fc0331f3a3f6c3b4876307ca056421f843711fa3f0c5304047805e04b40a7853b02e6011c08f40f19f3a107c1fd823b0e2e04b416382b3050a02443d4843e812318040488e1714c1014e02980f082d33fdc52841599f3e29b20a4c65f05a9051e2d68a8881fb00d42e840fb8afe059c131862a81df0fdc14b83ff01dd03e60b985d9008e41e41a940d38cae167c06940ef8066053c2b288db06ad034e340851902b200ca051c23b09a5017601a800502920bb201ac007002a00d42e4803501a601740028a59014603e40778a8281f328e45168d450ff61fe43c48793201229242a183b314ca416453d40d3806a172402e800514b229c40518a3901a6001401a8a830cfe017452c866d0d0a1fec32f900703aa29f2069c66d0d0a200c3da86ee81470174002803514b219b434287fb0f12001c0518a830cfe0e440ea8a7b11c628b40698a490dc6260c802819e81a709e419240a38d0e40ca02ec05d006b001c11885ca8047158474f40138d1615ba003c0070026150407d800701a6004e0098007000a00d40a480a3004612940ad40ad882613e2011c0350026028c4938f9d0d5a36fc01140a38ba200d601a85c9006a004c0038005145a028c51c80ad000a004c0038e3b1b3e1ab407e40a3806a001c051867f0be61ab404680fd09f605ea051c013000a2a0c82186870ff6001401a80070b8e30fc52440358b9608a411b8007006a081c05180f9032612842eb40f9802600d41c5872707a5) (ReplayFast.packedGroup 6 0x24f4026801b1512001c031809d12d20224600824f01d9014e029801900be2a32029c019151203e42cc86010b7e1f1c3e8804d00021a52003c0f911e2240c477890911ee255c3e387890fa240244cc88f3086e1bd2000c06d009a13a400d829d000e000415d8e3a800f0ccc0874001853a013400c801b0b9202442da84f500a6196c00584ef0ca6001c27484f71512156c040817d0172052c2c784a70c5e18d437b80a1014a000402b80dd01ee306460f85bb17fd015e02b8c4f16d609bc622400181e201dc03e80fb000231446238b6d04de0f8a07dc0dd008203dc6068c0116ce2fe40e981ce81ef048404490e2814b02940788c2319ae06bc62e40f183ba0fac0a940a599fe35d42dd8d6c812313a427a84f7113e02e40a5809080db172408f40578f0a232a00dc15b009a0e3c02f829d00360e441c5800b0b1e337426184a50ae5014e14e800b00be3f342c7404d80be0134036829d00be2a2407b869102b6014c48188f111de23cc47d805707d6266480887d280a703dc036829d1512017c7f185c901f600140298aff15622b6c1f589a680a7014c56989330f062782029c05301e20fac21d892f0eca275a029c10900a60292084c6010b3210ec4cc902102121f5c0d68fde821310ec2818c29133103ee14e8a3e81ef01ec54a407d80fa124424c8d7a80fb35e42498d8080ef01dc03e8c210576434a062c38f012901b60058cd480bb0014341887a80af240c47d843b11e1011e18981768033017c026400b8b6a002c38d870c801717240ef805f0016130c26586350c5e00141af806d1e7e1c3c1018239070e00646fd83bb0f01002e2e480750b92025402380570c6e017c22683870252172407d81df0b6a017421580c5000a002a02ece251895011e2e4805f055a03dc3188c8503020ad475881171c1a162c352815b0aea059c2a08353084e1c3c04a838700ba011a052c38301490406118809481f319c433b8af481db00144fa40db800a10a202fd0e900be131406d871101da036c02f859d098a422c2e48df481db16741578b2e81cb104c53040db9352017e02f8237047a0252050c8f311ee23c4022874881232a6c4aa88ef01122a8c31982cf1325015e2e4805680bf43a402f862f02ea163a02fc5c901b602842ce860f103a1cb47428ea30122115c0e282b11c2a0cc402f865c8123167406d860f103a3a1475185c9191e028421390e91ca216d410a82b11d6e1d8c1e280910ab23e4c34140db81460e1c3188c411039028605080a38b920252050c01d0a82028437b81df0b2102861de801d070e08e42ce90e90376108c1dd85b50a820284005842d122d028600e8387047216740df822d032e15043b9405781f228ca025c04b0b920562025c0a100ae012c0ac4057889e217c12181190bde044c0cc86110212181c14c404b8142036c02b870f0095015e7e483890716015c26084c90c6a18bc66e813f0ef206641c2860680af11fc15c80ed0a5d012e06d804b08f60f9c54681a31501012e06d80a10712131426486350c5e0e2c051835b11be08340728cc709d2015c303855d0762066c5df82e704fa096c08081730a16012a080c1c30b09039608d860701bf0ec435240a3898a129c1c38ec101be155c27780a281bf402c06f40a18142113c06d40df8fea365c68f844481b70e1c06440a186fa156a04bc00513a101e6339856909b61a1c3318fc500ca0184405861d1cde07440728799091a0b44080852080e30c4c20b9091087900d601a80108053137401440679f56025c7d9800e80b7001413d40578d5a18dc2988e70808b23dc20988ee803f00c400f8246807704cc0b4806d070e0114005803b01422eba01dc1691e7e01b41c38045001633d402d80571a620b0406f80db19a22444496883911921dc41a0813b031a32c465b81cd00761af436186c50f6e1c2439981fb05ee15b425784ac8077019c79080710076354c1b380790fb9015e02281691e7e04ac0af80568257019c0b4806d070e01140058e99073205e40c68cb681b7037c160815f01b6322478b8cb0814305a479f816100af1dc4488404582d23cfc022877300ae05fc0af8771025604dc05040e7871a0c1a050c85913a21c3c61a80a107863d8c11c8df480af3cfc0b4804502f60e1c036813303de1dcc02b80e71d3205e4602818d03563292073c33b04e226e46208b9706de2df40c68178808b011478381691e7e05843b8885700da274c4298387137201140b5811d065636d40c3839d073e069c6758d11198a31dc073813b1382067c2438489091a342c0ab8d04834f215c429811d065609b46658c811a8e039409d89c1033e121c244848d1a8234ec0abce2d02ad067e5dc87b71b421cf41b4418799ea09b4698417f998a09c45c0417b99ea09c45d7416980da0eec0acc3870129055e68a826d1a9502fe2cc8601017d053e0a28200828f10240ed41458d3e0b9435140bf85160c5c05f411f800a3cfa034c0051f360074034411588260382089c19b043d041633a839b081903f600283c281f70b8c6df40f9800a1532079c0051f3503c65698ac107d62aa2077c0051ead038600286cd14c1037612e8942818303044b9800508c9034e673827117310306002801d0a9a28ca05fc39b030d021604284550a7502e611d822b006502d60028fd08147415c54a4095800a0d7a048c14b0a71)) (q (ReplayFast.packedGroup 6 0xc4c147834e801b19f40738a890cfe199c0068023023600f45238b07161a03fc555411b944a2b440898a26807b2a240068023023200f433f89e113d627c407f89d6823316542cc8b14807b039c1898023001a3f8c33e8a251512009c2d0864f0f1e00f40f58ad31ed62be201ec26100470034060867d01ce020c54480270b4219fc33380230b920462011cfe3144a008c57189e9161a104c189876e80473f8c512802313ca2bc4189803c804712dc0548adb00462bfa08ccb1f161e27cc5798b030b320c4c0f54117882615846bf411393ca2b8457483130d16075a087c1eb04c1003633e80e71512009c2d0867f001a291c56889e115a60c4c0878ad50b2a07ac551410f948e2b4456985610a8a07743b48d7e801b19f401380e1004e1684078800d14d9042e1898d0e820f194c39140e7804e261a069c98301fe264a062cb4316c216ec5ad408f804e023c83d40ab8a8602ac28640bf829a07b40858172814b004448d801d01e501562a2876080a3086402a80510a21024e01380f280f3041c03c4077820e1b62021c1071ca500fe2e7803b80021742008c26b000a004413282130023004400280bf022d0046089836300ee261c089803b0ee200440b88387071a0292008c01104d6031404a80d3007e039c049403f82260d8c474826b00ea02540088a91007e29443318a950d0e0014021816f070e30dc5038bf70799034e089803b0ee1031613580c4812700ec0898093067e0cf45c2827319cd00ee08b80d304d600140b1803a81a709ac03a811306c6001408b8387186e0e3c1c6818d11d202940b28e8b17dd00fe1358005027614f40898363002209ac53b80c10ba612dc1c686d5060e00fc266822e814b09ac008830700ea044c1b18005186e00fc06940118022044c1b18a81022e09ac087813b02320ca4013811306c629dc1c38a07000a30dc54a826b014a1a6c0d9881a8233001429e410f8022044c1b18a811466045c52883ef004e044c1b18a950d0e374205fc0270d910046089836300ee261c1c6802702260d8c0008a7704d600144a7815b14662a2411685b51e7e0e1c089824f06c623a40138a95112a00141dd8c37140e33bc0f380bf021e2a340088131147e0fac528411784d60252089c097124e09ac04b8095004e01fa03bc26b00ed043e00289c506c629b2084c02700dd041e4498005020e215c4258363003a20e2083c893000a0d8442b41038ac2364427086770826147a07dc475166d03e6705803881ef00142a940f1804e00ba01ec5991b0600f2040c0ef010226aa00fc027003d02c65ac817680cf16bc058806681db007405240678386089c1fd8139168e019a075c4510b1d03a610480d10d420b5c31b4093812609b41388b7281272dc41398c6e80ab015404940e5896e030206ec4131af9035645c80e88173001436640b3800a1b6a052c005081d028600280d4813b00144df4091800a3e62040c0051eb101fe002810280fb3f9c11f4077800a3fea037c005069101b6331830a80bf10dc69440578b32336a017c005138d007e87784bc800f007c02f858f00fa00bc06580072166187c3958056800f00bc46f805f0b1e01f424b89a900da0644003402f99ba017c2c7865500ee00bc329867f0ab22efc37b8172805f337402f858f0caa01dc03e86a3028a034407a800507723f3c0ae401f8d3e194c2ab805f0b1e01f466e802f03260e2c1aa801f00022dec225869900e9007e352869f0ca6156402f802f00de2eac2ab8651004e163c1c885ed0122007c7e6402f80be1a94037869f0ca615645d581e90aae19442c7807f033a00bc04085ed1f9a02464d485ca810301fc01380011f2a0e4a03fc07700be1a94037869f0ca615640f4835b177e155c2c783b10a6e03d40b9407d8936127c180407780be009c2c680772196150c795407780ee194c0e0855880ef1a8c03b81e9032a00140ed40778d460e2c03b8005005501de2ad869f00be05142c7849f00da083c2278b7a80db125c283405f99ba017c03681b90ab2156c32987f1029d01b602f90cb00da01dc0c4865318f101de02f80272196337446f80770ca6155c2ac807d0b16310c29383b10d4a0ddc1658f2a80fb05b402f407780be05b41a1406d9f8e01bc7e485f319ba081c217857680bf001402f806d00fa01b403b805e80fb079401384970d3e194c2ab855901920ee406780c901d6081c372407799ba184c2bb406d80be1a8c35286530c2618542ac820b04ed017e2e5805f0ab6155c0f086530d460dec0ed405f80be1a7c35286530ab201b41bd857880db081c01383b102020e4a02fc0010946017c30f820b0406105202fc0270202128c66e80bb0542051432985590c321c3c54480270002017c7a6827b018210a4079874f01c1017e013800119ba112c0de83931f9e1a642e8405d8452025202bc1fd1352187a029c5970bd10136270846e806f3dac7c68256803712c42388d3f04ad002e2668b30800f130c25c87c90c4e02ca000c05f00160a74026801b0002163c20d87310586130c317807f006e12e43528bbf06f607a4715817280031724003800100ba001c02680012112172414e800b00be163c083801509863f042d881bb1e7d001e0058ca9000d0066558841315e1001e00380191465001e00c8a8901ca17240298007071a3e72003c05f0032014c14e8acd0b92) (ReplayFast.packedGroup 6 0x1ec874859d0032009c04a805b007208dc3358e0b01ee1fec063878901b600d433c852a808301047f386850ff61e2401ac07b0046009c01780f300b603dc07084b7201237843ae80db07ce00d40484041a1d2167400c807b0ba208dc29584bd06fe0064351403f8716009c61a80ef0032001401f83910e1e43a42ce87e908aa114c02086990452063c086808f008e1dd405740478e1e43a440e8619082a08141934041804e02d201fc391186a009c0778041004600fc002870f004e00bc079809100b60f2c26e8027012a43a407b8039201e12dc33580db0eba32ac022880f01720474102828320e61a62020c0050e1e006430c8041078e2072020cc350081011630b82228047001c0138091004640e437480270cda02e201fc019000a0754387403b898a338400383bd0b1e13ec2b1804e806f18342628e9101d603a4181803e804700dc01180070032009c002809501e602443878c3509ba339407786550b3a03841c980f7078219b4151909f008e1fe43c9828302e600e40a1903a806f009c003865f01e6024404e80250f162d4c07b4023986a009c08080ee80330064073800d000e199c01380228033009c00680070032199c011c6e9012100660068023000200dc01d8231046e001c33e8a89012619fc1418055008a0e2c3dc80191b2602ec04d8062803300640118651007608c4006867d01262a240008037000e19fc1418055008a0e2c3f487b9046e43a435b881d038e18642a480fb00c73f7408e82f280ab009c070805b01b601c4058404591ee241c47880450e9a23ba01dc00d0076008a01bc00d0046000401b85d0808f080c1058622806f003400c802321d2011c30b861900aa00dc2c740558032011c30c869d004643a4006851b0406015433c8283017e1a6202ac019008e179c0068023098e194411882370fd216d47338480808f006432885ed1d0a1a9201bc2030dad008e00c800d0ca2172c30685eb00461314224908b007e0c340aa4023801a001c33e80190b96194430685eb084219fc42d86df00462894544809304c20fc4201841319f22d5c6f08d6f0b6e1e1c35a8047006e2762023c9eb008e2ba200cc67d0cfe003404980070e1e289400c8055151204647f180270cce098404083ef05b60c4c4e680ff13c9015638780271346034c4d54019803200340008049804e016a00cc0e70cfe2744189800d000e19f45128a89004e168400c8d2315e10066544832d001a19f418980071fc6289454480270b42199c00c8413015a166a00cc3131a462ac2006c00d00d2009c00680f90ff600642d0804900da1c7c3ec4049804e0272020c02701dd00660068c35004e03bc00c802700f6016a00cc0f10cfe0034387810708c2175461a80270cfa199c34287fb0f121e7405c8b691bc20104084875d1b2212bc1f9400d804e168433f867d0cce194c544808301ce00340249099020e015418980dd0152040c00c86890b32018c57184db0eb62aac3e580b680c72a242fb86890cfa018c04c8a2680c72a2418984db1a450066312908915122c3458a85451562018c00c84b71afa13547c285570ab203d42258bbf0d32432c0b94103815201540068049020e039c5468689151219f433380270216136c07040a981ba00340248107151219f452380a915a1037601380f3010600340248103020e043c58f868901b9043e041800d0092040c083804b0bc60372081c1071512166408c85c9163d03760738055062600340248107010619f433380dd15e22c7c24a85c9063a2c5206ec0e700aa2a2401385a10cfa0c4c7c18d228093012402a40b18e9e275a02ac67f13a1012653b80930092020c2e48054815b166454640558046039c1898a890cfa01542ca854508060fc405840558046039c02483131512009c2d0867d0ca2015430685eb08421514201826107e21b4a02ac4db1512348c58a40498cfa01240118a8900aa2b7405680a995b602a455140ad80aa2aec56e84b50cfa15140ee8769036101560118055015a037426d80e706262a2433f867d0cce040c1a7903f0a8a13343bf84051afa09a42dc8d10820719f42a284cd0efe2d7a06ec0ad0046015426d80e7062619f43338a890a8a13343bf903f1afa2d7c1468018815b008c02a84db0cfa327c2a28b5880ab008c26d80e70626020c54480270b4219f41f3803d1a462b241418a9b0ed2015201ec3eb0181008e33e802701c100360738a890cfe19f433386510d22289400680231b922b445708abf144e0fac089900309fe2bc43c6807b0ef61ae42d98af280470034544867f0cce008c4f089e913ce27642b080ad13ad008e0068a89004600f406e80c102222b0206eca89007a16542d4802301ce0c4c01385a1021d00f6011800d0cfa289401e8ad315aa2aec2b08a890cfa199c55181dd020638041d484370f2e2b6c4cd87b31e8e2b7201ec023001a2a2401e80c1158212c43a3403d8046039c189800d0cfa289454480270b42199c328868b0ac200f456280dd022e18342f584370206098208bcd0d163103761f08119051100f607380230ac20c4c006867d144a2a2401385a10cce00f406e859915922ac400c84f881bb15840f58151051100f60118a890cfa15143b481170181008e073800d0cfa28945448667148e2bdc56180230b2a16645838b0d00f615143b48aab099a1dfc06e40238d16))) (q (q (ReplayFast.packedGroup 6 0x74038409b804e0154005866510161bfc32980192136335408e81ef011e06dc04480da80f70ec406f837705c601ec0fb809880b3016404d846c801702dc3458025004e00bc1c5808100aa023c03880890d1600941c58055000638ec05984b50015012600180488143202c3be811d00de144c1f380d508d610dc0314071804e036a02ac389016d014e332868f0e760014038405187160144195800d018e01540018051065602843438051000a014a02ac055015a0142058c06708f50156002805500a20cac05080510122024e332832b0d7e1cd40068313018e0cba02ac08f00a20154040406d8d161a24036809880ab0034049808300aa1a2c04f85e080ab0cac017800d0126048c332804700aa018c0be84370162036c03680990d121fd43e78d2701b902c604486b308d9020e05c865480a719943f68735065e0c4c0484051870e027200ac099018a014a006c01506520144006803501ba16543ed81d90105014600684e7004e19f429f8050801b14fc40683e907f204b409d80050162003434c40b182760252057c05b02920682038c32f00220c4c03840838d0e191c1108082815b0cac02d40ab814a00f427f40598fe61dec23682e100b1015e01e8f64803b17d41bb80dd00ae0262003c01d000d027e26e809280f7128c03d409b88760262019c0330069023621980c080fb104c060407b8a8e116a01cc559007101ae2af803880cf113c01c404b889600e2023c4ef0071006e45c801a802f43a400b4045819e0112021c54300cd01060088042806f032c0a3402d8d1a0f3200dc83f025a1a62003c01100ed000e00280070716000a003c01101ba00140018037009600b40038077011e02d404080a90b920224060801b006900de03d803707ce00d402081a301310106020800500060754328806a806f01040028003008e1a7c328806b006d011e01380050006183406485f50c1a18bc04c8039004e01ec23d803501b6011c19b40419d4600de03d80991f7e00d2016c0050712000a006d041017d000e01b8099092e010401b80990c1a09040208037013201d43068c95000e009c15e8449011a18dc18182fd0a960754328800d10b60a6c1c9802d00fa0f5c001813503fe0722046c041006e026415e80271b620e4c03ec041006e026404f8fe901c5010601b809903aa1944158885a806f024405b803b00f600dc06e807504d618940478315004e3b042cc828b0176010400c82b6808300d42cc80410072275414583150e4a1d143e982ab05520d7477487c30b0603640c283970d51010618a84e9135a1d143e9835d05ea160a01dc027013900de0608015004e037408a807d00ea172401380e1016e024401a80dd004e3b042cc8689000e0c5c24e803712fa026c08881eb0306348c057803907ce13641d1803a806f1a2406e8599004e3b0401b864f04a21e643e385c3067e148a01bc689006a03742cc8317093a009c17f800709b2138401c802f01e6044405483a3006e00ee84482250a7500de1f381410b55001e00380370082259c01d8099000200d4013854301820c3c58b80f2808302ac05440378c1a02b401b81d5000e010201bc60d0002131401b86510b9e17ac845844902aa163c0f286a4806f32540468036815b325400c808d006e001c1de830f015600e43458001006a009c05780ad09a202c433d83131a1e0372055c0e701560262073c001006a03041f681a2815702ac071c01903a902ae0ea8461000e1834020c2d90ca202ac2f5403b86b6185433e8371098a03ac01d401f803e010204bc01f012d037600f8a8881ab007c3bf40d3803e30da063c01f1421031600f900a817f007c42840bb803e223a05cc01f112902de00f8a06816b007c53b40b3803e2a42058c01f13b102be00f899c815b007c55f40a9803e28fa04ec01f130d026e00f899e8133007c5464091803e2742047c01f129d021600f8a948107007c4db4081803e23a203fc01f11a101de00f892a80e3007c489401b87da006a037c4e9007101b61268038803f001400f4069964a00e2031c55700710176791803880ab2d4401c404f8962030201ac0fd003a0202014c0ed01c100960038038803f01b402785c90e1e01b4031804f018243a40128029006a007c02d807f00aa12cc7bb80b2806b08a411b812680530094036804f01aa013c00f805c804b018c060831b005219bc1b0897d096e1a1440087fd0d7200d432f86290bea123c0128038806b018c014866f01820d844be868510021ae418d84b7009e01b426686290bea1cb413c80b31b9a03143684029809e030401a801f0052249c4f1862113b500a601a804f003e0c6c2ce8063018200bc03f8069096e351401488fd007215a439184ef01c100d602790e900da005c036804f046e43a411484d30636018c2ea80c1124e00bc02a80350d1600e42da80850aad00d626b84b70cbe1f643d08d0d1b4e32f43d882c501c6074c77a8f3b10a600d2036c0b500c7009c02ec92700fd015637080da809f30d4077801d01f9011e1f680c0808317ec544403f8966030201cc06f003a004448f40358f5601da019c3ef0181008e1fd85d1046e08a42a88698803f009c05a859d046e0104011807b007e009c00c83c121d200bc02d80391c161fec40187890f6a08a414180f7006a12dc00f8587006607bc8394041804e0174020881d0bea) (ReplayFast.packedGroup 5 0x6605984610016021401f80af01b9005e004800311720fec09e806f107e4364006803100960084097401581460022009c80f004500462e88003002e002601a801d010a1a1c0174005816a013c0304003800a000c00480a501020cac0638011010a1a1c0488065012600a2008c665000a0244189801113161fb2008c013082e00a2004c0070139000e002838b0006009c00480d30cca02cc04880850cea007c6574009804e000c13a80090722023a004c027016e005404c82a5002201dc0138665016e1a34347873b04aa047400580b90032011414186a30d3e00dc015818b001205ca00ac6650d1a1fd43e78391011e072c06e4003805a000401a8007013a00f405b8003010a1a1c01985a10fb21fd440d8741000a034c79682870bd2091400a402d812e001c2d080a50006021401e80b7016a00ec014839b020a00b4023817d007100f600180850d0e0294019838900a23fd40144033800e029405180328077087403c402f810e0372013c38f01390096033872d0b3a17c416f80b1090230e41c581a4802701b4005c027013a004c024807100161a3433287a1004e002c009868d00e219943fa87411e8a1dec012800d0092001407080a717f63434037856b0ace02ec048806300ba10dc0be870b1d021b74153839700810096013809d0016009c2d080130afa1a44024800301aa009404c80db01e61a343fa87410fda1e2c3f9877b00ae00f45fd8d0d0ea242a469484711bc2327c0e980d7024a10dc21c857b09b21e9c0358e7702fa436c0454025804e036c01385a100260124005836d0d1a00742ce80f3020200f402f87e8803b000c2e540138006009c02d801d002603c401380db0722026406e80250876009c005868d0bee349c3ea8f450fe601fc31c8252803b004c013802f011e00ec04c802500160a2c0138f450faa00742ef80da803b17dc06e401381e2004c0058035004a1a3401380dd00760c54041804d01c1004e0138013012a1a4c0474013a1d203c40128027054a004c06e80db01e6195401e80e1007e01f4542808c8027002c1b680271bce0e4a005c0270026009401780490016004c01280b7004e01541c5807310161e3c3be86ff00e20144001808f01c20204044846d086e007403780a1036a01aa00ec0f3018e2da2009c01301020e2c05b4013800a015405b805100160074039803b009201d4047880b0f461df4054802900b2004c6d780350352192a03ac4b5015101ce0138148803b009c04e8091004e00bc038801d00aa01d405b80510136150c87082e900e602e403d80d08137002c332880b0f1e027c055401d801619943f987d5018602f4066809b0d3e)) (q (ReplayFast.packedGroup 2 0x5a005c0b90012000c00080a9000a0e2c00a8012800b005400080a90022000405480030012001400a80b3013a1994021868b0006003401480b501ca086a002c0090006000405483fb013a01bc012806901320474344893f00a6003c025801a800302743328003001a00a400484610016021400c80010009) (ReplayFast.packedGroup 1 0x48001071a0402000c0070012000c00680b9005202743328001015200540598005071602dc34683150016026406e80230cee01f42fb85990de2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29129 : (runProg 6 (evenMask 217) (s29129,get4 s29129 0) p29129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h54 h64 h76 h82 h94 h96 h100 h111 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,(R (R Z5515 u32 32) u96 96),Z788,Z788⟩,⟨Z1758,Z6964,Z1758,Z1758⟩,Z2836⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4448 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u82 Z1009 82) 116),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u116 (R u82 Z1009 82) 116),(R u116 (R u82 Z1009 82) 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7244 u44 44),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5049 u115 115) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5834,Z1224,Z1224⟩,⟨(R (R Z2159 u44 44) u46 46),Z7612,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3458⟩,⟨⟨Z609,(R (R (R Z5347 u32 32) u96 96) u115 115),Z609,Z609⟩,⟨Z1485,(R Z6789 u44 44),Z1485,Z1485⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7831 u111 111),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5584 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z7016,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2876 u115 115)⟩,⟨⟨(R u7 Z302 7),(R Z4536 u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,(R Z5668 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2016 71),(R Z7303 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z457,(R (R Z5120 u32 32) u96 96),Z457,Z457⟩,⟨(R u121 Z1276 121),(R Z5871 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z7669 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3524⟩,⟨⟨Z649,Z5384,Z649,Z649⟩,⟨(R Z1574 u32 32),Z6834,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2542 121),Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z912 82),(R (R Z5607 u32 32) u96 96),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1894,Z7076,Z1894,Z1894⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z325 71),(R Z4716 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z5730 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R (R Z7392 u44 44) u111 111),Z2059,Z2059⟩,Z3353⟩,⟨⟨Z491,Z5204,Z491,Z491⟩,⟨(R u28 Z1350 28),Z6427,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u76 Z2275 76),(R Z7719 u44 44),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3589⟩,⟨⟨(R u94 Z684 94),(R (R Z5433 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1604 u96 96),(R Z6870 u44 44),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2635 u52 52),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,(R (R (R Z5623 u32 32) u96 96) u124 124),Z964,Z964⟩,⟨Z1924,(R Z7159 u44 44),Z1924,Z1924⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5794 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z7478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415⟩,⟨⟨(R u76 Z574 76),Z5299,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1398 28),Z6687,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2402,Z7786,Z2402,Z2402⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R Z5471 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z6896,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2744 u54 54),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,(R (R Z5530 u100 100) u124 124),Z799,Z799⟩,⟨(R Z1762 u100 100),Z6976,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2849⟩,⟨⟨Z267,(R (R Z4454 u32 32) u96 96),Z267,Z267⟩,⟨Z1025,(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),Z1025,Z1025⟩,⟨(R u7 Z1984 7),(R Z7261 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z415 65),(R Z5056 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,(R (R Z5845 u115 115) u124 124),Z1231,Z1231⟩,⟨Z2166,Z7618,Z2166,Z2166⟩,Z3472⟩,⟨⟨Z621,(R (R Z5351 u32 32) u96 96),Z621,Z621⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6811,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2498,(R (R Z7850 u44 44) u111 111),Z2498,Z2498⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4072 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z894 82),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1817 u115 115),(R Z7024 u111 111),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),Z4600,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5685 u100 100) u124 124),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2032,(R Z7339 u44 44),Z2032,Z2032⟩,Z3317⟩,⟨⟨(R Z462 u12 12),(R (R Z5124 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1282,Z6031,Z1282,Z1282⟩,⟨Z2219,Z7677,Z2219,Z2219⟩,Z3534⟩,⟨⟨Z653,Z5404,Z653,Z653⟩,⟨Z1579,Z6849,Z1579,Z1579⟩,Z2560,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4262 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z916 82),(R (R Z5611 u32 32) u96 96),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1900,Z7101,Z1900,Z1900⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4908 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5748 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z7438,Z2072,Z2072⟩,Z3372⟩,⟨⟨(R Z518 u12 12),(R (R Z5241 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,Z6509,Z1381,Z1381⟩,⟨Z2306,(R (R Z7727 u44 44) u111 111),Z2306,Z2306⟩,Z3595⟩,⟨⟨(R Z700 u110 110),(R (R Z5437 u32 32) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z6878 u44 44) u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2705 116),Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4428 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z969 u115 115),(R (R Z5628 u32 32) u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1937,(R Z7184 u44 44),Z1937,Z1937⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5805 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z7582,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3427⟩,⟨⟨(R u76 Z581 76),(R Z5312 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z6725,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2407,(R Z7795 u111 111),Z2407,Z2407⟩,Z3653⟩,⟨⟨(R u71 Z745 71),(R Z5492 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1717,Z6911,Z1717,Z1717⟩,Z2764,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,(R Z6988 u44 44),Z1771,Z1771⟩,Z2855⟩,⟨⟨Z288,(R (R (R Z4462 u32 32) u96 96) u124 124),Z288,Z288⟩,⟨Z1047,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z7274 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R (R Z5089 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5852 u124 124),Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z7623 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3501⟩,⟨⟨Z629,(R Z5359 u100 100),Z629,Z629⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6817,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2506 u110 110) u128 128),Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z903 82),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1831,Z7047,Z1831,Z1831⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 Z316 7),(R Z4632 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z5703 u100 100) u124 124),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z2041,(R Z7366 u44 44),Z2041,Z2041⟩,Z3322⟩,⟨⟨Z476,(R Z5146 u124 124),Z476,Z476⟩,⟨(R u94 (R u82 Z1319 82) 94),Z6083,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨Z2235,(R Z7701 u44 44),Z2235,Z2235⟩,Z3548⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5410 u115 115) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,(R Z6853 u111 111),Z1594,Z1594⟩,(R u116 (R u82 Z2590 82) 116),Z3759⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4308 u124 124),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R (R Z5615 u32 32) u96 96) u124 124),Z935,Z935⟩,⟨Z1909,Z7121,Z1909,Z1909⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R Z4950 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5759 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u100 100),(R Z7457 u44 44),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3382⟩,⟨⟨(R u76 Z523 76),(R (R Z5246 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1387,Z6577,Z1387,Z1387⟩,⟨(R Z2318 u46 46),Z7771,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3609⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,Z6886,Z1680,Z1680⟩,(R (R u116 (R (R Z2717 u100 100) u115 115) 116) u124 124),Z3803⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4432 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z978 28),(R (R Z5632 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7218,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z365 71),(R Z5010 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u32 32),(R Z5812 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),Z7598,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨(R u76 Z590 76),(R Z5338 u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1464,Z6751,Z1464,Z1464⟩,⟨Z2413,(R Z7808 u44 44),Z2413,Z2413⟩,Z3665⟩,⟨⟨Z762,(R Z5504 u124 124),Z762,Z762⟩,⟨Z1729,Z6925,Z1729,Z1729⟩,(R (R Z2770 u118 118) u125 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5575 u124 124),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1787,Z7009,Z1787,Z1787⟩,Z2866⟩,⟨⟨Z295,(R (R Z4468 u32 32) u96 96),Z295,Z295⟩,⟨Z1067,(R Z5659 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R (R Z7287 u44 44) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5116 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5860 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,Z7654,Z2200,Z2200⟩,Z3517⟩,⟨⟨Z641,Z5367,Z641,Z641⟩,⟨Z1565,Z6830,Z1565,Z1565⟩,(R u57 Z2518 57),Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z908 82),(R (R Z5602 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1874,Z7062,Z1874,Z1874⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z320 71),(R Z4696 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1116 94),Z5713,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2052,(R Z7380 u111 111),Z2052,Z2052⟩,Z3335⟩,⟨⟨(R u76 Z481 76),(R (R Z5185 u115 115) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1344 28),Z6325,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2240 u111 111),Z7713,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3569⟩,⟨⟨Z679,(R (R Z5418 u32 32) u96 96),Z679,Z679⟩,⟨(R Z1600 u96 96),Z6863,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2629,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4320 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5619 u32 32) u96 96),Z943,Z943⟩,⟨Z1920,Z7146,Z1920,Z1920⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5781 u115 115) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z7473,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z535,(R Z5275 u124 124),Z535,Z535⟩,⟨(R Z1391 u92 92),(R Z6615 u44 44),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7779 u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5462 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2738,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4440 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u82 Z1000 82) 116),(R (R Z5637 u32 32) u96 96),(R u116 (R u82 Z1000 82) 116),(R u116 (R u82 Z1000 82) 116)⟩,⟨Z1963,(R Z7224 u111 111),Z1963,Z1963⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z369 71),Z5032,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1209,(R Z5826 u124 124),Z1209,Z1209⟩,⟨Z2131,Z7605,Z2131,Z2131⟩,Z3452⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5343 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u94 Z1475 94),(R Z6760 u44 44),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2426,(R Z7820 u111 111),Z2426,Z2426⟩,Z3674⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5511 u32 32) u96 96),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1746,Z6939,Z1746,Z1746⟩,Z2827,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1759 u100 100),Z6965,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2839⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u82 Z1012 82) 116),(R (R Z5642 u32 32) u96 96),(R u116 (R u82 Z1012 82) 116),(R u116 (R u82 Z1012 82) 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7258,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨(R u1 Z392 1),(R Z5052 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,(R Z5835 u124 124),Z1227,Z1227⟩,⟨(R Z2161 u46 46),Z7613,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469⟩,⟨⟨Z611,(R (R Z5348 u32 32) u96 96),Z611,Z611⟩,⟨Z1487,Z6806,Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7833 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3927 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5586 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7019 u111 111),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R Z2877 u115 115)⟩,⟨⟨(R u7 Z304 7),(R Z4548 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1075,(R (R Z5670 u100 100) u124 124),Z1075,Z1075⟩,⟨(R u71 Z2019 71),Z7326,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z5121 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 Z1277 121),Z6005,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),Z7673,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3527⟩,⟨⟨Z650,(R Z5388 u124 124),Z650,Z650⟩,⟨(R Z1576 u32 32),(R Z6835 u44 44),(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u121 Z2550 121),Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4202 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z913 82),(R (R Z5608 u32 32) u96 96),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1895,(R Z7078 u44 44),Z1895,Z1895⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z326 71),(R Z4724 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5736 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,Z7417,Z2064,Z2064⟩,Z3355⟩,⟨⟨Z493,(R Z5206 u124 124),Z493,Z493⟩,⟨Z1355,Z6431,Z1355,Z1355⟩,⟨(R u76 Z2281 76),(R Z7720 u111 111),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3591⟩,⟨⟨Z689,(R (R Z5434 u32 32) u96 96),Z689,Z689⟩,⟨Z1605,(R Z6871 u111 111),Z1605,Z1605⟩,(R Z2637 u52 52),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u115 115),(R (R Z5624 u32 32) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1925,(R Z7160 u111 111),Z1925,Z1925⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z4985 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5800 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),Z7567,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3422⟩,⟨⟨(R u76 Z576 76),(R Z5301 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1403 28),(R Z6699 u44 44),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2403,(R Z7787 u44 44),Z2403,Z2403⟩,Z3647⟩,⟨⟨(R u71 Z736 71),Z5472,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z6897 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z802 76),(R Z5540 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1764 u100 100),(R Z6978 u44 44),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2851⟩,⟨⟨Z268,(R (R Z4456 u32 32) u96 96),Z268,Z268⟩,⟨Z1032,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z7264,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5060 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),(R Z5846 u115 115),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2177,(R Z7619 u44 44),Z2177,Z2177⟩,Z3473⟩,⟨⟨Z623,(R Z5352 u100 100),Z623,Z623⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6812,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z897 82),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1819,Z7026,Z1819,Z1819⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4614 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5691 u100 100) u124 124),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2033,Z7347,Z2033,Z2033⟩,Z3318⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z6067,Z1288,Z1288⟩,⟨Z2223,(R (R Z7682 u44 44) u111 111),Z2223,Z2223⟩,Z3545⟩,⟨⟨Z654,(R Z5406 u124 124),Z654,Z654⟩,⟨Z1590,Z6850,Z1590,Z1590⟩,(R (R Z2581 u52 52) u54 54),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4263 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z5612 u32 32) u96 96) u115 115),Z917,Z917⟩,⟨Z1902,Z7106,Z1902,Z1902⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),(R Z4919 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5750 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,(R Z7440 u44 44),Z2076,Z2076⟩,Z3373⟩,⟨⟨Z519,(R (R (R Z5242 u32 32) u96 96) u115 115),Z519,Z519⟩,⟨Z1384,Z6511,Z1384,Z1384⟩,⟨Z2308,(R Z7729 u44 44),Z2308,Z2308⟩,Z3596⟩,⟨⟨Z705,(R (R (R Z5438 u32 32) u96 96) u115 115),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z6880 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u116 (R (R Z2713 u100 100) u115 115) 116) u124 124),Z3789⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4429 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z970,(R (R Z5629 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z1945 u46 46) u54 54),Z7196,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4990 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1186,(R Z5807 u115 115),Z1186,Z1186⟩,⟨(R u121 Z2117 121),(R Z7584 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3428⟩,⟨⟨(R u76 Z583 76),(R (R Z5314 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z6740,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨Z2408,(R Z7799 u44 44),Z2408,Z2408⟩,Z3656⟩,⟨⟨(R u71 Z748 71),(R Z5497 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,(R Z6913 u44 44),Z1723,Z1723⟩,(R (R Z2766 u118 118) u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5564 u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1773,Z7001,Z1773,Z1773⟩,Z2859⟩,⟨⟨Z289,(R (R (R Z4463 u32 32) u96 96) u124 124),Z289,Z289⟩,⟨Z1049,(R (R Z5651 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z7275 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3228⟩,⟨⟨(R u65 Z427 65),(R Z5100 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5855 u115 115) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7627 u44 44) u111 111),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3503⟩,⟨⟨Z632,(R (R Z5361 u100 100) u124 124),Z632,Z632⟩,⟨(R (R u94 Z1547 94) u96 96),Z6818,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2507,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4116 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z904 82),(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7049 u44 44),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2914⟩,⟨⟨(R u7 Z317 7),(R Z4644 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u82 Z1108 82),(R Z5704 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2042,Z7371,Z2042,Z2042⟩,Z3323⟩,⟨⟨(R u76 Z478 76),(R Z5155 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z6207,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R Z2236 u111 111),Z7706,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3550⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5413 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1595,Z6857,Z1595,Z1595⟩,(R u82 Z2596 82),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4317 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R (R Z5616 u32 32) u96 96),Z938,Z938⟩,⟨Z1911,Z7122,Z1911,Z1911⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,(R (R Z4953 u32 32) u96 96),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5766 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z7462,Z2080,Z2080⟩,Z3384⟩,⟨⟨(R u76 Z525 76),(R Z5255 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1388 u92 92),Z6579,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2319 u46 46),(R Z7772 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3610⟩,⟨⟨(R u7 Z714 7),(R (R Z5442 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z6888,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u116 (R Z2718 u100 100) 116) u124 124),Z3805⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4434 u32 32) u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z987 28),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,Z7220,Z1951,Z1951⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z366 71),(R Z5019 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,(R Z5814 u124 124),Z1205,Z1205⟩,⟨(R u121 Z2125 121),Z7599,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5340 u32 32) u96 96) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1469 u30 30),Z6753,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,(R (R Z7812 u44 44) u111 111),Z2415,Z2415⟩,Z3666⟩,⟨⟨Z773,(R Z5506 u124 124),Z773,Z773⟩,⟨Z1735,Z6926,Z1735,Z1735⟩,(R Z2771 u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5579 u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7010,Z1788,Z1788⟩,(R Z2872 u115 115)⟩,⟨⟨Z296,(R Z4500 u100 100),Z296,Z296⟩,⟨Z1070,(R (R Z5661 u100 100) u124 124),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z7298,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3234 u64 64)⟩,⟨⟨Z436,(R (R Z5117 u32 32) u96 96),Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5864 u115 115) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,Z7660,Z2206,Z2206⟩,Z3519⟩,⟨⟨Z644,Z5369,Z644,Z644⟩,⟨Z1566,Z6831,Z1566,Z1566⟩,(R u57 Z2521 57),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4140 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z909 82),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1879,(R Z7064 u44 44),Z1879,Z1879⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z321 71),(R Z4700 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z5715 u124 124),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z2053,Z7383,Z2053,Z2053⟩,Z3337⟩,⟨⟨(R u76 Z482 76),(R Z5188 u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1346 28),Z6327,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2241 u111 111),(R Z7714 u44 44),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3570⟩,⟨⟨Z680,Z5427,Z680,Z680⟩,⟨(R Z1601 u96 96),(R Z6865 u44 44),(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2632,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z944,(R (R (R Z5620 u32 32) u96 96) u115 115),Z944,Z944⟩,⟨Z1921,(R Z7148 u44 44),Z1921,Z1921⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4980 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5784 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z7474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨Z538,(R Z5283 u124 124),Z538,Z538⟩,⟨(R Z1392 u92 92),Z6635,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7782,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3627⟩,⟨⟨(R u7 Z722 7),Z5463,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2740 u54 54),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4442 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1003 116),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7232,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z370 71),(R Z5034 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,(R (R Z5830 u115 115) u124 124),Z1212,Z1212⟩,⟨Z2136,Z7606,Z2136,Z2136⟩,Z3454⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5344 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u94 Z1476 94),Z6773,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2427,Z7822,Z2427,Z2427⟩,Z3675⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5512 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1755,Z6940,Z1755,Z1755⟩,Z2830,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R (R Z5517 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1760 u100 100),(R Z6967 u44 44),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2842⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4451 u32 32) u96 96) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1015 116),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1977,Z7259,Z1977,Z1977⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5053,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5837 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7614 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3470⟩,⟨⟨Z615,(R (R Z5349 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1499 u125 125),Z6809,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7837 u44 44) u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z891 82),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R (R Z1815 u100 100) u115 115),Z7022,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z2878⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5675 u100 100) u115 115),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R Z7328 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z460,(R (R (R Z5122 u32 32) u96 96) u115 115),Z460,Z460⟩,⟨(R u121 Z1279 121),Z6007,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u44 44),(R Z7674 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3530⟩,⟨⟨Z651,Z5391,Z651,Z651⟩,⟨(R Z1577 u32 32),Z6838,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u121 Z2551 121),Z3750⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4204 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z914 82),(R (R Z5609 u32 32) u96 96),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1897,Z7099,Z1897,Z1897⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z327 71),Z4728,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5741 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z7419 u44 44),Z2070,Z2070⟩,Z3357⟩,⟨⟨(R Z514 u12 12),Z5234,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R Z6435 u44 44),Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u124 124),Z7722,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3593⟩,⟨⟨(R u94 Z692 94),(R (R Z5435 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1659,Z6873,Z1659,Z1659⟩,(R Z2638 u52 52),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u115 115),(R (R Z5626 u32 32) u96 96),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1928,(R (R Z7167 u44 44) u111 111),Z1928,Z1928⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z5802 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z7572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3424⟩,⟨⟨(R u76 Z577 76),(R (R Z5305 u115 115) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1409 28),Z6713,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,(R Z7788 u111 111),Z2404,Z2404⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R Z5479 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z6898 u111 111),Z1706,Z1706⟩,Z2758,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u96 96),Z5541,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,Z6985,Z1765,Z1765⟩,Z2853⟩,⟨⟨Z269,(R (R Z4458 u32 32) u96 96),Z269,Z269⟩,⟨Z1041,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z7266,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z421 65),(R Z5071 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),(R Z5848 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7620 u111 111),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3498⟩,⟨⟨Z624,(R Z5354 u100 100),Z624,Z624⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6813,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z899 82),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1822,(R (R Z7031 u44 44) u111 111),Z1822,Z1822⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z4616 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u82 Z1103 82),(R (R Z5696 u100 100) u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2036,(R Z7349 u44 44),Z2036,Z2036⟩,Z3319⟩,⟨⟨(R u76 Z470 76),(R (R Z5126 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1291 28),Z6077,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2224,Z7697,Z2224,Z2224⟩,Z3546⟩,⟨⟨Z657,Z5407,Z657,Z657⟩,⟨Z1591,Z6851,Z1591,Z1591⟩,(R (R (R Z2582 u18 18) u52 52) u54 54),Z3757⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4264 u32 32) u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z924,(R (R Z5613 u32 32) u96 96),Z924,Z924⟩,⟨Z1903,Z7112,Z1903,Z1903⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R Z4935 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5752 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u100 100),Z7453,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3375⟩,⟨⟨(R u76 Z520 76),(R (R Z5243 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1385,Z6513,Z1385,Z1385⟩,⟨Z2310,Z7769,Z2310,Z2310⟩,Z3606⟩,⟨⟨(R u7 Z707 7),(R (R Z5439 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z6884,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 (R (R Z2715 u100 100) u115 115) 116),Z3791⟩⟩,⟨⟨⟨Z164,(R (R Z4430 u32 32) u96 96),Z164,Z164⟩,⟨(R u28 Z975 28),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7215,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R Z4999 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R (R Z5809 u115 115) u124 124),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z7587,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨(R u76 Z585 76),(R Z5325 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1447,Z6741,Z1447,Z1447⟩,⟨Z2409,(R Z7800 u111 111),Z2409,Z2409⟩,Z3658⟩,⟨⟨(R Z754 u111 111),(R (R Z5501 u115 115) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1724,Z6920,Z1724,Z1724⟩,(R (R Z2767 u118 118) u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5565,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1777,Z7003,Z1777,Z1777⟩,Z2860⟩,⟨⟨Z293,(R (R (R Z4464 u32 32) u96 96) u124 124),Z293,Z293⟩,⟨Z1053,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z7278,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231⟩,⟨⟨(R u65 Z428 65),(R (R Z5102 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5858 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7629 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z635,Z5364,Z635,Z635⟩,⟨Z1553,Z6823,Z1553,Z1553⟩,(R u57 Z2509 57),Z3718⟩⟩,⟨⟨⟨Z35,(R (R Z4137 u32 32) u96 96),Z35,Z35⟩,⟨(R u82 Z905 82),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7059,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z318 71),(R Z4656 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z5705 u100 100) u124 124),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z2044,(R Z7373 u44 44),Z2044,Z2044⟩,Z3325⟩,⟨⟨(R u76 Z479 76),(R Z5163 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,Z6269,Z1341,Z1341⟩,⟨(R Z2237 u111 111),Z7707,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3566⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5414,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1597,(R Z6859 u44 44),Z1597,Z1597⟩,(R u116 (R u82 Z2602 82) 116),Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4318 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z940,(R (R Z5617 u32 32) u96 96),Z940,Z940⟩,⟨Z1914,Z7139,Z1914,Z1914⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4966 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5777 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u100 100),Z7468,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3385⟩,⟨⟨(R u76 Z526 76),(R (R Z5256 u100 100) u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1389 u92 92),Z6581,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2320 u46 46),Z7777,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3611⟩,⟨⟨(R u7 Z716 7),(R Z5444 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z6889,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2719,Z3806⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4436 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z997 82),(R (R Z5634 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1954,Z7221,Z1954,Z1954⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z367 71),Z5023,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),(R Z5816 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2126 121),(R Z7601 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5341 u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1470 u30 30),Z6755,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,(R Z7816 u111 111),Z2423,Z2423⟩,Z3670⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5508 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1743,(R Z6928 u44 44),Z1743,Z1743⟩,Z2825,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5582 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z7012 u44 44),Z1790,Z1790⟩,(R Z2873 u115 115)⟩,⟨⟨Z297,(R (R Z4506 u100 100) u124 124),Z297,Z297⟩,⟨Z1072,(R Z5666 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2010 71),Z7300,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3255⟩,⟨⟨Z440,(R (R Z5118 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5868 u115 115) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z7663 u44 44),Z2207,Z2207⟩,Z3521⟩,⟨⟨Z646,(R Z5371 u124 124),Z646,Z646⟩,⟨Z1568,Z6832,Z1568,Z1568⟩,(R u121 Z2538 121),Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z910 82),(R (R Z5604 u32 32) u96 96),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1885,Z7073,Z1885,Z1885⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4704 u115 115) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5720 u115 115),Z1129,Z1129⟩,⟨Z2055,(R Z7384 u44 44),Z2055,Z2055⟩,Z3351⟩,⟨⟨Z484,(R Z5192 u124 124),Z484,Z484⟩,⟨(R u28 Z1347 28),Z6423,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,(R Z7715 u111 111),Z2269,Z2269⟩,Z3581⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1602 u96 96),(R Z6866 u111 111),(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2633,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4370 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R (R Z5621 u32 32) u96 96),Z945,Z945⟩,⟨Z1922,(R Z7155 u111 111),Z1922,Z1922⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R Z4981 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5786 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z7475 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨Z545,(R Z5290 u124 124),Z545,Z545⟩,⟨Z1393,(R Z6639 u44 44),Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7783 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R u7 Z723 7),Z5464,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z6894,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2741 u54 54),Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4444 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1006 116),(R (R Z5639 u32 32) u96 96),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1973 u118 118),(R Z7234 u44 44),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3056 121)⟩,⟨⟨Z386,Z5038,Z386,Z386⟩,⟨Z1215,(R Z5831 u115 115),Z1215,Z1215⟩,⟨Z2145,Z7607,Z2145,Z2145⟩,Z3455⟩,⟨⟨Z599,(R (R Z5345 u32 32) u96 96),Z599,Z599⟩,⟨(R u94 Z1481 94),(R Z6775 u44 44),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R Z7823 u44 44),Z2454,Z2454⟩,Z3677⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5513 u32 32) u96 96),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1756,(R Z6942 u44 44),Z1756,Z1756⟩,Z2831,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1761 u100 100),Z6975,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2848⟩,⟨⟨Z247,(R (R (R Z4452 u32 32) u96 96) u115 115),Z247,Z247⟩,⟨Z1023,(R (R (R Z5644 u32 32) u96 96) u115 115),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7260,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u1 Z405 1),(R Z5054 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1230 u96 96),(R Z5841 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2164,(R Z7615 u111 111),Z2164,Z2164⟩,Z3471⟩,⟨⟨Z620,(R (R (R Z5350 u32 32) u96 96) u124 124),Z620,Z620⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6810,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7839 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4070 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z892 82),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z7023 u44 44),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z2888⟩,⟨⟨(R u7 Z306 7),(R Z4582 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R (R Z5678 u100 100) u124 124),Z1079,Z1079⟩,⟨Z2030,Z7337,Z2030,Z2030⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R Z461 u12 12),(R (R Z5123 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),Z6029,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z7675 u111 111),Z2217,Z2217⟩,Z3531⟩,⟨⟨Z652,Z5397,Z652,Z652⟩,⟨(R Z1578 u32 32),Z6848,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R Z2556 u115 115),Z3752⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4248 u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z915 82),(R (R Z5610 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1899,Z7100,Z1899,Z1899⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z328 71),(R Z4730 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5745 u115 115) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z7428,Z2071,Z2071⟩,Z3359⟩,⟨⟨(R Z515 u12 12),(R (R Z5236 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,Z6469,Z1378,Z1378⟩,⟨Z2295,(R Z7723 u44 44),Z2295,Z2295⟩,Z3594⟩,⟨⟨(R u94 Z695 94),(R (R Z5436 u32 32) u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u1 Z1663 1),(R Z6874 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2639,Z3786⟩⟩,⟨⟨⟨Z141,(R (R (R Z4424 u32 32) u96 96) u100 100),Z141,Z141⟩,⟨(R Z968 u115 115),(R (R (R Z5627 u32 32) u96 96) u115 115),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1931,Z7182,Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u7 Z344 7),(R (R Z4987 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,Z5803,Z1177,Z1177⟩,⟨(R u121 Z2112 121),Z7579,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u76 Z579 76),Z5309,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z6724,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2406,(R (R Z7791 u44 44) u111 111),Z2406,Z2406⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R Z5486 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,Z2761,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5549 u124 124),Z811,Z811⟩,⟨Z1768,Z6986,Z1768,Z1768⟩,Z2854⟩,⟨⟨Z286,(R (R (R Z4461 u32 32) u96 96) u124 124),Z286,Z286⟩,⟨Z1046,(R (R Z5649 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7272,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5075 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z5850 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7622,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3500⟩,⟨⟨Z625,(R Z5357 u100 100),Z625,Z625⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6814 u44 44),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z902 82),(R (R (R (R Z5593 u32 32) u96 96) u100 100) u115 115),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1825,(R Z7033 u44 44),Z1825,Z1825⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z315 7),Z4619,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1104 94),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2038,Z7364,Z2038,Z2038⟩,Z3321⟩,⟨⟨Z473,(R (R Z5136 u100 100) u124 124),Z473,Z473⟩,⟨(R (R Z1313 u18 18) u30 30),Z6079,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2225,Z7699,Z2225,Z2225⟩,Z3547⟩,⟨⟨Z663,(R Z5408 u115 115),Z663,Z663⟩,⟨Z1592,(R Z6852 u44 44),Z1592,Z1592⟩,(R (R (R Z2586 u18 18) u52 52) u54 54),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4284,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z5614 u32 32) u96 96),Z926,Z926⟩,⟨Z1905,Z7120,Z1905,Z1905⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4939 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5756 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),Z7455,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3378⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z6515,Z1386,Z1386⟩,⟨(R Z2316 u46 46),Z7770,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3608⟩,⟨⟨(R u7 Z710 7),(R (R Z5440 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),Z6885,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R u116 (R (R Z2716 u100 100) u115 115) 116) u124 124),Z3801⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4431 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z976,(R (R Z5631 u32 32) u96 96),Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z7216,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5000 u100 100) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,(R Z5810 u115 115),Z1198,Z1198⟩,⟨(R u121 Z2121 121),Z7597,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3441⟩,⟨⟨(R u76 Z587 76),(R (R Z5327 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z6742,Z1461,Z1461⟩,⟨Z2412,Z7802,Z2412,Z2412⟩,Z3663⟩,⟨⟨Z758,(R Z5502 u115 115),Z758,Z758⟩,⟨Z1726,Z6923,Z1726,Z1726⟩,(R (R Z2769 u118 118) u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5573,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1782,(R Z7005 u44 44),Z1782,Z1782⟩,Z2865⟩,⟨⟨Z294,(R (R Z4466 u32 32) u96 96),Z294,Z294⟩,⟨Z1064,(R Z5655 u100 100),Z1064,Z1064⟩,⟨(R u7 Z1996 7),(R Z7279 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5859,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7637,Z2189,Z2189⟩,Z3506⟩,⟨⟨Z638,Z5365,Z638,Z638⟩,⟨Z1564,(R Z6825 u44 44),Z1564,Z1564⟩,(R u57 Z2512 57),Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z906 82),(R (R Z5600 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z4668 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u82 Z1114 82),(R (R Z5707 u100 100) u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2047,Z7377,Z2047,Z2047⟩,Z3326⟩,⟨⟨(R u76 Z480 76),(R Z5170 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1343 28),Z6271,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2238 u111 111),Z7712,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3568⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5417 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1598,(R Z6860 u111 111),Z1598,Z1598⟩,Z2626,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4319 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R (R Z5618 u32 32) u96 96),Z942,Z942⟩,⟨Z1919,(R Z7141 u44 44),Z1919,Z1919⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),Z4978,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5779 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u100 100),(R Z7471 u111 111),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3386⟩,⟨⟨(R u76 Z529 76),Z5264,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1390 u92 92),Z6603,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7778 u44 44),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R (R Z5452 u100 100) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6890,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4438 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z999 82),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1957,(R Z7223 u44 44),Z1957,Z1957⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z368 71),(R Z5027 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),(R Z5821 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2128 121),(R Z7602 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5342 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1472 u30 30),Z6758,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,(R Z7819 u44 44),Z2425,Z2425⟩,Z3672⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5509 u32 32) u96 96) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,Z6937,Z1744,Z1744⟩,Z2826,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5583,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z7015,Z1791,Z1791⟩,(R Z2874 u115 115)⟩,⟨⟨Z298,(R (R Z4508 u100 100) u124 124),Z298,Z298⟩,⟨Z1073,(R (R Z5667 u100 100) u115 115),Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z7301,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨Z446,(R (R Z5119 u32 32) u96 96),Z446,Z446⟩,⟨(R u121 Z1274 121),(R Z5869 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u44 44),Z7667,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3522⟩,⟨⟨Z647,(R Z5380 u124 124),Z647,Z647⟩,⟨Z1569,Z6833,Z1569,Z1569⟩,(R u121 Z2541 121),Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z911 82),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1893,Z7075,Z1893,Z1893⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z324 71),(R Z4708 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5723 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z7387,Z2058,Z2058⟩,Z3352⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨(R u28 Z1349 28),Z6425,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2272 76),Z7718,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3583⟩,⟨⟨Z683,(R (R Z5432 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1603 u96 96),Z6869,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2634 u52 52),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4372 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R (R Z5622 u32 32) u96 96),Z948,Z948⟩,⟨Z1923,Z7158,Z1923,Z1923⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4982 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5788 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z7476 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3413⟩,⟨⟨(R u76 Z573 76),(R Z5296 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1396 28),(R Z6675 u44 44),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7784 u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R Z5468 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6895,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2743 u54 54),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4446 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1008 82),(R (R Z5640 u32 32) u96 96),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7242,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨Z387,(R Z5042 u115 115),Z387,Z387⟩,⟨Z1221,(R Z5833 u124 124),Z1221,Z1221⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7609 u111 111),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3456⟩,⟨⟨Z602,(R (R Z5346 u32 32) u96 96),Z602,Z602⟩,⟨Z1484,Z6787,Z1484,Z1484⟩,⟨Z2463,(R (R Z7827 u44 44) u111 111),Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u76 Z785 76),(R (R Z5514 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1757,Z6963,Z1757,Z1757⟩,Z2832,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29129 ok29129)
