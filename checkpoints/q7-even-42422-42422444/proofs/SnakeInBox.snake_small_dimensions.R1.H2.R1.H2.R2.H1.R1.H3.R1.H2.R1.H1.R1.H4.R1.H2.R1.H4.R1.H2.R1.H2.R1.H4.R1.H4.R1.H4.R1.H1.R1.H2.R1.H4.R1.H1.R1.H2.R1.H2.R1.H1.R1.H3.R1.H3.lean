import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s12691 : Store4 := (node (node (node (node (node (lf 90117) (lf 62128917192781) (lf 3506533) (lf 7527091331768779194412)) (node (lf 48929945346057) (lf 53332690051153) (lf 810742494416699416) (lf 1080963973644107830)) (node (lf 1062946280693907620) (lf 1657386792527724592) (lf 1035922479140667420) (lf 1130534357749841932)) (node (lf 4094009373) (lf 7449862207) (lf 117659824472116) (lf 7674476113383164837896))) (node (node (lf 10000343173) (lf 9003002018649834406084) (lf 3375481) (lf 9150548925446248644652)) (node (lf 11476983971) (lf 1892455) (lf 1080963973643681816) (lf 1117004865827766348)) (node (lf 16174686381) (lf 2023635) (lf 1026920777309929500) (lf 138000520839194)) (node (lf 15369609413) (lf 3260687) (lf 136351656640566) (lf 15369609413))) (node (node (lf 42334217805837) (lf 53332287348761) (lf 3383707) (lf 8486457135990288580660)) (node (lf 1026919682161262724) (lf 61030076604459) (lf 117654187327512) (lf 1080981565830070358)) (node (lf 3557072917) (lf 2007221) (lf 116554675683356) (lf 137999850127398)) (node (lf 1630345) (lf 3424565) (lf 117661971955796) (lf 1630345))) (node (node (lf 14161191059) (lf 794717) (lf 125351036682264) (lf 954863183003811894)) (node (lf 90068884532267570048622602) (lf 15906676941) (lf 12214255644) (lf 1130494775062216712)) (node (lf 135252212596902) (lf 16577650871) (lf 131948912394268) (lf 138002668585022)) (node (lf 44535388872717) (lf 3424599) (lf 15301689444) (lf 44535388872717)))) (node (node (node (lf 548899) (lf 5839167571) (lf 3441003) (lf 819749697295401004)) (node (lf 33537051025429) (lf 6913040483) (lf 963864884028997656) (lf 1026922976333529146)) (node (lf 3288719399) (lf 974947) (lf 819754091852234780) (lf 137999715434518)) (node (lf 2105521) (lf 2105593) (lf 12080463924) (lf 882782497342144524))) (node (node (lf 11074117765) (lf 9003002018649834291348) (lf 3473785) (lf 1116987273641803820)) (node (lf 15235113123) (lf 16040911015) (lf 1026922976333217816) (lf 1080976068272013388)) (node (lf 3959873587) (lf 2056371) (lf 1116992771199516700) (lf 138002668584986)) (node (lf 1630279) (lf 3293463) (lf 12483035194) (lf 1630279))) (node (node (lf 13691363460) (lf 66526426865689) (lf 196615) (lf 8855401024664405458996)) (node (lf 10847144912193109417990) (lf 7584194667) (lf 1117010363385823256) (lf 1117010363385987158)) (node (lf 1098977826827436180) (lf 8121147479) (lf 1117009263874179100) (lf 1130511270018580522)) (node (lf 1663051) (lf 3244351) (lf 136353669906516) (lf 1663051))) (node (node (lf 46732801155093) (lf 6510321749) (lf 12080021528) (lf 8855401025763917086774)) (node (lf 102266125508770) (lf 62129856929895) (lf 14362001436) (lf 1130514566271811592)) (node (lf 8120606745) (lf 2056379) (lf 100067101294636) (lf 1130517868967493702)) (node (lf 8707800064226900869260) (lf 3473755) (lf 136354877866086) (lf 8707800064226900869260)))) (node (node (node (lf 1597573) (lf 14295916739) (lf 3408241) (lf 7822338316140471222316)) (node (lf 2617548835) (lf 15369789603) (lf 98962489376792) (lf 954875277631717452)) (node (lf 7449468971) (lf 679987) (lf 98962489376796) (lf 16844832790)) (node (lf 13624729795) (lf 3318163) (lf 112162400469046) (lf 972868784883023894))) (node (node (lf 188423) (lf 135254427492562) (lf 3375485) (lf 819754094670823476)) (node (lf 125905692565667) (lf 1892581) (lf 1026932871938015256) (lf 1026937269984690260)) (node (lf 12148170899) (lf 9224480056518695862450) (lf 1116994970222805020) (lf 1130500274499485732)) (node (lf 14430036163) (lf 3162407) (lf 131953878499386) (lf 14430036163))) (node (node (lf 1140957193) (lf 16711885015) (lf 229400) (lf 837769592691966006)) (node (lf 15436406946) (lf 7584194661) (lf 125351439925272) (lf 1117024657037197408)) (node (lf 4228309015) (lf 974903) (lf 125351037239324) (lf 138000118562858)) (node (lf 1671371) (lf 3227975) (lf 14362165334) (lf 1671371))) (node (node (lf 98966046916740) (lf 6241820701) (lf 14227767320) (lf 100062672453686)) (node (lf 33538393350187) (lf 16108085478) (lf 16107044892) (lf 1130534357481406472)) (node (lf 11584834534455804051482) (lf 2105595) (lf 125355869110316) (lf 1130534361910591562)) (node (lf 6376005711) (lf 3408225) (lf 6862999537914772619308) (lf 6376005711)))) (node (node (node (lf 106663500726404) (lf 1744981) (lf 3359091) (lf 9150503889449974857772)) (node (lf 6644129827) (lf 13134604257418382426180) (lf 837769590141796376) (lf 8412679180088710447180)) (node (lf 1450033) (lf 2007251) (lf 1080962874132037660) (lf 16845094934)) (node (lf 14295802051) (lf 3178765) (lf 125356540198966) (lf 936856480001851414))) (node (node (lf 1188959098322862084) (lf 53332287348821) (lf 3473789) (lf 8855274923874838855732)) (node (lf 125906229436549) (lf 1974501) (lf 116554675683352) (lf 1117009263874359380)) (node (lf 1482805) (lf 958517) (lf 1035940071326973980) (lf 1130500274633703462)) (node (lf 14564335815) (lf 3309867) (lf 125358016593996) (lf 14564335815))) (node (node (lf 5436219409) (lf 5570650139) (lf 102258473926680) (lf 918834385984782390)) (node (lf 1400875) (lf 7315693613) (lf 136347495776280) (lf 1117024657037197418)) (node (lf 135252212596902) (lf 16712130775) (lf 136347495694364) (lf 138000521216048)) (node (lf 44535388921925) (lf 3391829) (lf 15435874400) (lf 44535388921925))) (node (node (lf 10256632912558071889926) (lf 6510338135) (lf 15435874328) (lf 8855464076158700388406)) (node (lf 97318390292645) (lf 1974385) (lf 837764092583575580) (lf 1130500272888872972)) (node (lf 4094124077) (lf 2105565) (lf 100067638165556) (lf 1071975466422616152)) (node (lf 6375989319) (lf 3375461) (lf 8486313016404165951532) (lf 6375989319))))) (node (node (node (node (lf 155653) (lf 12396716465226540220432) (lf 3457383) (lf 7822239236948668891180)) (node (lf 3959660571) (lf 12986944728738600517712) (lf 837764092583575576) (lf 9150539925943575281722)) (node (lf 1062944631225090188) (lf 16175194289) (lf 94565113888796) (lf 137998641578004)) (node (lf 4228341815) (lf 210014640652382) (lf 12080382004) (lf 7453367386077380771848))) (node (node (lf 11074084997) (lf 9003002018649834406036) (lf 3408249) (lf 94565114314796)) (node (lf 12013854883) (lf 61029808136231) (lf 1116992771199516696) (lf 1026932872340865100)) (node (lf 16107577516) (lf 2023603) (lf 1035927976698888220) (lf 16844832794)) (node (lf 15369674949) (lf 3293455) (lf 112162668904506) (lf 15369674949))) (node (node (lf 81000834017446539126980612) (lf 66526426882073) (lf 3408255) (lf 963869282746941492)) (node (lf 1026919682631049348) (lf 13355938164705535475786) (lf 1026938369496236056) (lf 1117010363385905238)) (node (lf 93091568025196665124454420) (lf 2023543) (lf 1026937269984591900) (lf 1130534359494672422)) (node (lf 1777861) (lf 3522869) (lf 14227865684) (lf 1777861))) (node (node (lf 1220629) (lf 761941) (lf 126450682527768) (lf 8412670160794827784246)) (node (lf 90068884532267569981440010) (lf 15906676909) (lf 12482723868) (lf 1130496974085505032)) (node (lf 3691421721) (lf 2039929) (lf 136347495776284) (lf 16845094974)) (node (lf 114912724082829) (lf 3490135) (lf 131956697071716) (lf 114912724082829)))) (node (node (node (lf 77978150488493595035746308) (lf 696403) (lf 3457387) (lf 7527109346167288709164)) (node (lf 10478164998020038606868) (lf 7181475939) (lf 1026915279751708696) (lf 1116994970223116346)) (node (lf 4228259887) (lf 974931) (lf 837768490630152220) (lf 137999849668630)) (node (lf 2097328) (lf 2105585) (lf 131953475846196) (lf 909804095509020684))) (node (node (lf 13221601413) (lf 52232641372183) (lf 3506553) (lf 9150666019036560490540)) (node (lf 1351717) (lf 15503777959) (lf 102261695397912) (lf 963886874932985940)) (node (lf 12282405043) (lf 1859795) (lf 102261024309276) (lf 16845094938)) (node (lf 12027736546106338197510) (lf 3195163) (lf 125356808634426) (lf 12027736546106338197510))) (node (node (lf 13691617421) (lf 66526963769369) (lf 196619) (lf 1080962874132398132)) (node (lf 88859811120685952352403462) (lf 7315742821) (lf 125351037239320) (lf 9150666042126304673878)) (node (lf 134152566636692) (lf 8121147447) (lf 117654187327516) (lf 1130512369530224682)) (node (lf 7181279307) (lf 3277119) (lf 14362083414) (lf 7181279307))) (node (node (lf 46732801187861) (lf 6510321741) (lf 12214255640) (lf 9150548930943806783542)) (node (lf 12483649698) (lf 7584211051) (lf 786460) (lf 1130517864806744072)) (node (lf 1531963) (lf 892989) (lf 102266124582956) (lf 138001997611078)) (node (lf 8707854109071898132620) (lf 3490139) (lf 16107044970) (lf 8707854109071898132620)))) (node (node (node (lf 1335443) (lf 14295916691) (lf 3441009) (lf 918828888426643500)) (node (lf 2885984291) (lf 15504007363) (lf 1026919677798285336) (lf 954875278302806092)) (node (lf 4228243495) (lf 13651122103079349665842) (lf 1026919677798285340) (lf 138001997414422)) (node (lf 8338874188302428700867) (lf 3482023) (lf 116560447045686) (lf 91265773649942))) (node (node (lf 319495) (lf 1108004270019068102) (lf 3391869) (lf 8855256909476329340980)) (node (lf 125906229436579) (lf 16712081639) (lf 1035940071326973976) (lf 1117009263874277460)) (node (lf 12550856883) (lf 991349) (lf 954875276826345500) (lf 137999715647524)) (node (lf 15503909063) (lf 3227943) (lf 136351925076026) (lf 15503909063))) (node (node (lf 5435957261) (lf 16711885013) (lf 94560953008152) (lf 8486340043499488362550)) (node (lf 126456052375714) (lf 7584194637) (lf 126450951569432) (lf 1080989262411546724)) (node (lf 3691307031) (lf 7986798679) (lf 126450683084828) (lf 1130534359763107882)) (node (lf 13691871426) (lf 3195211) (lf 131955757547606) (lf 13691871426))) (node (node (lf 116558232961156) (lf 6241755165) (lf 14362001432) (lf 1080963973644025910)) (node (lf 33538124898341) (lf 16108085478) (lf 16643981340) (lf 137998104707084)) (node (lf 16778748082) (lf 2056429) (lf 11543593004) (lf 138002668699728)) (node (lf 5302214727) (lf 3440993) (lf 7527082324569524437036) (lf 5302214727)))) (node (node (node (lf 2483101701) (lf 102762974726248130400632900) (lf 3424627) (lf 7896161321232462676012)) (node (lf 11208532131) (lf 13134604257418382426148) (lf 963870381587218456) (lf 8486466156383682871372)) (node (lf 1369121227842879504) (lf 2007219) (lf 837769590141796380) (lf 138004682096662)) (node (lf 15369543875) (lf 3162383) (lf 126456051843126) (lf 936859778536783894))) (node (node (lf 1122436) (lf 66526426882133) (lf 3506557) (lf 8486421107193269551156)) (node (lf 810742502000967812) (lf 2040037) (lf 1026937269984591896) (lf 9150666041026793046100)) (node (lf 3557187621) (lf 2040053) (lf 112157300195356) (lf 137999849865254)) (node (lf 1712327) (lf 3178801) (lf 13691076684) (lf 1712327))) (node (node (lf 1812111379) (lf 1558297154291384394) (lf 116553869918232) (lf 8412634131997808754742)) (node (lf 58827026571307) (lf 7315497005) (lf 1117024657037197336) (lf 16845283422)) (node (lf 16510279858) (lf 16712130743) (lf 126450951569436) (lf 1130534360165761072)) (node (lf 44535388921869) (lf 3424597) (lf 868448) (lf 44535388921869))) (node (node (lf 10256777044238822162438) (lf 794719) (lf 868376) (lf 1035927976967716918)) (node (lf 97318390292621) (lf 62129856716849) (lf 918828887084204060) (lf 137998105034764)) (node (lf 4094124061) (lf 1941725) (lf 102266661453876) (lf 138004682096734)) (node (lf 7449731143) (lf 3391845) (lf 810742498040643628) (lf 7449731143))))) (node (node (node (node (lf 286725) (lf 16174948557) (lf 3359083) (lf 819749696624312364)) (node (lf 10404224881745549475850) (lf 1585320401457348696) (lf 918828887084204056) (lf 963872581281824826)) (node (lf 1062946280693858444) (lf 132507191877809) (lf 1080958476085461020) (lf 1130496974890811412)) (node (lf 4228309039) (lf 210014640652350) (lf 125356405981236) (lf 7674728314962298044424))) (node (node (lf 13221568645) (lf 9002984002601856041108) (lf 3424633) (lf 9150611975841031946284)) (node (lf 15235080355) (lf 13208400242012121219110) (lf 963872580610506776) (lf 8855464088253328293964)) (node (lf 1466419) (lf 2056419) (lf 100062672109596) (lf 138001997414426)) (node (lf 15369543813) (lf 3162391) (lf 116560715481146) (lf 15369543813))) (node (node (lf 112711552835717) (lf 66526963769429) (lf 3473791) (lf 8412679166894570913844)) (node (lf 10846928735012479320070) (lf 13355938164705535475754) (lf 1035945568885194776) (lf 8855473100950141190230)) (node (lf 134152566751396) (lf 991351) (lf 1035944469373550620) (lf 1130500274902138922)) (node (lf 1777873) (lf 3359035) (lf 125358553464916) (lf 1777873))) (node (node (lf 29139004497941) (lf 761933) (lf 136347495137304) (lf 8486466144289054965814)) (node (lf 11544125602) (lf 15906480301) (lf 13690830876) (lf 1130500272620437512)) (node (lf 8120623157) (lf 1693419988264583256) (lf 1117024657037197340) (lf 138004682096702)) (node (lf 8707854109071898132676) (lf 3359067) (lf 136354743648356) (lf 8707854109071898132676)))) (node (node (node (lf 1204357) (lf 712787) (lf 3285391) (lf 837764095804915756)) (node (lf 10478164998020038557708) (lf 7181492323) (lf 94565113888792) (lf 1035930175990972474)) (node (lf 3154468903) (lf 811091) (lf 918833285130780700) (lf 138000118136854)) (node (lf 1597507) (lf 3195139) (lf 136351522422836) (lf 936825693675896844))) (node (node (lf 11074183301) (lf 103367511432038939215151126) (lf 3187075) (lf 6863008549512073887796)) (node (lf 55528894341157) (lf 131407143297191) (lf 1116994970222805016) (lf 8486466160781729382484)) (node (lf 12550840499) (lf 1859763) (lf 102261695397916) (lf 138004682096666)) (node (lf 12027736550504854511622) (lf 3440925) (lf 126456320278586) (lf 12027736550504854511622))) (node (node (lf 385041) (lf 14564384981) (lf 14362001415) (lf 8855473082258443518004)) (node (lf 127005875298467) (lf 7315742797) (lf 126450683084824) (lf 1117019159478976608)) (node (lf 1499191) (lf 974951) (lf 1035945568885194780) (lf 1130514568553513002)) (node (lf 7181262915) (lf 3547567) (lf 125358687682646) (lf 7181262915))) (node (node (lf 117110136283283) (lf 6510321693) (lf 12482723864) (lf 1026920777310273590)) (node (lf 1417261) (lf 7584211047) (lf 15301640220) (lf 1130522262853320712)) (node (lf 34638710399003) (lf 761917) (lf 112161729380396) (lf 1130534361642156102)) (node (lf 8707854107422429315212) (lf 3318163) (lf 16643981418) (lf 8707854107422429315212)))) (node (node (node (lf 1597587) (lf 14430134467) (lf 3457393) (lf 918828889097732140)) (node (lf 2886000675) (lf 15504007331) (lf 1035926877187244056) (lf 8855392030659290234956)) (node (lf 7449468967) (lf 2056437) (lf 1035926877187244060) (lf 138002265882646)) (node (lf 1613893) (lf 3178761) (lf 117659958689846) (lf 6308741142))) (node (node (lf 581639) (lf 135254360342726) (lf 3416479) (lf 837768493180338228)) (node (lf 99517413499013) (lf 1974503) (lf 112157300195352) (lf 9150621005030519259220)) (node (lf 12282388643) (lf 958565) (lf 112156629106716) (lf 137999715909668)) (node (lf 126458200121538) (lf 3309863) (lf 117661435084876) (lf 126458200121538))) (node (node (lf 3288473609) (lf 136354006221012) (lf 98959536390168) (lf 837769593363054646)) (node (lf 15436529831) (lf 7584194605) (lf 1080990361923141656) (lf 1117019159479009382)) (node (lf 34638307581975) (lf 7986798647) (lf 7114326044) (lf 138000520953904)) (node (lf 1663170) (lf 3178833) (lf 136353804124246) (lf 1663170))) (node (node (lf 116560313360516) (lf 14832804045) (lf 786456) (lf 1116992771199860790)) (node (lf 24741897609229) (lf 1966319) (lf 810742494416699420) (lf 137998104739852)) (node (lf 137451504287914) (lf 2056413) (lf 131952938975276) (lf 1130534362313244752)) (node (lf 6375989323) (lf 3490145) (lf 7822230229749414133804) (lf 6375989323)))) (node (node (node (lf 2483134469) (lf 102762974726248130400632852) (lf 3506547) (lf 954857686116761644)) (node (lf 11476967587) (lf 13134604257418382180388) (lf 100062001020952) (lf 112157300359244)) (node (lf 11216124826914795126800) (lf 2056439) (lf 963870381587218460) (lf 137999849668634)) (node (lf 117111747289283) (lf 3211535) (lf 12214681654) (lf 91265773846566))) (node (node (lf 221195) (lf 48934106603545) (lf 3539325) (lf 918833287144243252)) (node (lf 1026919682631049378) (lf 2040049) (lf 1035944469373550616) (lf 1026938369496318038)) (node (lf 4094074917) (lf 2007269) (lf 1080976068271767580) (lf 1130512369261789222)) (node (lf 14027382921) (lf 3211569) (lf 131955086458956) (lf 14027382921))) (node (node (lf 1812127763) (lf 1558297154291384346) (lf 117653515763736) (lf 8486421108292781178934)) (node (lf 58827831877675) (lf 16175177933) (lf 11543085084) (lf 1130480481410842632)) (node (lf 135252212596902) (lf 16577781975) (lf 1080990361923141660) (lf 138001997414462)) (node (lf 42336231399437) (lf 3490133) (lf 16107044960) (lf 42336231399437))) (node (node (lf 1677910037) (lf 6510338135) (lf 16107044888) (lf 8855473083357955145782)) (node (lf 97318390243469) (lf 1657386792662171728) (lf 954857684640038940) (lf 1130512367516958732)) (node (lf 4094074925) (lf 1153058959936815324) (lf 112162266251316) (lf 7231754255613330292744)) (node (lf 7449862223) (lf 3424613) (lf 8855247897879028072492) (lf 7449862223))))) (node (node (node (node (lf 286739) (lf 1728595) (lf 3391851) (lf 8412535047308448284716)) (node (lf 15944730714125) (lf 1585320401457348688) (lf 954857684640038936) (lf 9150548933142830039098)) (node (lf 3288719403) (lf 9445818464107209818288) (lf 1116987273641295900) (lf 16844537878)) (node (lf 1432179320012849198) (lf 210014640521278) (lf 126455917625396) (lf 7674755336560062316552))) (node (node (lf 10000375941) (lf 9003002017000365523092) (lf 3449251) (lf 1080958476085968940)) (node (lf 12013887651) (lf 15504007335) (lf 102261024309272) (lf 9150611993433217990732)) (node (lf 3691421747) (lf 2056403) (lf 1080963973643681820) (lf 138002265882650)) (node (lf 125908377247941) (lf 3227927) (lf 117660227125306) (lf 125908377247941))) (node (node (lf 11543879812) (lf 53332287332377) (lf 3506559) (lf 8486466143189543338036)) (node (lf 10847144907794593103878) (lf 1941613) (lf 117654858416152) (lf 9150621006130030886998)) (node (lf 134152566751380) (lf 8121147495) (lf 116555346771996) (lf 138000118300714)) (node (lf 1777801) (lf 3391803) (lf 131955623329876) (lf 1777801))) (node (node (lf 46731190542357) (lf 761885) (lf 11543085080) (lf 963870382929657910)) (node (lf 12483657899) (lf 1957999) (lf 14227767324) (lf 137997836599304)) (node (lf 8120623129) (lf 1153058410315284696) (lf 98967589650476) (lf 1130514570432561222)) (node (lf 8117504253868195217548) (lf 3391835) (lf 131956831289446) (lf 8117504253868195217548)))) (node (node (node (lf 1335429) (lf 14430150867) (lf 3375473) (lf 9150422824656682041388)) (node (lf 1335331) (lf 15369789635) (lf 963869282075574296) (lf 9150666026733141884986)) (node (lf 4228243499) (lf 811059) (lf 954862082686615580) (lf 138000520839190)) (node (lf 5033746499) (lf 3293443) (lf 102266795671606) (lf 909804095509053452))) (node (node (lf 73735) (lf 1108004270019068102) (lf 3219847) (lf 7896026217641687826484)) (node (lf 99517413499043) (lf 9076870067985174806694) (lf 963882476215304216) (lf 9150548947436481200212)) (node (lf 12148170915) (lf 1728691) (lf 1080966172666970140) (lf 1130496975964553252)) (node (lf 98531217821735768159698950) (lf 3490077) (lf 12483117114) (lf 98531217821735768159698950))) (node (node (lf 9961593105863934033926) (lf 136903762043093) (lf 14362001419) (lf 7527109351664846848054)) (node (lf 12215181474) (lf 7315742765) (lf 136347495694360) (lf 136347495776352)) (node (lf 4228309031) (lf 974935) (lf 1117010363385823260) (lf 1130517867088445482)) (node (lf 99740291179273090748661770) (lf 3211591) (lf 126458199326806) (lf 99740291179273090748661770))) (node (node (lf 117110136283269) (lf 6241820749) (lf 13690830872) (lf 1035927976699232310)) (node (lf 26941055131685) (lf 7449960551) (lf 868380) (lf 137997836861448)) (node (lf 34638576050203) (lf 1711431637323710524) (lf 11543511084) (lf 138002266046538)) (node (lf 8707854109071898083468) (lf 3375457) (lf 136355548954736) (lf 8707854109071898083468)))) (node (node (node (lf 1597603) (lf 14430134419) (lf 3482023) (lf 8855355984270085161004)) (node (lf 3422904355) (lf 1876069) (lf 1080962874132037656) (lf 9150539935839179931724)) (node (lf 7449600047) (lf 2007267) (lf 98963160465436) (lf 138002668584982)) (node (lf 55531042086981) (lf 3293449) (lf 12214599734) (lf 909834881834975254))) (node (node (lf 9739988966106397196292) (lf 1777753) (lf 3441021) (lf 837768493851426868)) (node (lf 125906229502117) (lf 2040039) (lf 963886874261880856) (lf 1080980466318524500)) (node (lf 12282388627) (lf 958549) (lf 1026932871938015260) (lf 1130496976098770982)) (node (lf 1630405) (lf 3195179) (lf 13690994764) (lf 1630405))) (node (node (lf 5435957257) (lf 6375956507) (lf 100059182235672) (lf 7896125297933001785398)) (node (lf 126456052375714) (lf 7315693645) (lf 1117019159478976536) (lf 9150666050922397696102)) (node (lf 12282380454) (lf 7986667575) (lf 131948912312348) (lf 1130514568956166192)) (node (lf 1679437) (lf 3375445) (lf 15301640288) (lf 1679437))) (node (node (lf 47832447000599) (lf 14832795852) (lf 15301640216) (lf 1026920777712959542)) (node (lf 33538393350181) (lf 1958118) (lf 819749693805658140) (lf 1130496974353940492)) (node (lf 4094124085) (lf 2105581) (lf 136350985551916) (lf 138003205570648)) (node (lf 7449731147) (lf 3514795) (lf 810742497369554988) (lf 7449731147)))) (node (node (node (lf 9463472261) (lf 102762974726246480931749908) (lf 3252619) (lf 9150539918246993887276)) (node (lf 15235063971) (lf 9003074083391570215076) (lf 1026920777309929496) (lf 1080976068271931468)) (node (lf 1369155862660497424) (lf 2023651) (lf 100062001020956) (lf 138000118136858)) (node (lf 14295867589) (lf 3244303) (lf 131953610063926) (lf 14295867589))) (node (node (lf 352267) (lf 66526963769431) (lf 3359103) (lf 8412670159695316156468)) (node (lf 1026915284114751620) (lf 136355549855972) (lf 1117009263874179096) (lf 1035945568885276758)) (node (lf 4094074901) (lf 2007253) (lf 1117004865827602460) (lf 1130514568285077542)) (node (lf 1777863) (lf 3309873) (lf 136353133035596) (lf 1777863))) (node (node (lf 12013707411) (lf 1810525) (lf 6442680344) (lf 8855355989767643299894)) (node (lf 90067113590792198824411146) (lf 16175177901) (lf 12080021532) (lf 1130493675550572552)) (node (lf 16510279846) (lf 16577781943) (lf 1117019159478976540) (lf 138002265882686)) (node (lf 59928820162629) (lf 3359063) (lf 16643981408) (lf 59928820162629))) (node (node (lf 1677910025) (lf 778327) (lf 16643981336) (lf 9150620988537844842550)) (node (lf 130304007577741) (lf 1657386792662171696) (lf 94564442800156) (lf 137998105296908)) (node (lf 4094074909) (lf 7986864191) (lf 116560312827956) (lf 7453115184498247565320)) (node (lf 1712209) (lf 3457381) (lf 6863008545114027376684) (lf 1712209))))))
set_option maxRecDepth 524288 in
private def p12691 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc740ad80ce822b01e4002800101ae030e06181d48213075c0e8409981aa05340c340978132025c16d87a881af00041dc80c98ff21c9c39640c787021d42062c10f022d030e1cf841f07a2063400b802f072a06aa03cc00503f607e43bd4005800a000201bc02f0356063c0614031806200dc3aa4009821e05bc00481cd01c500de0188001000a1d6c1c0875880630004002800107721fb40178079006e1c8c3b1871100ba095c018403780020ee403c80c5018e07dc01b40c780020ee403c80c50fda00bc02783a1081a0f2c1c0872b0ea21c640b78151030d031600083b90fda00bc403871b0ef61f6c02783a1081a0f2c4048186818700bc3b787b503aa1dac0c681aa806f07f40fd803680731ed43b740318072013c1cf841f07a21d7c06b87b5029a1d74115803081230efc3b681f30ee1023e3f3875e80f320340858746807307d40fc875f0f6a1d7201bc0370edd000e12b87568003000401783690e0e1c2c38c803d00060c0c01c870d01d6005c03c871b022a0244047805500a21cc43874091863a0c9c15082a30e2606d40df823080f3000438387190e160c0c001803d005e0bdc17a82a100f2023c0898710811f030c063403980021c64181870b00061c1c01e802f021a00e438d82f705ea0a8406383b507da0e8c027807980aa015c38783050e2d00e6000871907021c42001c369011e0254075870c80030ca418e811d021205540b080010072000c028807880f70f24407407982aa044c017807b0eb21bfc03f80fb00f21f943a8407b80ba0554089802f06d20e440b7807b018a023c04880eb074a1cbc40086f680f70ed41f683a904fe01ea001c155022601fc0014039823a04240aa8329063a05840008113005e015401c80c90ef600f40898369023e1d440b7858e823f0da407580e7002e03b40ea87df03ee1dba064c02f0226055402a8039000200f41c8838106d21fa440380ed01cd00e617b82f505420be408f80c88003044c39583bd076a0ec41f6842d07460e5c1dd83810e5a0bd417c80010fd61c82000c2f5005e0c14394805703e2013c000803882131c8c08e8329063a05840848762823f1ebc08f410982a61fdc02e802f021203141da83ed075201ec115875d0e3b1ed424cc2570ebd04261ba837306d2042408681150eaa1d1c3b280eb01f60bd400b86fb060a07543b081eb0ebe076c2c8439186d209ec328411d8e820e4439d871d007a00bc1b488110e860bd417c84990e6e039c07681210e720154085811c89331c7439d816f06520c740b0836902a201fc24c48118e820e0439d480f82de061a3fbc369011e02543fb480d821e041c3aa480b83e607dc3b5877b055b0ab417b4117822e1d4a3f5c055023d035e3af87b503aa1d7400b818d04561fac06b480982a21d921cac2a101a1001615482f6800700bc00183ed076a031400380050729000e01783970752000a3a2c1fd0fb51cc607d86f2860707d40fc87150f6a1c4a179c30305e50e961b48731074a1d12403c8070e5903a604e80e8900f05bc3a940fb86d203ec073480586060bd21ccc399009d03a61b480f901d101e602e807890070984106827904b900fe01f80de87730da41dc43c7886a0f1a400c0fd00510ee605080ea871f0ee400583ed071d1ffe1b78423086a10ca3fec30505e91fee22183e7886a0f9a212c42708491fe61b485af06520c74391818302b616721ecc43507b11fde0758746877b00cc1b487e1018a0ef438f47f5869e09f41c3437186e2062a3e8c129030605c221fc441087e1f42393c71f05821c9a1c8c1f903ea0e4239ec74d0f6a1d2a1c8c73f0f6a1cf2018c031009e0e4403d43c588820f1237ec1530cf5078e3da81d10dfa078c3b447f38e7e0a8c3b347a986260dbc3d484188fe30e1c1b787a9087d1fbe10983f8805300a40234399873610b41cc43bf83ee07ec3b34035806600d439e43bd811e03aa0d7c18f045606ba01bc7b50ed5000e01b800300f1047608e804e874f10bc1de4391874e107c1cf411d874604741c883be8fdb00f401f871e8fd70a840d747e98fbe1f6c3bd43a5813a03aa1cac079006e0e9421683948fcf078c0e847e587520254062839107691f8e2218407886a101a061c3b5009e0e441d140bd817a003c06147e1812a03123efc11b009e0eec216839a8fbb009c02347db83f207d43ecc76d0f6a1dc2067c09b019d105617f8393872610523ebc345070a1e8e3d183648fab07fc0f24367867e067c13a8220814b0cfc12783668147028c05283308fa709b4142408b8106022a3e8c345070d1f1e1a0812b028d0a1e1b782870f8e10ca3e1c35b0f851f3e3e482848f9b0a1419b820907e60f6c10e47cb86a20e1a3e4c3d90f8f10d41f847c586b209443e1c3890f830cec1b3441b88360c4a1d6c3ad07b7109c1ed43e588820f921efc44107bd0f0621383c08f7f0d5c12087bd80ee08b23ddc38305fa10fc220840e8f730a0c3dbc425084e0fca3dac19103a91ece1a081448f6301c400980c08f5f0ec421683ba82eb0da40ba47ad825a051214ec335053a0c661b783fd084e10da10ac215042e0cbc18c8145017202cc00c47ab84ca072c166825b06de0f943d4c44108611e9e21183fb886a0fea3d2c26104b91e8e2108213888210fa108c211042600623d0c2cf0bd51e7e1308279041a096a1b2c33306c9) (ReplayFast.packedGroup 6 0x29e05380a9066107b604d80d083d70d341c2403f802a00fc108807283cb0b440d541e3887e10820eac2ff039f0e4c21441cd8ff6097208dc1cb0f1d041e0528078807f0a4c1af8330803f041c08d801f007d070606c8174837b026422383e9011e0bac1618309070506e60998174835f084c1c141ad86da08e43e641ab8512032a0d4c2090472037a0c7c7cf01bd063614280a5088d06260cf804282e70e241be416f818a10220b0c32d008d057e1ac87c082af09ec130828482ab0f641fd80cf061a035a0a6c12d006d052e1b0823482930d840ad414783460516107803c82870d041be411f812201e208ec3db01bd045e148828f00310456040805a82271ffc1b24111884a1022086c3e707e20a1205dc00d017503f63ee802701fe03f4024807504ea0cfc086410f82561eca086c18906f9042613a837c818300dc060407580e601d402f87b281f70934107836681eb09d402540e982ae0c8c0af40e7805a1ec2071c3390285038619b821e81bf0cdc10e40d7866e086a067c3350531032e19a829a8193109c20d40c7884e0f82062c42707f9017621a805c81870f341e140a587ee0fd204cc3f707d5025e1fb83e2812b0fdc1ee409187ee0eba047c4170815021e20b8402810b105c1ff4033888200ca040c441080901ee21e836e80f310ec1b7405d88660dba02dc43106dd015e21c836e80ab10dc1b74053883a0c4a019c419062500be019802e80a30d64052404f86820522026c36902e5012e19f8222808f0cf414f4043867e08a201ec33f044900ee19f822080730cfc11340378682051a01ac341029500c61a087ac80030004378402b80021bba012c0010dd9008e00086ea80430004372401f874e0eda00ec3790315002e1d9841f0791001610281e480070dc400280030772002c0644005800a000c1b880010dce006c1b983b9003d00161b88003003a0ee4010800500360dcc00fc023003e040a011c1230076003c15a80d0800b05bc00086e900020014378402180060ee400086e30042007e00f803a8043000c1dc86f700021b8c3a68375062a0ca41b9801b0e5e051401d8021004a1c143a481ed010e05040ee850c803b002c001401b804600ea005c2a905e5002604d80be800f06cc119400386e2000c39188050e5a0e043954003800e000437381c10005001e003801b06520c740b08007000606a41b4800901d203ec07380ed001606f4025400b807a07040214009822e05bc01c83690caa0b0404c400785ee0bd415080070e7e00cc089871502aa002404a80cb0766107c03d400986d200243a6400785ea0da40048329063a05843fe80030352001c17a87fd024200aa003c37506e6030c0f5803702de05441b486550396193a001c03d006a201404880030ebe1cec3b2875d0fee063c151871100ba00c41608747000e03a4399801d00160e3421783cf035e1d8a018c71106520c740b0873b100a1d943ae82a3064a0abc37e4003863a201419282af06520da4026880506d2000c0258031008e03aa026c73f0ee21fcc0b0871502aa194c33d816f05d61d34004867c8087000437881f70dc200cc021404b80021bc41c086ee808f003c01d404380021b8437586df0dba044c00e81db00a60e64021403984ae030c0aa8740800705bc12b877b0582000a017c10d0fc1002609080e6800f1bec07d8746800b0da416085ae80071d043bd8325063a0da43b582af05461a32000c00700aa014402b80010e421bd439487e70ffa035a000c00700a2015c00281e300aa000402380030132025c0028001000e01540288057000602641dc8037008e05bc017836904ae0b043b580090eee02042554009800e015c0dc877280070bd415680030ed10016002800700ae014402a80390096006c12b80090eb1012e02583810dfe1f9c3b9404b8e021f9c3ba401b812e1dc2004c0010772001c0288057003600e40b7802f00ba001402687ed031e095c3bd86ff05820024400873480731d8c3b086fb04ae023a017c0c30de61f9c38b401b8ea21bdc3a782570fce1d32001c3050df21d643f38002801300bc00d8093071e038a003c001000e002439287b5055a035a018c1170e8d0026003803100020ee43f6802f008e012c01b803902de013c1ce842f07560edc1e9805b00f21ed404c80c30012017404240098012025e1c0876e8013099c0b782c104ae096400480e101c6073c36d837f0302025a061c71904ae1c5204cc77b04ae1f6203cc76d07021daa02dc00107721fb4003804b005e00c401c804f073610b41ea82f5055a0be4182876b0ed2095c10181090ecd012e025810f02221d74156876480970ee43a3874b055a031201cc04b0e8a1dac405803880970bd415683050ed607c43b440478eba1c743b140378e7a095c3a8400780020ee43f6802f000a01e4003872d0e3e0454088804e800f001c3b1849900020ee43f68079005e001c00287650e8e0444061804e800f01e4002800107721fb401780c5009e0e7421783ab076e045401b8047010a045c003805b00ba037c38180ed019e1f7438480f50de5011e00083b9100e05bc063403780020ee43f68079005e0014062804f022a020c01b402b86ea0dcc023804b002200ac0ea81e4806f00041dc87ed00f200bc00280c5009e0e8420683cb073e107c1e88099054206b413f8036822f031c3a940cf8652)) (q (ReplayFast.packedGroup 6 0x7a0e5c1cb059a0a7c12d418984a6062224bc54904d21562249c26d04d2150a081c04902050f2e0c0826d00b908d60df823487670f2c2eb4141827e05041d9805484af0b2c12b4491823202120aac15506fd0b1609787b2854b09ec15241b585d60b12077c2ed069a1eea021c2750085024e19b827100b9007e04980ef003d06460c881b4801302f4004848f825600b401b40a3814607b4023448982d217ca04ac20904760252243c33502260c24128439b85d60e6c156444185da06ac21fc3fb0453104411443198d12060c33641f184ea07ba085c1f1021506160c2805903e21f7a042c28b010a023c18c80ca83eb0cd40fa443d887a17ac16985ba887b0b2416685bc877b020c401415182a2053c3c9431983d202ac06c810083d30b2c18c400584ea001201fc2630779005e00b803e83cf07a41bd81e687770cd41dd443b866a017221cc26500a90eb6133820b00ce037c1d6808a83c7078c10e443781d6040a21ac47102d215fa219c27b0f95106e1a2841a8177004c05d410582420412218c345022510be195804688370d3c20d442d825e04c400c4137826a04dc00c442784f609fc260405f80be01841984351868a0d4220fc41f04760924244441f8c36090c243441d82c611fa20dc34d0d8d106619187c0873f0e7c2c444178b3a059c23d440f84fe103a20ac59302ca15fa0eac2eb03aa0872207c20d0f790e6e1fd839a84bb097402d4351869e0d4433541cd869e09fc10681cd0705001616e819f0009103623a81670b2d081e0ca8206843f098419a82d902fa087a078c2eb01e1102e0b384688747059c24b421b8596102a064c12706a20322079c2eb08021f8c16240f185b20cd4078805d00b60e8c208808105fe03bc18c40f181e210441fd8407043603cc18c440b86ca1e9c10d4387849208ec26040c7818e08b20f2c0c503c901461c4805082df06341c3410d84c20904086879e81ef02ac3d940f185160bfc07880f702de0c6614582c484af0c6412b41f580ae0a2c0fa429f853e0b0a150c33507450a0e1508282880b07243ea43e5849211d212ec3e504b9100e13e839888030bac1a8838284070174221838281cb01a4101409d813a03921f6c3ed05b60b3430e43ed8d260b3c30843ab87560fb42fd41f3841607ca1ffc3ff059a0b3c30943ff8d3a0b6c31143fd851a0ba416243f7837a16221fac3f50922090c32143f5849608fc24743ed85b618f21f5c2eb05490f760b283dc837b072c0de4327841e0c9a1e7c3cf059a0b3c1648616839f073c10e43d587aa0b3c164862a840f081c01d424f841e093c01d43e985da0bf21f1c27d047e0c0a1f0c2650cb10f760b4849c87ab1b6416a862887a709f43e943cf879e1aa416d862687a309b4135853a835f016c1a682ed04fa06ba1e7c2d305aa18521e6c17d0a050f2e056856e879309fc13d86c287870984133855887830984133851085330cfc16e827505310efe1df853f04d615621dfc27304da1a8217ac2df05e90ef613082670a810ede3dc821c875f0ebc3f183b687770b6402e40d781ae10021dcc17d015a0a721dbc2ef069a0e0a1dac19702a90c3e02a83c1018a038c18780ca876703140d543b184fa0e0a1acc35f02b902860dc80a106b10ebe14682ef05850eae16782cd0be50ea602a80c5058104ce099804c874f0e9c1d4853304d615021d4c26d04e61a421d3c26f04d209c429a43a58a9209cc34b410784fa041a1d1c28b0596094618c80ca8223044412843a182ca13821cfc1650b390e7614287b706c90e36040840e86df0e341b74095812a037a085c05902161f7a0fbc28905a207da1cdc41105f90e661a682ed07050e5e0bf84ea842f09fc35f414b842e052a1b9c38b06e50cee0b4847a82e70cec0b9439584fa0a1204ac095085608721c8c2eb0fad07ae17681ea85eb048417a438f82ee05fc295438d82ee05fc29643818a3205ec31c416f82de032a1bfc42306c90df60b4846a86e704840c54371847e12da088c11104390dbe31b817b0a2d022e0bd808a8407098c10141bd85d606f212cc33f04b109461648250835309a40d440a3854e028a1acc13302b10c9e126803a862f026c0694315825a0132189c313062a0b4c16886a2862b0c4c36982d70d510c4e16482cd05961a92183c26708b50c1604e80be8117099c0454303868a1e8c1c142f784d2091408942f587160c1a050c0a101c9028e18f8317064a0cac05180d085e708f412082430d650b0616b80ce839f073c17e41dd8f0e07743c041fd84c607f2156c28b0596032a14cc38b05310a961a2838285430a843df42a385c602dc0b0c1610f650a861ef83ee853f023c1f4429b85360a7c23080690a850a7e032806b09750a6e249851300ce18fa14cc36906f90a3e1a3836484b3083c1b0833084af0a2c06741bd859209ec0de830d06160b0c3f18382837b09ec16481bd04c209ec12d425185d20a34161422b8336069400c42298316046417f422785de0a92112c0c50825088e111878d03b21e22111c1db03ba1e620a9c79502a61e72083c10705090886128815e81af025406b421f80ba108c10ec34506c9001e1ae800684370a2c0654203848e07f610580de83f7015c1c982fc83f3105402b41f780ae021406741f5811e0b1208ac115058907ce13d825c823b047402a41138666044a054c0a101a1) (q (ReplayFast.packedGroup 6 0x7c2070c19701c2123a0ccc19900d90a561978294896f0b6416b84fb0c1618040b8861288b30b6425b433f8d9a09f43634251866a0942183c6cf04fa1b22139c263060d017e108805e846b06040bc8458846309cc19f81d5077d06c611a823080eb1ecc01a81b1049a01d2181c507060614c2249c49302250e461c8847e8107020c256452d85960b242f1451580760dec0234483890611ea282c1670b21124e249821b0ad50e4623d839108f912561088494890711d423781bd08f910e629a859c885b01d401a40f982f6120a04ec0f9013904de13d8136852b0cb40c94293865a0a4c14a8504826f09fc3604117822e04dc12c41a586da0694133853287c3099c27542cd869208fc08942a384ce147a103c26107c1038618680e0834b0b3421c419b84ce1542067c0b705461ecc0cd81a50859013e057804e80670a2c0678207006512160c1839088bf0b3c166848488bb117c11f845c85d3178416885ea84670ba41da41b1864608cc0d8842c8a1b0b3c1e540d7848a035a281c1790ae913de168852e82830ce40a044e3825614320e5c26503950e6e168839a87630ec416882c90ced124e249818102f214b224dc17b09ed124e306817b0a050f46125849a84e70f4424982730d3901ce03984e28a170bac16f44cb899609b423044f58b3e059c23e422f849a08ba24ec51509ea05e428543c7878e1272137c5f30a8e09bc29d45f384e209cc34944a1894213da2f8c17b03b50d2e0bf85268237192c11f864880830104041811a868f0d1c1a5449d893a0924330421784f6085a2e1c47702ce1662280c4e1030215a226ec50109b915ae03985aa89c7138c0c0856a84670cbc11944f989f216dc13684e48983130430382cb0c11130616782d90ced00363d98037001a13022a0c2490a81129e3428243094d14560c0817b0be1124e1e885548583124c16086b089bb13740bf85668a0305f40c084de894305f40c0850886970d241a586648817140428a42a585ce0a92084c2e502110e8e20581650745102e319816909410df61be816508151416036803686fb0df42bc41398a0a04e40c085188b7b17dc2f8817109e915d60c0817d0a1514d62ed85af02e213ba039c17b02f2137202fc05f00e512e625c82d30a6904e609c817d0a0914562fc81810a2914060be817f0a0115be2c5816908f90ffe3d0857487cb09141f243ed87fe09141f641918322079a2abc27b0bad15162c3816908f1150e095810f00120562248c2cb0ae510ce213816905850f16125823f08e50c2e1b183098a8611da060c0c10b8208fc2e140178022005a036c06f00da00620b7c27d02dd0b0624982710aa10676108819c84470bac1da417182f6060c219827b010605c422141e983020eea042c2cb0109076e041826703b50776175849083b7016c1e287d083b30fe404081e880ff088c03f81db03ba07640f0877e84f309e4143415585ca12420a6c14d03f9035e137819702aa0c2418580d705810dfe1a6837e89230e4c168849105fd0536031814c833b067424a45438bca05a42c241db83b61df212dc1d904b509760bd825c87170b741c5453f85921ea20aac2d702a90ea616b8289075114f616482e905f914be14480ce83ef0cd40fb45058a0a05fc2fe450782f205ec28343b38bfe060428d41df83be0bf21b8c3b30b050b0e13d82c285e709cc150429f85e60dc2111c223053e1e2c0f0879a818308ec12285ca8137026c06044f984d609cc275433f8a5e14f4136869e858709fc32141df83be07641614109867e04221d2c17709f1024e1d2827104de14fa044c08901250f1e1228592875b0eb435382db0c490eb616c82d70c310c4612383ac84af0cd412b4171878e0f9c0b883110f490c0610083008a6b1adc16686948a5f09ac13985568a230bb41da44b98d260b2434a43b18cf20b2c340431b86460c6c194832f014d0e061c0817702fe14ba1c7c38f0a220e3c0bd863486bb060c3fa434d85ae0d72113c34d044d0b7e1a783b0836b0b240da40ef85a203ba0c4c2750311051e1268146820b0b7c08240f3859203ca207c34f081d032619c80c883e7098c0f94419871210620aac26b032e09140aa43b585a612e208ec33702390976133808304b90d7613783b4845f06cc1ae820f045d075616481d48a5702b40d545178a2e1b5c17786d88a2f0bac17686d489930bb42694227851a089a25ec2db079508961768224892b09d401d441988321eca181c18102f6183a0edc78503b61e0a14fc2230f2d019e14f830300ce01ac24a4303897a019432042af85d607a208fc0dd07f9022e0bd811f01150126013804880270abc1738302801b004c00680be8973080417e41f5859607d2027c42d009d123e0cb82c0870f123c08740718256052200ac015002201c2179c2f3070e092412586aa821b09e4086437786ee062a1c3c2f30d860bcc12386ae86e30dc426784bf047213221b8c371070e12e21b8c24506e10896168828905fa089406743fd85920ff2021c19f0085144e171804687170e2c0a14497892e09c413686b287070f241c140eb865a0c7c0ac40a7814e03aa155c2ab01a1116e22d845f048a1192286c7b30f8e130601680728977122c25bc2db096112ae16b848489330d84118415388d211c4035845082a305440a9429f88c61514034851480b3068c193401f80b2) (ReplayFast.packedGroup 6 0x534024410b843a108c1f383d9007e0d1420a812907460b44089810b02ca137c044c1fd011207ca085c1390af104161d9840c80df10ac0528423007e01bc1dd81e90941007e10e84290726108c20382d1068a086c17581d5055e007c17e40eb85d60cd415080eb03ea007c0fd40ed868a0874089842903ba0e02042c2e50242081404240d7840a0a9417a40bd82c2042a053c34b0c65028e13082a2814309841f0409184c2099c27f406f8c0a180c1228156800f01bc00380ab081a02441b984f504020e6c20b409189f202442808167062e06042334091800e02ac0488167000e02ac18b82f308f50246150859c811b02f4003408184fe029a013c23f0c5d001e003801d004e043c1854027800e00742e14007804e001c08780810afa05fc2724081811a001c0878027010202440bf813d09e208041cd84ee8123043c04084df0b1605ec2bd81b901b21624157838d04450236003810f004e0dcc26e4081872e160a003c00700df141423740498a3e05ec32840078102001c0188049004e0dac16e80d709ea0244209842500620b7400e821d049608fc046806f08e502361aa85a4810304a402483a3004e04e41fb4049810201240034081804e04e401384df03020dcc2b34027811a043c076808d021e13e40518027010202840b48482814310c412584688103009c05184f90666177402e805b082202042ed828b0142095a076c57d02d211ba051c2cb05ae16ea046c40d003a023400380490626001c02484f9066610c402e824b082213d423780918f6604bc0188035060204641bb80a2811b009c0a084f9074604a410082d7066607ec175839e804f0ad400e8027020a043c1b9831309f203b404683330862017412584110886024423e408d89f2160c27585b70bb202342ee41418afa05942c84091889611240488478820b009c1be8049003a0d8c15f4027803a0ccc082810f09f2009c2188055018a0504125846908ce14ac23c414186e206ac2ec410b8c5a05ec284409185da0fa40f58399021607e2046c33300ba104403c809107d207dc0a081e1011904e60bf83a0820b0df4003c3630062001a080c1a7092903861688440804f009c16b82d90911029e10681ca809304140248034810b0bd417380848147012421b40a185d6077a03ac4b10a6e024c34c4041866605941e58566804f12ec22c84aa803b065c02081a305720ac400e80750245007602081a3004e08dc00e4027802201040d182b105720d8c10e8423032e028408c823100ea04cc01340a1832e04cc02082b90346004419e80a105c60404289832b064a0c7c05340a1866613e4167407585c6028c289401d803a0ddc217803a80830ac403a836307520a7c1d3819700220ae40208133058a028408c822b02f60692050c37702020c6c0a4404186c60a7c1b083a706660fb407080a1008101d6158819700220ae410e8429072610f40ed813900ea046409981d080eb00440cb82b900ea0b8c08080a901d104e62c4817f0ac215542ad85110a7501d610e8423080e0e9c1e7802703b606e409c807501b20ff420542cf879e085402e424986761622115c435049208ac23e42c58972092423e82c905a612d2115c1f901d61322020c43500b60924040804083a307541c040eb85d607e2013c027042a10c2013c1d1004d028e05180ea842b1274281817f0749076e1d3843083a704d406841d187560b3c19d4027875605a401341b187ca10d20cbc01106f905860bf81770a3504a61ee858281c3033c12480e102fe05f427e40e18bea060428740cf819e05fc0be8452819f12040c0845480eb16240bf83cd0b1100460678010808311ec233847908fa047c2364011821e0042013c45f091900460188363000e0b840d08160800f004402087b3006a0cbc0378073004e0e9c09480630666015406283db000e164c0708590800f10c411b833302ce001c238846f032e11e2037c03500de01d2094c2d705b215b2013c073066616ac013859903b613b2020c0110f66085419181b08023010400883bf075a0c0c2d98129066a1792094c35100f20294094818307921fc2094c66b0a52128c33a809384820f4a020c0110082024c18182b1057204a2020c1d10f65009e2b882db0b71004600883450666170c27c8027096e0174211828f06c9009e1a382c502f60c5a008c7b305620ae40e8842d006a004401381d3008107461968131025e08ac023837b065e00e428a806d037e064e0e88192855b14b4174428f847611fc2ea82410bbd076623e820108dd013e0ec82ac8033013c00c41a5834a16942d685a908260914212828e8767091423843a988b6092c2a0435582f613b427584e701ae139218bc16708a10b76275817b0b510b161d98179093508ce16e84a683f30ccc0fc41a58b6216a42d785ad0466168a094c1a50bda17a42d085b30baa17242f7828d0252082419b853e81a7034c18b82c4868f163c0b3846c848711741258242832f065c1d442dd849608fc25242438486152a0d2c1a50cd60d4c33f41a586aa0d5c3634041879e0d1c03981a50082107a11dc3c50b96090c23a40418082090c11d8470808313a42e885b50082169a0cdc2610335022e133808a83cb079402a426f84fe080a131c2410fa50696199811306ca09bc131842503490676037819d00d9044629e8405022107c616e8205033e)))) (q (q (ReplayFast.packedGroup 6 0xc2c0be802f00bf0ac42a2402f88061602012c02f004a177c012858d004a15dc03085ef056217a409985ed00be16ca030c0010bc900be012800105721792005c22707fa0184005802e80db0d9421483930221018608f83fd01b6061a02fc28d05da05f416a833901ba098408a40578a2e015c13486bb0c3e1abc35a86830d720b7c3f1811e80af145c1ea805d00ae110c047841b04060b7c19f83070d96188408f86868073160c0b48474806700041854025871201b40c5400d87fe0b541648572800f0d040958331070e017c3e34001800e0ad4003802500c200043e3812b052e00cc1b9800d0fba07c41d64033821e07b41b9810f01561f1c1c3812b052e02fc182800d0fba027c0dc81f106060efc01c4007804a01840008007026601bc01982d109b61b44347856506221aea037c025000e04cc030800100e2011614f804502f61564232854900de153a022c29f0d1612b4341806f0d0d00ce3e3849700c6043c055843b04a20fc41868071092e0a7c08e84bf0d66152404986ae800f018401280010266011401983c3000d0116030800109e605ec2d94007821e001c05582a108760fc402240398876094414e83f10512065401c815d06be135c366855f01261b1a019c2d10bdd009603080010b1a00cc1b98061000211fc2ef857709e60194136817d05b20092019c061000200cc2c6406f84d20d3c13e80788067018400085ef08fe177c01985c9048e0212019c06f0112018400085df0bde0b4419a80fb0b7e09ac1008033045e17a2044c061000205fc279406f80c20a3c0374085810a16cc0dc80d90bda0a2c0da840907b60392042c2d104d201a40bb820b023901be03080010b1a17bc2ea85df026616cc13082d1066a01ba03ec12b06b6056a03cc209050a06b41f9807d018d01be0bb810680db0d6c091815b01d20acc0e94061856e013e1ad804f00b70344074404f826a056a009c01308cd012617781c1009d011636784d90d920c1c131856280870cd416881ae8083084c1c1403385da07ea011c7ef09ed00861338450802702b423440018002004c16c84908027008414b800106c6004c011829f06c2150a011c00100420e1c08780ab052e0c140dc80bf013e004c3e3806302560cd40118033049613ac04585a8806700cc11a80f908a500ce19a8251053a0c340ca8033007309641ba83268067090c119842704b9008e009823b01f613e2009c021021e0a5c0008387060a06e405583450002008c1b6801280470a5c24940218002008416c8026804300840d8802280430004011802107ea0a5c07d808c8043008c0008169019e02840138237015a005c010819500c6051411d4023800200cc1e08022806705a40678033043e0244218403389d6099c21840278ace05a42334025815a0082011c4dd0861008619a830e803f0d1413e839c802f0b641dc40138142121a003c24d041e1262000c373052e0d8c15f8001000e08bc0d9814b09c5001e00381b10ade087421480170362004a003c363052e0afc11780018002043c003856e802f0b940ee82488027087421183d907f610d42b7834506fe0b441d38013004e15f2003c23b08660874210821307d60922000c29706c60afc00387c700020a7c12a812b06820d7c271835900c20a9c00d80250661000600387c7015e04ac1b18341052e0afc1af815d05520aac153801b003e0b9413a819f00da067400b81c5000200ac01181ef026e0bec4008020803f02d405787c700da06641088192800f02ac1a2823b043a108c1fd83d9000e10d41a680130266007a009c435052e0c4c1d385b705ee032c18680df027e15f2003c29706c60afc1af800701ce067c13a82e50476010c01c81bf038a10cc195832f002607bc022809a800f0a5c11d8313068a0cd427c84330266001a013c13d0861007e01f80c105ca0a5c156848701da0dba003c365084a0e741c78054800b001c02080fb0476001402084170596001c07d8275068a0d8c10d80ab00621ecc1a3832901ae060c1c58167072100160208007003e05942c4828b004e08dc002829901f60d9c161832f02ea0364079811a800b007c0b28589078204140208007066a03ec161800500de0bac07884010b7a055422240058b1200140e482b5075e161a013c01f02ca16241e081050082001c2188049004e0a641d1402787020dcc10a401f820a010400380a3006605ac14c801f010a03ec0138079047e199c02d851c80f3028c28f867100b705fc0754027804e18c200fc041000e00cc14c816b0146041421880a7003e1672019c0a3020a001c0208275068a0cd405e805500f2016c08980c5013208dc04480330a4a19c432a83bd01f6199a019c335054204ec019410585960e7a06bc40d014613840bd8113059a0f42044c631059a03ec31740858ce608fc07d866880df14642f886388093121400f4041808201240b3810480930f1c020c03f068a001c10e84290856029402080490596086c08980ab006201cc172808503ba0462024c315087101060248165043a10a421180070252042c2c484df059602140204049843a1084109803f068a001c03780d70226164c10e842307b2012418a808881af0a5c16584c10762035c338406f843a10a4003810b0b3a0214037411982ae1772044c21d08460f9c1ec8089043a108c1f3851b04f607cc0b681e28093) (ReplayFast.packedGroup 6 0x83400d4017801e0e243e0832300c600dc19082b702be191c19c80170d5a012c07a854d0d7e097c34d821702fe0af4362820105a60a1a00bc3890f820c8c031803702be0adc007864700d21312007c023005e0e240af85c107120aec15e8023004e1f041918063006e0d0c190815f009603d401e825f032a003c2e980170d7a00b434c400f8c921914161800e804700bc1c487c10646018c01b80230062018c1c487c1064200f40ca804b04be03d4191803706860af401c82ed008e160c2db833902fe0b4c137404785da09f4201800f088a0aec1c983b50b7100c601783890f82018c1a1832109ce03d427584e5005a0052017c38902be00c401787c10646018c01b8580805f01a4018838902be11ca00bc017089a113c0174031802a086401f83890f820c8c03180370062160c11c827d031a100a018c0690025009e3e18027006201ac0348456806300c43e185928063009c19c82bd00c60e243e08321056e057c3e180f5040e00c433285230cba19f4337817f05a6080413c403187121f0419080630f8603d401e8027057a0d0c0af8597032a0ce401886690a4e197c09b817f041a1eac3404031805a195c13e800f0576196a016c2ed05a6080413d87ba804f1f0c1c487c10646018c01b857880430bb4006401b84820a0a002c0070009005615e803880270084009846f002a013c23b80470039004e024847f002a11a4018804f08ee0cd400d846700260b6403d80c3000e11ac09380e300c606240a9401b809211fc1c484510062013c23b833508f60b2c1458055005a0054234804f08ee0cd42f880c908da082c1b4810908e10056027847700360af400a827308e200c40278477066a00e4168805108ea1f142398239020d00560108051004e013c23b8015057a0adc197803908f20d9c026846e802b03dc018804f08ee0cd415e82b70072005423c40478f8a11cc15b8479057a011a00dc01b08fd00c6018805188fe0126027801b08ed00c615b8479006211b40bd84508063013c23b8051025a00c4055804908f50146234817f08a1013e15d8475056211e413d801d009e0ae422183990071013e23a847f0666004422884670a1a11ea026c47505f2075c0ec822505f2011c2398195049e0de4110404780720116132820d04fe03bc1cc844307f60f9c12d84f68073001c2cf80330b16058c23e4033806617bc3e285d3056e179c1a9800701a6167c2ee847d0072090403b85c704a61e44278814f04da05ba020c007082d00e619b87c50ba6082411e807706ae010420781fd012e018c01c8037024a014a020c20907ae0f7c116827d0bb900e601c82b70bce0a2415d85e28073059c2f7402f89ee0fec20883f904260b4417681eb044a0e640c282fe804f009c129847e804f009c0178033800e13d2017c0070036093401782b9098500be00d802f046e0ae41a483650842084c2118333093e132c2308033053212c413e83e3076e12f417381ff05ea122a019c35d095100be129802e804f094c0178237068a009c1b28421042600cc01c850b08060ac426940398346093411b84af098e09d417082b100da1312019c01b046e0d141b2842104260934261850b09a1009e11b820104d609341db802704fa131a009c01308ed00ae00e8033000e00ac2d081710bbd00ce18a85b2805f001c20684ce803f001c2064005800a007a016c00708d50076003837d003900ae014816709e500a600384e0804f0b2417581ce804b001c1be402389ce15fc0328470803f001c2e14011816e004200ec5a1083a163200dc0070009005616881e4801f008c1cc400d847209f4134818d05bd00260e281e6800f003c000c07100120ac400787c700c6002415b8001002a003c087812b00120d64066801b06be000414980070aae00aa004c00905720074012800f0012013c00f8027068a0a3c27c800c803b00a4012804f0a2e0072014c2b9001100762f485ed051a0072013c12b009900960078009009e0094013801f05720d14099829f007e0032013c0250012003c02782b9003e04cc12a829f008a0bc428b877900ae177a012c00903420b840078025017202cc00f810104ea071401481ee801b0d94212833300e6003402a4025821e003a00fc0b7021d00562e684ed0bca171413880948013003c0048373001e01f415f4009821e0024074400f803e0ae400f82b1004e00941b08015003e0b8c02d800f016204d408180a902b1009e00f801503420ac402d82e3052202c40234025804a00b400f82b1004d00b601c85de804f04cc01280a1004e08ec2ea8517048207340418464804f009c0168285073a0fbc28b8040805b0d141a785d4804f10cc1e440258576007e00085d7003e000418480010f860a6c2e282370049007e00f800100a20c2200fc001004e175c2e6823f0336007a013c06100021f0c11b825305820a6c2e285d70aae082c0c7402582ae1f240fe401d8baa16fc04085ec802b00bc013801504d20074012800105720c2a00ac015086a0092013c039004900760178015004a009c0d8856f05aa10c40be805e802b009407d803300b2051c00e8375002a00b405d8116803f007c2e6405f82f204cc2bd402f804a0004185802f057215ba017c23b043a1084109842907260d1401c802700020c2c16a802f0226017c1f48281073100be013823b043a108410980390002)) (q (ReplayFast.packedGroup 4 0xa40bf8007007e0aec15e80390b32165c0218594802f001c2bc400f83760642006c2bd001a1064055801b071200e407082bb02be173400684190156006c1c4803901c20bb415d87c106860c8c3e1800f05be0e1418c818b013a05d2007c00d083202ac00d83890072038415d87c1001e0c840af80270bae005c2e2402785da0d9c2eb8447014a11141c983b500e90036011838902be160401c80270036008c1c487c106420bb4016857f001a160a016c367008a15f2013c02305761612011c2bd0072008c3e182bb0b320e2400d802705da0654168843f09ed009e011838902be1f0c2ca87c307121f0400d802305760ce4017802702fe04f40708520804f006c1768389004e097c016402f85da0c8416882d30cb60d9c331800d0cd9009e00d82ed07121f0418e832102e60b1c013802d80ba08a2013c25f007600fa00dc01b056e1f0c2cd802382c6004a00dc2b70b0e0adc2ec82b70f86166c00d82b70f86034c13e815080370e240af82b70b9d005e0d483d907e209a411c8394801f005c00783890f820c8c0318037056e019a00bc2bd001e0adc03183890f820c8407a8323006e005c2c1863b07ee193200bc06307121f04190800f056e057c10b804b04be03d400b80270036019426a84cd096606f4269401b8aa614e42ae84630402) (q (ReplayFast.packedGroup 3 0x1f140018001056e03540c58253000e09dc0a182bd038e070c0e2812301fe004c007807f02a21642003c005001a0e24001818b000e03f40e18008800f00140068389056e062c3e28037006a04c440082bd000e048c0e18295001500460a8800f84fe09ec2e5400b816a0062003c1b7001d001600b80050562007c0088025000e013c0208167049615a42cd821d05de0ae421184290fae00cc20380870015004601280110009005600a8012802f00ac0284015802e059c0158015002e058c0b3802b0f8a160400682530afe0adc2c38021002e058c2c14017803a005c00382b70b35005e00e801700461f14129801d002e) (ReplayFast.packedGroup 1 0x15000a001c3e28003039200040098597021a1652003c0050f8a000415b80d50021000e0028389001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12691 : (runProg 6 (evenMask 217) (s12691,get4 s12691 0) p12691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  intro h20 h28 h45 h63 h64 h76 h79 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u96 (R u80 (R u79 Z787 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z794 79) 80) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s12691 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2044,Z3782,Z5211⟩,⟨Z555,Z2456,(R Z4768 u76 76),(R Z5503 u117 117)⟩,⟨(R Z1124 u94 94),(R (R Z2904 u52 52) u64 64),(R Z4932 u78 78),Z6100⟩,⟨(R u62 Z1520 62),(R u63 Z3231 63),(R (R Z5079 u20 20) u84 84),Z6726⟩⟩,⟨⟨(R u65 Z63 65),Z2183,Z3858,Z5283⟩,⟨(R u65 Z849 65),Z2613,(R Z4810 u76 76),(R Z5736 u112 112)⟩,⟨(R u96 Z1223 96),(R u121 Z2956 121),(R Z4960 u78 78),(R Z6252 u77 77)⟩,⟨(R u100 Z1750 100),Z3386,(R (R Z5100 u20 20) u84 84),(R u100 Z1750 100)⟩⟩,⟨⟨Z267,Z2249,Z3881,Z5377⟩,⟨(R Z914 u84 84),Z2735,(R (R Z4869 u76 76) u112 112),(R Z5799 u112 112)⟩,⟨(R u28 Z1302 28),(R u126 (R u121 Z2998 121) 126),(R (R Z5014 u78 78) u112 112),(R Z6440 u111 111)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z3566,(R (R Z5148 u20 20) u84 84),(R u116 (R u100 Z1854 100) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R u62 (R u45 Z2351 45) 62),(R (R Z4745 u76 76) u78 78),(R Z5466 u112 112)⟩,⟨Z1047,(R u126 Z2815 126),(R (R (R Z4906 u20 20) u78 78) u84 84),Z5980⟩,⟨(R (R Z1393 u75 75) u95 95),(R u121 Z3060 121),(R (R Z5051 u78 78) u117 117),(R Z6584 u95 95)⟩,⟨Z1937,Z3719,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1937⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u57 Z2086 57),Z3805,(R Z5218 u117 117)⟩,⟨Z658,(R u57 Z2509 57),(R Z4775 u76 76),(R Z5566 u112 112)⟩,⟨(R u7 Z1135 7),(R u57 Z2939 57),(R Z4937 u78 78),(R Z6180 u75 75)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R u126 (R u96 Z3303 96) 126),(R (R (R Z5084 u20 20) u84 84) u117 117),(R Z6909 u75 75)⟩⟩,⟨⟨(R u65 Z67 65),Z2188,Z3862,(R Z5308 u117 117)⟩,⟨(R u65 Z856 65),(R u116 Z2646 116),(R Z4820 u76 76),(R Z5747 u117 117)⟩,⟨(R u57 Z1248 57),(R u121 Z2960 121),(R Z4964 u78 78),(R Z6276 u77 77)⟩,⟨Z1765,Z3428,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1765⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z2258,(R (R (R Z3977 u20 20) u76 76) u84 84),Z5387⟩,⟨(R Z942 u20 20),(R u62 Z2774 62),(R Z4874 u76 76),(R Z5812 u117 117)⟩,⟨(R Z1339 u94 94),(R u57 Z3021 57),(R Z5019 u78 78),Z6464⟩,⟨Z1871,Z3609,(R (R Z5155 u20 20) u84 84),Z1871⟩⟩,⟨⟨Z456,(R u62 Z2360 62),(R (R (R Z4752 u20 20) u76 76) u84 84),Z5478⟩,⟨(R (R Z1074 u69 69) u117 117),Z2826,(R (R (R Z4912 u20 20) u78 78) u84 84),Z6008⟩,⟨(R u28 Z1410 28),(R u126 (R u121 Z3157 121) 126),(R (R Z5058 u20 20) u84 84),Z6636⟩,⟨Z1973,Z3738,(R (R Z5185 u20 20) u84 84),Z1973⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2117 121),Z3827,Z5258⟩,⟨(R u1 Z814 1),(R u121 Z2542 121),(R (R Z4792 u76 76) u112 112),(R Z5710 u112 112)⟩,⟨(R u7 Z1145 7),(R u57 Z2947 57),(R (R Z4945 u78 78) u112 112),(R (R Z6200 u75 75) u95 95)⟩,⟨(R u65 Z1698 65),Z3326,(R (R Z5091 u20 20) u84 84),(R Z7223 u75 75)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2238 u75 75) u111 111),Z3873,(R Z5320 u112 112)⟩,⟨Z897,(R u116 (R u100 Z2695 100) 116),(R Z4853 u76 76),(R Z5768 u112 112)⟩,⟨(R u121 Z1271 121),(R u121 Z2964 121),(R Z4977 u78 78),Z6360⟩,⟨(R u100 Z1793 100),Z3498,(R (R Z5112 u20 20) u84 84),(R u100 Z1793 100)⟩⟩,⟨⟨(R u7 Z335 7),(R u100 Z2276 100),(R (R (R (R Z4733 u20 20) u76 76) u78 78) u84 84),(R Z5424 u112 112)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u62 Z2783 62),(R (R Z4890 u76 76) u117 117),(R Z5850 u112 112)⟩,⟨(R u28 Z1347 28),(R u63 (R u57 Z3031 57) 63),(R (R Z5036 u78 78) u112 112),(R Z6484 u111 111)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z3645,(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R u62 Z2367 62),(R (R (R Z4758 u20 20) u76 76) u84 84),(R (R Z5490 u112 112) u117 117)⟩,⟨Z1078,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z4918 u20 20) u78 78) u84 84),Z6028⟩,⟨(R Z1470 u61 61),(R u126 Z3195 126),(R (R Z5067 u20 20) u84 84),Z6672⟩,⟨(R u7 Z1986 7),Z3759,Z5194,(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2136,Z3833,Z5266⟩,⟨(R u1 Z830 1),(R Z2581 u52 52),(R Z4799 u76 76),Z5719⟩,⟨Z1182,(R u121 Z2952 121),(R Z4949 u78 78),(R (R Z6224 u75 75) u111 111)⟩,⟨(R u100 Z1740 100),Z3372,(R (R Z5096 u20 20) u84 84),(R Z7267 u75 75)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z2243,Z3877,Z5337⟩,⟨Z910,(R u116 (R u100 Z2704 100) 116),(R (R Z4861 u76 76) u112 112),(R Z5784 u117 117)⟩,⟨Z1288,(R u62 (R u57 Z2972 57) 62),(R Z5007 u78 78),Z6408⟩,⟨(R u100 Z1849 100),Z3524,(R (R Z5142 u20 20) u84 84),(R u100 Z1849 100)⟩⟩,⟨⟨(R u7 Z344 7),(R u45 Z2313 45),(R (R Z4737 u76 76) u78 78),(R Z5457 u112 112)⟩,⟨Z1023,(R u62 Z2790 62),(R (R Z4899 u76 76) u117 117),(R Z5869 u117 117)⟩,⟨(R (R Z1389 u92 92) u95 95),(R u121 Z3047 121),(R (R Z5040 u78 78) u112 112),(R Z6524 u111 111)⟩,⟨Z1925,Z3708,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1925⟩⟩,⟨⟨(R Z514 u15 15),(R u45 Z2402 45),(R (R (R Z4763 u20 20) u76 76) u84 84),Z5496⟩,⟨Z1103,Z2878,(R Z4923 u78 78),Z6060⟩,⟨(R u62 Z1509 62),(R u126 Z3202 126),(R (R Z5073 u20 20) u84 84),Z6697⟩,⟨(R u7 Z1995 7),Z3775,Z5203,(R u7 Z1995 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z2053 u36 36),Z3789,Z5212⟩,⟨(R u45 Z609 45),(R Z2475 u64 64),(R Z4770 u76 76),Z5549⟩,⟨(R Z1127 u94 94),(R u116 Z2911 116),(R (R Z4933 u78 78) u117 117),(R Z6104 u75 75)⟩,⟨(R u63 Z1566 63),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5081 u20 20) u84 84) u112 112),Z6857⟩⟩,⟨⟨(R u65 Z64 65),Z2185,Z3859,(R (R Z5294 u112 112) u117 117)⟩,⟨(R u65 Z851 65),Z2632,(R Z4811 u76 76),(R Z5739 u117 117)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R u121 Z2957 121),(R Z4961 u78 78),(R (R Z6260 u77 77) u95 95)⟩,⟨(R u100 Z1752 100),Z3388,(R (R Z5104 u20 20) u84 84),(R u100 Z1752 100)⟩⟩,⟨⟨Z270,Z2252,Z3882,(R Z5383 u112 112)⟩,⟨(R Z916 u84 84),(R Z2740 u61 61),(R Z4870 u76 76),(R Z5800 u112 112)⟩,⟨Z1313,Z3018,(R Z5015 u78 78),Z6448⟩,⟨(R u116 (R u100 Z1858 100) 116),Z3570,(R (R (R Z5150 u20 20) u84 84) u112 112),(R u116 (R u100 Z1858 100) 116)⟩⟩,⟨⟨Z440,(R u62 (R u45 Z2354 45) 62),(R (R Z4746 u76 76) u78 78),Z5467⟩,⟨Z1049,(R u126 Z2816 126),(R (R (R Z4907 u20 20) u78 78) u84 84),Z5984⟩,⟨(R u28 Z1397 28),Z3071,(R (R Z5052 u78 78) u117 117),(R (R Z6592 u95 95) u111 111)⟩,⟨Z1954,Z3722,(R (R Z5180 u20 20) u84 84),Z1954⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u57 (R u45 Z2089 45) 57),Z3806,Z5224⟩,⟨(R Z675 u16 16),(R u57 Z2512 57),(R Z4778 u76 76),(R Z5570 u112 112)⟩,⟨(R u7 Z1137 7),(R u57 Z2940 57),(R Z4938 u78 78),(R Z6184 u75 75)⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u126 (R u96 Z3305 96) 126),(R (R Z5085 u20 20) u84 84),(R Z6911 u75 75)⟩⟩,⟨⟨(R u65 Z68 65),Z2207,Z3863,Z5310⟩,⟨Z864,(R u116 Z2649 116),(R (R Z4822 u76 76) u117 117),(R Z5754 u112 112)⟩,⟨(R u121 Z1265 121),(R u121 Z2961 121),(R (R Z4972 u78 78) u112 112),(R (R Z6284 u77 77) u111 111)⟩,⟨(R Z1788 u36 36),Z3443,(R (R Z5109 u20 20) u84 84),(R Z1788 u36 36)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z2261,(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z5400 u112 112)⟩,⟨Z943,(R u62 Z2777 62),(R (R Z4883 u76 76) u112 112),Z5814⟩,⟨(R (R Z1340 u92 92) u94 94),(R u57 Z3022 57),(R (R Z5022 u78 78) u112 112),Z6468⟩,⟨(R u45 Z1879 45),Z3610,(R (R (R Z5158 u20 20) u84 84) u112 112),(R u45 Z1879 45)⟩⟩,⟨⟨Z459,(R u62 Z2362 62),(R (R (R Z4753 u20 20) u76 76) u84 84),Z5479⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u63 Z2827 63),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z6012⟩,⟨Z1447,(R u62 Z3192 62),(R (R Z5059 u20 20) u84 84),(R Z6644 u111 111)⟩,⟨Z1974,Z3739,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1974⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2119 121),Z3828,(R Z5261 u112 112)⟩,⟨(R u1 Z817 1),(R u121 Z2547 121),(R Z4793 u76 76),(R Z5713 u117 117)⟩,⟨(R u7 Z1146 7),(R (R u57 Z2948 57) u61 61),(R Z4946 u78 78),(R Z6208 u75 75)⟩,⟨Z1706,Z3335,(R (R Z5092 u20 20) u84 84),(R (R Z7224 u75 75) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2239 u75 75),Z3874,Z5324⟩,⟨Z899,(R u116 Z2697 116),(R Z4854 u76 76),(R Z5772 u112 112)⟩,⟨(R u121 Z1274 121),(R u62 (R u57 Z2966 57) 62),(R Z5002 u78 78),(R Z6368 u95 95)⟩,⟨(R u100 Z1799 100),Z3501,(R (R Z5113 u20 20) u84 84),(R u100 Z1799 100)⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z2282 100),(R (R Z4734 u76 76) u78 78),Z5426⟩,⟨(R (R Z967 u67 67) u84 84),(R u62 Z2786 62),(R (R Z4894 u76 76) u117 117),(R Z5857 u117 117)⟩,⟨(R u28 Z1349 28),(R u57 Z3032 57),(R (R Z5037 u78 78) u112 112),Z6492⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z3663,(R (R Z5162 u20 20) u84 84),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R u62 Z2368 62),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z5491 u112 112)⟩,⟨Z1081,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z4919 u20 20) u78 78) u84 84),(R Z6036 u75 75)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R u126 Z3197 126),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z6680 u111 111)⟩,⟨(R u7 Z1990 7),Z3760,Z5197,(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2157,Z3837,Z5268⟩,⟨(R u65 Z840 65),(R Z2582 u52 52),(R Z4804 u76 76),Z5720⟩,⟨(R (R Z1203 u20 20) u32 32),(R u121 Z2953 121),(R Z4952 u78 78),(R Z6232 u75 75)⟩,⟨(R u100 Z1741 100),Z3382,(R (R Z5097 u20 20) u84 84),(R Z7278 u75 75)⟩⟩,⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z2245,Z3878,Z5368⟩,⟨(R Z911 u84 84),(R u116 (R u100 Z2706 100) 116),(R Z4862 u76 76),Z5786⟩,⟨(R u28 Z1290 28),(R u126 (R u121 Z2992 121) 126),(R (R Z5008 u78 78) u117 117),(R Z6416 u95 95)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z3545,(R (R (R Z5144 u20 20) u84 84) u117 117),(R u116 (R u100 Z1850 100) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R u45 Z2316 45) u61 61),(R (R Z4741 u76 76) u78 78),Z5458⟩,⟨Z1027,(R u62 Z2792 62),(R Z4901 u76 76),(R Z5942 u111 111)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),(R u121 Z3048 121),(R (R Z5047 u78 78) u117 117),Z6532⟩,⟨Z1928,Z3710,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),Z1928⟩⟩,⟨⟨(R Z519 u15 15),(R u63 (R u45 Z2404 45) 63),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z5499 u117 117)⟩,⟨Z1105,Z2888,(R Z4926 u78 78),(R Z6068 u95 95)⟩,⟨(R u62 Z1510 62),(R u126 Z3207 126),(R (R Z5074 u20 20) u84 84),(R Z6708 u111 111)⟩,⟨(R u7 Z1996 7),Z3776,(R Z5204 u117 117),(R u7 Z1996 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u100 Z2068 100),Z3801,(R Z5215 u112 112)⟩,⟨(R Z620 u15 15),(R (R Z2477 u16 16) u64 64),(R Z4773 u76 76),(R Z5552 u112 112)⟩,⟨(R Z1128 u94 94),Z2914,(R Z4934 u78 78),Z6124⟩,⟨(R u63 Z1571 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5082 u20 20) u84 84),Z6858⟩⟩,⟨⟨(R u65 Z65 65),Z2186,Z3860,Z5301⟩,⟨(R u65 Z853 65),(R Z2635 u52 52),(R Z4817 u76 76),Z5740⟩,⟨Z1235,(R u121 Z2958 121),(R (R Z4962 u78 78) u117 117),(R Z6268 u77 77)⟩,⟨(R u100 Z1754 100),Z3422,(R (R Z5105 u20 20) u84 84),(R u100 Z1754 100)⟩⟩,⟨⟨Z292,Z2254,Z3884,Z5384⟩,⟨(R Z938 u20 20),(R Z2741 u61 61),(R Z4871 u76 76),Z5808⟩,⟨(R (R Z1336 u92 92) u94 94),(R u63 (R u57 Z3019 57) 63),(R Z5016 u78 78),Z6452⟩,⟨(R u116 (R u100 Z1861 100) 116),Z3589,(R (R Z5151 u20 20) u84 84),(R u116 (R u100 Z1861 100) 116)⟩⟩,⟨⟨Z452,(R u62 (R u45 Z2356 45) 62),(R (R Z4749 u76 76) u78 78),Z5476⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u126 Z2818 126),(R (R (R Z4910 u20 20) u78 78) u84 84),Z5988⟩,⟨(R u28 Z1398 28),(R (R Z3092 u52 52) u64 64),(R Z5054 u78 78),(R Z6600 u95 95)⟩,⟨Z1971,Z3733,(R (R Z5181 u20 20) u84 84),Z1971⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u45 Z2095 45) 57),Z3823,(R Z5231 u117 117)⟩,⟨(R Z678 u16 16),(R u57 Z2518 57),(R (R Z4780 u76 76) u117 117),(R Z5577 u117 117)⟩,⟨(R u7 Z1141 7),(R u57 Z2945 57),(R Z4941 u78 78),(R Z6188 u75 75)⟩,⟨Z1659,Z3319,(R (R Z5086 u20 20) u84 84),(R Z6912 u75 75)⟩⟩,⟨⟨(R u65 Z69 65),Z2212,Z3866,Z5313⟩,⟨Z882,Z2658,(R Z4824 u76 76),Z5756⟩,⟨(R u121 Z1268 121),(R u121 Z2962 121),(R (R Z4975 u78 78) u117 117),(R Z6292 u77 77)⟩,⟨(R Z1790 u36 36),Z3454,(R (R Z5110 u20 20) u84 84),(R Z1790 u36 36)⟩⟩,⟨⟨(R u7 Z305 7),(R u100 Z2270 100),(R (R Z4153 u20 20) u84 84),Z5409⟩,⟨Z958,(R u62 Z2780 62),(R (R Z4884 u76 76) u112 112),(R Z5845 u112 112)⟩,⟨Z1341,(R u63 (R u57 Z3029 57) 63),(R Z5024 u78 78),Z6472⟩,⟨(R u45 Z1888 45),Z3620,(R (R Z5159 u20 20) u84 84),(R u45 Z1888 45)⟩⟩,⟨⟨Z476,(R u62 Z2364 62),(R (R (R Z4754 u20 20) u76 76) u84 84),(R Z5488 u112 112)⟩,⟨Z1076,(R u63 Z2830 63),(R (R (R Z4915 u20 20) u78 78) u84 84),Z6016⟩,⟨Z1450,(R u62 Z3193 62),(R (R Z5062 u20 20) u84 84),Z6652⟩,⟨Z1975,Z3756,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1975⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2123 121),Z3829,(R Z5264 u117 117)⟩,⟨(R u1 Z823 1),(R u121 Z2548 121),(R Z4794 u76 76),Z5714⟩,⟨(R u7 Z1148 7),(R u121 Z2950 121),(R Z4947 u78 78),(R Z6212 u75 75)⟩,⟨Z1712,Z3351,(R (R Z5093 u20 20) u84 84),(R (R (R Z7262 u75 75) u95 95) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2241 u75 75) u111 111),Z3875,(R Z5333 u112 112)⟩,⟨Z907,(R u116 (R u100 Z2698 100) 116),(R (R Z4855 u76 76) u117 117),Z5781⟩,⟨(R u121 Z1276 121),(R u62 (R u57 Z2970 57) 62),(R (R Z5005 u78 78) u112 112),(R Z6392 u111 111)⟩,⟨(R (R Z1817 u67 67) u103 103),Z3505,(R (R Z5139 u20 20) u84 84),(R (R Z1817 u67 67) u103 103)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2291 u76 76) u112 112),(R (R Z4735 u76 76) u78 78),(R Z5427 u117 117)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u62 Z2787 62),(R Z4895 u76 76),(R Z5864 u117 117)⟩,⟨Z1358,(R u57 Z3033 57),(R (R (R Z5038 u78 78) u112 112) u117 117),(R Z6500 u95 95)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3689,(R (R Z5163 u20 20) u84 84),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R u126 Z2391 126),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R Z5492 u112 112)⟩,⟨Z1082,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z4921 u78 78),(R Z6040 u77 77)⟩,⟨(R (R Z1498 u77 77) u94 94),(R u126 Z3198 126),(R (R Z5070 u20 20) u84 84),Z6688⟩,⟨(R u7 Z1992 7),Z3762,Z5198,(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2159,Z3840,(R Z5273 u117 117)⟩,⟨(R u65 Z843 65),(R Z2586 u52 52),(R (R Z4806 u76 76) u112 112),(R (R Z5734 u112 112) u117 117)⟩,⟨(R Z1206 u32 32),(R u121 Z2954 121),(R Z4957 u78 78),(R Z6244 u77 77)⟩,⟨Z1743,Z3384,(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z7602 u95 95) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2246,Z3879,(R Z5369 u117 117)⟩,⟨(R Z912 u84 84),(R u116 (R u100 Z2709 100) 116),(R Z4863 u76 76),(R Z5796 u112 112)⟩,⟨(R u28 Z1299 28),(R u126 (R u121 Z2996 121) 126),(R Z5009 u78 78),Z6424⟩,⟨(R u100 Z1851 100),Z3546,(R (R Z5145 u20 20) u84 84),(R u100 Z1851 100)⟩⟩,⟨⟨(R u1 Z398 1),(R (R u45 Z2318 45) u61 61),(R (R Z4742 u76 76) u78 78),Z5459⟩,⟨Z1032,(R u126 Z2812 126),(R (R (R Z4904 u20 20) u78 78) u84 84),Z5956⟩,⟨(R (R Z1391 u75 75) u92 92),(R u121 Z3058 121),(R Z5048 u78 78),(R Z6576 u95 95)⟩,⟨Z1931,Z3713,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1931⟩⟩,⟨⟨(R u28 Z549 28),(R u63 Z2407 63),(R (R (R Z4765 u20 20) u76 76) u84 84),Z5500⟩,⟨Z1114,(R (R Z2899 u52 52) u64 64),(R Z4927 u78 78),Z6076⟩,⟨(R u62 Z1518 62),(R u126 (R Z3210 u94 94) 126),(R (R Z5077 u20 20) u84 84),Z6723⟩,⟨(R u7 Z1997 7),Z3778,Z5205,(R u7 Z1997 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2083,Z3803,Z5216⟩,⟨Z657,(R (R Z2478 u16 16) u64 64),(R Z4774 u76 76),Z5557⟩,⟨(R u7 Z1132 7),Z2928,(R Z4935 u78 78),(R (R Z6172 u75 75) u77 77)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5083 u20 20) u84 84),Z6869⟩⟩,⟨⟨(R u65 Z66 65),Z2187,Z3861,(R Z5307 u117 117)⟩,⟨(R u65 Z854 65),(R u116 Z2643 116),(R (R Z4819 u76 76) u112 112),Z5741⟩,⟨(R u57 Z1239 57),(R u121 Z2959 121),(R Z4963 u78 78),(R Z6272 u77 77)⟩,⟨Z1755,Z3425,(R (R Z5106 u20 20) u84 84),Z1755⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z2255,Z3885,Z5385⟩,⟨(R Z940 u20 20),Z2772,(R (R Z4872 u76 76) u117 117),Z5809⟩,⟨(R (R Z1337 u92 92) u94 94),(R u57 Z3020 57),(R (R Z5017 u78 78) u117 117),(R Z6460 u95 95)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z3591,(R (R Z5154 u20 20) u84 84),(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨Z453,(R u62 (R u45 Z2358 45) 62),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z5477 u117 117)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z2825,(R (R (R Z4911 u20 20) u78 78) u84 84),(R Z5996 u95 95)⟩,⟨(R u28 Z1404 28),(R Z3120 u92 92),(R (R Z5057 u20 20) u84 84),Z6632⟩,⟨Z1972,Z3735,(R (R Z5184 u20 20) u84 84),Z1972⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z2112 121),Z3826,Z5233⟩,⟨Z811,(R u121 Z2541 121),(R Z4790 u76 76),Z5584⟩,⟨(R u7 Z1143 7),(R u57 Z2946 57),(R Z4942 u78 78),(R Z6192 u75 75)⟩,⟨(R u1 Z1672 1),Z3325,(R (R Z5088 u20 20) u84 84),(R Z6926 u77 77)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2236 u111 111),Z3868,Z5318⟩,⟨Z895,Z2665,(R Z4850 u76 76),Z5759⟩,⟨(R u121 Z1270 121),(R u121 Z2963 121),(R Z4976 u78 78),Z6356⟩,⟨Z1791,Z3456,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1791⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z2271,(R (R Z4155 u20 20) u84 84),Z5420⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u62 Z2781 62),(R (R Z4887 u76 76) u112 112),(R (R Z5848 u112 112) u117 117)⟩,⟨(R u28 Z1346 28),(R u63 (R u57 Z3030 57) 63),(R Z5027 u78 78),Z6476⟩,⟨Z1894,Z3644,(R (R Z5160 u20 20) u84 84),Z1894⟩⟩,⟨⟨Z486,(R u62 Z2365 62),(R (R (R Z4757 u20 20) u76 76) u84 84),(R Z5489 u112 112)⟩,⟨Z1077,(R u63 Z2836 63),(R (R (R (R Z4917 u20 20) u78 78) u84 84) u117 117),(R Z6020 u111 111)⟩,⟨Z1461,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z6664 u111 111)⟩,⟨Z1976,Z3758,(R (R Z5190 u20 20) u84 84),Z1976⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2125 121),Z3830,Z5265⟩,⟨(R u1 Z828 1),Z2560,(R Z4796 u76 76),Z5715⟩,⟨(R u7 Z1149 7),(R u121 Z2951 121),(R (R Z4948 u78 78) u117 117),(R Z6216 u75 75)⟩,⟨Z1729,Z3357,(R (R (R Z5095 u20 20) u84 84) u112 112),(R Z7266 u75 75)⟩⟩,⟨⟨(R Z162 u20 20),Z2242,Z3876,(R Z5336 u117 117)⟩,⟨Z908,(R u116 (R u100 Z2700 100) 116),(R Z4859 u76 76),(R Z5783 u117 117)⟩,⟨(R u121 Z1277 121),(R u62 (R u57 Z2971 57) 62),(R Z5006 u78 78),Z6404⟩,⟨(R u116 (R u100 Z1847 100) 116),Z3519,(R (R (R Z5141 u20 20) u84 84) u112 112),(R u116 (R u100 Z1847 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R u45 Z2310 45),(R (R Z4736 u76 76) u78 78),Z5455⟩,⟨(R (R Z969 u67 67) u87 87),(R u62 Z2789 62),(R Z4896 u76 76),Z5866⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),(R u57 Z3034 57),(R (R Z5039 u78 78) u112 112),Z6512⟩,⟨Z1924,Z3707,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1924⟩⟩,⟨⟨Z503,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z5495 u117 117)⟩,⟨Z1087,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4922 u78 78),Z6056⟩,⟨(R u62 Z1507 62),(R u126 Z3201 126),(R (R Z5071 u20 20) u84 84),(R Z6692 u111 111)⟩,⟨(R u7 Z1993 7),Z3763,(R Z5201 u112 112),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2161,Z3854,Z5275⟩,⟨(R u65 Z847 65),Z2611,(R Z4807 u76 76),(R Z5735 u112 112)⟩,⟨(R (R Z1207 u20 20) u32 32),(R u121 Z2955 121),(R (R Z4959 u78 78) u112 112),(R Z6248 u77 77)⟩,⟨(R u100 Z1749 100),Z3385,(R (R Z5099 u20 20) u84 84),(R u100 Z1749 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2248,Z3880,Z5376⟩,⟨(R Z913 u84 84),(R u116 (R Z2714 u84 84) 116),(R Z4866 u76 76),(R Z5797 u112 112)⟩,⟨(R u28 Z1300 28),(R u126 (R u121 Z2997 121) 126),(R Z5010 u78 78),Z6428⟩,⟨(R u116 (R u100 Z1852 100) 116),Z3550,(R (R Z5146 u20 20) u84 84),(R u116 (R u100 Z1852 100) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z2348,(R (R (R Z4744 u76 76) u78 78) u112 112),Z5461⟩,⟨Z1044,(R u126 Z2813 126),(R (R (R Z4905 u20 20) u78 78) u84 84),Z5976⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),(R u121 Z3059 121),(R Z5049 u78 78),(R Z6580 u95 95)⟩,⟨Z1936,Z3716,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1936⟩⟩,⟨⟨(R u28 Z554 28),(R u63 (R u45 Z2413 45) 63),(R (R (R Z4766 u20 20) u76 76) u84 84),Z5501⟩,⟨Z1118,(R (R Z2900 u52 52) u64 64),(R (R Z4930 u78 78) u112 112),(R Z6092 u111 111)⟩,⟨(R u62 Z1519 62),(R u63 Z3229 63),(R (R Z5078 u20 20) u84 84),Z6725⟩,⟨Z2030,Z3780,Z5208,Z2030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12691 ok12691)
