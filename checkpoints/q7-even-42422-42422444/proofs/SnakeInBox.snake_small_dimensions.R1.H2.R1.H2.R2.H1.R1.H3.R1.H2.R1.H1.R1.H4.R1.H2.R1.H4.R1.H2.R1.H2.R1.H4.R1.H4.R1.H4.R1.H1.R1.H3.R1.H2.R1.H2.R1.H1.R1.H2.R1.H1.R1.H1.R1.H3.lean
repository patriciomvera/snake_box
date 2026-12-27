import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s23373 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035953265466703912) (lf 155653) (lf 155653)) (node (lf 62125695672361) (lf 1026932872340865100) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 972852292208754696) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 385041) (lf 918833287546896436) (lf 385041) (lf 385041)) (node (lf 35738356244535) (lf 9150612004428334268512) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 972881979022753824) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3482023)) (node (node (lf 85232590957989897477251082) (lf 1008906380545622070) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504451858438) (lf 1130514567211335702) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13503521126143666995246) (lf 126452293746699)) (node (node (lf 88859811120685952419553286) (lf 963875881829974080) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1958097) (lf 138002265882680) (lf 1958097) (lf 1958097)) (lf 1040449) (lf 1035926877187244072))) (node (node (node (lf 4630585349) (lf 8264952087519248678956) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1117009263874228308) (lf 12282405043) (lf 12282405043)) (node (lf 6510288969) (lf 882782497342423052) (lf 6510288969) (lf 6510288969)) (lf 3227975)) (node (node (lf 1269907) (lf 1035926878798266420) (lf 1269907) (lf 1269907)) (node (lf 4362592305) (lf 126452293779558) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 7969786164642314584102) (lf 195719848542244) (lf 195719848542244)) (lf 85767946993675)) (node (node (lf 4228128799) (lf 1008911876090232890) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 138000118136864) (lf 48933703852041) (lf 48933703852041)) (lf 2007251) (lf 810733702350274588)) (node (node (lf 31338833158153) (lf 1035933474928508992) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473473078722576) (lf 1130525565549002822) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3178765) (lf 7516667944))) (node (node (node (lf 319495) (lf 9150449846254446313516) (lf 319495) (lf 319495)) (node (lf 93696104730989123407855638) (lf 117655261102166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454554312) (lf 891795194289520662) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391829)) (node (node (lf 116558702723204) (lf 1116992771199549494) (lf 116558702723204) (lf 116558702723204)) (node (lf 13624729795) (lf 134699301666824) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 936845484885475376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 98963563118603)) (node (node (lf 2886000675) (lf 1117009263874179130) (lf 2886000675) (lf 2886000675)) (node (lf 7969930299079227113608) (lf 1130525563267301412) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2007221) (lf 85770363420700)) (node (node (lf 26941055131685) (lf 9150539933640156676168) (lf 26941055131685) (lf 26941055131685)) (node (lf 963886882651390098) (lf 7305586267904576503816) (lf 963886882651390098) (lf 963886882651390098)) (lf 3490073) (lf 1026930672914726952))) (node (node (node (lf 1155085) (lf 819754094268170292) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 1026943867054456922) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825498701911) (lf 855768595756941338) (lf 69825498701911) (lf 69825498701911)) (lf 3391845)) (node (node (lf 5972877321) (lf 918834387058524214) (lf 5972877321) (lf 5972877321)) (node (lf 125907840344261) (lf 1130507969470382092) (lf 125907840344261) (lf 125907840344261)) (node (lf 16644882632) (lf 1071964470836232248) (lf 16644882632) (lf 16644882632)) (lf 112157300195339)) (node (node (lf 88253503491431971867082756) (lf 7517061178) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495237412451287052) (lf 1130507971483648042) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1693419988264353848) (lf 963864884028997672)) (node (node (lf 1062946280693907596) (lf 1035937872975020104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721031) (lf 7305649318299359805448) (lf 52232775721031) (lf 52232775721031)) (lf 3326247) (lf 116555749425192)))) (node (node (node (node (lf 548883) (lf 125352782102568) (lf 548883) (lf 548883)) (node (lf 62125695639569) (lf 112158642667596) (lf 62125695639569) (lf 62125695639569)) (node (lf 5973401685) (lf 7305766411889671651336) (lf 5973401685) (lf 5973401685)) (lf 3359031)) (node (node (lf 2214731789) (lf 963869282344288308) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 123152819372128) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823844560) (lf 792723698129174564) (lf 123709823844560) (lf 123709823844560)) (lf 3375481)) (node (node (lf 10470252690) (lf 1035927977370370102) (lf 10470252690) (lf 10470252690)) (node (lf 127008023044291) (lf 137999044313114) (lf 127008023044291) (lf 127008023044291)) (lf 7584210993) (lf 8456634379)) (node (node (lf 15436406946) (lf 105560633196608) (lf 15436406946) (lf 15436406946)) (node (lf 1827015) (lf 138004682096696) (lf 1827015) (lf 1827015)) (lf 925793) (lf 100059450884136))) (node (node (node (lf 9463472261) (lf 7084369473998944649260) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764553) (lf 8191048005539336503318) (lf 119311441764553) (lf 119311441764553)) (lf 3408201)) (node (node (lf 12013723795) (lf 98964503134260) (lf 12013723795) (lf 12013723795)) (node (lf 1581246) (lf 136347495825514) (lf 1581246) (lf 1581246)) (node (lf 15369789637) (lf 909818389160460326) (lf 15369789637) (lf 15369789637)) (lf 125351036780555)) (node (node (lf 6375596059) (lf 105560632983610) (lf 6375596059) (lf 6375596059)) (node (lf 14027399367) (lf 138001460477984) (lf 14027399367) (lf 14027399367)) (lf 2023635) (lf 85767947239452)) (node (node (lf 58827831877675) (lf 105561572851776) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159329734856) (lf 1130525565817438282) (lf 123159329734856) (lf 123159329734856)) (lf 3293453) (lf 954868679756480552))) (node (node (node (lf 4899282953) (lf 1008900880974168108) (lf 4899282953) (lf 4899282953)) (node (lf 855784546461073558) (lf 1008923971792142422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558297154224275482) (lf 1071939182068695062) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539285)) (node (node (lf 5838921751) (lf 7822284278442500816950) (lf 5838921751) (lf 5838921751)) (node (lf 15235375299) (lf 1130512367248523272) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 882809985133166648) (lf 16040911015) (lf 16040911015)) (lf 100064014286859)) (node (node (lf 15235063971) (lf 117656200593466) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 134701314932774) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447) (lf 1008892086894460956)) (node (node (lf 1351106279510458404) (lf 963880278936961096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 186922681647172) (lf 693629113164054536) (lf 186922681647172) (lf 186922681647172)) (lf 3326235) (lf 109959619084328))) (node (node (node (lf 80999653353768227677749252) (lf 98963563167796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279119913) (lf 123153758814298) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913288357382577635358) (lf 8191210137324945391642) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3539301)) (node (node (lf 5973155873) (lf 954863183674900534) (lf 5973155873) (lf 5973155873)) (node (lf 125907840311429) (lf 1130525561656688652) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 999907975236206648) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116556688949259)) (node (node (lf 99517413499013) (lf 136347898544186) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301381) (lf 1130517867088445482) (lf 121510062301381) (lf 121510062301381)) (lf 2056413) (lf 1035922479140667432)) (node (node (lf 3288719399) (lf 1117002666804641864) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 6494001586253917896712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867) (lf 1008923970718318632)))) (node (node (node (node (lf 1335429) (lf 7517061160) (lf 1335429) (lf 1335429)) (node (lf 91882494649641645491159056) (lf 8412679184486756958292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5973401673) (lf 675616913677795340) (lf 5973401673) (lf 5973401673)) (lf 3440955)) (node (node (lf 3288473609) (lf 98964502954036) (lf 3288473609) (lf 3288473609)) (node (lf 96114251522628260181950494) (lf 1117015861346893920) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 936838887815708708) (lf 15504023779) (lf 15504023779)) (lf 3539321)) (node (node (lf 156132798865434) (lf 1116992771199991862) (lf 156132798865434) (lf 156132798865434)) (node (lf 48933166964805) (lf 1130507970409906202) (lf 48933166964805) (lf 48933166964805)) (lf 974899) (lf 864776894657396764)) (node (node (lf 26940786663461) (lf 8486511185782886891584) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 1130517868430622782) (lf 1712209) (lf 1712209)) (lf 3187075) (lf 100061598367784))) (node (node (node (lf 1155205) (lf 864785690750566444) (lf 1155205) (lf 1155205)) (node (lf 169328549208114) (lf 1035944470984310868) (lf 169328549208114) (lf 169328549208114)) (node (lf 136903762043081) (lf 882787994900365334) (lf 136903762043081) (lf 136903762043081)) (lf 3244363)) (node (node (lf 12147990675) (lf 954863182198292534) (lf 12147990675) (lf 12147990675)) (node (lf 1597507) (lf 1130480481410842632) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 792726996664057898) (lf 15369543845) (lf 15369543845)) (lf 963864884028997643)) (node (node (lf 4362346525) (lf 109957203165242) (lf 4362346525) (lf 4362346525)) (node (lf 114912455598217) (lf 138003608223776) (lf 114912455598217) (lf 114912455598217)) (lf 2056371) (lf 9150449837458353291292)) (node (node (lf 90068884478223274941366282) (lf 918844282260521032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1130525566756962392) (lf 6107619411) (lf 6107619411)) (lf 3244303) (lf 1026926274868150312))) (node (node (node (lf 13422895236) (lf 1026915280557473836) (lf 13422895236) (lf 13422895236)) (node (lf 1107989974220062870) (lf 1026938371241181270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3359067)) (node (node (lf 14362534034) (lf 864791191529979958) (lf 14362534034) (lf 14362534034)) (node (lf 55530505183301) (lf 1130525561388253192) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 972881979022753848) (lf 16711999717) (lf 16711999717)) (lf 6040272907)) (node (node (lf 12013887651) (lf 7516930106) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 1130512369261789222) (lf 13758980291) (lf 13758980291)) (lf 7986667575) (lf 1035913684658733084)) (node (node (lf 97318390292645) (lf 109958679707720) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832804051) (lf 882780298318970888) (lf 14832804051) (lf 14832804051)) (lf 3178785) (lf 1026932871938015272))) (node (node (node (lf 95118293049477) (lf 8412580087702768582708) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120705081) (lf 126451354222682) (lf 8120705081) (lf 8120705081)) (node (lf 53332690018385) (lf 104457765847072) (lf 53332690018385) (lf 53332690018385)) (lf 3391851)) (node (node (lf 1269787) (lf 8265105215404137693238) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 1130493676490096662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 999913472794427448) (lf 15906676909) (lf 15906676909)) (lf 7114276871)) (node (node (lf 810742502000967812) (lf 900825487046672448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323533) (lf 1130507971886301232) (lf 130306155323533) (lf 130306155323533)) (lf 8523800671) (lf 94566456066088)) (node (node (lf 4228243499) (lf 954875278705459276) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 765686707202113544) (lf 122610110881943) (lf 122610110881943)) (lf 3440941) (lf 123151745499176)))) (node (node (node (node (lf 1597603) (lf 8456634408) (lf 1597603) (lf 1597603)) (node (lf 12886352044) (lf 963886876946251860) (lf 12886352044) (lf 12886352044)) (node (lf 6510288981) (lf 747674507715854348) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 5436219409) (lf 1026919678603984948) (lf 5436219409) (lf 5436219409)) (node (lf 1564854) (lf 125352782200932) (lf 1564854) (lf 1564854)) (node (lf 15504007331) (lf 7969885242734605287460) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 14832345229) (lf 918839882200645690) (lf 14832345229) (lf 14832345229)) (node (lf 48933166964745) (lf 1130525562596212762) (lf 48933166964745) (lf 48933166964745)) (lf 1666396739890462770) (lf 85769423487004)) (node (node (lf 26940786663433) (lf 1026926275673751616) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 1130525565414785092) (lf 62128917192777) (lf 62128917192777)) (lf 3350935) (lf 1116992771199516712))) (node (node (node (lf 1613957) (lf 864785692495446060) (lf 1613957) (lf 1613957)) (node (lf 12148170917) (lf 1117009264277127252) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930377) (lf 747680005273993238) (lf 136904298930377) (lf 136904298930377)) (lf 3178833)) (node (node (lf 14295474309) (lf 1026920777309962294) (lf 14295474309) (lf 14295474309)) (node (lf 13356277955) (lf 1130493675550572552) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 855780690384846896) (lf 56631493189671) (lf 56631493189671)) (lf 94566456066059)) (node (node (lf 87046201075363972919820304) (lf 1035940071326974010) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564335817) (lf 1130507971080994852) (lf 14564335817) (lf 14564335817)) (lf 9224480056518695862450) (lf 8265105201110486532124)) (node (node (lf 1409195) (lf 7896161336625625464904) (lf 1409195) (lf 1409195)) (node (lf 14295916739) (lf 6051207670890045292552) (lf 14295916739) (lf 14295916739)) (lf 3227927) (lf 1116998268757737512))) (node (node (node (lf 106507) (lf 1116987273641852972) (lf 106507) (lf 106507)) (node (lf 66524279136309) (lf 117656200757334) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 7969930271034297679894) (lf 14832738461) (lf 14832738461)) (lf 3539291)) (node (node (lf 2214780937) (lf 900819989488533558) (lf 2214780937) (lf 2214780937)) (node (lf 117111478853827) (lf 1130494775330652172) (lf 117111478853827) (lf 117111478853827)) (node (lf 136354878750920) (lf 909834881834975288) (lf 136354878750920) (lf 136354878750920)) (lf 954873077803057163)) (node (node (lf 29140078370853) (lf 125352782102586) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 1130525563401519142) (lf 44535388921869) (lf 44535388921869)) (lf 16577781975) (lf 85770363600924)) (node (node (lf 130304007577765) (lf 1008916276150272072) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564368581) (lf 999873890375434248) (lf 14564368581) (lf 14564368581)) (lf 3162407) (lf 963886874261880872))) (node (node (node (lf 112160656171140) (lf 864790092957876276) (lf 112160656171140) (lf 112160656171140)) (node (lf 1414164371814629418) (lf 136347495825498) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287299617) (lf 114354578456608) (lf 53332287299617) (lf 53332287299617)) (lf 3539307)) (node (node (lf 50031738740763) (lf 100063075057718) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687899719) (lf 134700241190934) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574827) (lf 1071978764487606328) (lf 69826572574827) (lf 69826572574827)) (lf 125351439925259)) (node (node (lf 1026919682631049348) (lf 954868681635692608) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8707854109071898083468) (lf 1130525564072607792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826438225983) (lf 954862082686615592)) (node (node (lf 7449600047) (lf 112158642487372) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 882780298319167496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178801) (lf 1026943867054456872))))) (node (node (node (node (node (lf 286725) (lf 125351439925288) (lf 286725) (lf 286725)) (node (lf 62126769446957) (lf 1035940071998275660) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 999873890375630856) (lf 53332287348821) (lf 53332287348821)) (lf 3473717)) (node (node (lf 385055) (lf 954862083089530932) (lf 385055) (lf 385055)) (node (lf 69823350956091) (lf 1026943868799320160) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958095064) (lf 6494001601647080685604) (lf 123709958095064) (lf 123709958095064)) (lf 3359091)) (node (node (lf 85232590957989897410068490) (lf 8486529194683838267446) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736550504384708614) (lf 1130517865746268182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13503584177088541540398) (lf 7517061131)) (node (node (lf 88859811120685952352403462) (lf 1008911876090445888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663175) (lf 138002668585016) (lf 1663175) (lf 1663175)) (lf 991345) (lf 98963563118632))) (node (node (node (lf 2483134469) (lf 810742498443296812) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 116556688998484) (lf 12148170915) (lf 12148170915)) (node (lf 8120967257) (lf 891789696731381772) (lf 8120967257) (lf 8120967257)) (lf 3260743)) (node (node (lf 1466515) (lf 98963563561012) (lf 1466515) (lf 1466515)) (node (lf 4362592289) (lf 1117019159479058534) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 855775192826708006) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94560953106443)) (node (node (lf 6375612447) (lf 1026926274868150330) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039078920) (lf 138000520839200) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2007219) (lf 810733703289798684)) (node (node (lf 31339370061833) (lf 1035933475868033088) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101206733) (lf 1130534361642156102) (lf 15101206733) (lf 15101206733)) (lf 3195149) (lf 8456192040))) (node (node (node (lf 581639) (lf 864785694911365164) (lf 581639) (lf 581639)) (node (lf 93696104703966975552176150) (lf 1117010363385856086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909905947) (lf 936831191234314262) (lf 52232909905947) (lf 52232909905947)) (lf 3424597)) (node (node (lf 116560313417874) (lf 100064014319670) (lf 116560313417874) (lf 116560313417874)) (node (lf 14161600707) (lf 137997836550152) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 972874282441310256) (lf 15504007367) (lf 15504007367)) (lf 98964502642699)) (node (node (lf 11208532131) (lf 116556688949306) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1130534359360454692) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 8486511165991677591580)) (node (node (lf 26941055131661) (lf 954873080621727816) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (lf 3522841) (lf 109958276907048))) (node (node (node (lf 42333143965709) (lf 8412535051706494795828) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 1035951066443415642) (lf 8120639543) (lf 8120639543)) (node (lf 69825364451415) (lf 882790193923817498) (lf 69825364451415) (lf 69825364451415)) (lf 3424613)) (node (node (lf 5973155863) (lf 954863182601158710) (lf 5973155863) (lf 5973155863)) (node (lf 125908377215173) (lf 1130512367516958732) (lf 125908377215173) (lf 125908377215173)) (node (lf 16644866248) (lf 909835981346619448) (lf 16644866248) (lf 16644866248)) (lf 112157702848523)) (node (node (lf 99517413499043) (lf 8456585274) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912724082885) (lf 1130511270018580522) (lf 114912724082885) (lf 114912724082885)) (lf 16712130777) (lf 94564040146984)) (node (node (lf 1062944631225090188) (lf 1035937873914544200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 7674584199774221926408) (lf 52232641470535) (lf 52232641470535)) (lf 3408169) (lf 1117009263874179112)))) (node (node (node (node (lf 548899) (lf 126450951569448) (lf 548899) (lf 548899)) (node (lf 91880723694654925561987088) (lf 1117004866230616140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348809) (lf 7674701293364533772296) (lf 53332287348809) (lf 53332287348809)) (lf 3408183)) (node (node (lf 3288473613) (lf 963869283820683316) (lf 3288473613) (lf 3288473613)) (node (lf 96111964126363120197550110) (lf 123153758896224) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 855774093315080228) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 1269906) (lf 1035927978309894198) (lf 1269906) (lf 1269906)) (node (lf 1035945575462789314) (lf 1130494776270176282) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129856716849) (lf 136347898544135)) (node (node (lf 126456052375714) (lf 1116998268757950528) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958087) (lf 1130511271360757822) (lf 1958087) (lf 1958087)) (lf 925761) (lf 864791188308672552))) (node (node (node (lf 1122437) (lf 7822239236948668891180) (lf 1122437) (lf 1122437)) (node (lf 819754100241744018) (lf 1008922873220038740) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136903762043093) (lf 738672804677025814) (lf 136903762043093) (lf 136903762043093)) (lf 3457353)) (node (node (lf 14161207443) (lf 1116991672091082804) (lf 14161207443) (lf 14161207443)) (node (lf 12953567408) (lf 8456634474) (lf 12953567408) (lf 12953567408)) (node (lf 15369789605) (lf 936839987327336486) (lf 15369789605) (lf 15369789605)) (lf 7516520459)) (node (node (lf 4228112407) (lf 1116998268757737530) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614601) (lf 138001997414432) (lf 114912455614601) (lf 114912455614601)) (lf 2023603) (lf 864776896402423836)) (node (node (lf 58827831894059) (lf 1116998268758130752) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1130534361910591562) (lf 1728595) (lf 1728595)) (lf 3326221) (lf 963875879145439272))) (node (node (node (lf 79791760605864921497911300) (lf 94565516918828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974220161190) (lf 9150593984532266614870) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558297154224209946) (lf 7969849206241004863510) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 7896071254737473241142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 1130514566271811592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 891817184522125368) (lf 16577781959) (lf 16577781959)) (lf 109955995090955)) (node (node (lf 11476983971) (lf 123151745499194) (lf 11476983971) (lf 11476983971)) (node (lf 12175256454401242972170) (lf 137999849816102) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 8523800663) (lf 8486529180390187106332)) (node (node (lf 1351106279510458380) (lf 9150548940839411433544) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 186922882998340) (lf 738665108095631368) (lf 186922882998340) (lf 186922882998340)) (lf 3440925) (lf 954875276826345512))) (node (node (node (lf 81000833945388945089052676) (lf 98964502691892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639541) (lf 125351842578522) (lf 8120639541) (lf 8120639541)) (node (lf 15101321431) (lf 7969903251635556663322) (lf 15101321431) (lf 15101321431)) (lf 3408231)) (node (node (lf 5973155849) (lf 954863184077553718) (lf 5973155849) (lf 5973155849)) (node (lf 125908377182341) (lf 1130534357749841932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 1071965570347876408) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1008923970718318603)) (node (node (lf 125906229502117) (lf 8412616123096857378880) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323589) (lf 1130525563669954602) (lf 130306155323589) (lf 130306155323589)) (lf 2007261) (lf 94565113888808)) (node (node (lf 4228259887) (lf 109959619412040) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 747672308692598792) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326251) (lf 117655261069352)))) (node (node (node (node (lf 1597573) (lf 136347495776296) (lf 1597573) (lf 1597573)) (node (lf 12886352044) (lf 963886875604074580) (lf 12886352044) (lf 12886352044)) (node (lf 8120901719) (lf 6125012663782550487052) (lf 8120901719) (lf 8120901719)) (lf 3473723)) (node (node (lf 5435957257) (lf 8412724202890844700724) (lf 5435957257) (lf 5435957257)) (node (lf 12886466742) (lf 1035953266137808996) (lf 12886466742) (lf 12886466742)) (node (lf 15369789635) (lf 972867685371543588) (lf 15369789635) (lf 15369789635)) (lf 3187075)) (node (node (lf 156132597514252) (lf 100064014762038) (lf 156132597514252) (lf 156132597514252)) (node (lf 40136939708425) (lf 1130512368456482842) (lf 40136939708425) (lf 40136939708425)) (lf 811091) (lf 918820090991149084)) (node (node (lf 31338833174565) (lf 1008911877164236864) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750395977) (lf 1130525565012131902) (lf 53331750395977) (lf 53331750395977)) (lf 3195139) (lf 1008906378532012072))) (node (node (node (lf 11074117765) (lf 94564040261676) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869924) (lf 116555749605460) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 123709622493385) (lf 972859988789952534) (lf 123709622493385) (lf 123709622493385)) (lf 3342667)) (node (node (lf 14295474323) (lf 963870381587251254) (lf 14295474323) (lf 14295474323)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 882798990016839722) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1026915279751708683)) (node (node (lf 6509830173) (lf 109958679560250) (lf 6509830173) (lf 6509830173)) (node (lf 14564270277) (lf 138004682096672) (lf 14564270277) (lf 14564270277)) (lf 1859795) (lf 864776898818342940)) (node (node (lf 90068884532267570048622602) (lf 918844282663174216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 1130534363252768862) (lf 6107586627) (lf 6107586627)) (lf 3260687) (lf 1035933474257109032))) (node (node (node (lf 13422895236) (lf 1026915281496997932) (lf 13422895236) (lf 13422895236)) (node (lf 9076653868811560468630) (lf 1035945569556414550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 7969876227838769135638) (lf 15101304989) (lf 15101304989)) (lf 3440987)) (node (node (lf 117659959222418) (lf 9150449851752004452406) (lf 117659959222418) (lf 117659959222418)) (node (lf 55531042054213) (lf 1130534357481406472) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 999903577189630008) (lf 15504023753) (lf 15504023753)) (lf 7516667915)) (node (node (lf 15235113123) (lf 8456454202) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1130514568285077542) (lf 13691871426) (lf 13691871426)) (lf 16712130791) (lf 1116978477548781596)) (node (node (lf 97318390292621) (lf 109959619231816) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916741) (lf 891787497707929608) (lf 14295916741) (lf 14295916741)) (lf 3277089) (lf 112157702848552))) (node (node (node (lf 112711552835717) (lf 8486367063997741006900) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639529) (lf 126452293746778) (lf 8120639529) (lf 8120639529)) (node (lf 53332690018337) (lf 107756703383584) (lf 53332690018337) (lf 53332690018337)) (lf 3441003)) (node (node (lf 50029725442067) (lf 963870383332311094) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670170696942895236) (lf 1130494776001740822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 1071971067906097208) (lf 15906480301) (lf 15906480301)) (lf 7516930059)) (node (node (lf 1026919682631049378) (lf 8265060184905422045248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707854109071898132676) (lf 1130512369932877872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735135) (lf 819754091852234792)) (node (node (lf 7449468971) (lf 963882476483821644) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 792708304966385672) (lf 119311441649815) (lf 119311441649815)) (lf 3457325) (lf 7516930088)))) (node (node (node (node (lf 106663500726404) (lf 136347898544168) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691421747) (lf 1026937269984641108) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 7453232280287582666764) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 1204243) (lf 9150611980239078457396) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1117018060370149476) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 7969930278730879074340) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 774704900767711243)) (node (node (lf 120956816408716) (lf 954868679756480570) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933703852101) (lf 1130534358689366042) (lf 48933703852101) (lf 48933703852101)) (lf 2023669) (lf 85770363011100)) (node (node (lf 31338833174537) (lf 9150611986836148224064) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396644407632368042000) (lf 1130534361507938372) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3514795) (lf 100064014286888))) (node (node (node (lf 13221798021) (lf 8265006130714777223212) (lf 13221798021) (lf 13221798021)) (node (lf 134152566751396) (lf 1008923970718351446) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008925627905638600) (lf 7969741119849947774998) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211601)) (node (node (lf 14295670941) (lf 1035927976698921014) (lf 14295670941) (lf 14295670941)) (node (lf 13624713411) (lf 1130494775062216712) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 882802288551723056) (lf 65428391780423) (lf 65428391780423)) (lf 954862082686615563)) (node (node (lf 1335331) (lf 112157300195386) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 1130512369127571492) (lf 119311039013001) (lf 119311039013001)) (lf 2040053) (lf 963856090620674076)) (node (node (lf 11544125602) (lf 8265096218100487585864) (lf 11544125602) (lf 11544125602)) (node (lf 14295916691) (lf 675614714654539784) (lf 14295916691) (lf 14295916691)) (lf 3277079) (lf 105561572507688))) (node (node (node (lf 221195) (lf 94566456623148) (lf 221195) (lf 221195)) (node (lf 4362543159) (lf 1117010363386036310) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 747682204297248794) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 3825475607) (lf 7822338321638029361206) (lf 3825475607) (lf 3825475607)) (node (lf 125907571876035) (lf 1130496974353940492) (lf 125907571876035) (lf 125907571876035)) (node (lf 16644882660) (lf 936856480001851448) (lf 16644882660) (lf 16644882660)) (lf 109958679560203)) (node (node (lf 55528357437477) (lf 126450951569466) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 1130534359494672422) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 1116978477951549468)) (node (node (lf 130304007577741) (lf 1026930673317609544) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804037) (lf 6125057697579801018376) (lf 14832804037) (lf 14832804037)) (lf 3211559) (lf 116554273030184))) (node (node (node (lf 112161729912964) (lf 900818889037381684) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814629402) (lf 8456634458) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025212113) (lf 118753161838624) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 50031738707987) (lf 100064014581814) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027664485213765386246) (lf 137998776074262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826572574823) (lf 7305793463174249873470) (lf 69826572574823) (lf 69826572574823)) (lf 125351842578443)) (node (node (lf 56628540153895) (lf 9150539929242110165056) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712331) (lf 1130534360165761072) (lf 1712331) (lf 1712331)) (lf 1040505) (lf 98962086723624)) (node (node (lf 1450033) (lf 8486511192379956658252) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 891787497708126216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309873) (lf 1035951066443415592))))) (node (node (node (node (node (lf 548869) (lf 125351842578472) (lf 548869) (lf 548869)) (node (lf 62125695672337) (lf 1035940072937799756) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106603593) (lf 1071931485487300616) (lf 48934106603593) (lf 48934106603593)) (lf 3506485)) (node (node (lf 9961448981879765155846) (lf 954862084565925940) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 69823350956087) (lf 1035951067114553440) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095056) (lf 747687701855387684) (lf 123709958095056) (lf 123709958095056)) (lf 3473779)) (node (node (lf 10470252690) (lf 1026920778115612726) (lf 10470252690) (lf 10470252690)) (node (lf 118210990497987) (lf 1130525562327777302) (lf 118210990497987) (lf 118210990497987)) (lf 1958118) (lf 8456585227)) (node (node (lf 127005875298467) (lf 1026926274868363328) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827019) (lf 138003205521464) (lf 1827019) (lf 1827019)) (lf 991329) (lf 1116991671687872552))) (node (node (node (lf 4630618117) (lf 810742499382820908) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 8412724220483030745172) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 972854491232010252) (lf 8120901705) (lf 8120901705)) (lf 3293511)) (node (node (lf 1728659) (lf 98964503085108) (lf 1728659) (lf 1728659)) (node (lf 35737953509409) (lf 126452293828710) (lf 35737953509409) (lf 35737953509409)) (node (lf 1603336999258325028) (lf 882796790993584166) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 112155286634507)) (node (node (lf 2080595991) (lf 1035933474257109050) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 16442130464) (lf 13490512069) (lf 13490512069)) (lf 2056439) (lf 819740901605031964)) (node (node (lf 10920724719606218129416) (lf 105560633327680) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15101206729) (lf 1130517869235929162) (lf 15101206729) (lf 15101206729)) (lf 3244301) (lf 900825483422728232))) (node (node (node (lf 1122313) (lf 954857685043019820) (lf 1122313) (lf 1122313)) (node (lf 105015642841239) (lf 117656200626262) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 972859988790149142) (lf 52232909840411) (lf 52232909840411)) (lf 3473749)) (node (node (lf 116560313335940) (lf 7379562420672666271798) (lf 116560313335940) (lf 116560313335940)) (node (lf 15235342531) (lf 1130507969201946632) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 999895880608186416) (lf 15504007335) (lf 15504007335)) (lf 100059450884107)) (node (node (lf 11476967587) (lf 117653784674362) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1130496976098770982) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495) (lf 1008892085954936860)) (node (node (lf 24741897609229) (lf 963880277460566088) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522516036) (lf 7969669054559328321544) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195163) (lf 109958679560232))) (node (node (node (lf 42333143932933) (lf 819754095744565300) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362543157) (lf 123152416637018) (lf 4362543157) (lf 4362543157)) (node (lf 12913153249393756520478) (lf 891797393312776218) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3457381)) (node (node (lf 3825475593) (lf 8412670160794827784246) (lf 3825475593) (lf 3825475593)) (node (lf 125907571875973) (lf 1130514566540247052) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 936857579513495608) (lf 61030076604459) (lf 61030076604459)) (lf 112158642372619)) (node (node (lf 125905692565667) (lf 136347495825466) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 1130512369530224682) (lf 114912724082829) (lf 114912724082829)) (lf 136905708437720) (lf 1008900880973791272)) (node (node (lf 1062946280693858444) (lf 109958679838792) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 7969732104954111623176) (lf 52232641372183) (lf 52232641372183)) (lf 3457321) (lf 116556688949288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126451354222632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494582086001678942224) (lf 963886874530332756) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288983) (lf 7969849198544423469064) (lf 6510288983) (lf 6510288983)) (lf 3424567)) (node (node (lf 5435957261) (lf 1008905279020679220) (lf 5435957261) (lf 5435957261)) (node (lf 96114251527134608856825886) (lf 1117015860944175200) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 882795691481956388) (lf 7181475939) (lf 7181475939)) (lf 3449251)) (node (node (lf 1286173) (lf 100063075188790) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1130496975293464602) (lf 1646665) (lf 1646665)) (lf 7583965233) (lf 136347898544139)) (node (node (lf 15436529831) (lf 105561572720704) (lf 15436529831) (lf 15436529831)) (node (lf 1958111) (lf 1130512370872401982) (lf 1958111) (lf 1958111)) (lf 794689) (lf 900819985864507432))) (node (node (node (lf 11074084997) (lf 819749697698054188) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 9150611997831264501844) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 82467130441750) (lf 123709622509769) (lf 123709622509769)) (lf 3162443)) (node (node (lf 12013756563) (lf 900819985864540214) (lf 12013756563) (lf 12013756563)) (node (lf 12953567408) (lf 136347898544234) (lf 12953567408) (lf 12953567408)) (node (lf 15906676933) (lf 972868784883171366) (lf 15906676933) (lf 15906676933)) (lf 8456044555)) (node (node (lf 6375596055) (lf 105561572507706) (lf 6375596055) (lf 6375596055)) (node (lf 14564270279) (lf 138002265882656) (lf 14564270279) (lf 14564270279)) (lf 2056419) (lf 8486367050803601473564)) (node (node (lf 58827831861283) (lf 105561572900928) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 1130525566220091472) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 105559156588584))) (node (node (node (lf 1122436) (lf 8412724198492798189612) (lf 1122436) (lf 1122436)) (node (lf 1107989974220161174) (lf 1008923972731666518) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558295504352788506) (lf 8191210135125922136086) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408215)) (node (node (lf 118209782145171) (lf 8412580088802280210486) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 1130517864806744072) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 909831583300042808) (lf 15503777959) (lf 15503777959)) (lf 116553870163979)) (node (node (lf 12013854883) (lf 126450683035706) (lf 12013854883) (lf 12013854883)) (node (lf 12175328519691929477130) (lf 1130507971215212582) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 7986798679) (lf 1035913683316555804)) (node (node (lf 1351104630041640972) (lf 963880279876485192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564368595) (lf 74770549047304) (lf 14564368595) (lf 14564368595)) (lf 3490077) (lf 112156226453544))) (node (node (node (lf 81000834017446539126980612) (lf 864790090541957172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362543145) (lf 125352782102618) (lf 4362543145) (lf 4362543145)) (node (lf 15034212566) (lf 90163711868960) (lf 15034212566) (lf 15034212566)) (lf 3457383)) (node (node (lf 1261056277933637640) (lf 954863185017077814) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8412670172896167502018) (lf 1130488178931875862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 936859778536783928) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 117656200593419)) (node (node (lf 125905692565637) (lf 900825485704495168) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 1130534359763107882) (lf 114912724033677) (lf 114912724033677)) (lf 1941725) (lf 94565516541992)) (node (node (lf 7449485359) (lf 1117002667207360584) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (lf 3375405) (lf 1117010363385823272)))) (node (node (node (node (lf 1335443) (lf 8456585256) (lf 1335443) (lf 1335443)) (node (lf 1450156) (lf 963886876006727764) (lf 1450156) (lf 1450156)) (node (lf 53332287332425) (lf 7969687071156861091852) (lf 53332287332425) (lf 53332287332425)) (lf 3522875)) (node (node (lf 3288604689) (lf 1008905280094470196) (lf 3288604689) (lf 3288604689)) (node (lf 1573055) (lf 1035953267077333092) (lf 1573055) (lf 1573055)) (node (lf 15369789603) (lf 999889283538419748) (lf 15369789603) (lf 15369789603)) (lf 3219847)) (node (node (lf 156132798865420) (lf 1116992771602710582) (lf 156132798865420) (lf 156132798865420)) (node (lf 48933703852103) (lf 1130514567479771162) (lf 48933703852103) (lf 48933703852103)) (lf 811059) (lf 85767947091996)) (node (node (lf 22542605918217) (lf 9150593972437638709312) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 1130534361105285182) (lf 62127843418185) (lf 62127843418185)) (lf 3252619) (lf 1026920777309929512))) (node (node (node (lf 13221601413) (lf 94566456180780) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 1117009263874408532) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930389) (lf 999881586956828694) (lf 136904298930389) (lf 136904298930389)) (lf 3375437)) (node (node (lf 14295670931) (lf 100061598400566) (lf 14295670931) (lf 14295670931)) (node (lf 5033730115) (lf 1130488177992351752) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 891806189405798442) (lf 1892455) (lf 1892455)) (lf 94565113888779)) (node (node (lf 53330676293661) (lf 109959619084346) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502109321) (lf 1130494776941264932) (lf 119310502109321) (lf 119310502109321)) (lf 1859763) (lf 918820093004709916)) (node (node (lf 90068884532267569981440010) (lf 9150503904843137646664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 630578718380752904) (lf 6107586579) (lf 6107586579)) (lf 3293455) (lf 105560230330408))) (node (node (node (lf 1638537) (lf 1035922479812231212) (lf 1638537) (lf 1638537)) (node (lf 31339772813353) (lf 1035945570495938646) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 7674737329858134196246) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 14362787991) (lf 864791192469504054) (lf 14362787991) (lf 14362787991)) (node (lf 55531042086981) (lf 137998104789004) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999689) (lf 1071961172301299768) (lf 16711999689) (lf 16711999689)) (lf 105560632983563)) (node (node (lf 8338730055520019054755) (lf 123152819290170) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 85770363551772)) (node (node (lf 95119232770189) (lf 1008916275210747976) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 936823494652723208) (lf 121510599237829) (lf 121510599237829)) (lf 3326241) (lf 1117004865827602472))) (node (node (node (lf 112711552966797) (lf 864790092018352180) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115739) (lf 7517061210) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338129) (lf 108856349229088) (lf 6510338129) (lf 6510338129)) (lf 3457387)) (node (node (lf 50031738724379) (lf 963870384271835190) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172896167501956) (lf 1130496975025029142) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307430383788) (lf 999917870841004088) (lf 130307430383788) (lf 130307430383788)) (lf 123152819290123)) (node (node (lf 1026915284114751620) (lf 9150503900445091135552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 1130514568956166192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735103) (lf 864790088797028392)) (node (node (lf 4228243495) (lf 1008918473160212556) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 7969786148149640167432) (lf 135804250415255) (lf 135804250415255)) (lf 3506477) (lf 136347495645224)))) (node (node (node (node (lf 872488965) (lf 7084360466799689891884) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 1035944469373599828) (lf 3959857203) (lf 3959857203)) (node (lf 5973385289) (lf 792710503989641228) (lf 5973385289) (lf 5973385289)) (lf 3162439)) (node (node (lf 1812127763) (lf 1026919679543509044) (lf 1812127763) (lf 1812127763)) (node (lf 35738356228145) (lf 126451354255462) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 765703199876530214) (lf 1876069) (lf 1876069)) (lf 85765799510027)) (node (node (lf 2214846491) (lf 963875879145439290) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 137999715434528) (lf 44535120437257) (lf 44535120437257)) (lf 2056437) (lf 7084324429206577840156)) (node (node (lf 31339370061861) (lf 1026926276613275712) (lf 31339370061861) (lf 31339370061861)) (node (lf 12396716465226405969936) (lf 1130514570432561222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3178761) (lf 105557411708968))) (node (node (node (lf 73735) (lf 8412580083304722071596) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 1026938369496268886) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530504) (lf 855766396733685782) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342673)) (node (node (lf 14295670917) (lf 100062672142390) (lf 14295670917) (lf 14295670917)) (node (lf 14161584323) (lf 1130496974085505032) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 891809487940681776) (lf 61029808136231) (lf 61029808136231)) (lf 963869282075574283)) (node (node (lf 2617548835) (lf 112157702848570) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 1130514568150859812) (lf 14027399305) (lf 14027399305)) (lf 2007269) (lf 1008892084881145884)) (node (node (lf 1400994) (lf 954873079279550536) (lf 1400994) (lf 1400994)) (node (lf 14430134467) (lf 7010438362724686807048) (lf 14430134467) (lf 14430134467)) (lf 3326231) (lf 918844280247222312))) (node (node (node (lf 352267) (lf 1116987274044571692) (lf 352267) (lf 352267)) (node (lf 66524816023607) (lf 117656200806486) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690034775) (lf 8781415875692177211418) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 5972959255) (lf 918834385582129206) (lf 5972959255) (lf 5972959255)) (node (lf 125908377182403) (lf 1130500272888872972) (lf 125908377182403) (lf 125908377182403)) (node (lf 15436906696) (lf 972885277557686328) (lf 15436906696) (lf 15436906696)) (lf 963882476215304203)) (node (node (lf 55528894308389) (lf 126451354222650) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 1130500274902138922) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871) (lf 864785690750451752)) (node (node (lf 130303739076749) (lf 1026930674659786824) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 6493992579054663139336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227943) (lf 1026937269984591912))) (node (node (node (lf 112161730035853) (lf 900818889976905780) (lf 112161730035853) (lf 112161730035853)) (node (lf 1414162721943142426) (lf 136347898544218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179345) (lf 122052099375136) (lf 123710025179345) (lf 123710025179345)) (lf 3309935)) (node (node (lf 85231410240267290920763402) (lf 8486511180285328752694) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736542807803314182) (lf 1130507970141470742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324327) (lf 7674728344649111994430) (lf 69826438324327) (lf 69826438324327)) (lf 125352782102539)) (node (node (lf 88858040197222780681601030) (lf 954868682575216704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712327) (lf 138001460478008) (lf 1712327) (lf 1712327)) (lf 1040497) (lf 1008905279020367912)) (node (node (lf 35737416605737) (lf 1008918474234003532) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 909801896486043656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375413) (lf 123152819290152))))) (node (node (node (node (node (lf 286739) (lf 1117018059967332392) (lf 286739) (lf 286739)) (node (lf 62126769446953) (lf 1117004865827897420) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 7231979435594699227144) (lf 66526426882133) (lf 66526426882133)) (lf 3522869)) (node (node (lf 1140957193) (lf 954862085505450036) (lf 1140957193) (lf 1140957193)) (node (lf 69823216705591) (lf 1035951068054077536) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062288) (lf 8191102056431446442020) (lf 123709958062288) (lf 123709958062288)) (lf 3252619)) (node (node (lf 1278107) (lf 1026920779055136822) (lf 1278107) (lf 1278107)) (node (lf 127008023060679) (lf 1130534358420930582) (lf 127008023060679) (lf 127008023060679)) (lf 7584211025) (lf 136347495825419)) (node (node (lf 12215181474) (lf 105560230543424) (lf 12215181474) (lf 12215181474)) (node (lf 1958091) (lf 138003608223800) (lf 1958091) (lf 1958091)) (lf 991297) (lf 98964502642728))) (node (node (node (lf 4630814725) (lf 819749694074175532) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 1008922872280514644) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 7010456384819777716246) (lf 123709622509781) (lf 123709622509781)) (lf 3342663)) (node (node (lf 10403111059) (lf 1116991671688364084) (lf 10403111059) (lf 10403111059)) (node (lf 12953567408) (lf 1117019159881777254) (lf 12953567408) (lf 12953567408)) (node (lf 195719848296484) (lf 891803990382542886) (lf 195719848296484) (lf 195719848296484)) (lf 123151745089547)) (node (node (lf 4228112411) (lf 105560230330426) (lf 4228112411) (lf 4228112411)) (node (lf 110514274869385) (lf 16844783648) (lf 110514274869385) (lf 110514274869385)) (lf 2023651) (lf 918820090991296540)) (node (node (lf 1400875) (lf 1116998268758081600) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 1130522267282505802) (lf 123709085556937) (lf 123709085556937)) (lf 3260685) (lf 918839882200645672))) (node (node (node (lf 2751602697) (lf 963864885774172204) (lf 2751602697) (lf 2751602697)) (node (lf 105015642742935) (lf 8412724221582542372950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 999881586957025302) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490133)) (node (node (lf 116560313417860) (lf 7527136373262611120182) (lf 116560313417860) (lf 116560313417860)) (node (lf 14161633475) (lf 1130511267736879112) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 1071953475719856176) (lf 16040911047) (lf 16040911047)) (lf 1008906378532012043)) (node (node (lf 12013838499) (lf 1008923970718318650) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1130500274633703462) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 9150593952646429409308)) (node (node (lf 26941055082509) (lf 8265105225299742343240) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922882998354) (lf 8191029983444245594120) (lf 186922882998354) (lf 186922882998354)) (lf 3277083) (lf 1117002666804314152))) (node (node (node (lf 42334217805837) (lf 819754096684089396) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639465) (lf 123152819290202) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932669026334) (lf 936833390257569818) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3506533)) (node (node (lf 5972959241) (lf 8486457137089800208438) (lf 5972959241) (lf 5972959241)) (node (lf 125908377247941) (lf 1130517865075179532) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 972886377069330488) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116555749425163)) (node (node (lf 125906229436579) (lf 8456634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 1130514568553513002) (lf 112713566560397) (lf 112713566560397)) (lf 2056429) (lf 1026915279751708712)) (node (node (lf 3288719403) (lf 109959619362888) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 8191093033839028895752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195179) (lf 117653784674344)))) (node (node (node (node (lf 1204357) (lf 126452293746728) (lf 1204357) (lf 1204357)) (node (lf 91882494649641645491191824) (lf 8265105231896812109908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882121) (lf 7969885227341442498568) (lf 66526426882121) (lf 66526426882121)) (lf 3359035)) (node (node (lf 2214731785) (lf 98963563429940) (lf 2214731785) (lf 2214731785)) (node (lf 96114251527134608588390430) (lf 123153758945376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 891802890870915108) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 18143888236557) (lf 100064014712886) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453701) (lf 137999044509722) (lf 44535120453701) (lf 44535120453701)) (lf 974931) (lf 85765799608348)) (node (node (lf 126456052375714) (lf 8412724209487914467392) (lf 126456052375714) (lf 126456052375714)) (node (lf 1071978771065159878) (lf 1130514569895690302) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3162371) (lf 954863182198259752))) (node (node (node (lf 13221568645) (lf 819749698637578284) (lf 13221568645) (lf 13221568645)) (node (lf 1387139475112869924) (lf 1035944470044786772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136904298930391) (lf 855766396733489174) (lf 136904298930391) (lf 136904298930391)) (lf 3195211)) (node (node (lf 14161240211) (lf 918834384642457654) (lf 14161240211) (lf 14161240211)) (node (lf 1581232) (lf 136347898544240) (lf 1581232) (lf 1581232)) (node (lf 15906676901) (lf 999890383050047526) (lf 15906676901) (lf 15906676901)) (lf 918828887084204043)) (node (node (lf 6375858207) (lf 918844280247222330) (lf 6375858207) (lf 6375858207)) (node (lf 13490512009) (lf 138002668584992) (lf 13490512009) (lf 13490512009)) (lf 2056403) (lf 864776897878818844)) (node (node (lf 90067113590792198824411146) (lf 1116998269160849472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1130534362313244752) (lf 6107603027) (lf 6107603027)) (lf 3211535) (lf 1008911876090232872))) (node (node (node (lf 13422895236) (lf 8486529189186280128556) (lf 13422895236) (lf 13422895236)) (node (lf 1107986125593821334) (lf 1026938370301657174) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 7305793441184017317910) (lf 15101305045) (lf 15101305045)) (lf 3424599)) (node (node (lf 12215050386) (lf 8486367065097252634678) (lf 12215050386) (lf 12215050386)) (node (lf 46734412161093) (lf 1130522262853320712) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 936853181466918968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 117653516009483)) (node (node (lf 15235080355) (lf 7114276922) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519691862294538) (lf 1130511269750145062) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986798647) (lf 1035913683719208988)) (node (node (lf 1351106279510409228) (lf 1008916274136957000) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510330785989) (lf 855758700152094728) (lf 121510330785989) (lf 121510330785989)) (lf 3522845) (lf 1008918473160097832))) (node (node (node (lf 81000834017453136398098442) (lf 8265006135112823734324) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 66524816023593) (lf 126450951569498) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 91263223513120) (lf 1843297) (lf 1843297)) (lf 3359083)) (node (node (lf 1261056277933719560) (lf 963870381855916086) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 7822338331541218279556) (lf 137998775877654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676941) (lf 972891874627551288) (lf 15906676941) (lf 15906676941)) (lf 123151745499147)) (node (node (lf 125906229436549) (lf 900825486107148352) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 138000520904752) (lf 121510062301325) (lf 121510062301325)) (lf 137455329968348) (lf 1116987273641295912)) (node (node (lf 3154468903) (lf 7896161338824648720460) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 8191102041038283653128) (lf 122610110881991) (lf 122610110881991)) (lf 3391789) (lf 117656200593448)))) (node (node (node (node (lf 1597587) (lf 136347495825448) (lf 1597587) (lf 1597587)) (node (lf 1573041) (lf 9150548947436481200212) (lf 1573041) (lf 1573041)) (node (lf 66526963769429) (lf 76969572302860) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 5436088337) (lf 1008905281033994292) (lf 5436088337) (lf 5436088337)) (node (lf 12886466742) (lf 1117018059967430756) (lf 12886466742) (lf 12886466742)) (node (lf 15504007363) (lf 7674737337554715590692) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 10537361549) (lf 900825483422728250) (lf 10537361549) (lf 10537361549)) (node (lf 44535120453641) (lf 1130517866014703642) (lf 44535120453641) (lf 44535120453641)) (lf 679987) (lf 1008892084880736284)) (node (node (lf 31339370061863) (lf 1008911878103760960) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192781) (lf 1130512371275055172) (lf 62128917192781) (lf 62128917192781)) (lf 3318163) (lf 100063074762792))) (node (node (node (lf 1351813) (lf 7896071249239915102252) (lf 1351813) (lf 1351813)) (node (lf 169328549208100) (lf 116556689178708) (lf 169328549208100) (lf 169328549208100)) (node (lf 136903762026697) (lf 738672806019235862) (lf 136903762026697) (lf 136903762026697)) (lf 3490125)) (node (node (lf 12147990661) (lf 1008906378532044854) (lf 12147990661) (lf 12147990661)) (node (lf 5033746499) (lf 137997836353544) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 972870983906426922) (lf 61029808365639) (lf 61029808365639)) (lf 94565516541963)) (node (node (lf 6510092321) (lf 112156226453562) (lf 6510092321) (lf 6510092321)) (node (lf 13490495625) (lf 1130500274499485732) (lf 13490495625) (lf 13490495625)) (lf 1728691) (lf 963856088204754972)) (node (node (lf 11544125602) (lf 918844283602698312) (lf 11544125602) (lf 11544125602)) (node (lf 14430150867) (lf 675614713043927048) (lf 14430150867) (lf 14430150867)) (lf 3326223) (lf 105560632983592))) (node (node (node (lf 13422895236) (lf 1035922480751755308) (lf 13422895236) (lf 13422895236)) (node (lf 3825655861) (lf 117655261233238) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 7969885235038023893014) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 117659959222418) (lf 900819988549009462) (lf 117659959222418) (lf 117659959222418)) (node (lf 112713432342723) (lf 1130493675819008012) (lf 112713432342723) (lf 112713432342723)) (node (lf 16711983305) (lf 891820483057057848) (lf 16711983305) (lf 16711983305)) (lf 105561572507659)) (node (node (lf 1351717) (lf 123153758814266) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1130522264866586662) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 1116978477548830748)) (node (node (lf 97318390243469) (lf 9150593976835685220424) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836821) (lf 972852292208558088) (lf 14832836821) (lf 14832836821)) (lf 3178789) (lf 112158642372648))) (node (node (node (lf 94568470126724) (lf 9150449850652492824628) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576050203) (lf 8456585306) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 111055640920096) (lf 53332689952801) (lf 53332689952801)) (lf 3506539)) (node (node (lf 50029859659795) (lf 1008906378532306998) (lf 50029859659795) (lf 50029859659795)) (node (lf 1630279) (lf 1130500273559961622) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 1071975465952673848) (lf 62129856929895) (lf 62129856929895)) (lf 1117015860944044043)) (node (node (lf 1026919682161262724) (lf 8412670166292385923136) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 1130517867491098672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523604031) (lf 900818886352863272)) (node (node (lf 7449468967) (lf 112157702963276) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 855758700152291336) (lf 118211661586583) (lf 118211661586583)) (lf 3522861) (lf 8456454184)))) (node (node (node (node (lf 2483101701) (lf 7822230229749414133804) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 116555749474388) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 855760899175546892) (lf 8120901717) (lf 8120901717)) (lf 3211591)) (node (node (lf 1237139) (lf 1035926877858742324) (lf 1237139) (lf 1237139)) (node (lf 35738356162593) (lf 1117019159479009382) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 792724797640802342) (lf 195719848542276) (lf 195719848542276)) (lf 918820090991050763)) (node (node (lf 2214846487) (lf 105559156588602) (lf 2214846487) (lf 2214846487)) (node (lf 48933166948361) (lf 137999849668640) (lf 48933166948361) (lf 48933166948361)) (lf 2007267) (lf 8264916049926136627228)) (node (node (lf 26940786647049) (lf 1035933474525855808) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078755344) (lf 1130517868967493702) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3227913) (lf 6040272936))) (node (node (node (lf 188423) (lf 8486367059599694495788) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 117654858448982) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570696) (lf 882787994900561942) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375445)) (node (node (lf 98966516678788) (lf 100063074795574) (lf 98966516678788) (lf 98966516678788)) (node (lf 15235326147) (lf 1130500272620437512) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 909823886718599216) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 98962086723595)) (node (node (lf 2885984291) (lf 112158642372666) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 1130517866685792292) (lf 14564270217) (lf 14564270217)) (lf 2007253) (lf 85769021243420)) (node (node (lf 1417261) (lf 954873079682203720) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7231799291609604079624) (lf 14430134419) (lf 14430134419)) (lf 3408153) (lf 954873077803057192))) (node (node (node (lf 614411) (lf 7379517383576880857140) (lf 614411) (lf 614411)) (node (lf 3825655849) (lf 1117010363788755030) (lf 3825655849) (lf 3825655849)) (node (lf 69825498701915) (lf 792718200571035674) (lf 69825498701915) (lf 69825498701915)) (lf 3514795)) (node (node (lf 3825393673) (lf 8265060179407863906358) (lf 3825393673) (lf 3825393673)) (node (lf 117111747322053) (lf 137998104985612) (lf 117111747322053) (lf 117111747322053)) (node (lf 136354878750920) (lf 999906875724562488) (lf 136354878750920) (lf 136354878750920)) (lf 1026932871938015243)) (node (node (lf 55528894341157) (lf 126452293746746) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 138000118251562) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2039929) (lf 918828887084204072)) (node (node (lf 1062946280693907620) (lf 1035937872572366920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 738665109437841416) (lf 1761367) (lf 1761367)) (lf 3309863) (lf 116555346772008))) (node (node (node (lf 918828892453707908) (lf 918833286070501428) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564735) (lf 1026943867859796064) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 130849266139168) (lf 123709890961617) (lf 123709890961617)) (lf 3342703)) (node (node (lf 85232590831888008332066826) (lf 1008906379606097974) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821732469624815622) (lf 1130512368188047382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324271) (lf 7674737351848366751806) (lf 69826438324271) (lf 69826438324271)) (lf 126451354222603)) (node (node (lf 88859811084653856798556166) (lf 963875880890449984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827025) (lf 138001997414456) (lf 1827025) (lf 1827025)) (lf 1040481) (lf 1026919677798285352)) (node (node (lf 26941055115281) (lf 8486529206778466173004) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798001593970114710) (lf 936823494652919816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797) (lf 123153758814248))))))
set_option maxRecDepth 524288 in
private def p23373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c02720cae515d611141a7c4e5069d38fe2bc84450e81387e0f88e1e9c7b13942ba8962869307c413b80090016040c1a481b49b4b00f46d24e3b87ca362a71cc29f04ee20c271bce2103d62d8271ac10f08ee1c5a719ce3303ee07e45a64e3396b607d45ca4e31853e2632717cb6116ce15e42228a72854715e413b82a3051938b6272894e82f305e40bf4db189ca36c26e9cdd30369384670880848f130a0c3c44e2b828209dc0df81ae9c530a0414289529c4f09dc1454e2587be11bc2364e2396da37fc5a14e2183e2079c5b84e1f83f22db270ec0d91659386e25a81889c3311dc1d0428f851e385e14d82169c2b03645984e138bf60602708c5b31bdb19ec30b4b1d964237fc58e4d77853606fc1094b8997122c9a6bac00d010a35d42c94b89807a03640738afb1bda2e1404f811d01a20f7c1f98b7f010a16c43438621060212d425e850517112cde59b8d7716b9383e04f8e0c9c17382c58d4dff828a37fa706c3f101a1382e13b8b6c9c1305140f04e078c32189a702c1d3037136ae6d580849c0716bc0424e0196ba09dc5b84dff83a206ea54cc57b153137f613b81ae9bf71174541460f8c1e02126fcc295049937de55a8b0f01ca2c226fac1d7042917a631e85ab8c3216aa2d4c5e90cba16a26f9c1d71b5d37c60a581bc9bdf2c142bc8b068bcb180c34085e48c1f19ec2d9427b843a09ec30786990bfa08c2451c57d1145378e6f18aac9bd716d40424aed95da359c5844aed9bd637bc0728aed1ac635c455a4def9bd637b2576cd6715d937b657d8d63161d190634b86409bd7036c6b38b0e9bd308741184de7843a09ea6f2cd711589378e2c18aaa9bc308741174ddf8142045c0844ddd83f63542685cd0b1569376e26485049b1b079c0f48b449b0300fc5b58b651b1a04b46c04dd9856e00326e6cdcd164136d66da8aed023a2bba6ebcb21023a047c5868d6315e937560d88dd3810a35d42f34d27805a349a195c32b00a9374606c8b0095ff036457f4dcf96ce0e0c5b24dcd81b22bd26e5c1b9037a06fc09d8d7c9b93050425e81829b8f01046b28181097a2d926e2c0851b8717ec6b24dc18322066455c459f8d0e167a6dfcacb07062b226dec02b1a4d362e01f80851b16032a6ddc099010936e634c860e9b070dec6c14db7812a024455b4db5823e04945844db396a612f45ce4d5d8d2a168a106cd5d041936c62b98a769b5f00cc03b45db80ba01040a08d970362176c6d6c6950bcd17ee2fd85dc9b5716b434985a09b2b00a403b4d8792be13e44ad45d994e2257407a874e8b6f00ac02745978b6e365c2ef85910b2e2b2c3128d948b6f2c2c5a984e5056e256c53782fd01f2166631380850b3216da2c8c5d90bbe16442cb859d0c4a361a2cac5951b5316c40424da79b0607b46c28b0d16ca2da455e850b14e2257407c8da5810a16b42d885910b2a16743108d879b0e012a6d1c08505fa16c46d0c6870c41367e0ea81b89b3b177c32e86249b3701040218b50953b01740f68d9b0a162a74538895d035208342fc85910b5a17640428d9701f22c2a6cdcb55173e365c2ef85970c4a0bf415b83851749366609d81bc9b2f05040bf4d95856e0bf26c9c2b707ca0c0a6c8c0150379363e020817d1aca04ec0de8b5c9b1b026c04e810b161934460168d10841f026410749a5935a269427e89a09b1716e42fdc6870b61083e042850b0b6a083c2cb85fa9b1304940948b049b0f001417e4d8580b601745864d83813202445664d8187ca032a2e3c67b0b8d35fe1fc80d09afb07a402080851abe16c414d85950526177411e817c9a43082c690817c9af700dc0264d7983ca35de0a281bc86cb0d541c1836706ca2e8c5cd8baf05660c3c6bb8385176535de0218129010a16b42d885910b2a18e4310839b08ba0bea6bac6950b5d35ce5998b8901ca2b4c6b8c02b009935b66b685b49adf027c0674d6d82fa35ae2cb85de9ad300a402646718d2e19c26b3c0a1021505e62ef80850b2e16d20b9c173002205e26b2c14102f9358e053810a9ac302646afc20b1abb17e46adc5910b5a02126accba307062eaa6abc143030d35561ec80c49aa7050c0c44d51855e0a5228ec5670a5a1474016802f0965353e6a58d4c866300bc1984d4d90ba15f442c4d4b8af6160c42d4d498a7e0b7c22a83dc9a7734ec30745658a7e10ac2b2414d829a053c29c4d4781ea04426a2c68b0bff1a5c2ff43e78a9a0be41f34d438aae350629d85649a7f052400d4851840e214269ec03302e9182634c86089a771a642fe4d39875e0f1a120c0c90481190e2e585c18d1a190a2cdc59b0b8134de31f86518d32194269ac453023534ce31f864b8d32192a697cd2f0a7134c62e586018d1a1802697c015002e126a696c551081a03241f44d2b880a0eb41e24d29801e005c1774d27867e014a692c239014602fa691c0bf002a05da690c5d90d2617e22ddc67b0b75347e26184cb0a7105260a381490a7134761c28ad09a370cec0274d1988a20dd268bc5270a660fea68ac09f0181344e22883789a230cf40284d0f89e615ba686c4e309ba154c2b24337866e0142685cacb088a2b42198c331009d05be0b781670035342622c856e9a0f1a2c330c6970cc11486297852109e611442b74d05868e1132681c3b90776006a680c14b031d09be22e83b1088d097612e826f0f2d) (q (ReplayFast.packedGroup 6 0x16c434386210b5a1a4c31c838317462ebc1b284b69c2f023c0498dcd86f62cba6e3cb2b090a39aa6e2c38306ca1d36595868581ca2dfa221c44308ee2caa2eccb1f01ca2d2a2cac23d0531110e5c68295053604e45954365807a0c5c231845f05f60e6c158835506a501be0378365073f37c45b08299048e37321b2c59501ee35cc15180f10ad20d940de814506f60e7c0f681f7168e2cd45aa8e0516962b64242811b163e068471a439f837a00641a9835506f605140dc81bf0a4a0e0c29684cf0252016c01e80850b5a1a4c2d086391cea38741b380750886117c34285d9073e2d5425e8b9e8d0b13e427d8d8701ea1d322cac06f05460e0c07b812900b600f45b68b4516c207dc1b285950bba07dc14c823d1b8e066c5af44438ad2159c1bc80751cee39ca010c03d16b62e8c5bd8b9b03320084189804a80df0a8c07b836500de37c4729837b0886111413acdf116d2016c094803d1c3e02142d9867b0c2e2db42bc8275097639c45ae44bb9be2387c25bce17051909d66f88b6900b604a401e8e1f010a16d432e867d0b6619ec30b8b6d0af209d46e284b5096e12ec28c86850d0219d472d8b5d0a1613b45554e5b831a08f41474dc58a0e140a1b2c091010e024c72d837b16ee3814573406f81ee09fc719852505460e0c29684cf0252016c01e80850b5a1a4c2d083650af237140dc81bd003205141a9837b00de39de07a896312be13dc4b34e75803a01b2037c355037e00f404285ad0d261684292852d099e01bc70e80751ce71d643aa84f70ea138765738ad915c62b5c18b84bd032a36926e2c57901ee016c094827f1c6600f404285b50cba19f47298b45097a140c2838e5a86cb016c5b681b9037a06fc00c814506a62d0c1aa8365003e01b45754ae585420a32151c0f7088a2eac5728b6703e604a402d803d054602140478b2c854703dc2228bab15ca2d9c0f985b10d0e17741518dc5171d0a8e2d9867b0c2e2eac0f9812905452b962228e1d0122021c5ba8e0515c939b65d582770af239b2738c50b12cd39b65d28569090a2cb4735c47712ad371614c823d1cc62d4c1238dc49cc700f46b28e4583362e02151c2a31659387607b8445175604a402d803d1be206f45a98015027605140fb8b3d010a06542d886870bba05f411e80cf0532395c11f8b8e81ef0e1c1c080f68b1f00f415b858e8e1f00f42c7c31705f903de3878ba9175a024c01e838b17420adc18b8e4517260a6411e80f716d6163c0418d89048e2e1c5ac819b0e2735946ec85908b1f0a6418b870f17520adc01e8e1d0126016c01e86210d0e16c404281ef16b2091c59880d91cad03de14c823d175a024c02d803d1be206f45ac813b028a2d040ca801f00961674349858f001a03dc07987129c8b1c3c1c58ba1062e0adc049805b007a049c6be8b6b03e202142d886870c42387617e8dd9896a14126bec03d1be206f45ac814503ea398c5a0459f8b3e02124a3c19902f11c3e1c08d7d1bb21c3c222812900b615a4292852f07160e1c5ce8e6b07fe395c72283e508be12144a3470f888a04a402d80f10ad20e1c5c78ba516ce024c6f881bd16a6051459e81951b962dd47028ae5165a046c087870e9bb30e041c38dd903e239b422281291afa016c01e8e57174a027404980850b5a16bc2d886930d2a1a1c31c85c50bce188407e8ba501260e2c5ce83171c3638740d74e6d870239b2737cae503c238e60e18e389cdb35f46ec81f1070e016c2228ba5012604a401e80850b621a1c31085af0d2a179c2e285ad0d2618e41c58b9d062e386c0d78e1d01fa026c00482fb1cd30f7c0684e1b807a04ec005814105fa386c5a94e1d821a15a42b381bf1c3a01dc03e803506e538765d285690ace0dd45728067127e117c1cd4dd9888a04a402d83871cca39a26becd7d1c2a0e1c2228d7d1b8b387472b4d7d81f603d407c8d7d1bb22e4c14c824716b20e045c3819b053208f401e8bad01261c4c1c38ba88e27016c3898b6b03de3712389cbad0686016c07885690ace372c5bc8e0515d20dd408d83590e25376602d827716d637c41c381bd16b22ea409d814503ea2d0400f8dd91ccf0e045d64dd9807a024c04285af0d2a0e2c2c98dd9174135f61c080f901ea11147338d7d00b60e1c735c03d171e2e940498299170208f41238b5303de35b60a0819b1ada02126bec381070e016c07885690ace2d9c5c78ba51be206e404981bd16a606fc5c0813b033635f45ba8e0502360dd438c84850e2e0e5c3894e67888a399c1c38e6987162e72733c27701f20e04222805b070e399601e8b2d16ce2e940478df1037a0c5c5a9814503ea2cf4731c085032a007c2cfc5b10b3e012a730cbb307ca2c1a72fc37b175939761bd8bae9cb72dac5b4844506f62d9a72ccb931b622e3a71ec2771c79395e582844516012e5670f8b949c2b38545824dd19ba22cb257fcaff165539565c68b93070611145c74e539b9e11145b54e5189f225425cacb6103e62e52727ce4f01b2039457d4e4f964e393606f8aee9bdf36147268953020602746f74e4d9c1609dc57a8b6b0af20f942344e4b86aa0e6a724c18d042608f414d828a9aef00f404285b30cf6185c2d886870c4216bc34a85e706260acc17e84b50312063409d823d035e35dc1454e4780220622722c52f08b6149417b83ff12a625242228e4387ca) (ReplayFast.packedGroup 6 0xc5c15b82fb07be11b4237850707411656037838d1ae600340f98317070a0e2402d80f1007a01142968525099e16542d28b531b6639142cb45a580de0e3429283890a5a133c6b984e512c6168e572895a8b2b06d4037838d1ae600340f9838500b600f407c80850b621a1c31085dd0bb2050425e858f030616545c7400d836a00342d18df11aa22d822d1c06f071a0dfc00683171ae60e141c480f10a5a1494267839f037206fc07980f912ba12f45cc8b4681e7166402d803d01e62dd45a981990a1608322ccc1ed03ee2d1a1cfc03d008a2d745a28199097a369a006c1b5073e01bc1c68d73070a0e241bf805b007a14b429284cf0b462b5c2d2800d1c0a2d140fb8e1f1bae1662006c00d023a2b522d2c5690ace01841ac8375127624fc27e89388b4701bc02d80f901ea16942d1800d1c0a391e59080e516bd0036037838d1ae60e1456d800d15b11696037838d1ae60e145b38b53001b07dc00645a3803a0adc1ac806b0b4a168c34386950c4218ec1504e25847e139445e4e1d86fe0e245cf41b580de0e140da4443974a2ebc27284429c372c847028ad49b0f2b9c7028b68836b06d40498087012201bc1bf8947174a2ddc5738e051c7a2da2221c2f70a5a14942218b54836b01bc1c281b49adb0c741cd420b853e249a0dac20b00de06d46b68e3d07122e726b6c1b51aaa01ba5a0c12700b62d026aac389071a2e8a0dac20b03e2016c093803d010a16bc34a85e7036a38f42d886870c4209dc037837f174a0c5c70d81af037e08545ba850b0aea259a5a7c46f07412b5e6d9895d9b0e25720dac06f036a2b5c10581f100b6049c01e80850b621a1c31085af0d2a179c2e285ad0d2618e413b806f0692251c2c782a1096a0d541a383591c8e06cc0df838d00f62baa0dac06f036a2b5e1c68baa836b082c0f8805b024e00f404285b10d0e18842d786950bce17142d686930c7209dc0378349128e0a841a381b502820e345ad494786fe0e345d742a1807a0c5c17d8e250735082e03783851c3a07e4093806f00b600f404285ad0b6216cc34986870cf618e43108617041637c45b38e23051f37c401e82b706fe0a3c5b48b5d0a160c5c1d08e2505f50a3e15b8df103f200f41bf8b69062e163c17d84b507be11b4237818d074208f427d828e841738740fc812700de38d4006894700de049c02d820b07122d42105c1f9007a02140dc81bf071216b434985f903f22dcc0cc82a10415251e0fc805b024e00f404285b10d0e177417b80f316a636cc6b68b7481e7016c01e808501e62d1c2c9c5ad0d26175c2ce803d037206f40df8011002a04ec0a28b35003e067c0b0804b045a0c641898b571aaa2d3a079c03d010a16c43438621097a163c1bf81bd16ee04ec4a3400d80b600f4042806f1bfe38140dc81bd037e04ec0068389173a16bc34a85930b5a1a4c2d0805b007a2cec571801f01e5003602d803d010a16bc34a85930b5a1a4c2d08ad7003e392c5a98ad9056e0032725c03d097a06540bc4ad78b5e1a542c985ad0d26168402d803d167a2b5c15b801d001b00340344e3583f2016c093803d010a16c4343862116ce2d1470f8e2387122d9270fc4bd0b1e0dfc5b44e1d80de0e345b68df116b609fc719812700b600f404285ad0d26167470b8b7b0332367c1c48ba29b3f367c18b837f175d367e01e804b003a007c5758d9f1685385e2d886870bba2db46f88b5b04fe38cc01e8e23032a04f40de817d002a08f411f80cf160d371e0f581f5168d371601e8b5116ca2dcc6b6c1bd033204ec0bf4b87870239925a0c09d047e362a25dcb4100b6049c13b84ba9683024c72f44bb976607cc5c38383174200f404285b10d0e18842ee8d6d09762de45a08e5f1733142c4b384fd12c12d0601e80850b621a1c31085af0d2a179c6d282fd033e002c1598b41035e2e640a184b1007606fc0ba44bb87062e1c5d98ba103e600f404285ad0d2616c434386210bba35b42d9867b0c2e16bc34a85e70c720dec5d684bb0e1e12d40c4818d027608f40da84fd052112ee0f982b100160d4c0da8355097613e41ce4d6d976607cc5d0803d16b2050425e8183060208f411f83df01aa2c125c3c38317420c5c72f4ae589f625822efcb59176614b42928ba10887133c1b2c4bd12b501be0378345970e039459842a380b600f414c8b31047a04746b68b86851b016c01e8df116b206f414c81f70276051411e8b41032a05f42ef865d0b6a021407bc11d166103ce73a8069068a0036079800c80df0a8c70b80f700b604a403782a3051a35cc0f9803d010a16c434386210b5a1a4c31c837b088638741bd83830ad237144b18dc7007a0c5c57284f706c92b9618b803d15c9110e1bd805b025207cc07a84431c3b373425bc0e51705110e01e80850b5a1a4c2e88383088600f404285ad0d2618e42d886870c420c5c283836587420e7422e835505f60ac41a9428d8252016c13b828d012639742bc80470f450a360f8803d010a16b42d885b30d261a1c33d86390c42185c25b83650af20a3470f837b1c3a2dda70fc963070600f44b384f70a162dcc18b8ae58e1e0c04158845d1c960d4a1b2c1f1007a02142d9867b0c2e16c434386210b5a1a4c31c838317462dec72e836515c938764b382070f4512de01e80850b6619ec30b8e1d0af212da70ec37b007a02142d9867b0c2e))) (q (ReplayFast.packedGroup 6 0x43c08d87148c4f384c042400b871a03dc1c08569090a0e2c006800b17422d44595895d16fd03de09480f6801717641c68345070205842b4838d090a0e1c006805b001607bc6ec8627165a2e044aec47703361fc2313c2b70b1e003402d861f0d2a18bc1a583591c8e381456a80e515bd002e14c823d007a02142d886870c4217746ec870f0016060a150c37f17250586150816117222d34006852d0a4a0df41c08b8d099e16d46b9416185420584006852d0a4a0dfc1c4838d128e38745aa84cf0b69175e0878e3e8b6b12f45378a7309f229c20b0c1270542003402d803d0b6a38cc04285ad0d2616842eb862715e20df45d68b55175e15e44a9827716d2361c6ff81bd0372007459f8011002a04ec0df819502c201a4116810d017d189e093805b007a02142d9867b0cb60034296852505ee133c3138b5916aa2d6c2bc8af314e60f8417c8b570672274a313c12700b600f404285b10d0e17740068627097a25345398277050e15e45b58d990305189e093805b007a02140068bb31c2e15de13b857712a516d609382a100b600f41c3838107162e945d68b55173e0adc0fa80850b621a1c3108dd91b260c0c58183a187be24e2150c2a1169a0e84006805b07120e341c28b8d1ae62e3c25e82b70b1e140c30f834d8d2a18ba150c1270742003402d803d07120e341c28e33010a16b42d785b10d261a5434386390c5e18841a68b5116a62d6c15b895d05410d3602d8127007a02142d786950c5e179c2d686930b420e141c4800d0b6a0c5c6aa8b9d153a0d341a584e5000a2b8a2dac05b024e00f404285af0d2a18bc2f385c50b5a1a4c2ce8525071a14b41c484cf070a00342da8b9d153a25841a545b580b6049c01e80850b621a1c31085af0d2a171400685b504ee040c4a6809b0012027425e82fb1cd22c1a2dac05b024e00f404285b10d0e188470b8e35097a37fc6d2858f032a2cf22d5ca7709ee29ea001c03d010a16b4349859d0096000c0bc43a18b56003402d803d07422e4c5c6812907060e2c5c78e331ae602142d685af0d261a542d0862f0a0600142da8db116c116d670281b915c206fc1ac806c8a070d3c1a58b6106b2381457043a18b56003402d803d024e2b9471980850b5e16cc34a867b0c5e196c578838316760e845c385030b6a09dc1a789530af22ea22dac3910ad2159c2da857908ce0e4c1a589f91b9e38141ba45b597522dac1a58e0506b22ba2281c5ab007a0034572805b024e38cc0428b8715e216bc34a85c50b6619ec32d8b3b07420c8418685b50cba19f42d886870bba0e442b482b10012002c08182770c4e0f7c18584b503060a1c2818399090a29a2313c12716822bcc5828b6b176206f41f98626970f16bc34a85e70b8a049c02d8d591c2e0d245c34b3b824e2d645cb8b5a87430e0c2d9867b0cb616bc34a862f024e00341d08b8716762e5e2bc847508cd2cee093800d00b62cea5c3c5af0d2a18bc2e28127001a016c6ac8e17069609dc1aa835706b204045cd8aeb021a2d3e01a8078967735f45d4834f16d52bce2bc8468874316bc34a85c50b5a1a4c31c859d024e003402d803d000a0024025810301fe065413b8e17072215a42428b1d026629a453284f907412bc60068ba116a22e8c2bc895304ee2d946ff8b3b032a1fda572c12700b60e1c1c58b9d16a207d404285ad0b5e1a4c34a85a10b8a179c3178a9d069600141a48ae396ca38140dc8ae3037e01b254ec1f500b60d541ab8359172e2b8c702803516ca38ac03d4961824e016c01e80050692012c5b281951bfe2cea4aec34f06b22d147028ad88b570c5c17b800d00b600f429685250b562e4c5a6812912ba35cc71984cf097a02145398a6f0b5a16c427c86930d0e18e431083a108c20c024aec00d00b600f41c38b8f056e24ec49fcdd90b1d24ee30f86210d2a1a1c31785b1069602141ac81ef15c238145b045ab862e0bdc1c8805b007a049c2d58e33071e021449d83df1272016c093803d010a16cc33d865b0b5e1a542e2800d01e237bc7308d7d1bfe06f41f28af10276392c579493b8b621a1c31085af0d2a17142d686930c72049c18b800d00b600f417d8301056200241a9810301fe0d5413b839b1c2e04cc25e8b1e8b57049c02d803d0b560f7c49d808503e207d45ac8b4507ca06f45798627802a03422d5c387024e0c5c02d803d127e02140f881f5170e2d1415b8e0503720bec56c81bf0c4e0d642d58e74927f00f42d785b10d2a1a1c2e2862100de0bea49dc3870b5e16c434a86870b8a18840378dd90e1d24e604f80d080df049c006805b00120adc0818277170d0036037800d011e024c3a6c37f165d1696078811d1b6a2ca425bc247053106d6406881109fa2062006c06f071200343a641b39016203427c880e801b01bc1bf800d096e2cba006c1b500de0e346b9838500b600f418b800d03e606cc6a88b8f16e213942858961155603e404285ad0d2618e42d1c57f0741165e01e8b7516a636cc0cc8a9c8b2b16c434386210b5a1a4c31c8317007a0adc2c782fb097a0f7c5a3846d0a162d3a0d9c1b500de0e142ca85a50b2e01bc1c68d73001a07cc02d84e512c6168c25a858f0c3e085434a81bf0bce06ca2cbc59500de0e140da85970b4b2e3c14c82471ba1165e02d806f071a35cc00681f3007a03e404285b10d0e18842d686930c72) (q (ReplayFast.packedGroup 6 0x2c00680f10a5a149400f84cf01e6000c09381291ae609d42858b71168e2de404184bd070a29bc272859684eb29ec53a84fd14e1020e01e8b47166e167c25e81950b21000e005801f01e6003402d803d010a020c2d886870bba000c14c8d73047a37245a3850b1696068c3f940038016007c0798083034e016c01e808505ee149429684cf062e003413a839d00062d645a68b5b070a09dc2ca8ad6873b0bdc292852d099e2d1c7008b7b097a253213ac00b01e6003409e8003169a17645ad400380b6066400184bd1ae504f65b885d916f503ce2cc8d728107159c00580f107220c5c00f813d037206f40a281e5037e006417b805b007a02142d686930b3a18e40418275071e03cc5ad81991b3d09d618b82f706a60d541b3839d0a16008209ec2f70a4a14b4267839f16d9020e5a38b3716f604f4725401f862e002c01e838d003e020c094818116b22de414a829903320a6c11e82750e262daa13ac1bd037204ec0df8d20803f0e34005805b007a09d414c823d003e2d645bc819903d202146e1858e803f002c00f81a70c3a36340f78b468c3b007c13a8299047a0e1c02d803d010a16c434385dd0136398c5a9409b80b600f404285b10d0e188449f401f84ea0e1c18b800b00b600f404d81bd002a05142c7870f03d22d4c59a801f033e012c2ce86930c3a24fa387c00b007a2d1c5ba8b37056e007c0ca804b0b3a1a4c30e82fb07be0f940688af68b1f0c5c14a829b013606e40df8387007a02142d886870c4217742cf85051abe12d40cc858f16a5167e14c823d168e2cdc0ca8d8e81372d745a281e90135119e13b879e84eb0e1c18b800b00b600f42338275037a05143878b4d16e22ce40f48199003e167a387c00b00b600f46e3806e88cf0e1c005805b007a0a36710806f810a376403742758016016c5ae8b61168a07ac04dc1991bb2000a005c00b051a026c005827508ce0a64123870f06fa2bfa387cb2f01b22c0a233c2750136002c6f8800d05433874150834508ce1a142ec84ba8d0b2e441be8b8c8bb309dc2bc895288cf0a845d7837d17450d165b4837d16c90a861c0838b173d09d613a800b0532091c11e809b1be2003402d803d054235cc3428467068a0dfc1c28b69174a07cc2ec44ff89fe0212233c2f70a4a14bc22d83ff08cd1a1613a800b0532091c04d8df1001a016c01e8b0315ea0dec0f98b010bb3021418084ff869a16ba233c05b013a0f9451f8a4509fe362a150c2f700b615a4292852f071a0e04281848507fe2da45818161013a0f9451f81ab1b1509d604d800b1be2016c01e84670a062e54042827505422e4213ac5af0d2a18bc04d8503001637c4006805b04ea0f8c1bf8385128e0c045d24503871a399a233c09b001637c4006805b007a140c5ca80850b5e1a54317846716c216965c88d7306f60c045c7446780b600f4042800d0aee16cc33d865b001a385c2bc84670b1229ea281c381172215dc5b444bb97422dac5d9838304ee38b45d443e3801a016c5d98b6b09760c045d4409b8016026c14c82471c9d0d3e1c58afe86030adc1a742a385f6002415b80cb160105864a9894b08c2251204dc09b02c2049c0c083891719058604d800b1be2058400682a316c22e346b9838307123962151c00b1be205845ca805b007a02142d9867b0cb6026c0068b87172e0a3c13b894f12a6139427e894d099a2e841c28b9c851f388c5b5409b8016026c146c1270b49026e0058df102c22e54006805b007a021404d85af0d2a18bc1468b931ae60e145c782b70a050a360058df102c22e5402d803d010a16cc33d86170b621a1c31085af0d2a179c2e2809b001a09d413b81030012001c38781af096a06fc72442759be22dac1c285b30cf6185c2d886870c4216b434986391be2385c1478b6681370c5c0b0800b001a016c01e80850b5a16c434986870b3a188404d8d7304ea2df414684b50312050c59c801f0342012a146c03d010a16c43438621062e369438781a105620acc59c8b8b028600ec04f801a84eb116c17b85250a5e0ffc57e83e5147e0c0427e8a448137016c01e80850b5e1a542e2839105ee116c1c783170016003413a827712a635dc4988101020615e45cd810d01360aec1a9803905be030213ac5b30cf6196c1a183910016003470b8af307c609d2144cb8d16ca15dc5d04181824e04a45c941619bb6002a07bc3910ad211dc242894b14d229940d5828916c101be2d886870c4216bc34a85c50b1e1c3c0378b8e80170604005811d0e9a03da005c18102c2002c6b9805b051a0a8c2ec862796aa0df45a845d9807a07dc04285b10d0e1774072895c85472dfc1be8b82851b1764292800b0a5a0bdc2678d73001a16d20c0c181051a047407b838916550a360c08161001635cc2ec805b007a07dc04285b10d0e17744ae828d07121a12146c1f700b600f404285b10d0e17744ae8391053208f42b484850c4e0a8c1468b6a92bb0a6411e803d164e066c0be8d65027a2c72313c05b007a07dc04285ad0d2618e4006847714d2299427e84f90c4e012470c418182c2002c6b98299047a00f418b895d0106047458f8b27097a066c2c8818092bb002c18b8d730bb2058414c823d00b600f40fb84bd0c4e066c5c4400b82c20a6411e800d00b603c401e8569071a0e0407b800b17062d54597819b1bb2189c0f78d8700c2) (ReplayFast.packedGroup 6 0x40c59880970a0505f65d28097165904f65c880971651040e222857681e7000455b80971599015e0798b0d1b0a2c845b38b6d168a0104023852d0a4a015c042809716d20d141bf837d00962dac2678e2e80af2db45a2804100022af42d886870c42040c5b5828f06fe0adc0258b6905fa0c341878b63005f00bc02b41038b6619ec32d8b610af211141d0846881e70e045b48b450082000455e80471b0a0e341c580f3010a02346b48ada81e72d9c5b282b7161a2dac2228001157a36142d786950c5e0d2c1ab8b63013700bc0264047808e07c40f78b4c808f011c5b040918716366c1c683811b0a02142d885b30d0e19ec2ee86170122085c04d823d1add026e14d838b1b3603cc713809b161503ce1c58d9b169a026e0a08dd9030502462d9867b0cb62d9c5868b6916d62c84222847707421192043cd630107093c14c407780ee2c1a040c4c9031101de2728af480972db425e8b4480030004576404783ea2d12010c23f1c7500366c8810a800f04ac0978b051ac62c62000c001011e024459180070002024c043808f0102003402d8dcd05322cbc5968ad51c0a2c9c590837d07022cac6b983010c621a1c2ee895d163e091c72640078002023c0038b2880172d346b9852d0a4a133c5c68009897a29ba003c00d000e0004048808f16460004043808f1c35001e13b879f008e0002001c29f123d0006000800b1aa10006000800d000637c415080830042000404d805b007a012c00580031be238dc04285af0d2a18bc00685a501060084000809b00b600f4025800b000637c471b80850b5e1a5431785e70b8a003413b810302020024003810d035e06fc0e181c101e6003413b895300b60dfc1bd83e31c8215e403b8037168503ce4a9894f1ca22eba041c0210136016c01e804b0016000c6f88e37010a16b434985f9001a2db45b08e37054e2d7c14e81a3130e263427c82108043000404d805b007a012c00580031be238dc04285af0d2a179c2e2802101060e045c840838002003402d827702060404003810d035e06fc0e181c107022b9c6d78b3e804337c41c08b6880070084001800d0002069c15040038042000434280210002189c04d80031c66020c01080030096002c0068b6d1b9e0d0c71a84bb0af20aac7188b208107020c02540218136016c01e80031c6602142d886870bba16bc34a85e70b8a16b4349859d00960bdc079802104ee2d346b98199097a365a010c5250a5a133c005800d00b6253c4a9810302022534003810d09fa06bc01081bf038600e403b8aea81e71494001852d05ee133c719809b0096003402d803d01e62d345b08d73033212f4537817914e604ec27c81bb037e0832079c0030136016c01e8e33010a012c0798593168903ce0068001000603cc292852d05ee133c04d805b007a38cc04285af0d2a18bc025837f06f604f4041c1bd010606e209ecb6d07c612f471740f38a4a14b417b84cf16aa16d45d7409b824e0474594400381360e040258001001a2d540018b9081370e04025800116aa2da45c881f5037a06e40938083827606fc0be404b80163544000800b16ee012c1be8b728097002c5b8812700b600f40418b7b03f202142d786950c5e00045bb800d009637c45ae813d06fe0f8a025cb7706fe012a041c00b00020e045bb406f84ee08fc45a40038332119a000c00b1aa201bc0798003001a026c6f88b950106049c00040839ae62e345b0850b0706020a000c05b007a02142d9867b0cb616bc34a862f0bce17142d686930b3a37c40798003001a03c413a838909762e5c000427597462d94285827712a1026e03780f30006003404d83890302003400180f300de026c1c18e3300b600f413a8d73169a2e3c285819914ea083427281bf051306e45b04275801a000c079809b07120a240de81b9027606fc0be8b5b04ea2d620bec05b007a02142d886870bba00340cc8d5f1c5205f2144c05b007a02142d786950c5e179c2e285ad0d2616740798003001a03c425d8275000335645b68e0b069200044a88395069509d6285857914f5026e29685251746133c04d406f801603cc001800d16e22dcc5bd806f001637c45a381a703f2049c006805b007a0e240de8b3716f204ec0ca85790b5605e2079c00304ea0a640798247069d03ce00580f3053208f402d803d071a0e2c5a88ba1033207a40948dcb010a370c5b242758006003413a8df1071a0e2c1444275800609d4005805b007a0e341c5818116a22e340fa8199010a16c434385dd1bb22d4401e8d971b8909d600580f387162dca04dc50b04e9012e17b85250a5a133c5b88b4716f62de400fc579097a29ca001c00b001a000c6f8801f1aa201bc0258127030235cc5b083850a16020e5c784e514e9012e006800b000637c400f8d5100de2e5418b805b007a02142d686930c7235cc28585a314f50006006805b007a040c4a88001000e012c10081ae80df38045bd894f1ca2254a00fc003071a007c0c084b71b11007e1c3838d000637c418b82f70016003401e85250a5e007c14c823d048e0ffc037809b03ce020c51f81ab1289026e18b805b007a02142d886870c4216e41518e150136390a041cb7907ca2bda037c2f716d62d9c57a82b71b020f942de8e0705f5007e1c3800b00b600f41468387000637c4005805b007a2d845ae81eb00dd000e18b82f70722)))) (q (q (ReplayFast.packedGroup 6 0x2cb414f8bab05562d9c13b8927125a040e27c892880df001c155804700de040c0b080fd026a00046b48ab6826b371c14f81a716b614b4292837f07122d542678134834f025414f812700b6069c0d7c04106fe06e40df81d5041e357c0c88b3e834f0a7c093805b0082251c0dc81bf03aa35840c88b4282c3001c155804701fa35a40008ad3156e342c568829f0af22632081c10301fb159c6bc81b880df001c15580471b8e049c02d852d0a4a0704037820b01fa0dfc1c48d9b099e069c13b823f1b7616bc34a85e7035e05040b041af805215a42b381af037e01ec19b8372834f2db45908b69053e04d628589a481fb001c02382ab038215a42b381e1023603f40d3806f06fe001c02382ab038215a408d80fd00de050402082771b8e049c02d838903861a542d78135047f110c5cf41c384ee016c2f38e3d035e070c57540fd9b8e2d145908adb00820a7c08780fd0afe1cca105c00115a62af455b84e504ee082a0e0cb5d1c7a2dea023c047037a05140dc81bf000e371c093805b03822d4c5ba8b3d165a01040c8829f012a357a0e0c007008e06e40de8145002206fc1c682ab1b8e049c02d81c1009a000455d8ab71b6e3704020829f1abd07062b48b2316f211141c0848516ee11dc4c1894b050629a20d3cb1f1c722b62023c007008e2d9c13b800115962dd41558b2d053e05f4014838d009f247c4968001159615a45d4846308be2474490804f090505f65b38b750ace39ba023c381008d040e0008d69157d03f6093805b16ba2b6c590810f01160a7c09c860f0ba501de2d9808480df001c15580031ad215a42b381e1023601bc13b807701fa11145988e3915d103f648f8833053e070c56a407796462b745bc810f088a1ca2037cb5d15b62c845b5810f053e1114395400380022af455f8ab71a1609dc0014047808e2d1413b8007168e0aac58f829f123e11141c68b58808f001c0378dc70556011c1c68076809f10b402740778082049c02d807704ee05040be85af0d2a17142f381af037e3654081810d020203f404e8e5682fb04d45bb8b2f012a021209ac0850132025c5914103805215a429285670a5e01ec2db8373013e0cd41938d7e80ef15a42428b5d16422dac5b4829f088a11dc4c14047800e0aac2b4856706ea046c1c6856703c215a4242807704ee011c2228729126e252c48f883300ce04d456a40778ad212145ae8adb16422dac5b48359053e11dc4b9406f80022af413b838d0015015e5c88b8f0ad2159c570837502360d640878734809700042b48ad31a162b4455b85d9157a381408d85d71561011e5748b31175a043c1ac8726801715a424280011a162b445668ab708ee252a003c0070002012c55a4007800e00040258ac4800f016c00581b9037e38146ff8127000e0df40258001008e2b2a025c06f0015011e0008abb0082011a003c05b024e001a00fc58314f5001e6cd800b037a06e40df8e051bfe001c1bf804b00ad001e003800b037a012c292852d099e000455d8ad31592342c00f8ad0800f002c0de8001000e012c55a400780160e2c0de8001000e012c562400780b6001c1c0800b037206fc7028dff1b36015c037c04b0379015e00080471595012e008804c808f000455d8acd15722ac40fa802306b20234010cdab00d9002e29685250042001c576812703022e3c5a68b611ae60e2427284cf171a002c25e80f912b5001e0238b11071a001a023c38d03010086000805700422bb4025804700de01dc562409180022b1417b8e55065609d203bc389038101be298852504a609dc0378b5316022eac11f88c30af20e245d4406f8a62149412982f700de058411f8e3d160d01be13b88b5117a11142728d551765011e0008de50a4a008429684cf00962bb4298805704a609dc0238b5316022eac6d9823f1175011e025802115da14c4292805704a6011c6c2806f06fe09dc048894f116a139403b8b5a812309dc048810300ee058671e8b5a80ef366c0a0823f15de2c0c03b80971ba5040e2b48567117a0d1c457837506e600a419b409180022aec5598e2515a501be0d3806e8097008457685310a4a015c1298b61168a2bd45b6823f00960bdc1c48b6b1ca615e447d404b96da14b42928b65099e012c2ba890a80432bb402b809107160e04298852504a6011c6c2852f1b360e341ff8021171e2d345c68b9315fa2e4415b83e5088a23bc3f3817b060604f449d4021871a0e0413b852f0a4a0ffc6cd8569090a058472b8103013a2d4c5ce8ba902fa00820b0c8b502c22d6411f8b048207111472b8b591662140c04e823f012e22dc04285af0d2a171409980fc80df14c4292825300022aec5598ac51a1601ba048c5310a4a094c5b08b67168a2bd411f838b15ea1494297838d16ca0ffc5b583e5088a23ba02bc0570122040c576427597262ca42b48485172207e623b8a64820735c408141a784ee069c27289630af2177a0d3c5250a5a133c2b48bb3088a069c24281f9175d07060e082f706fa09d45c78e6d175109d62b4848504ea2e4c71e8bb284eb111415081f9165235cc23b84e514c907e613b85d9129611dc59941c18a5a1494267838f034f0cf426e851d00a1040e000852d0a4a2aec5628acb15a609dc272894f1a160e242678365159102461c0804702062c5c58480970121040e1c08057008e0e34048813d02fa) (q (ReplayFast.packedGroup 6 0x107c2b0465d878e0cdc34785608cb706a42744657868e111a120c5510481193e1d68409078d191e2a880c908120fa469983c68c7b0f1c31cc2310c6f0e3c3244633864e184a318c48d094118ae3158c608c5f15042b7462d8aaa3502315cc1f021e31c20a9c7dd0f960b443df415182a2054c29c462799ba0c746774621802e17dc68180c08c3b15ec2c18aa48c37160c2bd89ea8c33185c30c857d0b0226aa30ccaaf0b1626ba30bc5830af6161c4d64615891a1292307c03b0b211836222834a8c0f0c8418e8c528bf700dc062437186e201ea2fcc03b003517de24b855b0a7117ce11f84ef09e201fa2f7c37f0911179e24584a08bbf0eb420183c68bbb113c2b740c7889e08ea061c0c7001e030a17ac64302250bb6176801305e9176e1c7822e8bb314d411f45d78e0215f437f45d38c82198424f85130789173e2ae83fe8b9b157412645c585ce08fa2e1cd3b1bd116f627c84ea8b73117c22545b580b6017c2d683af0ca617041e345b3892a124c00d45b1843a09f22d7c05f00ba123427645ad875e1132097c00f02e104b601b8176825704ac09285ac825704ac613812d18d104ae0958127025e30a22d6c129024e31322d5cd5d0c3d022e045835b004a00822d2c4f306ed01b6046802506ba01b219dc33b00a9126e24d85388b47115429f856e8b3f115c2b742c5858a0b0c29c459d844208422ccc015017d165e06080c7014608422cac429076e35222c9c2b305f5164615f82f28b1f0d74035436f82320dbc03c4579829205d22bbc53b0add15d614685fc8acb0db403d42bf857e0af429c451d8c1217f228cc1dd0add140e06882518aba092a124c2490a56094217ecd9d05f9008602c802082f301040bc44bb80ba37f2049c0931ad912ce0218dc888d300dc691446783de176a232c0011a1501b602c806c836301740d840ff80b603fa17fc04305fd0bf602182fc80d3016403442fb80860bea080c05b0201060e020818282ff01040bf40cb807e032a1a5c05f069501ae02c806a88871a3432743e38d1a18321eec68d0cc50e8634b85ee873f1a4c316439d8c3618521c7c61b0c0d0d9630d85f6869f186c2e743498c36170a1a2c65f0cad0cde32f8646866b197c31b432b8cbe1732193c6810ce90c0e340866c86031a0431542ab8d021992146c69905190a8e34c866e8543186433f429f8c3218f2148c65d0cf90a3e33d85d2851b1a0c28c428b84ee049c0f8828a851315542b24275806e349211fc53d096508ee29f83dc8423150411d400986860022107c0011b7d082e0008ad283f3000456841c380022b3a0e0c001159906be0008aca834f0004564418180022b1a0bec001158505860008abe827b000455e413b80022aea09ac0011571040e0008ab681ef0004559409580022ac2043c0011589021634085f2810313cc0ef405788c638441484009800614c429280870006002414c400b8c3218ca004cd71000215a455a8ac3156e2aec0048dff1c0a2ae408d8ab10102064c087871b0e2a1c6468584f9071a2b4a004c0011576010455a8ab7023a08f402f8abd03de015c0058d7300120dfc1c480f3159202142fd8dc8801335cc0008abb0a5a1494685809506fa2b242678008812b00045688ab70ad22b3424281f88103000455b8ab50ad2159c08d8ab10102043c685837f159a0dd41ac873480af000455a8ab7023a015a040c001156e2bb42b4811b1562043c39f405780022aec55e81ef09ca002c5694003800603c4576404f802a042a005c05f008200041c080f3010a16c434385dd1bb2060c09d8141037a2af2001c00315d9001e0a18080800700040018ac5000e16dc000833d1589001e0018b8f000e37c45b0800b009e35cc2728b2900022b146b48056809f0e0459482ab0ad22e441c684851726111423b804b94d216044c1400380160aac0038df10002000c5658b75165a2d9c0be829f04ee00a44968927009e0e340818baa808f050c0ba4003800e002c1558d711be2000455f8003071a082a005c0070002002c0238ac48017002c0008acb008e001a005c0070016011c0254091860e0ff2025cdf100022b4c71e8abc80170e340038df11b0a00040c0800b158a2e3c5b08b29172611140258d73172a13943788091171a0c0431786950b5e02140448d6915c1012e5c98001158a2ca46f8838107162e4409e8b8d01ee010c15b80850b5e1a54317834b06ae026c5c5400b801600046b88aca8017001c00580470095002e0038df10702002c023cd7b1be2159c10a8d6903c5002e0008abd04ee002a003caed008e2d340038b7103d201045c7805b1652047404a81351ae602142d686930bf205845be82a5032e0844285837f172105865c78001158a2e4c2228161034e159c19e8d1100a2004401481e50375069e5c78b93088a05841c88d731652047402d8b71012a2d3402081e9010a16bc34a862f16c20c043424161972635cc5948b710ad22e4424284770a16299a09acb711652025408e82ab169a07a40208b7d054a065c09a838d172504d602d84451abe247c4c381bf03520a22016c02d00a101be45f82831225011e00382ab008e371c093805b00de2d4c5ba8bab165a010414f8095026a05845d481af01f905860008acb165a2eac093805b0af202144c6892d0b5a03d434985d1005604e423b8473174a346c5d3413596ea) (ReplayFast.packedGroup 6 0x291a4fcc03905e127862ac853893bf19b411b467585a618f433a866693630eb4521498b82be05743ae49798b0a2a0a4a5c2d505a626c22e9c2d50ba51c9e16a83c58e4e19141e243ff819e0ffa31cc63907951cae3958666912f05743b8449f85aa127a2f3c6030556179a44ac21b045d1f2e2ad824e8ecb18e4327472785561442382c03300fd15ce2b984e683630b1c0d8470384aa105a37fc15d0ec9163e2c2858e8dfb2a6c2bf8a808df700cc03c451d8a3a198a37cc559099d1bd6059801a86f30dec1bc46f388c228f22c3c5870b0215ec4c54587931a161c53e46e78dca15f42bd8a348dcb28dc2c18a388dc71b8c2be857f144d1b8e51b858914551b8637086e30afa15ec54646e38dc22a3c2c18a908dc315fc2c48585155d1b7e2be8a8a8db71b5c44a857d112d1b5e2bf858911511b4e36985850b0e15ec4cb46d38da616042c68a908da726bc2bf89948d73005c00980c48d6f0ef400d45558aaa0fe235ac3c90d670cdc33346af8d1617fc32082310d57145c1e346a989f213f44f046a589f213f45174679877e14e2313c627180119de33b897d0afa25e233bc5810b1628da339c4f7146112fe17c84be8b5f19cc2c5858d0b5d19ce339857f0afa264a339c9ad0b12265a337c2d31a55191e323858b0b1a2252323c86f0b1221d231ac9df13c912061d384390901184e12c866285d30ba42fac16d047d17c66f1857d0af62aa22f6c57b0b0622a22dec4150afa160c45545af951e16044c9441792960f2a20ac8a90af6229a201c415082e100c4e5458f8af6225a286c4530e0114060cd85008a1309c439344ed8a7e1bfa25dc08d0b1d12ce1d6864688eb07c425d444b83e612ca1eec44f0cdd0dbe22c87ca86c3029c0674001800234721afc05b00be2c541c18b1300ba2c346f88b0b070e2c6c296852509d90d1626289f8866b00c41b742a380b6016408941cb8d82072c151805b00ba0cd435b86d308960874309827c866b1c0c2f6805f00b213c437d85af0cee0cd41b0835f05aa0b441c886e70db60f7437a805f00b213c437d85af0cee0cd41af8475068913d602d805d0b610f762b683dc8547072c38186c103960a8a276c4bd099e175a151c5ed08b60d141aa856d054613d2225c05900ba02140e681590d550a8e02f805d08961c1c2848635054613b424784d10bad1426225870700be01641b0835f0722142428684890de914361c9850c8a13142437382cf0a1b135c36d4509886e10d436d83930de9112e2bd8708868b016c02f84f10df616bc33b834508961bca0e5c6c1039615f438244eb8afa162c36b43dd886612020e5c5ed0396017c02e83dd0b5e16f435c84f10df90f762f681cb0ce60f742be86b909e21bf424686a30d59072e02f805900ba142427586790cee0d9419a850d0395142602c805d0be214240e545f180be01642fa83350a0e0d7a2f6c05f00ba17b427884ef0dc21b8c35785f10b7a1b922f8c05900ba19e41b281cb04021a922f6c5f100b2017436f84f30d661bec37c85ed0396080435445ed80be01742f682a30b7a1bf2351c15d094117c62f886a309e61b842d7848d0ce60f74250815d0d491a8e35a85af091a19cc1ee84a102ba1a8a2f8c05900ba057c0e685f10c020f74250851504691b0e21a8d408d831b0c360450d8a1a0d7a55cc5890d812ade214823a8d8715f43614ab5802a003c0bb4ab38286062a0c1c14103052ac616a8614953b15742ad830a93c7277c4f184f713cd277e27d84f913bd1ef616a82d30f7929be0a28174804302340104a658932006a51fc2b506ae0d2a4fcc5270a3e14b4299814d829a06224c1c409081a104c514417f897a05fa4b0c45b090525761d783c488ff11fc2b7495b9aba01a24a7cbd117aa0c3c5e9494d861e2f0a4a5c649071e08da4a3c94717f60c7c66b494786320c445fc493f8626337249dc32119c924de0af8237126319942534929862e33ba493c009035d248629e84ef1a11247e0ca8c908d1315841468688918714cc29383fc917b138c2708491047d22de61f80d918e520ce1898cda8f9713cc03a83788f7f1d345fd47858916127a3a6c317063a335a39fc5ab00d51cd6278856e8e570cdc1e545758aea08ba2edc5db0bcd1ca65db80e3179917ae06c8c7c8bc317fc11845df9bd2181419b864e8bb318dc6f4450183320654644446789e205ac150c5d904210a466218bff01b231e2104c199197908161d685df1a6634b20bfc1f702fd07fe06280bf03df115c11d402980520142092c14d030d032e092809d019506c61648538830707bc0c1417980be13940a081b102f205fc23385e1040a0a8428041b183fe06c42f58dad0542380c104850083ff08040ff82910a011c9e13682650f091c4e1758037047d1c3e21683a509011c066b3811a8cab0c9c32a46ff876e1bc62ae85388d3310dc6a444a585a60f2c322864905560e3c25282338a2a08ca31ec2d30a23123424f450f8a1e144431e469788a6121234ac5051ae51a4e0ae82330c06181415583370942144c1e3468f823600c403d468d99c230141898cea8d0f2fac6528313194d1a1624684a10bb7176c334468389ba1a06218862c8cff0854157467d885e18b233dc3a7091119d619b83c486eb11641ba466f886608ea336c4a10ccb0aac3014663843608c2048c55901210a461488dea8cbf))) (q (ReplayFast.packedGroup 6 0x1bc238bc8b701ca037c61847118e2e04dc09987108e2f1ebc0988716815b02b408248ad850a22b24a1c8ed12860a044be4949929223d414089808eeb1dd44c587b0971f0edc4f042598a920962273c2e3156d111e1a384e7088d2e362798d08971731c406c8c3c97130f641794b878032005c11545f589e20bac2fa4b8180f2078a449c5850b0623fa426c53d0a76138a410c57b11511fe63be889302b6208237fc6ff109a05643fc481f82b6207a2a7c56b0a9d28662be8a1896ff0db45a7454f88d61c3a13ec21d035209f2260c54f0981167e29f859e96fb057412a821b0d092dee5f18319192d01fe018807e96f3088c108499f88aa0b9c11d46798cf2006a492c83f133e06a44924b77807a00fc0218bc0827311dc09c4b5b88ae2d6a5bac44f084e2dce01c823a96e30a1c10f827896db0ec432b4ab7876e2ada467c9a3124a0a1c467494184ee25025b5c01300a103a65b580e901ba036c60040e996d62eec0748bc4851f0a3c09c4b6b81ce039406c8c4496d304bc05f4b678af6160c3ac4b65964e02fa5b1c44f07b22d86244837f0905103e207854704d215846a28a4696bf041c6fb47438032005c11582be8e5b1d0c09b872c8297052c0c340a7814e0342015c02b0189265e01b80468e672d7c4cb81330e652d7e09b81310e912d7604f80d2967f150459f4b5b9a0608ea5acc3bf07f9260e1c2898296af00ec59c4b55856e0bea314c6410c512d4e66a84bd19950a3610e828c96472fac25e8bfa89031144240462180ea2c8a174c4f305d1171627785c485fb0064310417f897a0bf40bf4b51807234a4060444981ea11225a6cd471a6237a25a3c3af078e190c6a34b45837a078a5a1c38306fa0dca5a0c0cd049d19e62b2867887770eec0854abd823602842fd49af80720312378c6f1135d26c6651819517ed0ef61de82ca90ef157455e450990ee14244d8465b89fa123c32d4b3f844217da0b8c03702e12cf66ee81609677042c08d4827875a271225dc2850506209a0e3cc93184a071c6614025804a12ea59bc57b166d04be00a812e96730aec00d4b3784d609cc3c34b3586a6124c15d823e966703441274ac599662fc41898cb4958714f4281853d0cf22b0a510cc011986066465649b184d609cc3ba49a98882070a496cac510b91bc64b482811229140e11086f08493140c124486390c626c4510491b816205ba469c55b0aca14e2460c8c111a522b614188ac8f3b24b40d489a88f131e743c4878a8a03246c5ef850119092cc61278b2f815614e2562caad035225a233cc55d0cf128a6058801a844b088c112801a8acb089c5144035806a15921fac3f507da14e248dcb2f123528a6114801a8f3b0a14143879c9257107c21189ba82f307dc0bc45eb980617ac62348d392560a1c4694479999e11e46384407880e2b145144b2f833e06445f54b2d87260c8a1bac07506e922ce141828511652cae132878695931064564491b993e14045f9487790ee142413387b88f33246c12d826d0f31246e469825f0f71232648d828711912306142828311812ca62298576964f028c0528538964711642d24b218af6259a58fc4530add272e58f841d13952c7e50c84111385272e20489cc9383270420e840913952c764e48a178afa27324e0ca170822270258dcc51177e0c5c62740cf819e0ff258cc5430a8e297258ac5430a92244a589c55f09c52c462298482961b0ae41854b0b8abe17c2574c15b15d21582584c3af075a2902583c3ad0fcd2c160648c449423086c50849b58d161582452c2d5136919ee216867a9147228c4524b0193d616044b744bf89ee12fa4f6c9ed0afa27a24aec63b14f9185630a895c95ff114c244463b8afa29e21a6c34d0c752bf669b844895e72bcc57bc58115eb162c53d4af3931a2bc62be8988936b0b4c4da4863875e0ec450b47958f2a098c4314145828a34f21ffc38507fd29962ac8539092f125c5324aef803205d243bc50910ed2ac616a872b15612bae1de85f68aeb1acc4ae439f873e1682106c0990a1607b41064259843609642ba4ae99a0e18c2572c9010afa23fa526cae514992b9e31b83c895772aec2fe4ae58afa292244bc15f112d26ce16a82d313652b8e51187658436095c3b24ae18d662ac230ac6b30c290f16169841d0789193632683e895bf086c12b8230912f225c4124add88ae290a56dc45f08c22902508c15f0d09217e12f885e8cab17fc2df44c182f613022d6c5ad09cf195427343c180320f02288c3c90d661442472c8e50192284256cc6b3094d2b5e20083c695ab004400a80c495a729a4568c57d14cd2b3e10d82cf0c712b3608d8acb80620312564c421081a26e2563c41d0812271a562c42113812b0e1de816e947328e41374abf840608043d64abd877a14e255dc6510891292e103876293af0ec422e8d2c85df004400c82ee93070e0c1fc4407883210744eb41c984020722201c4070806108c4c18a16880f2aec2038a4a9577283c514840f1375101e203841b138d292e4eb8405149515162a185490a8a242a548c48f09ee13a21ffc38307fd2a2e1bc8376948f05641174a43876e10ac11d4a3d85760d4a2aac3b70aa928e62218652822304cc08846f388be1bca37fc15f0dfd155621585549457005c00980be8933156c24c853881df0124077479584b209a43ca4a2788c6) (q (ReplayFast.packedGroup 6 0x9743db826111a131362c587a8985b086c45f4c1f987a03845fb45ab98fa31e460b8c7318ea16ac61646f38de63132002cccf199a334c6308005183d20d62368cf4905320a441a4657875e195a5d8c559060e10a43b9c3b7176109ae13582630ee51e763ce8842916f084405b822483c308444be88b683bf07840ef4d0789e6168a5e1cbc312cd2f4629f8bd085e30bc41848bb0998316144804cb58b022662659cb27018130e616e8c38992f157c3734c5d835203d462e4ba38b062e8a648c5270a6a14b4299853d12722eaa643c3f30b9930e624882eb18713206098872c83c31bec0f04c7b82de124c4f84447891e111a634c2d90de9314e2c687b298a309cc13887b0989f003c03d4c4d939a2982625c939049d1dfe2af82730efd311e4938b3c987314fc68188d285fb004c17e4c35817a2d8a608cc4301b22ffa178c9cf05e12e3e4e7842705e30bc45c74c0d874a12225f8c0a102110ff645c8b97019a0ff25b1c0b500352a662c18a9895cf019c60849e189d227824f6c42716c62e3a4e3c3af15ce37a2241c44f0905245e2138b8e8907109c24148c5938a117c23189c6915b01d422c811a8d6f11444da461b8c3627b22f7c5ef16210a0614088c505021adc48b428197e20a0445688d897bb312c60680d919012aee6f483b101ea2aea5e8c3b714c919c62b681e48cd719c433549b589e618ba2e9c5d313692efe2798576967f09fc6f346b38d66193a56bcad71a852a6e279807503c503ee07c80fb1ae90f0600a83c08b5303d4033811288eb13bc68941c58046071409f80690b5211d22d5c3e50b5528a605b8a288eff201c135877e815302a406844bf891e12fa54bc4ef08a218ba541cce7195a12f467b49e98342066c64349ad8872350a08ac66700ce0cac08a41cf80ce073a4bcc4f10b3d08ce33085ff04661a8a39ac0750e69256e2788b288e2f1c5c5fc493d832e2f72497c5531a811fe638b8bbf0e93036c5e843978e9224bc1cb89328e930e4c1cc893c8e7b15ec4bc46ff8dfe1fe239cc73d0e72118c3a448c39aa2000a43bc57b13d119e642d81fd1359022e0f6808a8a6f047c04543fd8aba0ff4461852f0a6e19e22a3c1fd040e21622a1c5470a850ace159895a8cf321dc33c4a27953615f454b4a0989ee20524adc0431b451ee62bd858314110b1e1638b3e8e5313cc394476f902e1dbc10187b89247256c30f45ab924616ac03644a38916057425149cd944e2a0a44bc45f08ba2732412c8970f0e056c0ae882498671d6c2be875694bf296c2be8a5e971701740f38da88bb7057c2ed4a9f953e2e2a2f2c5e5034930c64cf85330b89195609982670ca930a621583588cab37a432a80ef884203ba5f8c8ad12692eb66498cc3032232b25c7c3b7018d2bde57b898c8bb3176469c4b758a6a2eaa418cccf1972142c66a4685843a1a120fac1f50f6e099c43a41f584da09943c141f183ea07c464e4637879618dc5d6482f905e20c2291c52b0a4614c429b88ce8a8715242a188f4966314fc5c7451b8a3e2fc20eac4510a3505160ea8144939f0edc5ba49c184522cc244bc22d112d05e602081788a07150428149b99372270233dc4510cf512661138498938b27144e98461139d309e01b8d3e984b114424447bf8f7e33925f8c5270a6a14b45974be388ae2ada0aac18502a92f6610f82408bdf114c2f74bd7892217125eacabd03c92f4e1838559076e0fe2582c41316092f1e29f85dc978729ec07a8758953f2a7c55184fd15512a7e27c84fb153d2e2e5538aaf09ee2ab2564cb8b17ed2b1e63f8c4901b23012507c55907f926e62128413083e26e24ddcac9158e26ec2088a0e973b0f645ce4bb780ba37525c4c039171111e623c8cd0976712444f04bb187fa027c0674baf80720f6469480c4975b087411a45e78bce08da5d5c14d049d2ea66378c3901b22faa5d3c4ad09b92e960648c3c958708442958d408893118c22449f184422b0a4d9c9b3137e0b444f8469384ce1a4a5d1c57b10312e862c18b9f8afa206a3e8c55f0dc11ef619c83a887e30fc406a41538f7a054c3e84b9d80721ae41794b9b84da097c4624b97802200540604b95814234d20a9c1530f7a0b3c3e04b93816e02c424b4591807216423dec7bd02a52a461c1837b06811ade140828712e118ce0d48a908a230b5428844e9814a1ada13cc4e90c6609e25c8c5b302d60d2a5b8c03100f12cbe162830a93bf05744ef4a3d889e1b82465c8b31195146e28d85251a1d25660ae8959046d28965f98cc1063a32ea4bec015001e05d24afc0370b39256633284a28d0b0574342473589e60792394c3a71a2517ae22e8a5c8b93299c56d8a7a8b4f17ac2d38c3501be2f622d3c0e501b62f1a1bac53d0e690d9e074872886b30edc4cf434b89e208fa07fc1a916e10236279837480170d9c51e4005811a0d6422280ff0b92171c00585a706960014035492b812e356a0a1c1430bf1248e1878592919f05440de48c1899a0622054c0a9165d22ee02e81f11b5117e615f85f8880f101c212892a9173084445bc0370181108e20f8423144920d6467895f0502242a418c907133a0a044ac482f905e23341438922905f0a1414188b89053233c1428283117512ee25d882910620a1c42144bb897620bc14088348e531ca45eb8c7b01be30ca394c72901c203ac61646f19182) (ReplayFast.packedGroup 6 0x181c5e248338a822c7c370474d89223242201c08308062bfc3704403810617bc04180bb0806070c1d4845909c613bc3174749932e2392352cc09061e302a041c5b7010518d6352892888cf350c271443f929e1d2406d894d17810d1644b88d885970b7461a40838cfe0aa4041883283b3160c63e4083810605ac26e40e18e9a18d2041c083059603840b48163186a0aec68180c7086a119a070c2cb0106058c61a82bb055e07640b1816b0a8230d41a883a91a1a0d0c21f83d70aee083c0c081c1070a0c3c07081f885970abc0b5808309c6154c6a083d9010607640b584e30aa635040b182cb030e249c1eb85768597154c6a088e5079a0d1446082cb186924a66738929180124365cf881691d3064c5f748e797ca326c18b8c988cd700e41794175806e052429c8c27092605d20d1c4b111d1066e51081a3032e066c5fa41a397da068c6504323997a32ec1898bf2810716dc04183230cd62b0c2f8466b864615043358d0c855b0a641564323855220cc21e88e70646158c2f5895f0442093c5cb817509a20622191c2a9087a100404183230b2e158c26e829911ce0884472882b049923a657782f2810716dc04146338b0615ec4898b0514b9020e041855f0c65239e5ae82211005239611088db8ab6312a041c5b7010618ce27084e3092210f44dc81c30c6623165ae83668c67150431940838b6e020a339c1a30342066c6414083810619ca44bc57d11ad20ce2ce82988ce716742f540e1918a271444b89d88107038433982a90aa620ac2a982391006020a415c5411aae131412388b90fbf2c9c3ecc10301b603da3dfc57d0b1227623c7c7c50afa1f223a6c9e3127d1cae06f872b16351d263a48b1a8e570c741898c54854f2cf415347278382060418781a68dbf296c53c8463155d1aa63df874d10662ffa352c6a517fe0c545fd46a5863224ea2d1c4ef0b4519ce26e866b82d619fa2f5c299055117261f28cea897f23a44ea42fd8a820bf21e2c58912010bf62ce895f04420bf40b18b62837717ac2e440e1837610044dc8d4316ba35042a989cb0a0a16dc1e286a91892038460243c5878a243460243c589f21a9427e840514a506ee3ef83c50c3612fc3ef83c5087a138c5cb8597037632dc2be892c8c6722e42ad8b268c531b7c66e44bf8fbe0f1421e88170b6e2cb2259c04901d90f161e284b3142e12cc1e284bf09a216dc31483ad02fa19fc35b857d136e1c9c4ee46298afa270a25fc3c5096618a45ae850513c6312425f80c9142d12fe2be88d8878b18a425984bf0cd613445ae83c50afa18f452843c58b6e05f41d6867f0d6e18cc06483c50ce519ae4ed84dc897f18a45ae84bf09a216dc0be866b0d6e19fa335c2ed0c66239446d8bf900921e3c06487d8897f13743358597097e2862339c57d120d12fe06484be8cd714144da8673189118ce1768c3f177601240a944bf91ce22c441584bf0cd618ca259c6290e5627ac46b89c9137e12cc23189d08e5718a44de894b13b6293c31ec2d30e5618f24a5c629137a193c31f86090b6e0aa413f8629075a2d7433a894b00922eec064890513b7165c33f46298c52350a4deca1516ba23ac06487e1009226ee2db8bba936b14143528c4892971e845ec87968fbf252c37089bb0876350456185530a0a1f7c4f18cf692971b844dd843b1a822b0c2a985050fbe33dc49fc6a913d5243618f831919c22c3467545c994922a3c23185c88bd72b6c2f585c88e9b1d341878bf891d315fc4f54803842200dc68a46df98020c4c673466f85a62b64337446788ce138a191c6df06462a242bf8aaa88cf0f6423346df86461b7a2cbc46702d6165a36fc5890dbd0c8e33e832315862e146a085530a0a33dc40187df0c6b18d44f348039a82154c294844f018e2e9c31747df806e030400b830b19ce16dc26e8c01096224fa191c67d086a18a4191890d1466295c4f283ad01920f1c324834901da012440843238646141433e84350c522d746de88030fbe15f452c4803902a202c27d8ac68fbf2b1c4f18049177603242be890e864719f421a862916ba0c8c47489bd14261f7c0248dbd17750c8e26889b5129628044ed8803072a0124191494b89a210d44da82ed0cfa18a45ae894b1b7a1c5a4dac451055e36f40be89b5042918a62a0859d0442155c45c8d27172e029404f817d049e14e4262818886470b3c19186290795344e2d9856509d9234e2fb849711a50b964678a9a85b705643c8422582d6119c10882db05ca089267ac44f09cd267e6188cf5133d25c64b7857d12e122560ae88949a230894108483b826620ea687c49116612e46098872e908f07f44234837840220da596c0491801277e05c80b30b65262e0cc8cb8903b0124596474593161dd40ad881c85e315641db842705e11cbe39781370e891cf605a80bd17210b0e161823a8273025c09c46fd8e7a1bf2495c5690e0109a613489de9173088445c454d824624aa09cc123027112fe2a684be9237246c45b45978072165a4f7c07300722a2a46dc2d305a2236c06489ee819f156418383b70852033a12ec58304b9342668483dc9a1715041db89cf016a2992509c0c91425342616c8c3487730ee411d4773860e15643b943b9877230d267ac0b5077205ba63ec26318f933360eb807a98fb09cc3cb4b0584c62c125e9c42917a5098620f88ea84bb))))) (q (q (q (ReplayFast.packedGroup 6 0x244c508885a82972c2c2f6814b16fa2254462414b8e8e052c2c18260927f15bc57680f514ed225620f814a8a4314841ee4109893a0422209c57f0ff9042608487d085e3118439b41098f72185c2bd8263111a020c06785d3006e04240b189288213174c4468083019e10cc2bd85830abe1c144be87591a96019c5e18109182a136c20982f114b922362bd88210bd9220610e8c2c9043160c2af8ba312262df42f8481d96e22d12138c57b04e10f2616a83c8819f157c30c881d0b3a2cdc067481d83b2033a3b7c57b0b061dba389c255112903ee02d80fa8d5f0a6c64042698a1a076c58f40cf819e1abc5d1855f0be2123413440cf8fa217b42ce80cf0176174c35740cf8bda020c2ce857b00e2157c38980b5086604242c187b90be229ec5e18285068e00641a98c6b09b6104c0678a5c8e2717b4357859d0ba7157c2c18b150ba51bd6167881c8d5f01c454c46ab82ba208a348c583162918ce183842d141d106e20d86e6879f03345d5407180e2185a0e1c3a5131d0556299852d16e901c63e8807102aa10040e1844f1819070e4a5815580e21a4407ec44f08663032038c1c3080203f42af82af02aa17bc33f84f1117a101c17582dd079e074c37a801500e10556157867f0abe13c445e8b4f01fa0f3c0aa440f85d60b746894155929e070a038c0710036055427043cf89e222f401783cf09c1070e2af81c30dc10d2e627850c83870d2c3558457136a14f402a840f09e215bc3198baf03851aae2af834b136a19fc27888bd1a521b84229810b15991a3e229868e86970abc07e894d09221aac1a58b4f005e1a441e7c4f103c612441a5855b0a7a2d146f88b35124e05441e7856e8d57157c370840f8d2203f44a68491037205544da8055081e245c21381c31871103e2af857b0b0616f46a5861b174629744b3821d081d055611381548d231a444da8b368d2326d432fc55f0b7a052c37340fd936a220407e463393be0d2a07ec0fd128613c429e8633163e1f42319c52d0696026c0be407189e212542d98071168909ae4478589111903f607e89b504d609cc07e461382f628c20a5c50f0d5e158207ec0fd136a160c0a58865162a09842b0868b0bfe1904355414b81fa325c4da858310421524331838f0d22197a07ec7d1089e03f421984e716ba18ca07ec44f0c2613c41ba852d166a1c4c1a58b810136052c5a7892701f9184e30989b5110309cc13546138b0626d429e807d00aa25342488b15174605f4309838f0d2215844db89cf0ab22d92309c6131102056411b48818e42220443d8067127d1aae33182310d5623aa4dbc42508262722140c8b305020be4414402183ee0082309c8230c2620b24a5c57b129526d64a182258c2e0894041494b883e252a4d8c0830c2d26ae58883390d2d2656212841f137d263e2168afe929f15ec212841f138525362af84e084e309c413987ba9297160c51b45d38af61b9c20f85d285e32ec417846f1928619fc37849499362322a2e9c583146e174c3dc426384e6098c3cd49438cfe185a378c2930432151c3788799197124fe0248bb48edf104c52e45478a8e1dba49dc2bf093524762628cb2923315042bc48418b161d722a3c5471356151c420449b8292126a019c03319991a2610f86888cbb0ebc32e484184022102465c4d30105231e1d78b06918b160c3f048af83162acc5bc47478b0623aa398c21102c630d2394cc4d0fc11c7e05e8bd0819f02d406746438c86193a1fdc3fb0b16163453f43fb931e16244cc4137803613a404f83fa826304dc098871e8d13107c1d786888d6b24ec35a81370e8d1ad649d873086ef0b5435a849e85af01d416b8728850b02f4494428385060a1c1428918850722bc14188c682570dec1bb409d979a23146394005825630f4630809d000922ce4a488cb050e22cc48e48c98afa32d2458c94311920a0c14288b081c72f740718c1e927704cc09889949253340c68448e58b1616044f540eb91aa15f446840e381c603ac5de48c5862631d2415cac91056039406d8bbc905730bc06f8bce8bd737ec5364467953e1a5220cca81083228b2153c57f11fd020e2db85eb0b3a0a9c04182af042a075c495417587da093a041c5eb0442020c15385410b3a05d40b587cd15d613720bac2a70bd602c4041859d18f617ac4af8221010615741538541016216740ba80470a66093c1fa84668f9b22dc1fec16314510f6e02487cc854f020c1fe867d07b614c410888c507b6085415345978cfa13821edc67f10560dd42cb83db0e7920ae1fe80830e5719f427145cd889e2d821fec08307fa1494298817d042217ac3958289172e200c2e6824f10560622395c3fd0a620844462867e87fb020c2a085eb0b3a257c110855d07fa0a246598803049e13146a943fd810617ac2ae822112be15041fe872b0712110465988031a2d1cae11084ed016a16cc27143fd89c2020c2f5895f07fa0884472443f8d521cac21f48e59a1e138a462c16b09c50ff6110854108820ff208ec11d023e37dc6b180f687ff0ffc00b83528d4b0f645a845d18ba204e2201c4030d4a0c4c18e8cfe880733f4603831719f5020e2db8083080623141578df50106100c46cc4590e01231615788b7003206f454d82148807020c20182af016e17ac2ce8ccd0a19100e0418403017610ea201c403112f350c462460798b2) (q (ReplayFast.packedGroup 6 0x37c40de80151665093629884f10ab62f5c17380bf1516027c0eb8d51049913a606d84d10cea15f427441f58fbe165c0fa43518a0a082a0fac4e10a9613743ef85570e8a1a444ad85050a5a14c4387835103ea21ac27d8d728e1f13c4157850d12721a240eb824f047e0bbc0c446918d221f7a2bac575102d1a2603a88d88ceb201413388988c9b10dc6a1463789e22d1222fc53d0a6614b424983ce85e3117c17843cf8aba15941e7801a85d706241ac416d89e205b417588bc8c2b13c424a8165047d174e29985f51a0513a64048267113906763bf819c86b315743a3435190461e02138c271121a15f42ba42d7884e0d6215dc0db144d09c640d8267115506764038267113505a60ce89e911d1036e32686370442036c2a08271093a1c6c16b816901761674058824b0f9a058c57585d3037a042c6bd813d1bee114c14a8003010e11ac1a882bb12821c3c4528180849702dc2ce855b0442011c12582950386020a0b4c2d70e36193431b822101b6127430a859d02d2058c2748675100618cc27146758b3a058c0b487228c2b0b5c38d864d0c6e088424e81e10ab6088468583b7139e109c026859d008e260c623824a85af1c6c2ad864d0c6e036c138849d0e4202ec2ce80b1016e1ebc0ab81630036218c39486150cea1a2416b84e28d131a2438f46158fda204c3f187f50812185455882d30faa0b5c3e347298ba61672390c71b0c6e0884390859d1af61de440187d90c6e08842ad859d02d21ca446d47798c6e1c842ce816904421c6c46d818501b6193424e87239252138a390c6370442127439081e08d131c8c34447298a822472390c71b0c6e088424e859d11b602f4023471f84da25ea38dc0db093a136a344c26d12e919d613689a68cdf02d438f464d81b61b8231bc0db0b7a099c06d8271121915d613388a684cb0994224c8190b021eda134c22110421dac0b1859c81b7155c3378d41086a10e4200867d01b609a4041859d02ae112431b8645055615d231bc3cb15ae34e416988268aeb18c425382d311251126041867684d319bc06d86370aae350421a8439080219f429d849d0c9a15d40fa8449055e14341348dbd00ea0bb44d98180889319d41e3863f0ca2099c447888b115221a422487208aeb19bc33e80db0c9a15d433ac3af075a099c44445758aae350421c84010afa15d4133887c8aeb15f433e85750cea0574451464d8cde155c6a084350c9a1a2231bc5571a82127421a867d0a96088431b454b8cfe152a348c5571a8210d4061468984ce2212326c57d04ce221a320c15d103d036e33785571a8210e421a867d01b6020c2ce81570e52231c56b86450556129c31882d30f8518de3d781e084cb15f42c587ba81b719bc2ab8d41086a10e4200849d0c6e036c32087a90ef21ffc1d78675114609943da46418aae350421a84390a760abc28682691b7a01d40a982ed0301036e06d854b83ea15f443540db8cde155c6a084350872100433e86910fc21fcc38c87a10d121fac40c8b09168e19042a5846301b61932348c86d0afa1fdc38d87870f4634e407a863f1b722cfc15446378aae350421c8435080219f4348815f0f061f843d086890c6d1a462be88250d2121b62be87e48f531ea4133826d10d91ea63d682650ef51de63d487788cdf19bc3ef859d02c621ca449c26d12d921ce2d7886f8442155c041868109aa1daa3c0c7810f651ea613287a88f931f243fe482384da208a435c86b04ce09b443c486b96561eea3ffc7a504ca1dda3efc7ff0cbb1f7c32e478184ca1e02411c26710e51aae10381fd104519ce451815d0ce5057e0af86ab0ed9057e0ad815f0f05208611087af1041216e6a98b328f5f08842ce80b70162011c599477d8efa09b4133886e8efb1df413287ae90432e5c3b5c189189519be33f85ae825704ac1d4457585a619bc2538575148903962c4857f1031037e0728bcb01be30aa339c8a302be1daa0cec9e917cd064e0c9819c81cb036c0728bb8833b19cc49e8bda832706740c981a117d11ffe13386da8fbf16243e4c57d0ffd1f164b4857d12c91d56517857d14611d1e1148b40869710a405c834a8df314b44938383070e1be23a2c4351a851c8e57083c88b1f05445c0427184e2163c33f40fd81fa020a348c7c90fca19bc3f746418c820f2a347c49d0e891a263e282d30fc1197620988188b1f2cdc2ce87d104e235ec041816302d2157c24e84db0ba624a42c745d388a60abc0eb87008b1f156c1108541100622e43e584c50fbd16162ad8221100637e22a4c30708522f4c05a837f009a0d0416c801a869731a45ad41d98bfe37a2084c61703b20424446834b0176174a1a5c55f111a04241a586e10a4301d449586b68697042444680830fa202ec33d85430abe16142f842df86fa0e2434b42618d1e0d2c08541098af6098c084414b8d6e0782084c617021215ec0a5808304c21524660867b0a8509862af86e10212163c279814b010615042bd84510cba160c13082df0a410986246826112ce28dc3448a7a8cbb1d5449f89628b1f1f440a5808302122c2c2c786910b09163e1d38451086612222c2c55f0dce352c5d1841f15d1098647688fb083e19720a5c57b1616052c130858511262df43ff42618b1e052e084814b0a7e15ec13084f30bba2084083872310d6224407a8b0e84c317b4585857b0b06) (ReplayFast.packedGroup 6 0x311c6ab8021819605f2000c081000205940de4001810237c4344810706be14c429685250a5e0d5427881bf056a026c5af81350276010404c81e5012a249c0118363070e00040e0820b0252008204ccdf1027601041aa81bf00160db40e981af0382058404c819103d203dc105838b071a069c0fc82b70c1a04a427f40f78a1608343f980f90f41020629682e90d1213c40df82b303c617cc040800b06da026c0018927027a06bc09a80f3023a12dc6ed813f1ae603dc27281f3007e2eda159c56909e212c415983790b490ace29682e9099e1a2427883e709d215a4258837305660e1c6bd820a856737cc2b484b106e60e0c1a185011af606045af813d010e1c9c0e080f3041e09dc5cc82b28a0335ec0b044e99be63542267c04d023b047408143e79be60dec46143e38c2a18da07fc21f01fe0a1c30883e304810f86551857d154d0e7e2ab808306121354326826886131a0404142f781961e1c12b879a858333e42e48c48856b14f411f85670a7106de6698ccb07c233420d9c4b105d9065e20883e680d70ad41ad860d073e01aa0bcc3d9135d034e18681b7161a0c2c1be801701a6181a070c0110b31035e00c81870026014406b801700320384493838316720dec39340e1802601440be813b01c2082c00c8161032e05e40d781bd027a1394408857d102905e6105813b0a5a14941a18383041e133c25e81b281af004c0288019030e035c070c299070e000a06bc13b0a5a149400b80190416038425a84cf05ee0c24160820f124e06f408580d702c204f46da8178898b131404180cb09d2217c3bb44e98196099c12b878c8993114c55e44c591ca032c5cd87a4897f27ac43b844b8896131443d444b926627ac10e84bf089619f446b8b1d04ae0a1c28e8240898b020c580444b93d6032c30d88e50afe25bc4ea80830e8a19f443d89bf0bbe2c7213cc28704f1108e28a86a2880f173c203441991ce2dec190831517c1101e4cc87b1040220f21dec84b03fa1fca159c05d03e60aca12ec0cb04ba1e621dcc11b014200aa1abc68f0eea21c40ac883c869b1cb4357813313210c1e39781331722264a0c9c1930a010bfe5fe8c03088a2f22152c2a50de62942165c2cb069a28fa165c35701250a9637985ea848f091c3b087ab04061faa123c247106e25fa14ec78905171eec2c5881884e3020c125c8e512e1091e103884683cf1e2c06487aa836f2dac185419d928e18a20c1cc23176a0c4c6104167807a010c5fd4127845234ba06dcb671865032e0ce81b7049616742968037054a01342b480cb02ce036c0c184d30106152c10c81610b0a02c448d8309021637dc25883bd1b06069c02181b9027a079c02e823d052a021c14e81271c220a2a0c1c2cb084e0ee206dc19d054a092c2ce80370196134c268804d01b6101c4d440db833a0a94125859d006e032c269808309a2152c02680bb0206086439981610af6151a065c1b701b6032c264867d07f5032e0ce8221036e092c2ce852f006e013415284b507be020c18381a70cfe058c0de813d0a92032c401863304e1032e041830d053608f40588a2902160ac46fb82ff0c4618942dd8ded1ad6032c14580f7010e091c0c1813a84970a940db819d049612444f8859c849706dc0ce82210a820a945758597006e106406d819d04960a940db82210cde14242cb8037099215044be8219008e125c3e583f509aa16dc2ee8423083a066a211c7b10b162012125c24b033a0a940db822112be16742a08aeb0833058c4f0801b098a0d62125c19d054a06dc110866f010613544af859d0a82157406d8919132e078429987cb04960fd410a804d09d2066c2118418854b06740db85d30a9619d40dc859d006e112c02682190a0a04f40b0820b0d220a9408146918f3a249427d89a4889716742a581b907be08f40418d531af60c341ac813b027a05bc34a82b1060a069c17d8d9d089519d60ce85d3036e165c22fc03702ce117c4f845d38ba606dc06d8683099117764b5826d0f81174e0db819d01060aee34084da84e712c42ce41b784e606dc15d84d10c31173e2e781fd10a1173e3b3820310090aee06d8273057514263ee826d12ed0aee464880904da2672139c1b7033a020c269819d036e020c26a80db057609cc27442bb833a036c0db808309aa289a0dbc2d7033a06dc2ce82bb095e167411080b110b6155c29288328577167411080b110b6155c15d41b7836e0b5e1398ba2836f14240ce82d70b2e152c0b38bf1036e2a7c2828d4d18661f142f88c5d12b9165e2ce819c8a9705ac2ce450985ae06742ab82210ed6059c2ce44e9901215ec40342d7833a0b5c06d80b509933144403826d133502d6110855704d202d442d859c85af06741388083135a136a138c19d0b3a09c40b180db10de1bf2138c0830442036c0f0864d0df9093630a85d307b906763ef819d135a07d659b8270833b152c12687df0cfa142406d819d0a7a13c40fa82d70bde0abc1548b1f1b7a1be4297846b099a091c2e742d781b61f7c126867d033a152c06184f105ae245c4e784b1017e005440e424d83ea1f7c2a580db09d2067429e84f1049a2c7c02a89390fb109360fa84e90a961f7c06180db033a14f4278855b089e17740b68531020e014c6fb824d0b2e04f451588db06a613240d78d7309ca01e40818b370ea6043c04a45978a62))) (q (ReplayFast.packedGroup 6 0x63a1f5cd43125e01fc1fc807f125e16dc3c7819d06fa0e2c31381b519c20c6c679407f80fe0fb21b2c57f1215073e1d48369177d05a60b4801d192a0654601407f8b9a24bc0e78a2f039e01fc497862d1a86294c3b28908839f01fc497862d1a8615f452a890b0eca28c203fc92f07d61d542108ac302ae020c26b8d411a8624bc1f685ef086614a4063844103621a64166807f08be073c481874b1002213c22489fe839f129c33483650afa203c502875110ae08040e7445f82ea2424501874f10aa1126064825f15cd10864978420888318b46a18b5c87db24bc1f68a870afa2a121f6c433125e18b46a183ed1216203c5ae844087db24bc6a183ed0866350c3168b5d0afa05d4220c0c904be10346224433925e18b420943eb925e18b41f5841394aa15f452943eb878624bc1d683eb01062b0c26b8157082610cc5428a93029611045014433925e020c26b8ac302ae15f4219444185aa2b641e4414b8106135c6a0852b0a4a17bc0a54433952a1acc3188aa0882715fc20943eb87d60f0c0614421914215f444f44138b122a92204c17b07e90fe60bd825507eb063400e43ed8afa24221f5c5ef0db50fa62c1841487cf11743a043b592120be4479426d84be09b446843b3923e2ffa1cfc16b04210de6098871086e705ec46f43078ebe080c3d34131860e0804098883b0e390db6176815306c71fe438b436180921fc2184c0cb05250bee0ed867e85df122c389815d0cd90ba66188070800300042d142e188a60dd2164c57d02e90a1e04184d7073d09ee22f849113e105d640c817508250936171824c82ab149c0aa424181962e6a0d6c4210de9055628f81548357107431e41a38076068a0bac449103205d42bd881682eb05d42f7843508721f840418783035a032c12b879682eb1c640ba82410f060c2407b8083101a10e44d68ac31a821e5c5ae84d702ae35ec29481ab01d220143f0848b03621a643b687d3022b0454250424182ea08b406187450f2e095c33185fd0c12086c13d87eb0482206414387a084f708b44f680c2835b05d43d0867d0bbe1faa0d5c23d0612020c07b87eb16ba203445784090192154440c81ab075a191431f82ab0c960fa41f5845b08c21ff421c84811876135c3e984b9093e20120d5c3090c9e1faa0bacba3102d02de2a085570442350c2ce87af0b6e02dc023817d024305d42bc40958b0a0252032c505198d018e07a8b4d04f637a409085fd0c0a19446dc832b1a0a16c408983b3076a06ac0d6806500c635d215bc67910310ad610082030f7506d60da806b14110ace2f28de0846708040ac85e5148d04760bd811c834b057410381a50466178a142c9570afa255213cc2d102ba24c4389427785c211d2134c433086e1b82131ca3913ad09463a189f8807b0b8c2278433006e00f20fac25d010607d2122c64f07960b3c58e423b806e2da2111c44f084e122210fc00106e908364c58bf683e314f45d941eb904a202442981591139020604081eb04be206a040c0cb010107ae0658263122907a6065886704ce0bda0e2c0cb11aa09b43cd41b1817a0a1400c81631a2102062be8080835f00a41dc40a1870a0dec34b40318062028408b80be834f0b141fc41999226242c27b890e80d701ac0da4191980a0664663414596463012094c8af0039047612f801c81e3123c27e80f0821f0c945864101986e2f7c06c8c6c81e306a410f8278814b2aa4503844714f1023e0b582188103244412f881680d713ec27c880a80d31f9430988ec803b007463740578aee110201ec0c3017e029411d4025813e05e200ec01d1ae22faa00ec04501ce2ea4656809f034e020402280e7195a04a402b8caf02462ea404f808f007a2d245a5811d01a215741ef83ed07ea007460c803114ca16cc0128acb0852155426f4025994e2d245a58211029205142bc81d70bf2327464f8ca50d0e01a45c5401d96962d2404f80d107ea0fb42ae8c5b194e32bc047801d021e009462d80f10421009600e809f01a20f7c0bc8191194a164c035861f004a32a2078cb491696052461385f9059232940358ca8810301140738cad00ae2ea404f808f1bbe3064040810d0209020605383ed07be0d84653809f008a00740408ca901e205e40c88ca516aa0d6c39f40f187be15746538b49169608440a4803718f617e42bc8ca50d0e06fc49185928103029c1f683610aba027c5a48b4b0362309c10880a707be027c0bc8191194a164c30f80259aba00941bd8caa80af01140738cad02522ea404f80811832040411e8245044e08840c881af194e015c6b18c5a80af32bc091808f021e015a034cda10b25015e0788ca3195e00f403481bd193a07c402b41af813e069e1f980d08323027c0bc8ca5008a1a1c18e837d19550406022811c80d3316c6518069194a00e41ec80c5047232140e28523193901a6651801d00b200f42c9861f1b4235746d4806903d606fc10a8c9e810301140738cad025232bc091808f007a020202bc27700b6015c13b805b0202171c03b4081806214d42958ba9013e2d245a5811d01520914113822101020f7c1f98ca3018a0ac465383d90d0e0bec6d088bb037a32720b2c2231039058601c801a8253383c5d4411d9ade2ea207cc0cb111a1e5207bc4d50105026630a84d705dd02562ab868304d102062b28250800b18ac00240238006) (q (ReplayFast.packedGroup 6 0x10e4217840100b2065c0d3816c80b3016c02c869b02261ac20dcc10706bd069e02d80590b6a091417a86a0832f11445df416d80b6016434f86dd0227190c089415180be044403f84350872020c0a8414d80fe10e40418435029a054635d80b902a21b320a6c07f0872020c360807f080210bc21c8083029a06fc21a80b902a21a7422981af02da06560e58b2882db01740dc813c829b0a8c2e586010b8205341e38517017208c20a6c64f0d790446386857d0e0d017e0ca814d00be03dc14388af0bae15fc0b6405f834e06ec55c81cb00be016c088826f0b721bb403f842b0dd1044603f805b0ca61964221834f073a044427a81d50bae078c0ec83b108ba065c36541e380fe10dc36641d583c6135403f86d903aa10ac58e41e380fe0c340ea81d98d9e10ac36641d580fe017c1ef826308761b1434e859f039f16dc01041bb80fe10042da41a781721afc0a886d0832b1bdc37781950dd60ec402d805f034e113436d8659073a13d414241a781ee0a1c45786a70bae0474363419580fe100421585b50dc505b6364811d0d5905462e184f4829b15fc3864147802e1cc44be40b981720b2417b4117885e1b6a05cc25f04ce032c432857d03d1014621c86da809b0edc05c81ef009a014405d8289007614fc08b874305ba156426c4117807602e422b83b703de014405d80b3009a14fc08b8c2705ca0dd412841178ab201340e740b9884e024614486e080a3014401d83b70a4a0a6400188ad07fd014614480bb022e02cc05c804d00760edc29f80910ab2125c0fa805102fa2cc41158b87028e054417281e309e22e3c3704091809a1382039ca8502f623fa026c03b17620132029ce0903c9013602682e305750136214804d1af600dc1db805303fe027c1b3405380761a045d8873d09b50136340803b17622adc2b6859517c62dc40f18d01122e013421480531ae22a42029c25d16e235c4029404d97c6165401d8bb1085201fc5b883e309b500ee039816d032a05340d380910076032c026817c8123065429f807302da05340d3855d076e0524214893b012203342fc41a7885215741db853f156e15a401b81490376126c18281a706fe35ec1a041bb88520edc29f80910bee033400d4195832a05b414484da832b032c0ca8d7102f906560a68429076e0244066859500e6157429f84990696234c5b9856d032a20720a6c14d02db01cc0dd84ed092a13c40b6859505c62f8c255881c82db01cc0dd84ed092612541db81f1051214fc0b683ce839f0a2427041bb8ad2139c29685f5019606c6028817c801f003c05f41958022163a039c535044208a40ca80730bea06c456e80be8363065409bc9170dc1033e117841480e701cc0ca8229044e088406784e308522f8c09b80be819f01cc0ca8229044e08841db842b026e07fa039c229044e088403980bf019e22b20cac229044e14c401c801b081e0b640a6c28909c501ce2798073006e2d1209bc3b716e615b422b82751039033e114810a80a7033c35a801d18e631b45e68c77182e06541ad87d4801f03342ae800f00a60c945ac40538666003e0668017001e00542ae805317122d641c4813680a7003c02983bf04521574065853d06b205f40f8814c831f35ec0be414b87be1ce423083e6825f030c2fd8689025d04563b286e281d32f640ec860a81a712c430740c79ad20ee204dc58915c901fe316807f1586350c06a8d7b06cd01fe063809b1a8601fc2be886680ff01fc04d892f1a8606ec1648786818f026c03f892f0c5a350c0c780c701d2219444c80c909ae034c25f40e9810622bc0ba84d7023a2412063c18f00fe3504294892f0c5a350c24580c7039e020c4578ac302ea2d740ab8d7b023a03a447f85ef022a23ac0a583ad06ee238208ac72503623524416811511c1073e04d807f125e350c43281750377063408e40d385f210440698b5d18ad031e6a1892f00fe026c2bf88a9018e244a0c7c09b00fe24bc3168d4311e6222c063c8af023a05d204dc09b031e01fc6a085290c5a350c0ba81cf03aa05ec4798267018e23ac2ef88be818f031c0dd883483ab350c497818f02ea0634133801c839f063c04d822d00fe3504294892f0c5a350c0e785ef018e030a0e7c17507f223cc20688fe83432ad42fd419982f6095400e409b8332063c1168d410a4a350c1a2890503aa135c25684b10896026c0ba81a10bde2f1c06141a18c5a24bc586807f1a8623cc17c8d410a4a23fc0e7840b083218d40d08c0e868b063c03f892f1a860fe40ba41d58332063c497862d1a86241441684d70962112c5868175076a05641338c8e8333063c166807f02ea128c0ae8669071e099c11b418f8afa01fc0ea84d71a8624bc0cc83f9031e0b344048adf0cca1e1212bc36b0751075602a862d112d06663168d4311ea075426b8345082201fc3168d4311ea135c1a282f9045a24bc0cc41d59a86241c03f8d43045a1e6c0ae81e90bcd063e03f8d410a5218b46a1818f0afa23d40ea890709161e6c3518667066e0f14063864f11d907560c7862d1a8615f447a822d00fe3504294892f09ae0d1417c81d5033307a40cc41d58816101448080c711d90666673838b033233da0c7c07f1a8224bc3168d43031e135c12b84090cba14a4063821b0afa1fbc3f28809075a122c1bb85db0fae07543b8418f84ae0faa00cc30b0032) (ReplayFast.packedGroup 6 0x12c36d88f701722b7c06486050b360d8407640d780fe10dc21c84310252045400f80d7022104a60258050822315fc51d40d78afe04a2025c14f01ae012c21c807f028d03a62be815481af04c431d80e88097020c2c38083029603a40a1804b0106033c0cb86770356261a025c04b0106006c04d87ad04b61e42025c04b0106033c10c80d70b6e2fcc024826481af04440a6404b829603a402584f3051213742a985b70d86350423680830036033c5ae86a50526169c4158363054a0b44141404b803605840b18c3501ae020c317844f0095058610885311a0e0594108414b826203a431d84d70295053e0a780e90afe299a0aac5811311053e2be80e88297020c0a3c0e9032e2bc20a1c581130904c62bd801e8243017c00d40d38636033a063c56b0a7e15040a180c70262048406941438a7e150406140d39272034a098c5410171034e0698af88243213429d854f0dc1034e56080d91649033e25f87bf0c36092c03f8271097e15f4262842f086a2c7449a887d0bbe270a066c219191102ee2b0868b0bfe160c2af80cf0bd902de0a5873905e21cea05ac4bd19d102c6228821e815700b4017823e812b185c2af86e10b06032c04a80ab0196157405880b50b3a257c04182211af6263c0be827b12320edc0f040b5816215ec2c180b50802107c57f8a37139e003c48b40b58b0617b405880cb0af615842878223146d02c62af80b1084a0e9430d40b1819615ec2c18561016217b42878a37084e273c48b85ef001d02c61d280828157160c0658095015600ec1d2801b132a197a055c5830196157c04a803b08d61b9c243841f085a006c32f409596321dbc2b040638b062c82006c00d00c501de006854c80c3003403b4057801a356a023c397050900de15b82b51086081c3b8401b84e2001e06680ab0196075404e859d006e033406580ab03aa0674354817d0a82001c0c183350036015c6d780bb087609ec02340578b3a032c0ea817d019a02ac354819d000e060c02b8221073e01d409840578a8200dc19a801b0df601ec05d81dd00ad006e23f851906e1001e09080d3019a075406580ab010605f40ce859d0242085c191809500c2114c08d80b1017600dc0b382210e56029c21e8557016e02d459981bf02c61adc5c9801b000e0db434681ed00922fe45dd853717f9048604a80bb0b3a00dc06680cb015607540ce86a902fa10ec13d804707520dec31040478aba08842a080470241025606680cb0156075404180950262152c1098379064504c60418095019a032c05581d502fa085c19180830e2204c426e82fd0b090256069808309c6155c361809481a7150406581d502fa033405586a9033a1674257847e819b09cc069855b005e03341108541019605f401c809f0b220f4c46940d384e61372066c221019a1f2c10881850ab6032c017817d044215040a180d3044230e40a340cd819600bc0be84e102aa08842a08557049e0afc0c48d53116e00446a183d9196502ae0d8814f01560ae454e822101060a544608252815706c415c8a9d0442020c2a080cd02c202ac1c18539052a000a0b0c02f019603441fb817d0a0503360d880cd09862c32066c1b1029e033415c8160829f06c41108083002a05bc0a78295049105be00a802f05722a741108541019605bc06883f702fa14e20b7c01500220ae41b383d905e605bc2ce41b18396004c1108541019606c40e482c483970df40e581d5805a16720e5c2210106072c0ea830b1a860a5464341d5819605f454e82210a82347c26184cd13821f2c1fb80d08397032c110808309c60e7c10c8a25136a151a0e4c5570996138204dc25f013606ee16b80808137032c04d81bb122609b403f8439054d06ee05c81bb0106090204dc0cb0392032c0dd84c500fe10e404d41c98b1615f446a41bb837602e20e2c2d306c506ee18680830376032c2be826c8347068c35b81b283770c3405c8083038906e62bf801e834f15f400f41978b0203a2025c01f0afe012a0cac8cf078206f20b6c41d0c71054621a807e829b0ef44c4405180a201fa094c76511ed045647181151419044655f8a4b1071007e00f8a7d0222044e0748891025223ec00f8a7d0226274c218843715c62912094c0e91122007c53e811313a6032c57a898d00fe193421889531446177c52240e9803e29f4074828715ed03a63fb88fb04be03a457b41138226007c53e4113829a134457b8a6d14f61fdc089830d010601fc44880b902ba12940948a22829b0c342db8af70fee0c3404180b9009229ec539850514ee13dc6024129886a162453441138802109453e811180fe2bda074c7f7047a007c53e80f701d205ec53940e981ee04a2067c881019d02961548965014a10544d58082814b09fc0888a5b045a029448880b901d104465888401090610b451a8083017210540888964814b2c4420080cb014a120c51a81118bb229e2052c0cb1bd217f43288a5b0d2e0e8c5038a790dbe2db4554405f80be0eac1e883cd133e134c54f83e10dc22584052857d141629f42238aac80bf0b8c1ee86e080bb05640e4400d801a15ec2c187088037156c2a08b27058e006a02dc15902e9003602d800d09d61c2202dc581001a1b5400684ea80b30ff42fd400d80be044403f8439086a020c02c8453035e01740ca835f001a04f202cc05f022205440dc814d00fe)))) (q (q (ReplayFast.packedGroup 6 0x25434585ff044a0b5c2af82370b79005e00b8453004201c40508d7b095e008c07640178af6008403881570abe005c04a868b0b061ee46a585f107421d6403381cd0352259a00bc57b003e008403887051746157c6a585830f7217c43ac8913068e019c021861d156605ec60d8353002e04145e18c128087008416b84d3019e26c405d80e480432a6401080cb0211009e00286e08043008408480950d1617fc6f48062804304242f680950d161984585863102ae1672005c5c518521d32004c2cf019d000e15780090042002400280751ad2074c09e8d69000604d46ef810303f204fc00f8df708ca11141bd800b070e0d4c10781c101e6060410582b1008611dc01381f301f60a12010c5690ace2d14027811a801300242b48d690e0100260be80cb01360abc0e88d570172008c09e813b0012020c3e683870282083c18682b102fe082a002c02108a6001428680290106052c1ba4021800a1a24229837500c20084269807108cd0086002824d08a605ac55e81d7055d00166b882af000a01f44d58003870a000c010829880fb114c07681db0a19018621c807e800b020c2db80b9000a114c157817d0023076c0764005800a0544271400580fa020c5ca80b90b6e033c237810d05360bb4062801109c601fc002842f08fa0b7c0688b77037a0e045628183013a02dc34681f30112048c1478060813310140674081845a020203ec521013101e6218807e809313cc22880ec80270f4c33540078092033a002c0050d52032c04d8155061a020c14e8293080500160b1848508a215a42b686970ac610bc21a830d0706030c041800702da004c261830d000e020c1498217018e041c05481df0096058403e800480270a4c18683830a36052418580ad002601e4054804b02c2001604d800482db0c3421784d1054208e40a4416599be33642228c6282c7058c1f880cb07121aa20b1c389087d058641781c51161055605c86a8829f25fc2be8980818f031c0ca4127818e049a0a4c0c7165d051e0638d1e8287031c2bc40a9818e02a2098c0c7171904a60638b26824b031c09240f9818e0522076c0c70add035e03f85ae810303e404040bb81da035c4d88b130fa2055c25889170ede150c05d411183e21382076cb1300e2035c4d8855f01da0ba45eb84010a8a158434585ff0af6160c2de8663122503b606b89b1019e03962af841b0cbd035e4d88b368133114c2798075115a27bc02781771689012e14e882a803f2bcc00f8083017203b4094835501ae01fc00f80cf009610ac0a383930752026424e82d1029d0266094801f019e0394167809901ae01fc200808302221dec0a18762822304a400f80cf01ca0b3c0a380d700fe10041e58645060206b2072c09901ae01fc025842b003e020c09880cf11c6220c4228a1f043604443ed409981ae01fc025842b0252007c0418131019e026416788e31106286c26887db031a066450e4099828e035c03f804b085604a41aa813102aa0264268818b01ca007c06b813109a2020c0b088f9111e066453841618b12051a0aac12906aa007c07683a9019e051c1c980d700fe012c215814f85da336a0a3c0ed01ae01fc025842b0252100400f80830262033c47b86db159e1b8a025c01f01da020c36d8131003e03b409480cf037223dc0258a6104f21fc2025c0ed147604c447b80c90436012c00f80d700fe10ec22b8b5d02520d5406783a914ce0e545818375109204443f840ed803e020c06b804b0172114c098807f085e2d7421a81af019e03b447187db028e2832076c01f0106035c05c807f0252100406782cf029e0f2c324838f1bd21e7c094801f019e0b3c0a7808301ae02e403f8401079619241c78de9069204c402480ed02aa032445a415581ae01fc2178944829f007c04180d7009602e4229813100fe10bc5ae8435035e033c430877b1112051e02480c91775050e098801f019e05b420b821b05b504a606b807f0802007c0418131028e10bc0a188dd10fe27cc10d80b9019217842df812901d9053602a814b817205f20a3c1470287012c099c6890cfd04c602580d7003e073c09881430265051e4fb858913e9050e490895b04c104ce0dc8ad2826304c425a801f09b904c600f801b0196069c0988a7514d6223c4a8868502e904c606b84d114e104a600f83db019d0456185810f0585007e00f80d715e601fc21c857f15a1044e1ca80ce81d30b4c067404b803e03a402580d782622572025c04b022502de66f8c03062633a2025c11501ae0a24236864d019e032c02580b70e2a012402a8c028097035c32680cf00960454569858912a219540ba404b809609ac08ac07f086a044e02580c281af069c06b4111809208ca077c4f1178e09340168b3702f9035e06b813114f1035e025807f0802035c06780ef086a10bc08888611106222432780c9017219243bd8349096504460d3807f01de10bc5208111034e1d9447c411180fe03bc21a80d7019e100402588e30172032456f8605022a1f6a077c0d7019e01fc200804b01de10ac08881290db623dc3718adf043602e430186050c720c0c19b82d3078e29842898a670fe213440898a62825315fc088411389f61302088c11300fd03be0778111003d04562cd84b281df035c067804b111223bc51d873715be04cc05c86050b3603bc3f341118afe035c067807f0802) (q (ReplayFast.packedGroup 6 0x26c2db801702d6134410c84bb156620a45f9811d0043080401040198076006201ec06b027a203a01dc00900c2020a00cc01b0526006400dc0091a8610e400d4019801219f45ae8019087216dc41540199ae2038a00bc009002e10e456140178012020c00d85b7010e00642a984d11a8210d400b88b1053a20bc04d800701d22f7c5fc815b05da1adc25d4017801219f400d8b5d01060a4c2db804b042e005a00cc0090b6e006c041867d00760a74140809b000e2fec00c8217032500ee00480830b6e006c149867d16ba22bc09a804a802f026c5fb8c8b033e32e200ac2ff03060252006c44f01ae002630c801f0dc20054004800f007619fc2de8005001a118c2be81aa801b1b8433f8005001217c400a85bd018e013c05480710136052c0068017000201f201dc009001e010a013cc0119ba060c67340158dc203f4004c009002a1bc2004c015042a009c2ce895f007602a404d8009002a0274100803d14de0344658403d8c32009c01d80a90136002400a809d040201940414027804e16f200ac0090afa00f400a86e500fa186401385bd1196005c05e85110be100f603d8618807715f40044015801215f434480150c32009c2de80710d12013c04183430dc213cc024801f074e041c07a8d191ad237da00ac5f10dca013c30c80270b7a01c404180090dc20054024801f074e005c08380f5091a2c5c28385ac804f009c11680c2804f18640138009174215f46a7809b02b208dc301808501a20172004c03b00121b9c30c803d082a016c0338063014a03cc2ef846b0189018e01e8415016e06ec03380b1014237a42fe801f1b7203d40d7405b801200f4373805b00ce031420a80f30bbd016e00b803d082a1b9c0338081003e271c33d80e8807b1864041867b0c3200542f880890dce03141d6803d000a02dc00f80670c9e03d42318afc807b031426d803d00c61d242ce403d814205d404d808901fe019a00ac083152e02b42698d6901ca0d42004c6e70176002432780c48013186437080bf001200f4033805b01de0284044801500c603c42f840158c32020c4af81c3002a030205dc645064e016c07786190dc202fc0048089007a0284033865b0be1016e30c80090106134c05f403d919600f2004c0bf0c321b8437380bb082a016c01e80f3003e134c004806680b7105430c86e10dce02ec050805b0a2a06ec11885fd0c0a19441958067003e16a406d81a90149016e050841500b61054067821d00cd033e05d86e7082a022411a85fd0ca2007c03383af051a15c40d340bf802e022405d86e7017a0f24322863f064e194400f85f1091a0d1c2b98656817b0ebc00f40ad874e09da004c009138d028e051807f02a202b43de8455177e19fa056c07f07b2135405180f70b6e01fc05c85530166130c1c183d7079a04a40d28147167602b41c4801f032e05940bb82fe8167024405e40a389aa028c07b814c8147135402a808782fa050408180cb053a021a04acce918ca1114671409181222fe40c08cd68123033c0bb8bfa80f700f4370404d853e062a01ac1831995003e1448035001e138a01dc1ad012900d61448619001e020c01a8289076e06ec04889cf017e16dc051817d022100d614480350da6013433f4035884e17ba007c289012233d426d84290ee60a2401a813705ce04fc07d803b001e01ec059892b081d04fe4e786e0817b336c5ff818319c900d62ae803b076e00d405e859d0196063c0a14035806a04fc227842b01ad04fe51e8035806a06c409f842b00fe0fea09fc03514860b3401d80cb027e145424688a30462180c1558673094d04fe0d88035085601fc3238035148606d4166813e836b290c166842b00fe00ec0658175126e21020d8c67d006b06c4059803b0dc2245c2138aff006a2cea0d8c00f026d06be13e85f0835b15fc044406589a601920cbc19719d900f626d84e1007a093426d80b1000a13c45cb881c807b138426d800502d600f406141ab81e606aa049c35d00da17a404941ab816e019c55d80c48353116c0d3c6570be106960be8198833b001c5ef4199855e0bec076419799e2111463341958b02053a05ac0b519f1062e186839a819f0c3c0674185862a033a0c1c313019d060618b80ce82ff0c640674177863a033a0b7c31f019d05b620e80ce82c70e6406741618622033a0aac321019d040620880ce81bf0be4067403981be0402007c039001d017e04d82b2807b017c01e414b81361a120a4c09b0349004e15e801280bf135c02f4141813605f209fc26712b104f625a81b48277026c106413581362522096c09b175904862c08356821316340a740f981f204b2082c393019d040e184817c80cb03940324017802e289a07dc0170241029600b80a480bf005c02f40f3802e15d2077c01707c1039600b8a9e81a3005c49640c7802e1c2a062c01714b502ee00b8a06816f005c3ab40a9802e206a050c01710b1027600b885c812b005c5464089802e2aba03ec017141501c600b896880cf005c4b24063802e2442027c0170eb5010e00b8a5e8047008c42a8207107d008e0fe8201134100860fe88d0802f005c3e84015802a0baa00bc943002e02c40104017804201c40ab855f003e005c112802301de0fa401082250af6008416b855f0b0617c437380e512260ebc067825909a6123c30e4023804201c400b81570042) (ReplayFast.packedGroup 6 0x9a000c083019e0002006c18502c205fc0128cbb06622fca000c00100d6162c552400181ae013c00980a5003a05ec01b80450002019405a891310ce241c0a4806e8003013c00980a5003a05ec016812d014202d447a800101be026465e800d00d100de282804f0336004c052801d02f6036406d8bf301a201941948325004a32ec01b81bf00260e241c18cc5197e11c41658093088a30740188c5e81a30df406840db809e02d400040d9803a06440a284bd041100de009817303d600da06bc0b5031902264fe87cf040e022200cc0190752009200fc463003d012606c80d7021e012467340d981b2034c0aa8bf881b333740bb8c0081af06140c08c0081ab03545fd816f19ad03560b0817f17f10346012815517e5033e04a805a80e31604038401b89de1372000c001003500860008020819b000408440878002021a011c0010045012e000804a818f00041a640c58002091a060c001060d02fe000877c817b000420340bb80020a7205bc00103cd00263a28008816b350c00440b1800222ca057c001105102b600084ba815300041ab40a780021c42052c00110d5028e33e8008814318b4004409f8872002204ec431001102562a98008811f00040a74089800225ca042c0011331020e00082168103000443a407f800221e203ec001119901ee00088d080f3000410c407780021eca038c0010eb901be00088d480d700044d14067886a0022008c1190021019626b800880c7000414940618002048202fc1750afa013a015c179173a00242b184a90251009600980b918f2017c00980b900562ffc0738c1119de009404f80b31c1a0fcc1c180a7032e007a02fc009002602e40158bff18f2039c6088cef086224e2015c013017231e46de8cef01ba310c04f8939001e00aa02ecc75179a060c63940378002013c04d80370199016e6a08008809f0004145404d8dc603a437186db02da18e2024c15517f50036006800f0229011e00085ae808300040ca403389aa002200bc0010ced00560ae80e90e05002e32282ab002d00060008048800b005400f4003991e32340c18bde80030abc0998003000a00cc00083a9000a0abc09980330002002c01ac0130171000600980010991002e0998005000600b4005817500322ffc63c80d918860024000807f087606cc026400b800a000c016800b000e2ffa005c2af02660014001815703f6002c003805f008d001600480030266004c03f8baf001219fc0028003000201fc21d80130172013c09983a9021a0a6c05983ef07e600d41c588c1008205d400c82908083007402083a902d20ecc563800703ee2f3403b85d0809f000c2db404d87e602ca001c67f00b6000c026819902350136004807900c2007c236807f002602e419c8333065a06fc0868939023216ac004807900c211b403f8333067e135c000829b009e169c1b18477012e04e437189cd0baa0b54026405b8012004c15480b900fe0a6419f817d09aa135c0048557021602bc093405185da337c601800702a5013e19f83390521002e004801300a2004c00080c30012002c000807f0876001433f40498002010e00980c2807b159c2b4817d170600a4198812a806b004c0008ad480170024009811700fd0006004807f086e020c05c8001005e028c0be83d5174e03b2000c00900fe36f4004807f086e003c0518083006a28ac1858151017202cc00584dd0752000410a82ac8017002403f8437010602e400780a3006a28ac18580b3001201fc0518035086e020c0a884dd0752002c000823a806b002403f8437006a028c157821512f2137200ac01502c900d6004807f086e020c0a6401982c6044c3e7401788461a4a009c0170026010c2d74013802e004c04d865c80270a640248013003200d45ae8c3c806b00d401e8013082603241b24049806a00f400984130032005c47e80d51749004e0048681002500d600484d50027002400c85b7009205f45fb804f0aa6016c09284d100263324266803480b7012400c85b70106007402e8cc900b6085c09d405b8b6e05f400b817500b60ea412b83690c5d017602480190b6e2fdc0c1817719960df4667405b803216dc5fb8083199e0604665838b042e20c2027c18d003a012400c85b7010600f400b821702761fec0418c52807b013c02485b7010612d40c6801d0032016c66a84dd007a04d4047813a80b70e2c00c85b717ee332c0c08381199d013e004868100120064027805b00fe017414b838d071606da02ec00900b601fc00c805d052e334463880e7065e2fda02ec00900fe12d40c6801d00320a5c5a9405b809e12d40c680171bb22d74196833f028a11b425a818d003a0b0425e8c4101b231d2027cdd916ba12d40c6801d00b601740318c490712013a031c01d097a0cb4620804f867e051406c804e80bb002425a818d003a006400b807f052e29345a9832908f1016e02d832d065e0d9a02dc4b5031a007400b80b5149a016c19c804f08ee339425e8cf280b700745418473009f31d425e8c7e8093020c149401984fe0aa400c4043850e002201dc4d10011006e46a8207122500662d780178012010c00d801709aa2acc00c803b053a20a404d801d02f603ac2c5806e8087002400c803b0036005c33e85b711660a74043809b0202001c60084351162010c41780e903462fe2021c0090032006c01d829d000e))) (q (q (ReplayFast.packedGroup 5 0x3400d858d00430004134801301720274010400b801a000400d8269002602e404e800b00431b6c37180210046104c20488f08047004c36d86e30172177c14240218f261d943f4400b801a000400d809d00421974000801b04d20274200858d011e005c011802d00ca193c005807c805b004c05c80230436154406485e10c16090c0bd806a8047004c03f402188c2033200dc00d003600d41d48025005a0fd200dc00d0042006c3e44021804e35c401a8087003605d40b1802501060a641be818d0702007409880bb16a6008c65c401b804e35c40c68459006a021c098801d00c601e409d8193015e02b426e801b096205ec5a1802117e632f40c18cba805b00b4017801902c60dcc4fd402f82ea280c0bd88e0805b0414089807302e9009e021802f004e00340218013000202e4134800f14560f64016830b016601740418381008a029a013c0130002010c05c800d04d200b401d802f07b211a41b180830326029c02e8027179900be00082690b6d00b600980e1030d00a600986d6804f0df40bb8024801b004c0008067001a030a00fc001013e004c5ce400d8002027c2db800d0002004c05c80a3013e009c23e801f005202c400385a717760f941be8bfa8053018c000809f17ee33240c1837d1995007e00980b902fa007a013c00d004a000400980b902fa019c051809f0d72007c048830b012a00ec26680830986064c094805902e5007e0008013013e00aa006c063009500060248013004e0004032817300520cf405a800d019e05d40c6819280030004023400d804e01e2000c029000211ec5b04001804e01e4067801f001a000406f802380461da403b820302e9003601a800d1985000600080a10081007e013802900f200d4050837d003e031465e401f806a00a41be8ce9003e0002014c0cf002602e4013802f009e00940008037005200b403c805b038e01c202dc025009e00bc02d81750226009c03c8037008e00a4050818501a601840878cbd184a0302030c175004e01e423a80c11975016e012804f006e004c013802d00b60184000402f808e0094027809b006e00b40138079016a00bc0c6812c805f0094027809b030a034c0178cd70712121a017c04f004a026c017803680b70284649818501a6323c5868c8c809f009c000801300f202d40328173006a017c024804f02be3224011858100f60bbc040404f8b020212024c57d0001009e05a8013017202845ae802706cd011606c80c6804f020c0238027067a35ec6b486710911009e067802700b6137429384f10155009e04180cf006e00941be8027008e05f426e82e116fe12c45d381e4806f0284024402781aa) (ReplayFast.packedGroup 4 0x404f80cb002612740b98007002a02a40ae86410d5603a400f8cba802b000404f800b019616dc5ef40118016000404f80cb002601e405e8b6f0b6e00ac5f98cbb02ee060c012837d1979001600580cb0009003e00580cb0306067c65e400d8016032c5fc819f1975002e6b7800b0066003432e800b0b6e00ec00b800d0026005405f800b004e0004007807900222e741b7401180f206fc04380250002004c0038bbb179a2ebc01f811f012e02cc5fc84cd098e007456381f700ae168403680111769003e00b8025001a004c00a86db017e009c00d8019000e2eec5f98089022623fc53f80c904362924007804c8037004c05f81730dfe067200cc4f300ea02341b7873500a62ad45ab4017801a004c00a80bf00160254013800107220ea4041833b007a116401d801709e601d439a88ad17aa0eec07c4017802605cc37f8038802b163401680010026005400b800f04d2023c05c80190192001c4dd40198026000405c802704d2003c0058095001a05d400c80b702c600ec57d802506760f3407c813100350056005803300520f0c0058001080200840ba803b002a0212010c0130172002c013800d0002058c012803d06760ea4009803b026204bc00dc0a90071002e006800100360274134800b0042008c0478017040a00b62c4807a8047)) (q (ReplayFast.packedGroup 2 0x1c06180cb013e16dc0be8131173a06fc05181670166000c23e808306f60034028805d000a24e41c0800f024600c45638bf317fa022c5da4011800e002c02380090002027c065801300aa05f417080c2800f017c00580470012000404f801300f2001c008803b00aa2b540b881890325001e03c800b0012) (ReplayFast.packedGroup 1 0x26011c005800900220684023800100be004404f85b709ba000c26680830325000e0098001008e002c004805f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23373 : (runProg 6 (evenMask 217) (s23373,get4 s23373 0) p23373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h92 h93 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u10 := (R u74 Z440 74)
  have u39 := (R u103 Z1977 103)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23373 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5178 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,(R Z5739 u117 117),Z1195,Z1195⟩,⟨Z2242,(R Z6844 u92 92),Z2242,Z2242⟩,Z3566⟩,⟨⟨(R u7 Z305 7),(R Z5370 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1554,Z5841,Z1554,Z1554⟩,⟨(R Z2501 u128 128),(R Z7457 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3830⟩,⟨⟨Z623,(R Z5493 u127 127),Z623,Z623⟩,⟨(R Z1790 u39 39),Z6212,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R Z2848 u39 39),(R Z4707 u127 127)⟩,⟨⟨Z942,(R Z5624 u127 127),Z942,Z942⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z6548 u92 92),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u64 (R u62 Z3268 62) 64),(R Z5083 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5201,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1265 121),(R Z5766 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2260 12),(R Z6993 u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3645⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5411 u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u64 Z1615 64),(R (R Z5865 u117 117) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7584,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4091 u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z5514 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,(R Z6304 u80 80),Z1836,Z1836⟩,(R u121 Z2952 121),(R Z4949 u120 120)⟩,⟨⟨Z984,(R Z5644 u120 120),Z984,Z984⟩,⟨(R Z2055 u39 39),Z6644,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z3372,(R (R (R Z5112 u84 84) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1364,(R (R Z5793 u109 109) u120 120),Z1364,Z1364⟩,⟨(R Z2294 u76 76),(R Z7250 u92 92),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3708⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5429 u93 93),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u65 Z1698 65),(R Z5990 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z7692 u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z5549 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1866,Z6392,Z1866,Z1866⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5035 u109 109) u127 127)⟩,⟨⟨Z1077,Z5670,Z1077,Z1077⟩,⟨(R Z2131 u109 109),Z6757,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3437,(R Z5132 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5319 u109 109),Z247,Z247⟩,⟨Z1403,(R Z5817 u109 109),Z1403,Z1403⟩,⟨Z2407,(R Z7353 u92 92),Z2407,Z2407⟩,Z3776⟩,⟨⟨(R u12 Z555 12),(R Z5461 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1750,Z6068,Z1750,Z1750⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z7747 u92 92),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,(R Z4539 u117 117)⟩,⟨⟨Z885,(R (R (R Z5581 u93 93) u117 117) u120 120),Z885,Z885⟩,⟨(R (R Z1949 u46 46) u54 54),Z6460,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3095 u52 52) u58 58),(R Z5064 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5699 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2194,Z6799,Z2194,Z2194⟩,Z3506,(R (R Z5154 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5182 u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,(R (R Z5751 u120 120) u127 127),Z1201,Z1201⟩,⟨(R u12 Z2246 12),Z6849,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3572⟩,⟨⟨(R u7 Z336 7),(R Z5382 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1568,(R (R Z5847 u117 117) u120 120),Z1568,Z1568⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7512 u92 92),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3858⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5500 u120 120),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1805,(R Z6236 u80 80),Z1805,Z1805⟩,(R u64 Z2887 64),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5629 u109 109) u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6568 u92 92),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5209,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2270,Z7185,Z2270,Z2270⟩,Z3653⟩,⟨⟨(R u65 Z427 65),(R (R Z5416 u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5869 u117 117) u120 120),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2589 116),(R Z7591 u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5518 u93 93) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1850 116),(R Z6316 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2956 121),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z1032,(R (R Z5649 u117 117) u127 127),Z1032,Z1032⟩,⟨(R (R Z2082 u72 72) u120 120),Z6664,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3378,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5285 u109 109),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1388 u92 92),(R Z5799 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7256 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3715⟩,⟨⟨(R u12 Z503 12),Z5433,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1704 65),Z6004,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),(R Z7733 u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5558 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z6410 u92 92),Z1888,Z1888⟩,(R u57 Z3022 57),(R Z5041 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5677 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6769 u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3449,(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5337 u93 93) u120 120),Z268,Z268⟩,⟨Z1409,(R (R Z5822 u109 109) u127 127),Z1409,Z1409⟩,⟨(R Z2427 u39 39),Z7367,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3783⟩,⟨⟨(R u12 Z565 12),(R Z5469 u117 117),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7751 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4587 u127 127)⟩,⟨⟨Z907,(R (R Z5586 u93 93) u127 127),Z907,Z907⟩,⟨Z1961,Z6476,Z1961,Z1961⟩,(R u126 Z3198 126),(R Z5068 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5705 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z6807,Z2212,Z2212⟩,Z3524,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1207,Z5755,Z1207,Z1207⟩,⟨(R u12 Z2251 12),(R Z6907 u92 92),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3593⟩,⟨⟨(R u7 Z340 7),(R (R Z5396 u109 109) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1579,(R Z5852 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2535 121),(R Z7526 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5506 u120 120),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1820,Z6260,Z1820,Z1820⟩,(R u57 Z2941 57),(R Z4908 u84 84)⟩,⟨⟨Z971,Z5633,Z971,Z971⟩,⟨Z2030,Z6584,Z2030,Z2030⟩,Z3318,(R (R Z5094 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5222 u93 93),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5782 u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2276,(R Z7194 u80 80),Z2276,Z2276⟩,Z3665⟩,⟨⟨(R u74 Z472 74),(R Z5421 u93 93),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1659,Z5956,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R Z7633 u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4219⟩,⟨⟨(R u12 Z770 12),(R (R Z5524 u93 93) u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1857,(R Z6340 u80 80),Z1857,Z1857⟩,(R u121 Z2960 121),Z4989⟩,⟨⟨Z1046,(R Z5659 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6692,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5300 u120 120),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1392 u92 92),(R Z5806 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),Z7267,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3733⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5440 u120 120),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1724,Z6020,Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R Z7737 u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1898 103),Z6424,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u57 Z3034 57),(R Z5050 u127 127)⟩,⟨⟨Z1103,(R (R Z5684 u109 109) u120 120),Z1103,Z1103⟩,⟨(R u74 Z2169 74),(R Z6785 u80 80),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3469,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z290,Z5346,Z290,Z290⟩,⟨(R u12 Z1413 12),(R (R Z5829 u109 109) u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2459,(R (R Z7444 u80 80) u92 92),Z2459,Z2459⟩,Z3803⟩,⟨⟨Z599,Z5474,Z599,Z599⟩,⟨Z1761,Z6180,Z1761,Z1761⟩,⟨(R u126 Z2816 126),(R Z7760 u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R Z911 u84 84),(R Z5597 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1966,Z6500,Z1966,Z1966⟩,(R u64 Z3217 64),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z5714 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,(R Z6819 u92 92),Z2222,Z2222⟩,Z3530,(R (R Z5165 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5760 u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u12 Z2255 12),(R Z6961 u92 92),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3613⟩,⟨⟨(R u7 Z344 7),(R Z5405 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z5861 u120 120) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z7548,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨(R u74 Z696 74),(R Z5510 u93 93),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1827,Z6284,Z1827,Z1827⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4918 u84 84) u120 120)⟩,⟨⟨Z976,(R Z5640 u120 120),Z976,Z976⟩,⟨Z2047,Z6620,Z2047,Z2047⟩,Z3328,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5239 u109 109),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z1322 74),(R Z5788 u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2285,(R Z7217 u92 92),Z2285,Z2285⟩,Z3689⟩,⟨⟨(R u74 Z484 74),(R Z5425 u93 93),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u65 Z1689 65),Z5976,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z7688 u92 92),Z2629,Z2629⟩,(R Z4251 u127 127)⟩,⟨⟨Z782,(R Z5537 u93 93),Z782,Z782⟩,⟨(R u116 Z1861 116),Z6368,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u121 Z2964 121),Z5022⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5663,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5310 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1398,(R (R Z5813 u117 117) u127 127),Z1398,Z1398⟩,⟨(R u126 Z2394 126),Z7283,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3741⟩,⟨⟨(R u12 Z551 12),(R Z5453 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1740,Z6052,Z1740,Z1740⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7742 u92 92),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z4475⟩,⟨⟨Z875,(R (R Z5576 u93 93) u127 127),Z875,Z875⟩,⟨Z1928,Z6440,Z1928,Z1928⟩,(R u121 Z3058 121),(R (R Z5055 u120 120) u127 127)⟩,⟨⟨Z1115,(R Z5692 u127 127),Z1115,Z1115⟩,⟨(R u74 Z2177 74),(R Z6790 u80 80),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3498,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5351 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5835 u109 109) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2472,(R (R Z7448 u80 80) u92 92),Z2472,Z2472⟩,Z3809⟩,⟨⟨Z615,(R (R Z5485 u109 109) u120 120),Z615,Z615⟩,⟨Z1773,(R Z6194 u92 92),Z1773,Z1773⟩,⟨Z2827,(R Z7767 u92 92),Z2827,Z2827⟩,(R Z4679 u117 117)⟩,⟨⟨(R Z916 u84 84),(R Z5614 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1976,Z6524,Z1976,Z1976⟩,Z3231,(R Z5078 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5731 u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,(R Z6840 u92 92),Z2236,Z2236⟩,Z3545,(R Z5172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5179 u84 84) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1197,(R Z5744 u120 120),Z1197,Z1197⟩,⟨Z2243,(R Z6845 u92 92),Z2243,Z2243⟩,Z3568⟩,⟨⟨(R u7 Z314 7),(R Z5374 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1557,(R Z5842 u127 127),Z1557,Z1557⟩,⟨(R (R Z2503 u80 80) u128 128),Z7490,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3833⟩,⟨⟨Z625,Z5494,Z625,Z625⟩,⟨(R Z1791 u39 39),Z6216,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2850 u39 39),(R (R Z4711 u117 117) u120 120)⟩,⟨⟨Z943,(R Z5625 u109 109),Z943,Z943⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z6552 u92 92),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5085 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5205 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),(R (R Z5767 u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2261 12),(R Z6994 u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3647⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5412 u117 117) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u64 Z1616 64),(R Z5866 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7588 u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5515 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1844 u52 52),(R Z6308 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2953 121),(R Z4951 u127 127)⟩,⟨⟨Z987,(R Z5646 u127 127),Z987,Z987⟩,⟨(R u103 Z2058 103),Z6652,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3373,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5246 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1365,(R Z5794 u109 109),Z1365,Z1365⟩,⟨Z2308,(R Z7252 u92 92),Z2308,Z2308⟩,Z3710⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z5430 u93 93) u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u65 Z1700 65),(R Z5992 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),(R Z7693 u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z5550 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6400,Z1871,Z1871⟩,(R u57 Z3019 57),Z5037⟩,⟨⟨Z1079,(R Z5671 u127 127),Z1079,Z1079⟩,⟨Z2136,Z6759,Z2136,Z2136⟩,Z3439,(R (R Z5134 u84 84) u117 117)⟩⟩,⟨⟨⟨Z262,Z5321,Z262,Z262⟩,⟨(R u12 Z1404 12),(R Z5818 u109 109),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2413,(R Z7354 u92 92),Z2413,Z2413⟩,Z3778⟩,⟨⟨(R u12 Z556 12),(R Z5465 u109 109),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1752,Z6076,Z1752,Z1752⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z7748 u92 92),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,(R Z4543 u120 120)⟩,⟨⟨Z895,(R (R (R Z5583 u93 93) u117 117) u127 127),Z895,Z895⟩,⟨Z1951,Z6464,Z1951,Z1951⟩,(R u116 Z3105 116),(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R Z1127 u94 94),(R Z5701 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2200,Z6801,Z2200,Z2200⟩,Z3509,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5183 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1203,(R Z5752 u127 127),Z1203,Z1203⟩,⟨Z2247,Z6851,Z2247,Z2247⟩,Z3574⟩,⟨⟨(R u7 Z337 7),(R Z5387 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1574,(R (R Z5849 u117 117) u127 127),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z7522 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5502 u127 127),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R Z1815 u67 67),Z6244,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2888,(R Z4729 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5630 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6572,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u64 (R u62 Z3279 62) 64),(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5212,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1282 u93 93),(R Z5773 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2271,(R Z7188 u80 80),Z2271,Z2271⟩,Z3656⟩,⟨⟨(R u65 Z428 65),(R Z5417 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5870 u117 117) u120 120) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R Z7592 u92 92),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5519 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1851,(R Z6324 u80 80),Z1851,Z1851⟩,(R u121 Z2957 121),(R Z4983 u109 109)⟩,⟨⟨Z1038,(R Z5650 u120 120),Z1038,Z1038⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,Z3380,(R Z5118 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5289 u109 109) u120 120),Z164,Z164⟩,⟨(R Z1389 u92 92),Z5800,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7261,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z519,Z5434,Z519,Z519⟩,⟨Z1706,Z6008,Z1706,Z1706⟩,⟨(R u116 Z2647 116),(R Z7734 u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4375 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5559 u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u39 39),(R Z6412 u92 92),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u57 Z3030 57),Z5042⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5678,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z6779 u80 80),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3454,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5339 u93 93) u127 127),Z269,Z269⟩,⟨(R u12 Z1410 12),(R (R Z5825 u109 109) u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u103 Z2432 103),Z7384,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3786⟩,⟨⟨(R u12 Z566 12),(R Z5470 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1758,Z6100,Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7753 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4595⟩,⟨⟨Z908,Z5592,Z908,Z908⟩,⟨Z1962,Z6484,Z1962,Z1962⟩,(R u126 Z3205 126),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5706 u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R Z6808 u92 92),Z2213,Z2213⟩,Z3525,(R (R Z5162 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5188 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5757 u117 117),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u12 Z2252 12),Z6919,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3594⟩,⟨⟨(R u7 Z341 7),Z5397,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5854 u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z7527 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3866⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z5507 u120 120) u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1822,Z6268,Z1822,Z1822⟩,(R u57 Z2945 57),(R Z4910 u84 84)⟩,⟨⟨Z972,(R Z5635 u120 120),Z972,Z972⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,Z3319,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5227 u93 93) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5783 u117 117) u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2279,(R Z7198 u80 80),Z2279,Z2279⟩,Z3670⟩,⟨⟨(R u74 Z473 74),(R Z5422 u93 93),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z7644 u92 92),Z2611,Z2611⟩,Z4231⟩,⟨⟨(R u12 Z771 12),(R (R Z5529 u93 93) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 Z1858 116),(R Z6348 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2961 121),(R Z4990 u127 127)⟩,⟨⟨Z1047,(R Z5660 u120 120),Z1047,Z1047⟩,⟨(R u57 Z2100 57),Z6708,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3386,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z5302 u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1393,(R Z5808 u120 120),Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z7268,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3737⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5441,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1726,Z6028,Z1726,Z1726⟩,⟨(R u116 Z2695 116),(R Z7738 u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R (R Z4411 u93 93) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6428,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z3046 121),(R Z5052 u117 117)⟩,⟨⟨Z1105,(R (R Z5686 u109 109) u127 127),Z1105,Z1105⟩,⟨(R u74 Z2171 74),(R Z6786 u80 80),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3472,(R (R Z5145 u84 84) u120 120)⟩⟩,⟨⟨⟨Z292,Z5347,Z292,Z292⟩,⟨(R u12 Z1414 12),(R (R Z5831 u109 109) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2461,(R (R Z7445 u80 80) u92 92),Z2461,Z2461⟩,Z3805⟩,⟨⟨Z606,(R Z5478 u120 120),Z606,Z606⟩,⟨Z1762,Z6184,Z1762,Z1762⟩,⟨(R u126 Z2818 126),(R Z7762 u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4639 u109 109) u120 120)⟩,⟨⟨(R Z912 u84 84),Z5601,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1971,Z6508,Z1971,Z1971⟩,(R u64 Z3219 64),(R Z5073 u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z5717 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,(R Z6829 u92 92),Z2224,Z2224⟩,Z3531,(R (R (R Z5169 u84 84) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5192 u84 84) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1239 57),(R Z5762 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6965,Z2256,Z2256⟩,Z3620⟩,⟨⟨Z387,Z5406,Z387,Z387⟩,⟨Z1606,(R Z5862 u127 127),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z7557,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4055⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5511 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1829,Z6292,Z1829,Z1829⟩,(R u121 Z2949 121),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z978,Z5641,Z978,Z978⟩,⟨(R Z2052 u39 39),Z6628,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z3337,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5789 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2290 u76 76),Z7223,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3690⟩,⟨⟨(R u74 Z485 74),(R Z5426 u93 93),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u65 Z1692 65),Z5980,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z7689 u92 92),Z2630,Z2630⟩,Z4275⟩,⟨⟨Z811,(R (R Z5538 u93 93) u117 117),Z811,Z811⟩,⟨Z1862,Z6376,Z1862,Z1862⟩,(R u126 (R u121 Z2992 121) 126),(R Z5028 u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5665,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6754 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5311 u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u12 Z1400 12),(R Z5814 u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2401,(R Z7322 u92 92),Z2401,Z2401⟩,Z3754⟩,⟨⟨(R u12 Z552 12),Z5454,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1741,Z6056,Z1741,Z1741⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7743 u92 92),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4503 u120 120)⟩,⟨⟨Z877,(R (R Z5577 u93 93) u117 117),Z877,Z877⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,(R u121 Z3059 121),(R Z5056 u127 127)⟩,⟨⟨Z1118,(R Z5694 u117 117),Z1118,Z1118⟩,⟨(R u74 Z2180 74),Z6793,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3500,(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5360 u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5836 u109 109) u120 120) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2482,(R (R Z7449 u80 80) u92 92),Z2482,Z2482⟩,Z3823⟩,⟨⟨Z618,(R (R Z5487 u109 109) u127 127),Z618,Z618⟩,⟨(R Z1787 u39 39),(R Z6196 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2830,Z7769,Z2830,Z2830⟩,(R Z4683 u120 120)⟩,⟨⟨Z926,Z5615,Z926,Z926⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6532,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5080 u84 84) u109 109)⟩,⟨⟨Z1182,Z5733,Z1182,Z1182⟩,⟨Z2238,(R Z6841 u92 92),Z2238,Z2238⟩,Z3550,(R Z5173 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5180 u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1198,(R Z5746 u127 127),Z1198,Z1198⟩,⟨Z2244,(R Z6847 u92 92),Z2244,Z2244⟩,Z3569⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z5379 u120 120),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1560,(R Z5844 u120 120),Z1560,Z1560⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7491 u92 92),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3839⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5496 u120 120),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1793,Z6224,Z1793,Z1793⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z958,(R Z5626 u109 109),Z958,Z958⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6556 u92 92),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5086 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5207 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),Z5768,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2262 12),(R Z6997 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3649⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5414 u117 117) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1623,(R (R Z5867 u120 120) u127 127),Z1623,Z1623⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7589 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4147 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5516 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1847 116),(R (R Z6310 u80 80) u92 92),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2954 121),(R Z4963 u120 120)⟩,⟨⟨(R Z996 u52 52),(R (R Z5647 u117 117) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u103 Z2061 103),Z6656,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3375,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5269 u109 109),Z141,Z141⟩,⟨Z1379,(R (R Z5795 u109 109) u127 127),Z1379,Z1379⟩,⟨Z2310,(R Z7253 u92 92),Z2310,Z2310⟩,Z3712⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z5431,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u65 Z1701 65),Z5996,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R Z7694 u92 92),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5551 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z6404,Z1876,Z1876⟩,(R u57 Z3020 57),(R Z5039 u120 120)⟩,⟨⟨Z1082,(R Z5672 u109 109),Z1082,Z1082⟩,⟨(R (R Z2157 u46 46) u58 58),Z6760,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3443,(R (R Z5135 u84 84) u120 120)⟩⟩,⟨⟨⟨Z265,(R Z5324 u120 120),Z265,Z265⟩,⟨(R u12 Z1406 12),(R (R Z5819 u109 109) u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2423 u39 39),(R Z7355 u92 92),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3780⟩,⟨⟨(R u12 Z563 12),Z5467,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1754,Z6080,Z1754,Z1754⟩,⟨Z2735,(R Z7749 u92 92),Z2735,Z2735⟩,(R Z4551 u127 127)⟩,⟨⟨Z897,(R (R Z5584 u93 93) u120 120),Z897,Z897⟩,⟨Z1954,Z6468,Z1954,Z1954⟩,(R (R Z3120 u92 92) u128 128),(R Z5066 u84 84)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5702 u117 117) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z6802,Z2207,Z2207⟩,Z3512,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5184 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1205,(R Z5753 u109 109),Z1205,Z1205⟩,⟨(R u12 Z2249 12),Z6852,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3575⟩,⟨⟨(R u7 Z338 7),(R Z5390 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1577,(R Z5850 u120 120),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z7523 u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3861⟩,⟨⟨Z652,(R (R Z5503 u117 117) u120 120),Z652,Z652⟩,⟨Z1818,Z6248,Z1818,Z1818⟩,(R u64 Z2898 64),(R Z4731 u127 127)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5631 u109 109) u127 127),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6576,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u64 (R u62 Z3280 62) 64),(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5219 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨Z2273,(R (R Z7192 u80 80) u92 92),Z2273,Z2273⟩,Z3661⟩,⟨⟨(R u65 Z430 65),(R Z5419 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5871 u117 117) u127 127),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u116 Z2598 116),(R Z7593 u92 92),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5520 u93 93) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1852 116),(R Z6328 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2958 121),Z4986⟩,⟨⟨Z1041,(R (R Z5651 u120 120) u127 127),Z1041,Z1041⟩,⟨(R u57 Z2086 57),Z6680,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,(R (R Z5119 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z5292,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1390 u92 92),(R Z5801 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7262,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3718⟩,⟨⟨Z535,Z5437,Z535,Z535⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨(R u116 Z2649 116),(R Z7735 u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z5561 u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u39 39),Z6416,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u57 Z3032 57),(R Z5047 u117 117)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5679 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u74 Z2166 74),(R (R Z6783 u80 80) u92 92),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3456,(R (R Z5140 u84 84) u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5344 u109 109),Z270,Z270⟩,⟨(R u12 Z1411 12),(R (R Z5827 u109 109) u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7401 u80 80) u92 92),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3789⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z5472 u127 127),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1759,Z6172,Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7754 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4619 u127 127)⟩,⟨⟨Z909,(R Z5594 u117 117),Z909,Z909⟩,⟨Z1963,Z6492,Z1963,Z1963⟩,(R u126 Z3207 126),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z5707 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z6814,Z2219,Z2219⟩,Z3527,(R Z5163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5758 u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2253,Z6928,Z2253,Z2253⟩,Z3596⟩,⟨⟨(R u7 Z342 7),(R Z5400 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5856 u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7528 u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3868⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5508 u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1823,Z6272,Z1823,Z1823⟩,(R u57 Z2946 57),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z973,Z5636,Z973,Z973⟩,⟨Z2042,Z6600,Z2042,Z2042⟩,Z3322,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5234 u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5786 u120 120),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2280,(R Z7199 u80 80),Z2280,Z2280⟩,Z3671⟩,⟨⟨(R u74 Z476 74),(R (R Z5423 u93 93) u109 109),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u1 Z1666 1),Z5968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7645 u92 92),Z2613,Z2613⟩,(R Z4239 u117 117)⟩,⟨⟨Z774,(R (R Z5531 u93 93) u127 127),Z774,Z774⟩,⟨Z1859,Z6352,Z1859,Z1859⟩,(R u121 Z2962 121),(R Z5008 u117 117)⟩,⟨⟨Z1049,Z5661,Z1049,Z1049⟩,⟨(R u57 Z2102 57),(R Z6721 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5304 u120 120),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1396,(R Z5810 u127 127),Z1396,Z1396⟩,⟨(R u126 Z2391 126),Z7273,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z5442 u127 127),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1729,(R Z6044 u80 80),Z1729,Z1729⟩,⟨(R u116 Z2700 116),(R Z7740 u92 92),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4459 u120 120)⟩,⟨⟨Z859,(R (R Z5569 u93 93) u120 120),Z859,Z859⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,(R u121 Z3047 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1108,(R Z5690 u120 120),Z1108,Z1108⟩,⟨Z2173,(R Z6788 u80 80),Z2173,Z2173⟩,Z3475,(R Z5146 u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5349 u120 120),Z293,Z293⟩,⟨Z1459,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1459,Z1459⟩,⟨(R u64 Z2462 64),(R (R Z7446 u80 80) u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3806⟩,⟨⟨Z609,(R Z5480 u127 127),Z609,Z609⟩,⟨Z1764,Z6188,Z1764,Z1764⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7763 u92 92),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4663 u120 120)⟩,⟨⟨(R Z913 u84 84),Z5606,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1974,Z6512,Z1974,Z1974⟩,(R u64 Z3220 64),(R Z5075 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z5725 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,Z6835,Z2225,Z2225⟩,Z3533,(R (R Z5170 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),(R Z5763 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2257 12),(R Z6982 u92 92),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5407 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1611,(R (R Z5863 u117 117) u120 120),Z1611,Z1611⟩,⟨Z2560,(R Z7568 u92 92),Z2560,Z2560⟩,(R Z4067 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5512 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R Z6296 u80 80),Z1831,Z1831⟩,(R u121 Z2950 121),Z4924⟩,⟨⟨Z981,(R Z5642 u127 127),Z981,Z981⟩,⟨(R Z2053 u39 39),Z6632,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3351,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R Z5790 u109 109),Z1341,Z1341⟩,⟨(R Z2292 u76 76),(R Z7248 u92 92),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3696⟩,⟨⟨(R u74 Z486 74),(R (R Z5427 u93 93) u117 117),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u65 Z1694 65),Z5984,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7690 u92 92),Z2632,Z2632⟩,Z4279⟩,⟨⟨(R u1 Z814 1),(R (R Z5539 u93 93) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1863 116),Z6380,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5029 u109 109)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5668 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3430,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5312 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1401,(R (R Z5815 u120 120) u127 127),Z1401,Z1401⟩,⟨Z2402,Z7342,Z2402,Z2402⟩,Z3756⟩,⟨⟨(R u12 Z553 12),(R Z5456 u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1746,Z6060,Z1746,Z1746⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z7744 u92 92),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,Z4519⟩,⟨⟨Z879,(R (R Z5578 u93 93) u120 120),Z879,Z879⟩,⟨Z1937,Z6452,Z1937,Z1937⟩,(R u121 Z3060 121),(R Z5060 u84 84)⟩,⟨⟨Z1121,(R Z5697 u127 127),Z1121,Z1121⟩,⟨Z2183,Z6795,Z2183,Z2183⟩,Z3501,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5362 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5837 u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2485,(R (R Z7450 u80 80) u92 92),Z2485,Z2485⟩,Z3824⟩,⟨⟨Z620,Z5489,Z620,Z620⟩,⟨(R Z1788 u39 39),Z6200,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2836,Z7771,Z2836,Z2836⟩,(R Z4691 u127 127)⟩,⟨⟨Z938,(R Z5616 u127 127),Z938,Z938⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z6536 u92 92),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u64 (R u62 Z3266 62) 64),(R Z5081 u84 84)⟩,⟨⟨Z1193,(R Z5735 u120 120),Z1193,Z1193⟩,⟨Z2239,(R Z6842 u92 92),Z2239,Z2239⟩,Z3563,(R (R Z5175 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5181 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1200,(R Z5750 u120 120),Z1200,Z1200⟩,⟨Z2245,Z6848,Z2245,Z2245⟩,Z3570⟩,⟨⟨(R u7 Z335 7),(R Z5381 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1566,(R Z5846 u127 127),Z1566,Z1566⟩,⟨(R (R Z2505 u80 80) u128 128),Z7498,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3854⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z5498 u127 127),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1799,Z6232,Z1799,Z1799⟩,(R u64 Z2886 64),(R Z4723 u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5628 u109 109) u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6560 u92 92),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5087 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5208 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),(R Z5771 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z7179,Z2269,Z2269⟩,Z3651⟩,⟨⟨(R u65 Z424 65),(R Z5415 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5868 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7590 u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4163 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5517 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1848,(R (R Z6312 u80 80) u92 92),Z1848,Z1848⟩,(R u121 Z2955 121),(R Z4968 u93 93)⟩,⟨⟨Z1023,(R Z5648 u117 117),Z1023,Z1023⟩,⟨Z2067,Z6660,Z2067,Z2067⟩,Z3376,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5282 u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1384,Z5796,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7254 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5432,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u65 Z1703 65),Z6000,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R Z7696 u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4343⟩,⟨⟨(R u65 Z845 65),(R Z5552 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z6408,Z1879,Z1879⟩,(R u57 Z3021 57),Z5040⟩,⟨⟨Z1088,Z5673,Z1088,Z1088⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6761,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3446,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5326 u127 127),Z267,Z267⟩,⟨(R u12 Z1408 12),(R (R Z5820 u109 109) u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2425 u39 39),(R Z7357 u92 92),(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3782⟩,⟨⟨(R u12 Z564 12),Z5468,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7750 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4579 u120 120)⟩,⟨⟨Z899,(R (R (R Z5585 u93 93) u120 120) u127 127),Z899,Z899⟩,⟨Z1957,Z6472,Z1957,Z1957⟩,(R u126 Z3197 126),(R Z5067 u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z6803,Z2210,Z2210⟩,Z3519,(R (R Z5157 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5186 u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,Z5754,Z1206,Z1206⟩,⟨Z2250,Z6865,Z2250,Z2250⟩,Z3589⟩,⟨⟨(R u7 Z339 7),(R (R Z5394 u109 109) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1578,(R (R Z5851 u120 120) u127 127),Z1578,Z1578⟩,⟨(R u57 Z2518 57),(R Z7524 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨Z654,(R (R Z5505 u117 117) u127 127),Z654,Z654⟩,⟨Z1819,(R Z6256 u92 92),Z1819,Z1819⟩,(R u57 Z2940 57),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5632,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u103 Z2024 103),Z6580,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3317,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5221 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5780 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2274,(R Z7193 u80 80),Z2274,Z2274⟩,Z3663⟩,⟨⟨(R u65 Z431 65),(R Z5420 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5872 u120 120) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2599 116),(R Z7594 u92 92),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4211⟩,⟨⟨(R u7 Z725 7),(R Z5521 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1854 116),(R Z6332 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2959 121),(R Z4988 u120 120)⟩,⟨⟨Z1044,(R Z5652 u127 127),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6688,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5298,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1391 u92 92),(R Z5804 u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z7265,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3719⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5438,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1723,Z6016,Z1723,Z1723⟩,⟨Z2665,(R Z7736 u92 92),Z2665,Z2665⟩,(R Z4387 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u39 39),Z6420,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u57 Z3033 57),(R Z5048 u120 120)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5680 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2167,(R Z6784 u80 80),Z2167,Z2167⟩,Z3458,(R Z5141 u84 84)⟩⟩,⟨⟨⟨Z271,Z5345,Z271,Z271⟩,⟨Z1412,(R (R Z5828 u109 109) u117 117),Z1412,Z1412⟩,⟨Z2454,(R (R Z7413 u80 80) u92 92),Z2454,Z2454⟩,Z3801⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R Z5473 u109 109),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1760,(R Z6176 u80 80),Z1760,Z1760⟩,⟨(R u126 Z2815 126),(R Z7759 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4623 u109 109)⟩,⟨⟨Z910,(R Z5595 u120 120),Z910,Z910⟩,⟨Z1965,(R Z6496 u92 92),Z1965,Z1965⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5071 u84 84)⟩,⟨⟨(R u7 Z1141 7),Z5708,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,Z6815,Z2220,Z2220⟩,Z3528,(R (R Z5164 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5190 u84 84) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z5759,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2254,(R (R Z6936 u80 80) u92 92),Z2254,Z2254⟩,Z3610⟩,⟨⟨(R u7 Z343 7),(R Z5402 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5860 u120 120),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z7547,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u74 Z683 74),(R Z5509 u93 93),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1825,Z6276,Z1825,Z1825⟩,(R u57 Z2947 57),(R Z4914 u84 84)⟩,⟨⟨Z975,(R Z5637 u127 127),Z975,Z975⟩,⟨Z2044,Z6604,Z2044,Z2044⟩,Z3326,(R (R Z5099 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5238,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5787 u120 120) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2282,(R Z7205 u92 92),Z2282,Z2282⟩,Z3677⟩,⟨⟨(R u74 Z483 74),(R Z5424 u93 93),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u1 Z1672 1),(R Z5972 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,(R Z7648 u92 92),Z2625,Z2625⟩,(R Z4243 u120 120)⟩,⟨⟨(R u12 Z777 12),(R (R Z5534 u93 93) u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u116 Z1860 116),Z6360,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2963 121),(R Z5021 u109 109)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5662 u127 127),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u121 Z2112 121),(R Z6749 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390,(R (R Z5124 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5306 u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u12 Z1397 12),(R (R Z5811 u117 117) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2393 126),Z7274,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5451 u120 120),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1739,Z6048,Z1739,Z1739⟩,⟨(R u116 Z2706 116),(R Z7741 u92 92),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4467 u127 127)⟩,⟨⟨Z864,(R (R Z5571 u93 93) u127 127),Z864,Z864⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,(R u121 Z3048 121),(R Z5054 u120 120)⟩,⟨⟨Z1114,Z5691,Z1114,Z1114⟩,⟨(R u74 Z2175 74),(R Z6789 u80 80),(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3488,(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5350,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1461,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1461,Z1461⟩,⟨Z2463,(R (R Z7447 u80 80) u92 92),Z2463,Z2463⟩,Z3808⟩,⟨⟨Z612,(R Z5481 u109 109),Z612,Z612⟩,⟨Z1765,Z6192,Z1765,Z1765⟩,⟨Z2826,(R Z7765 u92 92),Z2826,Z2826⟩,Z4667⟩,⟨⟨(R Z914 u84 84),Z5611,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1975,Z6516,Z1975,Z1975⟩,(R u64 Z3221 64),(R Z5076 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5729 u109 109) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,(R Z6839 u92 92),Z2230,Z2230⟩,Z3534,(R (R (R Z5171 u84 84) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5198,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R (R Z5765 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2258 12),(R Z6992 u92 92),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3644⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5409 u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1614,(R Z5864 u117 117),Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7578 u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4079⟩,⟨⟨(R u7 Z710 7),(R (R Z5513 u93 93) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1833,(R Z6300 u80 80),Z1833,Z1833⟩,(R u121 Z2951 121),Z4930⟩,⟨⟨Z982,(R Z5643 u117 117),Z982,Z982⟩,⟨(R Z2054 u39 39),Z6636,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z3353,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,(R (R Z5792 u109 109) u117 117),Z1358,Z1358⟩,⟨(R Z2293 u76 76),(R Z7249 u92 92),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3707⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5428 u93 93) u120 120),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u65 Z1695 65),Z5988,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z7691 u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4283 u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5541 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1864 116),Z6384,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z1076,(R Z5669 u120 120),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3433,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5315,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u12 Z1402 12),(R Z5816 u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2404,(R Z7343 u92 92),Z2404,Z2404⟩,Z3763⟩,⟨⟨(R u12 Z554 12),Z5457,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1749,(R Z6064 u92 92),Z1749,Z1749⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7745 u92 92),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4531⟩,⟨⟨Z882,(R (R Z5580 u93 93) u127 127),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6456 u92 92),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3071,(R Z5062 u84 84)⟩,⟨⟨(R Z1124 u94 94),(R Z5698 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R Z6796 u92 92),Z2189,Z2189⟩,Z3505,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5365 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1553,(R Z5840 u120 120),Z1553,Z1553⟩,⟨Z2491,(R (R Z7452 u80 80) u92 92),Z2491,Z2491⟩,Z3825⟩,⟨⟨Z621,(R Z5491 u120 120),Z621,Z621⟩,⟨Z1789,Z6208,Z1789,Z1789⟩,⟨Z2840,Z7777,Z2840,Z2840⟩,(R Z4699 u120 120)⟩,⟨⟨Z940,(R Z5622 u120 120),Z940,Z940⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z6544 u92 92),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5082 u84 84)⟩,⟨⟨Z1194,Z5738,Z1194,Z1194⟩,⟨Z2241,(R Z6843 u92 92),Z2241,Z2241⟩,Z3564,(R (R Z5177 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23373 ok23373)
