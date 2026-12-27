import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131953610285110) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 15034056780) (lf 12416589989) (lf 12416589989)) (node (lf 7896134315035445444742) (lf 5534653800828964536328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 201218077802574) (lf 792718202718519322) (lf 201218077802574) (lf 201218077802574))) (node (node (lf 42334217805837) (lf 112160387203096) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 1966186) (lf 16174686383) (lf 16174686383)) (node (lf 990904631520952460) (lf 7231979435594699227144) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139))) (node (node (lf 963870386017198214) (lf 1117002670293975084) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 1130507970141470742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 7305676342096147333132) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375405) (lf 8781650082664010203198) (lf 3375405) (lf 3375405))) (node (node (lf 990895282853224602) (lf 8486484158687564480566) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5033730115) (lf 1130511270018580522) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095008) (lf 111056043720724) (lf 123709958095008) (lf 123709958095008)) (lf 3359067))) (node (node (node (lf 1204363) (lf 963882479772155980) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 126458065109076) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 48933703852101) (lf 74773770174472) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 7453277327278972731424) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 131951596748824) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1130514566271811592) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 909801897425715208) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 131952938926124) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622809) (lf 1130512368456482842) (lf 16711622809) (lf 16711622809)) (node (lf 12691760790363645214744) (lf 909804097522712588) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522871)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 1130525564072607792) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 6494001593950499291158) (lf 57731139018789) (lf 57731139018789)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 16644833419) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 14362165334) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 6125012661583527231496) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7453340379872779288612) (lf 2040053) (lf 2040053))) (node (node (lf 792721505079361672) (lf 8486421093999130017820) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1098981675520925860) (lf 1130507969470382092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5704933443) (lf 855760899175251980) (lf 5704933443) (lf 5704933443)) (node (lf 3227927) (lf 909823887121399856) (lf 3227927) (lf 3227927))) (node (node (lf 101165808427144) (lf 1117004869854134324) (lf 101165808427144) (lf 101165808427144)) (node (lf 9224227824150620029098) (lf 1130514567882424352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 792718200033984532) (lf 120410684874907) (lf 120410684874907)) (lf 3227973)) (node (node (lf 10773132750418740527108) (lf 126456320278586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 138001460691006) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 7010591492808599076886) (lf 57731273252903) (lf 57731273252903)) (lf 3252619))) (node (node (node (lf 145140366901257) (lf 6715389545532692463640) (lf 145140366901257) (lf 145140366901257)) (node (lf 8707709976289488437388) (lf 1835114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 927853687049044106) (lf 6272640657369000624136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905708437688) (lf 8781415882289246978086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83418980732527781374738436) (lf 126454307012636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 138001057775636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522516036) (lf 6272586616372495335436) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244321) (lf 7305793463174249873470) (lf 3244321) (lf 3244321))) (node (node (lf 981886983751221386) (lf 7896044233139708969014) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819316918) (lf 1103483074916057126) (lf 12819316918) (lf 12819316918)) (node (lf 1826911) (lf 91264834125844) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 161631833481250) (lf 136354475868232) (lf 161631833481250) (lf 161631833481250)) (node (lf 47834057990211) (lf 138002265931850) (lf 47834057990211) (lf 47834057990211)) (node (lf 197919140266056) (lf 8781388854094412939290) (lf 197919140266056) (lf 197919140266056)) (lf 819749699509993516)))) (node (node (node (node (lf 548883) (lf 981886982677020730) (lf 548883) (lf 548883)) (node (lf 828759099600830600) (lf 126457528238156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466157489704943750) (lf 7305541231908302716936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436235950) (lf 7453340374375221149722) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1207006484530167821) (lf 116558433779736) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 137997836255240) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 855758701897170952) (lf 1695823) (lf 1695823)) (node (lf 3293443) (lf 8191264187117543702566) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1080980470344876076) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 137998776270870) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068439) (lf 7010591487311040937996) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211569) (lf 107758045757508) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 138000118448170) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 6979977236) (lf 1859683) (lf 1859683)) (lf 3162463))) (node (node (node (lf 1597587) (lf 123159530496084) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 16107864148) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933166948361) (lf 6124994647185017716744) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007219) (lf 909815091028377632) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 16107372568) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 137997836943368) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 74773770665992) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 8781541985277836836906) (lf 3162383) (lf 3162383))) (node (node (lf 48932092846089) (lf 16644407340) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439015923739) (lf 137999044771866) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 738672804676943892) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1130512370469748792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 747680007421476886) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 136354877988966) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 123159932911706) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829174300739) (lf 7231817306008113594376) (lf 58829174300739) (lf 58829174300739)) (node (lf 7986798679) (lf 8191237164420267802660) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1080980469271134236) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 137998105247756) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698586323) (lf 76971182817292) (lf 14698586323) (lf 14698586323)) (node (lf 3408153) (lf 8781560002974881234992) (lf 3408153) (lf 3408153))) (node (node (lf 50031738707987) (lf 1080980470881746996) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 1130496975964553252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 828750296124751892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211591)) (node (node (lf 12148056227) (lf 16644522042) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 1130512371275055172) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 855766398478565398) (lf 127008828350631) (lf 127008828350631)) (lf 3416479))) (node (node (node (lf 13490004101) (lf 810731502924365848) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 1117019166726733924) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 8781397851398063046664) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 7231952430489609371686) (lf 2056429) (lf 2056429))) (node (node (lf 1252030384833749010) (lf 6715425585324827770924) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 135802102669463) (lf 134703730999316) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531272257522401300) (lf 8781343810401557757964) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227941) (lf 882809987549134910) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228325425) (lf 1130512369261789222) (lf 4228325425) (lf 4228325425)) (node (lf 192420910907470) (lf 909828284765110292) (lf 192420910907470) (lf 192420910907470)) (lf 3342673)) (node (node (lf 12282290339) (lf 1035937872572366920) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106405347394) (lf 138002266128458) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1630363545429098538) (lf 7010510430214329516058) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328989228)))) (node (node (node (node (lf 1138821) (lf 136351925231674) (lf 1138821) (lf 1138821)) (node (lf 101166882275464) (lf 1008923978502946900) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 675614712372822024) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192107185) (lf 8191264180520473935898) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112710479093893) (lf 1080983767537631256) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 1130493675550572552) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 882780300735184904) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 7010555475006696325162) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188951) (lf 117659287601196) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416639157) (lf 1130491477735243802) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 7231979437793722482700) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391797) (lf 8781560015069509140550) (lf 3391797) (lf 3391797))) (node (node (lf 123705863938193) (lf 1035927976967716918) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 138000118644778) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 8781343815899115896854) (lf 6913024067) (lf 6913024067)) (lf 3342687))) (node (node (node (lf 872488965) (lf 136353804279894) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1026943874704900182) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7010438362724686807048) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 6789149506826970382372) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1116991674103791644) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869908) (lf 1130485979237498892) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513254010252525640) (lf 675616911396077580) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 3293455) (lf 8781559999676346351658) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349911) (lf 7527172400960118521908) (lf 101715631349911) (lf 101715631349911)) (node (lf 1414162721943142426) (lf 1130534358689366042) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 828744798566531092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)) (node (node (lf 11476983971) (lf 981886980462428218) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 1130525564609478712) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260004) (lf 7453250300183650320406) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391))) (node (node (node (lf 1122439) (lf 1138794) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 126458467762266) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328513094859710530) (lf 693629115311538184) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 16712130775) (lf 909817290051633188) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1117012564825030684) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 137998775795732) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134467) (lf 1071933684510261260) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 882806687940509752) (lf 3277083) (lf 3277083))) (node (node (lf 1270064576834265106) (lf 119858847760436) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12685058221) (lf 1130512369127571492) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 87966836064276) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 11611185285) (lf 1008922878185996360) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 138001863475268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 999881586957221910) (lf 135805189808295) (lf 135805189808295)) (lf 918817896196046872))) (node (node (node (lf 13490135177) (lf 1116992773347000344) (lf 13490135177) (lf 13490135177)) (node (lf 12819226791) (lf 16107995236) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 7453250292487068925960) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007261) (lf 828753596807315494) (lf 2007261) (lf 2007261))) (node (node (lf 1252047979033059346) (lf 1116992774689177644) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015642742935) (lf 138004682096660) (lf 105015642742935) (lf 105015642742935)) (node (lf 134155184283844) (lf 7231862344203410636812) (lf 134155184283844) (lf 134155184283844)) (node (lf 3260711) (lf 891817186803892286) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 8486421108292781178934) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516129) (lf 137999850078246) (lf 516129) (lf 516129)) (node (lf 123710025162959) (lf 104458973855764) (lf 123710025162959) (lf 123710025162959)) (lf 3490133)) (node (node (lf 15503646887) (lf 136355549610056) (lf 15503646887) (lf 15503646887)) (node (lf 113812943986883) (lf 138004682096720) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175177901) (lf 6494019610548032061466) (lf 16175177901) (lf 16175177901)) (lf 136351522578484)))) (node (node (node (node (lf 1138823) (lf 123158725189704) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 136354475966548) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120453641) (lf 891787497707831304) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175186096) (lf 7453223284083444187168) (lf 16175186096) (lf 16175186096))) (node (node (lf 7527046280383705464964) (lf 131956428963864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 1130504670667014152) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 828755795830571050) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846103) (lf 15033794604) (lf 48932092846103) (lf 48932092846103)) (node (lf 16711622839) (lf 1130500273828397082) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 7453367388276404027404) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522869) (lf 108858631192646) (lf 3522869) (lf 3522869))) (node (node (lf 123156108116112) (lf 16107618358) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235375299) (lf 1130512369932877872) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6125057705276382412822) (lf 15504007363) (lf 15504007363)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 136354072715354) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 15034138710) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 675614716802023432) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 7010555471708161441828) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 7527109337371195686940) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1130494775330652172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 184723389907016) (lf 747674506507747340) (lf 184723389907016) (lf 184723389907016)) (node (lf 3227925) (lf 855780692129726512) (lf 3227925) (lf 3227925))) (node (node (lf 87971199107208) (lf 1117002670830846004) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911276715) (lf 1130500274231050272) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 82469277843476) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 15235113123) (lf 15033909306) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1130512370872401982) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 6789194535126662774806) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 1122313) (lf 2031755) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 16107913306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416455883) (lf 7453205256490795139080) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577650871) (lf 6789167522324991524902) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 1117018062383251484) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 137999849668628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 6493929530858903093260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490077) (lf 8191264197013148352568) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 136351522308148) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 134701181108260) (lf 4228341815) (lf 4228341815)) (node (lf 15101304989) (lf 90165859352596) (lf 15101304989) (lf 15101304989)) (lf 3440973)) (node (node (lf 15369281669) (lf 1117010368754532424) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 138001997561926) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 6125057707475405668378) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 10201686040))) (node (node (node (lf 1400971) (lf 1008916277894905880) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 136355549855846) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 7010591485112017682440) (lf 121509793849485) (lf 121509793849485)) (node (lf 1810621) (lf 7453340380972290916390) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 8043618180232095678508) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8191093036038052151308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195179) (lf 8781560010671462629438) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 116560447045686) (lf 103914654638221) (lf 103914654638221)) (node (lf 401441) (lf 1130534359494672422) (lf 401441) (lf 401441)) (node (lf 123160269340878) (lf 999906875724562452) (lf 123160269340878) (lf 123160269340878)) (lf 3211609)) (node (node (lf 11208532105) (lf 116561923440716) (lf 11208532105) (lf 11208532105)) (node (lf 127007486189767) (lf 138003608305758) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080994217999302828) (lf 765696604954247194) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 981884783653765174))))) (node (node (node (node (node (lf 286725) (lf 136351656796214) (lf 286725) (lf 286725)) (node (lf 11879620745) (lf 1117018065604477004) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 5682227753418909384712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058063) (lf 7453313352777456877594) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1206988891270258692) (lf 1008922874964770840) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11879686289) (lf 2031722) (lf 11879686289) (lf 11879686289)) (node (lf 1062962225558880396) (lf 7305766411889671651336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3219847) (lf 8191246172719034187814) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 109962706092076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1130512368188047382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 7453250294686092181516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457325) (lf 891820483728162884) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939724) (lf 981884781439172662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033746499) (lf 1130512369530224682) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 111056580591636) (lf 123709958095008) (lf 123709958095008)) (lf 3440987))) (node (node (node (lf 1335435) (lf 981896878281670732) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 136353669791828) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 1071931485487005704) (lf 57729796874309) (lf 57729796874309)) (node (lf 1666396739890462770) (lf 7453313356075991760928) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 136349643259928) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 137997836746760) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (node (lf 3260685) (lf 855777393594843178) (lf 3260685) (lf 3260685))) (node (node (lf 48932092846101) (lf 136350985437228) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116994424628740248) (lf 1103492969715548186) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12691760790363645214744) (lf 8781559983183671934988) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277113)) (node (node (lf 2886000675) (lf 8043699252721969889338) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 138000521297968) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339076) (lf 6789149499130388987926) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 136354743804004) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 136355549724758) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 6272586614173472079880) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007269) (lf 855774096133701668) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1117004868243521564) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1130512367516958732) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 882782497342128140) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 909823887658270768) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 112162266251316) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1130525562998865952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 855768595756695572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260741)) (node (node (lf 10773348923200854310916) (lf 131953878450234) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 1130525565012131902) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 7453313350578433622038) (lf 61029808136231) (lf 61029808136231)) (lf 3449251))) (node (node (node (lf 9731907717) (lf 7822194189957278826520) (lf 9731907717) (lf 9731907717)) (node (lf 11879702699) (lf 16644964576) (lf 11879702699) (lf 11879702699)) (node (lf 981897982156300426) (lf 6789149491433807593480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712106168) (lf 6789194543922755797030) (lf 16712106168) (lf 16712106168))) (node (node (lf 83418980840614172431630340) (lf 10469851164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091735) (lf 134702925594644) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522515988) (lf 6493947545257412608012) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277089) (lf 7453367415764194721854) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 8043618185729653817398) (lf 1286173) (lf 1286173)) (node (lf 12819316910) (lf 1130504672680280102) (lf 12819316910) (lf 12819316910)) (node (lf 52232909938767) (lf 909820588183601172) (lf 52232909938767) (lf 52232909938767)) (lf 3244369)) (node (node (lf 161635054706722) (lf 15034024008) (lf 161635054706722) (lf 161635054706722)) (node (lf 56630151012419) (lf 138002265997386) (lf 56630151012419) (lf 56630151012419)) (node (lf 197919140249672) (lf 6272640667264605274138) (lf 197919140249672) (lf 197919140249672)) (lf 963864887586111532)))) (node (node (node (node (lf 548899) (lf 123157785698362) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 136353132920908) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 7453115184498247565320) (lf 1646665) (lf 1646665)) (node (lf 131957436039342) (lf 7453376403172240179226) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9887797121271134789636) (lf 1008923974476415000) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1080961229026328720) (lf 1130485978969063432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5436465227) (lf 7305793433487435923464) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 909818391173873702) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 1117009267363840044) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 1130525562327777302) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 7453313345080875483148) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244337) (lf 107759119499332) (lf 3244337) (lf 3244337))) (node (node (lf 2214830105) (lf 15033876534) (lf 2214830105) (lf 2214830105)) (node (lf 13624713411) (lf 138000118513706) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 130849266335764) (lf 6913040483) (lf 6913040483)) (lf 3211615))) (node (node (node (lf 1597603) (lf 136353670062164) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 16644735060) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729259970569) (lf 6272568599774962565128) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 909815091565248544) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 16644243480) (lf 1695883) (lf 1695883)) (node (lf 31339638579221) (lf 1130534357481406472) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 1071931485487497224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3211535) (lf 909820588586516522) (lf 3211535) (lf 3211535))) (node (node (lf 84628054252200188107210772) (lf 1116992775226048564) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1414164371814629418) (lf 1130525562596212762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 747680004065902612) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1103492971728814136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 8781397859094644441110) (lf 125909316706469) (lf 125909316706469)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 136354878021734) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 15034171482) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979639883) (lf 7305604282303086018568) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 882795693897973796) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1117009266290098204) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 1130525561656688652) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916739) (lf 76971719688204) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 7305766438277950718008) (lf 3162395) (lf 3162395))) (node (node (lf 1270046982634954770) (lf 1117009267900710964) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12685107381) (lf 1130500274499485732) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 855771894291628052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227975)) (node (node (lf 15369281699) (lf 1008918480139419720) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 1130514570298343492) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 7453367393773962166294) (lf 135805726941383) (lf 135805726941383)) (lf 3383707))) (node (node (node (lf 10268844169) (lf 1080962876816392216) (lf 10268844169) (lf 10268844169)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 6789167505832317108232) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056413) (lf 7305739406784581795878) (lf 2056413) (lf 2056413))) (node (node (lf 1252047977019793426) (lf 1116991675177533484) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 105015642841255) (lf 138002265882644) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283858) (lf 7010483400919983849484) (lf 134155184283858) (lf 134155184283858)) (node (lf 3162407) (lf 7453376422963449479230) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 1117002670965063734) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228325409) (lf 1103492970520854566) (lf 4228325409) (lf 4228325409)) (node (lf 1576312102422495310) (lf 101160975794196) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3375445)) (node (node (lf 15503515811) (lf 126457259802696) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504451858498) (lf 1130534361910591562) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1630361895557480490) (lf 7453232287984164061210) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136350985707564)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 8412679184486756958292) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 693629111150739464) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175186156) (lf 909811794104107034) (lf 16175186156) (lf 16175186156))) (node (node (lf 112711552966797) (lf 1117012564556595224) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 1130494775062216712) (lf 3959873587) (lf 3959873587)) (node (lf 5302214727) (lf 7453376393276635529224) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 7453277332776530870314) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 1080983768879808556) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107974297) (lf 1130493676758532122) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 7453340366678639755276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424565) (lf 108857557385286) (lf 3424565) (lf 3424565))) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 1130534359763107882) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 6789122477532624715798) (lf 15504023779) (lf 15504023779)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 14362435670) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 1035951073959657558) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056419) (lf 7453232293481722200100) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414745734) (lf 98966515908636) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1387137825643986964) (lf 1130488178260787212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1513254010252525640) (lf 693631310173995020) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 3326223) (lf 7010591507102250238000) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 7822320306140008218676) (lf 101715094462601) (lf 101715094462601)) (node (lf 105016045559987) (lf 1130493677161185312) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350219) (lf 882787994900283412) (lf 122610379350219) (lf 122610379350219)) (lf 3277119)) (node (node (lf 12013854883) (lf 1080983769819332666) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 134702523285560) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 765694405394120726) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935))) (node (node (node (lf 1237127) (lf 16644964491) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 131956025933914) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063703115) (lf 8781343808202534502408) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16712130743) (lf 909817290588504100) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1035951070067343388) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 137999044263956) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 6051207673089068548108) (lf 14430134419) (lf 14430134419)) (node (lf 3293467) (lf 8781541992974418231352) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 136354475704372) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 1130514568150859812) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 891802890870751252) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 15369347237) (lf 1117009269242888264) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1130534361507938372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 999881586957287446) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 123155503964184))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 16644866148) (lf 16040452263) (lf 16040452263)) (node (lf 1495237412451287052) (lf 6789194527430081380360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007229) (lf 8191183122324250886182) (lf 2007229) (lf 2007229))) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 1130488178931875862) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (node (lf 3309863) (lf 909831583702794302) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 1117004869988352054) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 3825606689) (lf 1130525563401519142) (lf 3825606689) (lf 3825606689)) (node (lf 122610245099727) (lf 891820483057057812) (lf 122610245099727) (lf 122610245099727)) (lf 3539285)) (node (node (lf 8486322024707295297670) (lf 16107765832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497987) (lf 138003608223832) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676941) (lf 7231889373497756303386) (lf 15906676941) (lf 15906676941)) (lf 12080734260)))) (node (node (node (node (lf 1204359) (lf 136352864723016) (lf 1204359) (lf 1204359)) (node (lf 1342104577746755618) (lf 15034122324) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 57730333745223) (lf 909801896485748744) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175169712) (lf 6789149504627947126816) (lf 16175169712) (lf 16175169712))) (node (node (lf 7527046286980976582794) (lf 125354526933016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 1130507969201946632) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 891787499989942280) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 828755796904312874) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 1117018063456993324) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 1130504671874973722) (lf 136901614297241) (lf 136901614297241)) (node (lf 48934106603545) (lf 7453376395475658784780) (lf 48934106603545) (lf 48934106603545)) (node (lf 3359031) (lf 111056580640842) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 16644489270) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1130514568956166192) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 6272631657866327261206) (lf 15504007331) (lf 15504007331)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 1117018066275565654) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 110514207752328) (lf 8191029983444245594120) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 8043618171436002656284) (lf 10805715081) (lf 10805715081)) (node (lf 1098981675520925874) (lf 1130496974353940492) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1728595) (lf 765688905285664780) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 855780693203468336) (lf 3326229) (lf 3326229))) (node (node (lf 101165808427158) (lf 109963242962996) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015911276699) (lf 1130504672277626912) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 82470351585300) (lf 122610245066955) (lf 122610245066955)) (lf 3457347)) (node (node (lf 8338730055520019054755) (lf 1117018064396517434) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1103492972131467326) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 7453277321781414592534) (lf 61029942616135) (lf 61029942616135)) (lf 3473779))) (node (node (node (lf 145137145552900) (lf 1080949682676662296) (lf 145137145552900) (lf 145137145552900)) (node (lf 8707655931444491223180) (lf 16644784218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410282221763) (lf 720650713075810312) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712122612) (lf 7010528451209908797478) (lf 16712122612) (lf 16712122612))) (node (node (lf 46732801155093) (lf 125354795368476) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 138000118136852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 7453160222693544607756) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 909828286778523704) (lf 3522845) (lf 3522845))) (node (node (lf 837755303000948874) (lf 12080463924) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 174826577150006) (lf 1130534359360454692) (lf 174826577150006) (lf 174826577150006)) (node (lf 14832804045) (lf 999889283538255892) (lf 14832804045) (lf 14832804045)) (lf 3490125)) (node (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 1130525565549002822) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720617126) (lf 7453223280784909303834) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 900805696709787676))) (node (node (node (lf 1663115) (lf 1117002668951797784) (lf 1663115) (lf 1663115)) (node (lf 20401496108) (lf 16108011622) (lf 20401496108) (lf 20401496108)) (node (lf 130305886871693) (lf 7453313342881852227592) (lf 130305886871693) (lf 130305886871693)) (node (lf 1126034063100707004) (lf 8191210143922015158310) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 819738705199775878) (lf 837764095804915756) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1130496975025029142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 6789149493632830849036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 104459510874174) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682637) (lf 8043744286519220420662) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441185969377509408) (lf 1130500274902138922) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 122610177982670) (lf 107759119400980) (lf 122610177982670) (lf 122610177982670)) (lf 3227993)) (node (node (lf 12416589991) (lf 8043744298613848326220) (lf 12416589991) (lf 12416589991)) (node (lf 127008023060679) (lf 1130534363252768862) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 7231916395095520575514) (lf 1957999) (lf 1957999)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 548869) (lf 12214951990) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 125358016593996) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 6789032397843495747592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192058031) (lf 828746999737548826) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1207006483456303108) (lf 1080980469002698776) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 16174686381) (lf 2031856) (lf 16174686381) (lf 16174686381)) (node (lf 1062970472097464460) (lf 7453340364479616499720) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3227907) (lf 909818389563260966) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1103492969447112726) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 7010555458514021908492) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522861) (lf 891820484265033796) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873420) (lf 1080983769550897206) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5570650179) (lf 1103492970789290026) (lf 5570650179) (lf 5570650179)) (node (lf 15101313184) (lf 1071967769371164692) (lf 15101313184) (lf 15101313184)) (lf 3473755))) (node (node (node (lf 1597579) (lf 123158993657932) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 14227947604) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120437257) (lf 5682272789415183171592) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 7453340377673756033056) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 10201415704) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 1130525561388253192) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 8781559980984648679432) (lf 14966972615) (lf 14966972615)) (node (lf 3293453) (lf 7453367404769078444074) (lf 3293453) (lf 3293453))) (node (node (lf 31338296188937) (lf 11543593004) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 1130514567479771162) (lf 1531963) (lf 1531963)) (node (lf 1549287205854838808) (lf 693636807732150292) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3359035)) (node (node (lf 3422871587) (lf 112162668904506) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1130534360165761072) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339044) (lf 7453232285785140805654) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 126453166194790) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 16107880534) (lf 103915728511147) (lf 103915728511147)) (node (lf 50032947060803) (lf 6493947543058389352456) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007253) (lf 7305793448880598712356) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 112160655638556) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1130514566540247052) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586627) (lf 891789696731086860) (lf 6107586627) (lf 6107586627)) (node (lf 3293463) (lf 8191264192615101841456) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 7896161325630509187124) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 1130534359092019232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 909811792090447892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342661)) (node (node (lf 10773348927598900822020) (lf 12483117114) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 138001460822078) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 828744800714293270) (lf 131407143526599) (lf 131407143526599)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 1116987275788779544) (lf 10268778629) (lf 10268778629)) (node (lf 11879702695) (lf 1966304) (lf 11879702695) (lf 11879702695)) (node (lf 981896882577490058) (lf 7305658325498614562824) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056411) (lf 7453277330577507614758) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 16107405340) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 138001460477972) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 7010456379322219577356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326241) (lf 882809985938522174) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 8486340043499488362550) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284142) (lf 1130507971215212582) (lf 12819284142) (lf 12819284142)) (node (lf 1576312102422495310) (lf 909823886718533652) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3260753)) (node (node (lf 161635054829607) (lf 1117018065336041544) (lf 161635054829607) (lf 161635054829607)) (node (lf 56630687948871) (lf 1130525565817438282) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 6494001596149522546714) (lf 61030076604459) (lf 61030076604459)) (lf 981879286095626284)))) (node (node (node (node (lf 1161964990027153412) (lf 1035930178205564986) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 96768164659336) (lf 13691076684) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453701) (lf 630578719991365640) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317645164718) (lf 909811792493494298) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479126669) (lf 8486466127796380549144) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1130488177992351752) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 882780299124572168) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 8781559997477323096102) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 116559775957036) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 137998776467478) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 828739303156154380) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3309873) (lf 107759119564868) (lf 3309873) (lf 3309873))) (node (node (lf 158331889221656) (lf 1117018064128081974) (lf 158331889221656) (lf 158331889221656)) (node (lf 14161584323) (lf 1130525563669954602) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7453178242589612261398) (lf 7181475939) (lf 7181475939)) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 123159664713814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1080983771698380886) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57730333810761) (lf 6493929528659879837704) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023651) (lf 909815092638990368) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 94568469331996) (lf 1433735) (lf 1433735)) (node (lf 31339638464533) (lf 134699569807372) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 999873890375893000) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244303) (lf 909820589123387434) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252196339615170568) (lf 100067638165556) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1414164371814629402) (lf 134700510019610) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 765694402843820052) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506491)) (node (node (lf 12013838499) (lf 1008926175781404730) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1130514569493037112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 6494019608349008805910) (lf 130307497435301) (lf 130307497435301)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059277) (lf 1117018066544001114) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829979607107) (lf 7453178234893030866952) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 8781532974780047196196) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 134699570495500) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 999876089398591500) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 7453340390867895566392) (lf 3195163) (lf 3195163))) (node (node (lf 1270064574820999186) (lf 116560312827956) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12685107373) (lf 1130504672546062372) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 909815090625380372) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 125905692565667) (lf 1080976074177347656) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 138001863278660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 8781532967083465801750) (lf 135805726941351) (lf 135805726941351)) (lf 774702708119928856))) (node (node (node (lf 110511187435657) (lf 1116991673835356184) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226795) (lf 136354743533668) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 7010528434717234380808) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056381) (lf 7453313359374526644262) (lf 2056381) (lf 2056381))) (node (node (lf 10256777044238889312274) (lf 98967589650476) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 105015642841239) (lf 16844980244) (lf 105015642841239) (lf 105015642841239)) (node (lf 134154714497220) (lf 7453205258689818394636) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211559) (lf 891817185193279550) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635348) (lf 109963377180726) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228259873) (lf 1130514568285077542) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195735) (lf 882809985133166612) (lf 123710025195735) (lf 123710025195735)) (lf 3424597)) (node (node (lf 12282355879) (lf 131954817974344) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504854519879) (lf 138003608223824) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175177957) (lf 747682205907861530) (lf 16175177957) (lf 16175177957)) (lf 11543863340)))) (node (node (node (node (lf 1335429) (lf 12483387450) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 828737101985120264) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507124990128) (lf 8781559990880253329434) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6346382602072256233604) (lf 119856968712216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959840787) (lf 1130496974085505032) (lf 3959840787) (lf 3959840787)) (node (lf 6375989323) (lf 891787498379329544) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 7010591503803715354666) (lf 3227913) (lf 3227913))) (node (node (lf 31337759301641) (lf 1117012565898772524) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297269) (lf 1130494776270176282) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553853078) (lf 855760900920426508) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3473717) (lf 108858631127110) (lf 3473717) (lf 3473717))) (node (node (lf 88521156264080) (lf 136351656525878) (lf 88521156264080) (lf 88521156264080)) (node (lf 15235342531) (lf 1130504673351368752) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7453205264187376533526) (lf 15369789635) (lf 15369789635)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 123159933182042) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 123159664476246) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 7453160220494521352200) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056403) (lf 7010528450110397169700) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 1116992773615435804) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112755220) (lf 1130491476795719692) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 184723389923404) (lf 720652908340871180) (lf 184723389923404) (lf 184723389923404)) (node (lf 3178773) (lf 7453313364872084783152) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349897) (lf 1008916279773954100) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559979) (lf 1130494776672829472) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 909809593067159572) (lf 122610379350171) (lf 122610379350171)) (lf 3350935)) (node (node (lf 15235080355) (lf 1117012566838296634) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 1130534360702631992) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 765694405930991638) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023))) (node (node (node (lf 1368199) (lf 1966219) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 136354072445018) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328519692063694914) (lf 6789122469836043321352) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781975) (lf 909817291662245924) (lf 16577781975) (lf 16577781975))) (node (node (lf 945853788618670227) (lf 136354475507740) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 34638307581975) (lf 134700912082964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 6124994649384040972300) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 909828285167910968) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 15033860148) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 134701180977188) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 909817289648668692) (lf 15101305045) (lf 15101305045)) (lf 3342667)) (node (node (lf 12148056197) (lf 116561655005256) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1130514570432561222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 7010483408616565243930) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 131951597019160))) (node (node (node (lf 1155211) (lf 1116994972370288664) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 131956831240294) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849541) (lf 7305703361494888349704) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941725) (lf 828753597881057318) (lf 1941725) (lf 1941725))) (node (node (lf 118207768879251) (lf 7379535393577343860780) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 1130491477466808342) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 7453223273088327909388) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326247) (lf 909831584239665214) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397517) (lf 112162400469046) (lf 88521223397517) (lf 88521223397517)) (node (lf 466993) (lf 134701315325990) (lf 466993) (lf 466993)) (node (lf 123160269373654) (lf 909834881834975252) (lf 123160269373654) (lf 123160269373654)) (lf 3408215)) (node (node (lf 11879637157) (lf 16644636744) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 16845176920) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909)) (lf 837769595577647158)))) (node (node (node (node (lf 1335431) (lf 136352864755784) (lf 1335431) (lf 1335431)) (node (lf 1342130966025822242) (lf 1117018066141347924) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 48933166964745) (lf 74772159561736) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 7453232291282698944544) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 1080990364607496216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 1130512367248523272) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 8781541966586139164680) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 7231979454286396899370) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 125355869110316) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416622745) (lf 1130507970409906202) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 909804095912099852) (lf 48934106505241) (lf 48934106505241)) (node (lf 3408183) (lf 1071967769371410506) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 8043681238323460374586) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 138000521101360) (lf 55530236715075) (lf 55530236715075)) (node (lf 1035953273856082082) (lf 6493992586751244533782) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 14630871130) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 125358687682646) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13490503816) (lf 8781325793804024987656) (lf 13490503816) (lf 13490503816)) (node (lf 1728691) (lf 7453313358275015016484) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1117002669220233244) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296319140) (lf 1130500272888872972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839167571) (lf 792710503452540940) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 7453367408067613327408) (lf 3162391) (lf 3162391))) (node (node (lf 101165338640520) (lf 7822338320538517733428) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015911211163) (lf 1130507970812559392) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1071939182068416532) (lf 122610245066907) (lf 122610245066907)) (lf 3178821)) (node (node (lf 1351717) (lf 1035930175990972474) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1130514569895690302) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 792716004769005590) (lf 61029942616103) (lf 61029942616103)) (lf 3506547))) (node (node (node (lf 1188989885655097348) (lf 1116978479695626264) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8707709976289488486540) (lf 15302656100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982156300482) (lf 7305649318299359805448) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136905708437688) (lf 7305676356389798494246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 1035913683316555804) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 134701985955860) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 8781325796003048243212) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178785) (lf 101162049732664) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 16107601972) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911309487) (lf 1130496976098770982) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 828753594659684372) (lf 14832803997) (lf 14832803997)) (lf 3539277)) (node (node (lf 125905692565637) (lf 1117012567777820744) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 138001997692998) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 738675006653104154) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 136349911965724))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 16644882534) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 828737104132898824) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 855775195645329446) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 102266124582956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 7453232280287582666764) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 104460584615998) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228684) (lf 1117010367546572854) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 1130504672948715562) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 108857020432404) (lf 123710025212065) (lf 123710025212065)) (lf 3277145)) (node (node (lf 11879637129) (lf 117661435084876) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 138004682096744) (lf 127007486173379) (lf 127007486173379)) (node (lf 1648378493627318350) (lf 7453277323980437848090) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 1035927979182309430))))) (node (node (node (node (node (lf 286739) (lf 918836587893719098) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 1117019165116121164) (lf 12416589961) (lf 12416589961)) (node (lf 8486466157489772093574) (lf 7010393326728413020168) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131957436235982) (lf 7305766421785276301338) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1207006484530044932) (lf 1117009266021662744) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 132503030833297) (lf 1130480481410842632) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097415308) (lf 855758701360300040) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3252619) (lf 909818390100131878) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 8412670155297269645356) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655861) (lf 1130514567211335702) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 7453277316283856453644) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178801) (lf 891820485338775620) (lf 3178801) (lf 3178801))) (node (node (lf 990895282853224588) (lf 1117012566569861174) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 97322144410151951708749891) (lf 1130514568553513002) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101296800) (lf 5906235412) (lf 15101296800) (lf 15101296800)) (lf 3490139))) (node (node (node (lf 1335443) (lf 136353133191244) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 136355549708372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745221) (lf 6051207670890045292552) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007251) (lf 7453376406470775062560) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 136355549216792) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 134699302060040) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 74772696924168) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 7453376411968333201450) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 16107536428) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 137999044706330) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549287205720621080) (lf 720658405899026452) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3391803)) (node (node (lf 6644097059) (lf 8412670162993851039802) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 1130507972423172152) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 747680006884605974) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 131956831510630) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 16644751446) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 7010456377123196321800) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 7453367401470543560740) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 1008922875233206300) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 137998105182220) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 909804095509004300) (lf 14430150867) (lf 14430150867)) (node (lf 3326231) (lf 909823888732012592) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 8412670159695316156468) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 1130494776941264932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 84668301131796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162439)) (node (node (lf 11611185315) (lf 16107651130) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 1130534361105285182) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 7453340372176197894166) (lf 131407143526567) (lf 131407143526567)) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 94568200896536) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243183) (lf 2031840) (lf 12819243183) (lf 12819243183)) (node (lf 981897982089117834) (lf 7453232278088559411208) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056379) (lf 7010591501604692099110) (lf 2056379) (lf 2056379))) (node (node (lf 47832447000599) (lf 16644276252) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 138001997414420) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 7453178237092054122508) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195173) (lf 882809986475393086) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 837769593363054646) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192430) (lf 1130511269750145062) (lf 105015844192430) (lf 105015844192430)) (node (lf 192420910940238) (lf 96762392346644) (lf 192420910940238) (lf 192420910940238)) (lf 3293521)) (node (node (lf 1324114369164140578) (lf 125357748158536) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12027664488512367419458) (lf 134703731245130) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1630363545429098570) (lf 6789149501329412243482) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035922481624170540)))) (node (node (node (node (lf 1106053) (lf 102263910383674) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 16644669516) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 8781280757807751200776) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 909811793030365210) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1130491476527284232) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 882780299661443080) (lf 6376005711) (lf 6376005711)) (node (lf 3547567) (lf 999890383050309670) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 1117010366875484204) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405154423445291032) (lf 1130534358420930582) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 828739304229896204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3375413) (lf 909835983359918150) (lf 3375413) (lf 3375413))) (node (node (lf 123705863938201) (lf 125356540198966) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 134701583761450) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 693636811892932630) (lf 7181492323) (lf 7181492323)) (lf 3318163))) (node (node (node (lf 1089541) (lf 131955757768790) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 119861129461846) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933703852041) (lf 6789077433839769534472) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 999887084515426336) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1080962877084827676) (lf 1695879) (lf 1695879)) (node (lf 1387139475112869924) (lf 137998104690700) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1513254010252525640) (lf 74773770731528) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 3260687) (lf 909820590197129258) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929289) (lf 102266661453876) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814563866) (lf 137999044902938) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 792716001010696212) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875)) (node (node (lf 15235063971) (lf 8486484160886587736122) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904068) (lf 138001057972280) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820260036) (lf 7010528442413815775254) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 16644137066) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1035947768177016922) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500821782594) (lf 693629114774667272) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 16712130791) (lf 7453376408669798318116) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 1130534357749841932) (lf 65424767508503) (lf 65424767508503)) (node (lf 14698602707) (lf 76972793430028) (lf 14698602707) (lf 14698602707)) (node (lf 3244315) (lf 855785090176237624) (lf 3244315) (lf 3244315))) (node (node (lf 1270064576834273307) (lf 1117012566435643444) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107357) (lf 1130507971080994852) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 87966299193364) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 12148121765) (lf 1117004871196311624) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 1130525565414785092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 909809594007109654) (lf 131407143297191) (lf 131407143297191)) (lf 819738704125280280))) (node (node (node (lf 13490069641) (lf 98966247473176) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 15301689444) (lf 16040452267) (lf 16040452267)) (node (lf 42336231399437) (lf 7305676339897124077576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007277) (lf 828753596270444582) (lf 2007277) (lf 2007277))) (node (node (lf 1252047979033067543) (lf 7896026213243641315372) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 100617327796375) (lf 138003608223764) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 7010501415318493364236) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227943) (lf 8191246185913173721150) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 7896125297933001785398) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 516145) (lf 137999850012710) (lf 516145) (lf 516145)) (node (lf 123710025195727) (lf 909831583300042772) (lf 123710025195727) (lf 123710025195727)) (lf 3473749)) (node (node (lf 15503581351) (lf 136352864485448) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504854511682) (lf 16845176912) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175177933) (lf 8781397861293667696666) (lf 16175177933) (lf 16175177933)) (lf 918833289358835764)))) (node (node (node (node (lf 1597573) (lf 918844284475113544) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874311) (lf 882780298318872584) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507124990128) (lf 1071941381092147226) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7526974222789667537028) (lf 1026943870544150552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 1130500272620437512) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 891787498916200456) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 7453313361573549899818) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 119858310889516) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 1130496975293464602) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 855760901994168332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3506485) (lf 999907975236354118) (lf 3506485) (lf 3506485))) (node (node (lf 1008894837687255184) (lf 12214681654) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161633475) (lf 1130507971886301232) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 720658409657204758) (lf 15369789603) (lf 15369789603)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 119856096428122) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 136354475982934) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490503876) (lf 675614716265152520) (lf 13490503876) (lf 13490503876)) (node (lf 2056371) (lf 7453250307880231714852) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1130493675819008012) (lf 103915996995749) (lf 103915996995749)) (node (lf 184723389923400) (lf 738667307118788620) (lf 184723389923400) (lf 184723389923400)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 828750302635278472) (lf 8412616116499787612212) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559963) (lf 1130496975696117792) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439179) (lf 82468740972564) (lf 121510733439179) (lf 121510733439179)) (lf 3375425)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 1130511271360757822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820014244) (lf 8781415873493153955862) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359091))) (node (node (node (lf 1630343) (lf 2031751) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 14630600794) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813212455107) (lf 7305631303900850290696) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781943) (lf 8781559996377811468324) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 15033663516) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 137999446966292) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 6272568601973985820684) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 909828285704781880) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 125356405981236) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 1130525563267301412) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 90165322481684) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 15369412773) (lf 1008923977697640520) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167501956) (lf 138001997496390) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 7453205266386399789082) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 136349643530264))) (node (node (node (lf 1269899) (lf 7822320290746845429784) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 136354877751398) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 7453277314084833198088) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941693) (lf 8781478932684030279718) (lf 1941693) (lf 1941693))) (node (node (lf 118209782161559) (lf 7527109346167288709164) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 1130493676490096662) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 738667310608580620) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162411) (lf 8191264200311683235902) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638235) (lf 1117009268034928694) (lf 103914654638235) (lf 103914654638235)) (node (lf 466977) (lf 137999850209318) (lf 466977) (lf 466977)) (node (lf 123160269373646) (lf 107757508788244) (lf 123160269373646) (lf 123160269373646)) (lf 3178841)) (node (node (lf 12416508069) (lf 1117009269511323724) (lf 12416508069) (lf 12416508069)) (node (lf 118211393167559) (lf 138004682096728) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906480301) (lf 765696604417376282) (lf 15906480301) (lf 15906480301)) (lf 918834388870463542)))) (node (node (node (node (lf 1597575) (lf 13422878792) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354539) (lf 125358553464916) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729259986953) (lf 74772696432648) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 7453250305681208459296) (lf 811059) (lf 811059))) (node (node (lf 2211918) (lf 126454038577176) (lf 2211918) (lf 2211918)) (node (lf 12550856883) (lf 1103492968507588616) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 909801896888844296) (lf 13893198023) (lf 13893198023)) (node (lf 3195149) (lf 7305766430581369323562) (lf 3195149) (lf 3195149))) (node (node (lf 31337759285257) (lf 1117019162968637484) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622837) (lf 1130511268944838682) (lf 16711622837) (lf 16711622837)) (node (lf 48933972287513) (lf 909804096448970764) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424567) (lf 6980042832) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1117002671233499194) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 138000521166896) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 7453223278585886048278) (lf 1876069) (lf 1876069)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 16644833415) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 126458199326806) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490487432) (lf 6051225685288554807304) (lf 13490487432) (lf 13490487432)) (node (lf 9224480056518695862450) (lf 7231979450987862016036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 1008918477186629660) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675319574692) (lf 1130504670935449612) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6107603027) (lf 828739301008375820) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 7453376415266868084784) (lf 3211543) (lf 3211543))) (node (node (lf 828750302635278472) (lf 8412634130898297126964) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816351084699) (lf 1130512368859136032) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 765696601867108372) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 55528894341157) (lf 1080990366889197626) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 138001460625470) (lf 112713432342661) (lf 112713432342661)) (node (lf 65427989127207) (lf 8781442895090918227990) (lf 65427989127207) (lf 65427989127207)) (lf 3539315))) (node (node (node (lf 145140366778372) (lf 85772107743256) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709974640019669132) (lf 15436873830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 7453223270889304653832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708437688) (lf 7453250308979743342630) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83417800140907063963435012) (lf 1117019161894895644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 138000520839188) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 6125012663782550487052) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 101162049798200) (lf 3211553) (lf 3211553))) (node (node (lf 981886983818403978) (lf 16644472884) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015844192430) (lf 1130500274633703462) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 909818389160312852) (lf 14832738461) (lf 14832738461)) (lf 3178833)) (node (node (lf 8412526040113556504708) (lf 131956429357128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 1130534361642156102) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 738675007189975066) (lf 57731273498697) (lf 57731273498697)) (lf 10470121500))) (node (node (node (lf 42333143932933) (lf 1117004867975086104) (lf 42333143932933) (lf 42333143932933)) (node (lf 132503030849709) (lf 16644964458) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097464516) (lf 828737105206640648) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3187075) (lf 7453367402570055188518) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 7822320301741961707564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 1130504671606538262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 7010528436916257636364) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309867) (lf 999903577189843006) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 1130507971483648042) (lf 4765294659) (lf 4765294659)) (node (lf 15101313244) (lf 108858631045140) (lf 15101313244) (lf 15101313244)) (lf 3342681)) (node (node (lf 12416508041) (lf 119860458373196) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 630578715964833800) (lf 127008023044291) (lf 127008023044291)) (node (lf 201218077835342) (lf 792718202181648410) (lf 201218077835342) (lf 201218077835342)) (lf 100064887128118))))))
set_option maxRecDepth 524288 in
private def p34261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc0c0505b8cda19ac02281849f5b10545c54a79a02a18ac31985dd0cd2185c7d68a78a033125c24d8bd48d1b1d4404f868d0d651a2e37586f30cfe1a2c348874f2031416604f86a90d5a19fc34386910e96406680c805ea0af027c1f486ad20ab1f043a54a798c56189432e8a788497092c115505385c6082a828c6eb2085413e24d809e9f4f3e9c13d504d8cfe412e354809ea09312842bd504783c641160ce822ea087068c0f15041842e26fa81bc38309f60fba79dcf3b00ea40545af90371e6d40e63329038a07f1a1c81ec6ad013d40ee013822ea06f40cc333809f0d5a1a1c377903b05860d9c1368b7b034640da81dc66703c23eac0ce8b7b04da08ba79dc6671e760d8281cc5070af540de0f185bd174540d6319862b0ba93cee80a8f371e762e72819c665092e126c5cd8f6917313cee5af8f3b1f722dec0d182c303c21bbc34390318d5a124404f4fa980ee3ea2817cf6917b540b606180c91f322c5a815c115013e1aa4356867f0d0e1a44360902980b6000407450278f8e1c22812d01f013d406e80d809ea0471f04360502196860dcc5d8501f8d8240763e086aca0371abc7ad80e88e1b1a2c3865019800a0fa280bc5e5160d40561388fcca0271f1435e5011806a043c807c05b201b027c7d2cfa50d21402e3d886d09fb7199c0d8822e9f8f09b41b14f379fb63f1c79b866d0cd209e412c900984da3f32803c48901654016333809f0d5a1a1c1b086ef05860782801c2c306c13ffe0888bb49f7f3efc3754ffd82c606527e3cfd305863f1c79b8ffd1556092c5c9866706c609c45bc8af11f5600cc375867f0d223ffc02d8bb502120b8c587500182ea3f5a7ffc69115e200cc08f805a9ffb199c1b08fc71e6e093c5d281f916f2092c5c981a304620b0c7f6cf6503c13f8e3e286ea9fbb1f1c3664fc79e6e3f9c79dc66d0cd2199c12e826100f209b40d5822e9e6f3ee45c98f3b1fba3f9c5d28235159e02dc7dc8b931fba3f9c5d28f3b046a2b3c03a823316b6012c7e38bb5012a2bc40ba8b311fc6058c79b4fe382462fda79bcf3b1f722e4c7f38ba5046a2b3c03a823316b6012c5788099018e3cdc5878fe301d21b0434386ad013e3fec5f58fb389162fc279bcf3b1f722e4c7f38ba5046a2b3c03a823316b6012c04c84691fda3fec5f5852b17f62fc47d984f317ee3cdc2838bde9e6f122c1c184151e6d3ece33386651f6615ea7fdc4690cca3da423b8bdf17a62fc42068ff69ff31f143a34ff7891a3fd604f86a91fdf19fc3af84b09fdb2bc406386651fde2fac7b48bdf17e212347f64ff38d9a3fc63e386aa9fdf2bc40638bf109163fb60a68feb8d9a1a0c7f4c6ab013d3f9e3338fe584ce0d8a7f1cfc7176a199c16182cb06ce09c45bc4fe18cfe3f7e36e818c9fbb3f1c5a28bb506e63f6e7e6826717493f667e986670c6e18ac17f827106c53f5e33386651fab01dc0af4fd38cce0d827e8c67f0d22016a7e3cfc71f9b199c1b14fc78cce0d8405280a91f722e4c79d8267174a08cc5ad8235159e012c04a827116f2068c16182e3161e08145558fcd168a05d47e34fcd83c21bac33f86911f9a043c7e7c00100b53f3608780e91f9707847e4c6c30f621bc27e3cb3101922bc41028aab021200cc7e2c0e91f87016c7e0c6bd1f7f1f143484fbd8dbe3eee3e386b69e77199c315862506c23eec1718f3a9f77199c1b1827106c218dc31582ff063224a27dcc6671f5f01e47d74f5580f63d527dbc6c5034607847dac68b0de53ece05883629f631bcc04f868b0d613ea633386651f513ebe136822a9f5b199c17183609f57068c0f04fa9819605827d3c09f0e0e3e963e286a89f4705945784fa18cca126424a8f9f97be3da45f54f9d814a0d9a7cdc0a506c53e6633386651f2f01dc0b04f95894a15ea7c9c6350c56100c20284a50a213e26333872184ea0d8a347c68f0e4106d67c48724836706cc0da863e9f2303dc17f4f8f828e05b2388c7c90e213e36323829705751c6e3e5871a9f171914263855d09d53e263e5870e9f0f039c16d47b98f72188a36bc6d70edb1f0c3b647878c821972396c7870f261cb27c2c76b1f071f2c3c04f818c82196a389c7c30e253dfe01380290b393df62af808d0322060a7bdc1b904de08a27bcc26d044d3dde13582289eeb14647b9c4bd09c13dc60098029079d3dbe1a18f6300f206ac1368228849306ac12482269edb141c27f80d49ed715540cb4515872214527b4c07b093e0e442334f679ece329c20b8c969ecf3d84654841b19293d9613d86eb0f8a1c1a1a3c667069a0d1a7b1c667068d3d86216841519353d7e02b84030caa10027aec74d1eb71ec43614f59815602bc01641af835a06bc31f4f5780ae127c2004f558942119a7a9c0570cb6193c32884089ea302ec09781949e9f184c30d82691e9b12a40594f4b8aae12127a4c62d0c7214427a3c64f0cc13d1624584b49e8702ec09781968f13123c25a85690ebe1f143c44f418aae121a79fc5f70cf53cf632086629e7719744944f398cce271279bc3e709623cd63a38f338f8a1d7a28ac07b093e117a287c5150c5e143a798caa10a562a92797c5f70c6a189c2af83550cf53cb62af867a9e5706c41134f298aae19ea793c4470a613c96069815c9e47132c266802c9e030a4c1ac832a9cf73c0477785c31cf53c860d8826b03e5) (ReplayFast.packedGroup 6 0x1bfc869c78f0d49434603a80b9049e29e2813c1b104d608ba344c78f0d113e9620c8f39813e3e9402e4a358f621aba3f4cb1d1f522c0214ac2910561057e14a8fd31f9a43447d48f39204e2e5c3f4866d0cd61994333816102be009c014818721aa434c51a8bc71f4e122424b8467177928d6580866b0c5618d486d84a9094e2f0c2c18bb90a2e13ec51a50db8cd242d2869cb9716fe1fa433280b108ce2ef4869827316ca43660d190d7a10e0872869cb9721a62f1a86ac6650cce43041178093016209bc2318bc7177a434e24b8fa6a04f1fa479c8b970cca199c0af900102c62b04572901180723f6e04190270d3d3ce67d487e90cda18dc3158669124a265c18182fd03da3f6c8084997932e3ce2868cfd31f9a2c74867c36f1631430e0d19069a0d23eaa85fc36916351fa6336866900f201d412e87e8a08b199c7d581e1208a2c5a808c1f704b13f4e14a8925050a2a024cbc359132d25662ea85d9094e182a392c7c1065f1bbc7d542959e723f3414a42cf85220aba14ac29521860cbc58e4295a1860a5439487c30e3e1c943e5870f04620b0c14990cf1f523f4c58090c116fe40445b290bf174e0b3c4ac50bf83ee07ec5a78233172d40461618fd3046243045bf8fa916020b2c5d390bf046608dc5cb8ac1040e2a6c05c8fa9160201dc332866702c2400400d8029167a404424480b308ce09a4866cbbd092e2f1a860c0770cce433285fcba7169e0abc1028a9b217a3ea45808ae5018a0424860907292b33ea41618fd316022d9416c8959169e07e454d90bd022a016c34987c715ca1adc0628307217d256631b866d0c4a0c140de82b905863f4c3158ae5055a19744ac50cf8586430c3338b1d21760d9a866c22d2197009c7cc4295a1860a52197cfa9065d431e358809ea187430c1ac86250c6619a44cb90cb1626433418890c6a19b19b431286370c6619a415c90c6a1970d5c31b862b21960bec58d81f506d22c62865c6690402432630d8a80a18f256c0df85b114dd430e1ac8fa906ae0cbe31b862b132e0bf418c8a82852b0cb4197829505260a448618fcd04622c7454d8fa91602431456080b520be05d45728b3d020e3ea45808ae501d21af436187c50f621ad437890bf1f5600fc5b281f9169d431611b8235169e080c5cb50c39f9a2c747d48b0115ca042485e805b21831a4c3e386b7217f01dc332866715ca037c0b1815ea17b00cc5724fcd9f9a42ee13a82670cfd42e658b85e516493cc67988a8ca16f19a425490b58c36182a859c6330c5642c62ec860ea15f0ab40e050ad895215da855c38300193cee24c84951e7542a61718366a14f02d482f50a5a14a429c55781651565429e0b5816715a5429656b8b1102d22ad2851c05305c603ea850c135213f02ec0ca508b8522422a84ec09f1fe21be2848c7c50ded420684890811575426e3328b871ed22e0a802c07904da199c117819d2009426604f8a5394a63eaa84bc7c10ddd425657d8adb152a424e08480e8a12308e411a8b48a11f1b84846c7c10d29419e2f28b6ca083199424b849b1e772db47b48b688f5f027c80f80f08d0f1994820467fa02a3cdc33386650f5e19fc79d8b6d15f201ec7b48b6909360d841618fcd0162119c0148f99162a032404f86ad0d0e1b04078904189e613ec2bd8b729e7719fc79b8f3b202a19a4319862b0c2a17548468be90b7a3f341368b872082419a846c6651ed241fc53d508b855e06d419650898f961c9283cc10915b5414e08b8be2a01310745f14fd99f6207927dcc6650d073da45eb467f9e6e41e48048fd920a63cdc24b90891f721a0c59b809f0d5a1a1c377867f152a08145c88b49205b16f444ec19f03c519fe04f86ad0d0e1bbc354867f0d22043c02d8003172216f40f146839e6e3cec24b90531fb240248448fa71f7240b480a86690cce18cc3158fcd014a02c41b082c3062e06540b1868320022aec56d82391692081430a85d517222a542de810911391a0e3328b17013e1aac35686830d0e1b34360814d01e214ac279857b1719422679b84971e7642161188fa6a013414c79b87af202a42148048afaa10b179484250878df2409e813827aa10b19a4319862b0c2a175458685bd14e93f663d78fd8a10308cc55b50738066016a829cf37202a402483c8b5c8f5f405433390530f5d2dde5b685c317a91ebe3d7901520e642045bb8b6ca1071f1c34f4b77a02a3cdc3328f6916ed420679b87af20e619942de90811ed22fa2840cf3720ff170c2de8bdca0fb199458a8b250b863da4590507ba0ba3d0a5bbcb690b762dda839cf3720e641e62f286690c2a2a0283bcbd720722fb283acac320722b2a839cfa90f5e3cdc80a866516ba2c5c2e18b831ed240e45c38b8d0a5641c6332866920df185c52c4a79809602523d7cf37202a29e481c87af20de2d745c6849d0cce027c356868706c21bbc16181e4a0df199c829c07904da08ac1178367038e414a3d7ca791e6e40543d7506d8346410c834c21d0dda40763e386f894a7407437747afa0723ea483484970bca17f43d786870dde294c835d04316e5294e33486150cca294c821852b162941a681c86651ed22db45f29043093a3ec281cc4a520714106333904114e9419e5b68f652085419635487c50d39418e0268098a0c310745c5505f80ea011404a505d80a619b4335905b00e6)) (q (ReplayFast.packedGroup 6 0xac0ce81ab16a6027c01a86a91f621f142dc912716ed2f3e29589a51f42199c25583d9179e2e1c04f86ad0f821b04377919122ca0d9c1618fab16da0bc4170916d175a032408a80e8a32319a419386130cce271a8c0c32706b614ac3358b6d06e20b541638b4122da2eb409890638afe066a5e7c0af015626942958fa10cce1f241178b6d004e06740d58b53013e00d435486ad0f8a1f0434886ef00b6078408282c301f60d9c8b682d51779269633289a520c601ec7b484a308ce2f6c1c58bcf006e104c8c08beca31f423437d5181891a4582855c4932291418e4d2906304d209d45d0836f1785418e4d28bed20c646045c6860f0b7226945f2848b215646345ed9113227a2dca8c6c48b0706462a835c60f0b72122c04f86ab0d5a1f1c3e086cd0df21d2c377914b23162f6c889906aa31710641f451818c1619a43338079045608bc00e80b3050e186a831c9a517ca418c5f650ab97ca122c3465063934a129c5ed8419014e02ac24590ab22a22e3404f86a90d561f143e3875f0df212cc234844708d611b410f8bcf159608c483151518cce08bc0d5915f16ad2f4620f841317a140fe24c903f0e961bbc1f4841320862d9a7f7c4990b8245224d2c9a504ea02c4054852b0cca3fbc8b28bbd177e118c2348ff69fdf269413480b1015214ac33291411ed2118c233846907163fbc5eb8bcd093245427f7c48f1fee027c5e486a9084a3fba8a0c36f1735269633586650cd246044d2807b228126964d29192a30326948c0852b0cce122425384a317aa2ef48c5836722da0b0c8c3c0c9228946062958667231a46241b18b7e934b19ac3328669134a01ec2519141a322118a4d2d181230e14ac855916d17c20324247809f0d521aac35687c50f8e1f04348875f0d9a1be4377814b134a183c2dc919717aa444c5b682d50346079a4d2cbe10156029c2538bd5083245044d2821aa30f014c855866b0cca19a48c0918700f6128c231846701660e2c8c78486a30f14ac5f0848f013e1aa435687c50f821d7c37791870c1e16e48cb8bd52226410c5b65197891e44ea8c3c52b17c2123c04f86ad0f821d2c35587c70df21b3435487c50d22014c05580a7094e2f5420c9141043626940a580c3001200041f3805d230713cc08280fc934b058c33586690462269404a809b009a11fa4d2c66b0cd2199c2428ac5010226928c0c52b230646248c0909aa307199c5f08b87091e01e43e4822f22fe06748c350ab8292460c8cb827521562f0a8cbc66721560d8c5e15195803e02ca8c9c52b231b199c1b18bbca307460c332918d00f6128c2318469232609d45df8ff722c9464e334918d00f6199425184630cd64646233838b090e007c059918f8172436a8c6d1830a56199c3908bbca157199c1938b8d00f21f241379189045e2dcc5f2819d03562d5c01a8bed09163ec404f85b90d56183c3e384a70d0242ac5ed518b97c2123c3338bbd04ea0d9c16182f121322db28c1c52b0cce0c9c8c1916300f21f24137822f033a461c8c4c66700f209bc117802b0cca128c233518797aa2f845b684a7091e183c8c2c5b91f61460e1939181893214ac332866722fe01ec251846308ce11a40158ff7171209bc1174ff788323fda8bfc667170e2f8403c826f045e10640d58b5322bf027c01a915ea2fb444c5eb517b97f613ec587517989f628ba8bbd131177945d61938150a2e72c04583914b08a945c635787b10f1a159c5c6516f864e199c4e2516d961614ac583516b961e125c5835167a1e22e0c8899166a2d31f043425167a136125c5c94f9f8cca3e7a8b2c66517722f0c7b4852b1779458e84d852b1719458604f915f8d521f14348805ea2bb1064084805ca2b711a42585159821203aa8abc10f01d54556017805ea2a7057c85c8b3088ab179422a5151813e1aa43e28691229f00dc209805e8d671acc04f514da11a1d8a4e2c5e51389452e1938009001605442268220a293107c82c51479ed22f928a2c4fb0f5d406680c8bdf09262faa8a1c23316fd4506001805ea27f2c5c89ec1a31f6144ee20c84b6a2730c9c4d65137850a08aa817d02f17c9449e3489126a21f170c88751358bca26c2899c51108113ec67d881e2a263179452b512f8f1e1bcc0f1512d8916027a59fc665092e126c59f512b8bca2dfa894c5fb0cfd449e20191258816017a891c5bd1789434e04190d30de544860d183270462086a886c6650cce44341ac89b6a23f4234385511da01a018288dc3890801446601a805aa22f16e43075115972643bc5ad51138b9e183a888c03315b13cee3328f3aa21f104c1f44fc5a0521e3c37981e1000e000c7e250298d321b148144fa1893a3e82886c66513112cfe5a08f69167d442e3d887329fa33f443545109892a027a883cb9705aa2bf2882c0c9064e0b540a590e92207408c3674ff1801a027c7f88680a2031e3c37f50ff84d2183a877c1ab21dd43f63a583e6a1f71f043a047518e6a1d4287cc0750cce091c11550f78f1e1b4a87ad065013d3fce193809f1fe6052a799c09f096e3ccc35450f384d2184a878c0790f9143be3338079048608b24acc6330c562562876c08300ba43ae84686a0a1d3032407450e7864e086a872c66d0cd2199c130825f204f098c11747c98cce409a393c7c90e4d438e3d886fca1c31da439a86a6a1bf087486ec08321ab) (ReplayFast.packedGroup 6 0x1a443a5919f0e8e2d445b4474787ce0fbc20985c316cd092e33284a100f6119c1c5837d08c611a4220909b17022d1c20987470f8a1d7c2588b88828b092c0a28491092e2f820a2c24b0e66199404f86ad0f821d2c360814521e22e1c57b8b832072129457d857b019213cc83c80ea968f19942bd84f320c20f9a57bd0f1171246048c6414584961ccc8e18145168e1ccc04f86ad0f821b0457b8b9f8cca2da481c84a515f215ec06484f301d6045c5b84af780f2027c35687c10d821aa43e2870706ae199433391a9015a02c42bd84f316a240e45cf8af7045a3e4e118827a95ef1ab43e086ef0d521f14348802b033a06ac0f181e10b720b547c98af70816443a5cfd107173e2bf408b80ee96a301e435687c10dde1aa43e287070d22199c5cc827b046208b4013819d035607845a882c305aa4464581810501f546a603c866d0cd619943348667045608bc00e81ab04c246a42528577016602dc2c351a986de2e625a3c079013e1ab43e086ef0e961aa43e286910cce0f645a38b6d16ee078c0f2819d0016000c16182d5045e0fbc02d8b07015a13cc8d44b47813e1ab43e0874b0cca0e0c8e38b47016215ec27991c907cd2d1e03c86a90f8a1a44333822f03562d1c01a805f239310745b851c7870601e404f86ad0f821d2c33286670b860fbc279857b238b02c41178ab7833a3ec20a2c079013e1ccc333826321de43e4115822f046200740ce8145234e2adc5ea51a78cd619942528577016602fc2c34ab78d561f1c34086a90f8a1a745a88ac3006a469a0a2c09f0d561f1c34086a90f8a1a7455b803523662db455c838302892ade35587c70d021aa43e2869d16a62adc1c18031028b051404151c3813e1ab43e0874b0cca2e1c5ae91c3170640e425291c115f5470e2e1918d1711092e399904717d63ecc5c980790f922de4332809f0d521ab43e287c10d221d2c1258bdf2072129458791c18af6032416a84f30f5d092e1c1824b16b710745fb424b80f2199433383e700be13cc01880350af62b3c5ad80b1049545fe35687c10dde1aa43e28691172601e43e48b790cce4454131819f223208bc0f08105003a009c16182d501f62c3a823c4a9208e43c41399113170646ec8bf8b910e8e107c3e2875f096e2e22823c4a9236a411c8dd9039236e2d748dfcb8b15f6045c8dec2d51f8946ee88b8bd509162f5a88bc493091a2f82823d1b50952027c35687c10e961bbc8bf91b91706411c1379116a3731994254857b09e640e48db8b5d20b22bea8dbc66904de42d2823c66716d22e0c03c826f208d45fe33284a90af613cc8bf838307de0f9c2dc841d0c1e09bc5c551b58cca12a42bd84f30aee19ac319862b04d2183c2ec80572072161c05f80b300f22e1c5ae8b8915f6122c82cc0c9134b0b543d74733934a1ccc82c9191235a2f0a8d9c5c31f6146a60828100a0b326943998bfb0cca46a47b48bdb093601ec5c687c916e6170c8d986651ed241645ed51b38cca3da45ed841917d946c62ee91af8b8626f287cc26321f146a63998be523522f0c4d291ad9fce19fa8d4c9a50e662fec8d490f122de2e328d5c221000e052a8d4c9a50e662fec24b809f0d561f1c37c8b7323522e342f28327034608828d4c733134a2fec24b809f23520dbc5d051a980f21aac3e386810d521f1434e87330cce098c87c822b045e2b2c118819d0062469e8d08083088a05160a2800c9fef40545df47339fee269439991911f42027c35487c50ebe40548b2913b177d468e7f38bbea3330d8c5df514f813e1aa43e2875f2275449e33486672331443e01a805ea07f106482c4733934a1ccc7fb9127234e2f1c03d86650162119c1c5837d1ed23e8404f86a90d5a1f143e086910e96443c13391a3207e170c8a78b66a21f26945e3916516ca443c5db51a7842a0d5c19382770cce0a044e351a38cfe2ee2893c9a51f42468c5e386650e663da404f91a9224e469a8d4c66706c62d92893c6b10f1e1ecc89351a78cce46961b18bb8a34726948c88ff6a32b0e2c05c84869ff746542334f378b822ff25e3cf37178d3fde399807b0cca3fec05884670056199c7fb8263045a2694332873300f6119c1c584630cd619a433384870c2e024c4728147138d467e5ef914f17a53fde399807b0cca3fec058846308d2458c7fb8b889ff726947fd90f122c646768788fa1013e1ac43c787b3172618048c0c5bb17213fee4d286650e663da403d8fa10cd2199c04f86a90f8a1a747fd9181045608bc118802b08ca11a48cf8147138e185c87c919d234300c4043519f88d208c404f86a90f8a1a743348089233a43e4049861711c946765638ab9158610648cdc5c320b146064d28fa1013e1ac43c787b322c62d74893c5c30c013fee03d86650cce2e4c115822f046200ac0d5846516b611a47fd8035010e2b3a5e7c5bb17d1204e5f586330c56199c8934733934a14ac7d08813013e1abc3d88733179e2e1c8c090bb1779460605286690cce0c9c8c082652331449e2ee8b7713812f3e136826322822ef2409c52b134a2fac7d08bcf224e2e1c04f86ad0f821bbc4098055233640545de519b8cd2199c1938815016626e405f91998c2e271a4dcc66b0cce160c4dc48138cce2db44098bbd06ce464e1618faa9027199c1938371102a204c5a080b3017e4502893c66700f21f241178b6d003a))) (q (q (ReplayFast.packedGroup 6 0x1f1c34e8753226e00148e7913116fd473e33390f904562b04118846d010d44de22a844f16fe11b487c8ac097a712248d181450cca199c04f86ab0d5e1f1c3d887530f1a44dc7b48bd32296473619389b6a297159c5f28b8d089e43e42368aca97a7468c0a2914b0912027c89b86af0f621e348e68bd3085e102c35687c10dde02bc1be800b239e13cc20285b903c5473e244856b17e5473624491518ace2dca5e9c6651ed21abc3d8878d0d561f1c3a98489028a46c45e98567091202c4055814522a12f4e35587c70ea61b3424480a7015605147cf917f089e0c9c234846b08da053c5e98acf02c6013404b5151a2a22f9422a8b8ca3631aa43e28691170144de05880ab028a199433389b7064e2e0c89b8a58a297122405880ab0cce128c2538bd516d2027c35486ab0f8a1f1c34e86cd0df21d4c5e4844f000a452c890cb8321f208ac5618231010d2f2605380ab08d211ac2368bc9158643e40268b83224202628d6c45508da46965ae90f91571466624684b6a2530f641f383ed06fa0e0c8e38b7717d540562ee8a518b8629425fcc5c117892c3656090f916fd1cce053819a88bb11742e08b7309f62be222ecbf909f62c320a2c14508ba44a47f3845c828b051422e8f89178d11760a28bbf08ba46640a291ad234a2f1c24890150e6546963338273222646928d6c14523622f1c24891ad0e6711743998665233215ec279814523972ee481c8b011782032408b91c9813e407c07551b18e6605148cc8ff708ba199485a8bb923623da42458bbca16b19a413a90b4a36311743998145177240e45808bc1022e10bc88e4ff78cca15ec335866917a209a402b8f69234e183c03a83fb1fce2b042428bc5177a11b4218881688bb05148d18ff708b92d9e3348b6688bb468c22e8145236219fc5df50b387b242ca8d8d1a307b246640a290b304ea2efa8d4c2732391468e246914e88bb05148d1845d0cca1ccc8cc857717c605148d491990e6619942bd84f3083212348d851c9891a183c2dc91c888bb051422e91a296e3126c1ec86650af613cc5b8837d0706471c5bb900907d9471e332904f80f6119a5b8c49b0cca15ec27983e707de10742e18b7088bb466439986650af613cc0a283d917a22f1c20c91c708ba413a8e4c3ed1e6b3cd425b445d89360f6433286a90d5a1f143e0875f0e9612c41f383ed08d20df422e8b76a38f10640a283d923322f445e3849b0cca1ccc2bd84f323630e0c34683e6a33302c433381450e6612948d280b10cce05148cf9198a3533f9c5de519f8912453a4dfc667137d4606018846d010a1a7c3e38761049545562528bd6a283015413280b2968f2f845f885e5168d41865c990f9159d2f46319862b20c12d1e1ec86330c56199c8d88b6e828b2d1c0a28bd09f7319a42488b671f3d2f4603d86650e661284233838b1ed22f2423184691f7200dc212805f0d2a1f043b184b8828b2f443328733168e12842bb81450cd2126c2468bf1179a09cc5f190b4979b01ec33284a108ce0e2c1be8b6f179a068c01b841300be1a443e2867d001a445e0638aeca16f10942584be380f61994233838b003e118c3348265016602e47a04bd1968e01ec33287330942119c1c58f6908c611a41be857b09e6027c35487c50ebe1ab43e0874b17a23ee45ec842f09612f465e883e6968f1ccc5a38489222e42dc5ea9039160e2f8c08b914122262fac2488be0a22709cc8895141960e46f45b650b78e662d1c88b8489092e122c22590b717e209cc8be50b786ae18dc3158bd720720c0c4cb50b18c6618ac134860f234e17625a3c1450e66199404f86ad0f821b045a390b122de2f5481c84a5160e15ec06484f320a7414c07550b1968e027c35687c10d821aa43e2875f0e6619945e7857b09e62fd45ee8b9f216241645ea9039160d2f761398bdd216d2fd63328bcf0af613cc5fa80c917ef03ac08b8bf697bb09948be9113096e10c45ee50b18cca1ccc5e7857b09e6051404f86ad0f821b0435587c70df21aa43e2875f064e15845cf81a30442111c82c8f4520f341dc5844bf597be40e45874bcf894a12a45ef4b47828a2d1c8b78be10832027c35687c10e961aa43e2869117022f3c8c54b81800a017a5a8cb7722792d1e399866917022d445a38beb09522d9e13990b4968f051404f86ad0f821d2c35587c70df21b34399866522962d1c058827316ce15ea5a8cb812282051404f86ad0f821d2c35587c70df21b3435487c50ebe0c9c399866522962d443e4857b09e60f9c20f841d17e92e0604f86a90f8a1d7c5c08265168e44ec5f04b47828a027c35687c10e961aac3e386f90d9a1aa43e2875f0d220c9c39986650cce452c5a3841904960f9c234844708da13cc8aa880f043e15ec11880a7095202645674b8187b21ccc319862b17022fac254906184d242c25c0c145013e1ab43e0874b0d561f1c37c86cd0d521f143af83270e6619948a58b510f922d1c2bd826916cf13cc5ad83e696a3199420c824b07ce111c27982210af6068c2548b78968f19943e4857b09e60f9c1f7841d0b72183c5fb47c989522fc2125c4190961051639981450882092c3e49189168e3e7c2488fb8968f126c2468bf08f93110484d8747891a2e22125c665094215ec279807b08ce0e2c1be801f00563da4333824b0f9246241178263013e1aa435687c50f82) (ReplayFast.packedGroup 6 0x53e8a780050cce053c13a83670586114c5b382e105e2129c5d4902b1605114e00290b50cce09d41b382c3094e2da4802809f14a62e0a0a7d14f000a05143328667029e43c45b384a71791053e8a79135226e00140a2866513662ee45b28f69236e2ef45bf809f03461aac8c287c70c1e1b343a980a9014a3e9c118823504662b045a7804b01320254234816308a6085c0a749b3800a19a430d81450cca199c8358327136541ae8a79135226e182c137906b08622e4289bc1450cce02ac05884a716d22ee404f86ad0f821bbc7d38231221a08ac1618fab170544d600286691732129c8db911316f62d7c0d191852257186c3035071828a0014838506b813e1ab43e086ef0d561f1c36686a90f8a1a440a28b5d16fe017c000800302a20d640f04be3974213ec57e4bdd8cca29621d8c4f517150016002805521e209941d88489207e41ac8b3917d1f422f745e3849717c52f767d081450cca199c5ee832717ae20248d3506ba07e1224249849917c719945f68be117c615da81fc4890cca1234248848b205e3e7c2bb911317c62f5280ac6650cce47325facbf1094e2f5a1d8cfe707612dc62548bec87630ec400290f1028a19943338bbf239a2e2257bc5870aed2676289857a87633f9c80a800504ca01540a286650762027c35486ad0f8a1f043af86c1133a2bdc5fa8bc717862ee47b491a716e22ef25fac26521e201540a286650cce2f742bd857717ea2f8c81f8327136220242f291a717a940fe2798b830a0e2bec5c580c9022e03aa5eec6650cce2f6c5c68bfb1ed20c9c89a8be495ef444c5ee8bda8763405400290f1028a199420c899d0762027c35587c70ea62bdc5bf8bc7178611542bb8be317792bde35687c10e961aac3e386cd000a43c40a28665207e15ec2bb84f317c60f9c57b800922e940fe8c88b8c876310641ec800504ca43c47fb83b117853fde20c86650af613cc8d443b1828a01643328667171a41ac19383b117c9267604f86af0f621e347fb482388da208a1d8c809133a118c23383b10875405600282650cce0d8c80a4455870611524dbc6650cce26da80ad03f000a43c480a81450cca44ac5bf8bb9178e3da48bb512b800a43c404f86af0f621e3481f81450cca199c2b391cd20832e342528b82a07f40540a2809f207e1aac3e3875320822f0c5e384a1177a0e0c89b5041800a405404f86ab0f8e1b3435487c50d2240fc20c814523ae43c45c684a115ef1ab43e0874b21e245fc57b8b86a07f40548208bc7207e16ec5e25041828a199433391cd208144a60638af0a08346740025015800a43c40a286650cce129c8a78bc9977247345c14b9f850a0262002c6671fca001241dc00300b50016002883b177d2dc63328079225620da5adcbc7235a2d9241dc005028a199431b862b16b6122441d8bc916e22f5c7b49039060645ac5f8904105aa26225b8c49b17e120ee244866516e23e845fd849b092e451c41d4b71891219945e88f6917da12545f04b5b800a05148d190151792027c35687c10e961b045ad8b71173e468c0029015028a2f2404f86ad0f821d2c3608b5b16e219942bd84f30ac2416483c4b5b8cca15ec2798bf516b644a280ac1450cca18cc31584a509521f248aa901516dd468e002809f0d5e1ec43c68bed1fef05142b34bd38b822fba002cbd3000a468c244848d0922122c7fb8f9ea34700145b28bd3028a19948d1857b1fee13cc5e391cb235b1994319862b07b240528d1c145094a12a42508bb9178e2ef42e18383231a44dc8b9c74922971f1c3a9400597a605140028489091a12442458bc91f3d00165e981450cd61994002857b0aee13cc5e4809f0d561ab43e387c10d9a1be43a9874b0d8244848a58bf5173e015c7b4903920b245cc2c391c3017e466e03c82630165452e332857b09e605145e4809f0d5a1f043a591210d561f1c3a986a90f8a1d7c3488bdf17b210bc258846922962f548c1c07b08c5452e0a28b8108da115456190f91705448620c9128979319943338bd104d2015c7b491a7236a26be1938808800b2f4c0a284a50952128404f86a90d561f143e3875f0ea600145b48b6d16f20e0c8d6824a800b027c35587c70ea61be435487c50d3a128425280b10156051433389af08322f3c5ea8bc908a6113c2f28005224126be04f86ab0f8e1d4c37c86a90f8a1a4431584a90c6612942ee84a1015e05144d78bd517922e0422749af813e1ab43e0874b0d561f1c36686a90f8a1a440a286650cce452c1938151135e030c00480010192170c1f3805d23062c3a8a5c09f233645fa5e9c1450cca468c5e9902f22962d945dc80571ed22ef48ec8bc7013e1aa435587c50f8e1a443a9913706fa002c5c0840b23a94766134860f0b722f148a8c43123a140be332848f091640ba8a5cbd32346051404f86af0f621e3441d914b22a146c605f80b2a29719947b4809f028a199c8d891d9239a452a8ecc40b00ae0df400591d5a30a100a8d8c6ab0f8e1b3435487c50d2205148d891d523af0c9c0a8800100bd47563328f6922971abc3d8878d0d561f1c3a98145229520ee3328667136e20ec1938a591706098c8e751d3817202ca8e8c09f0d521f14348805f00063ec28e7c66700f208ac143c287016544c60058fb097a7468c0a28665015602c42448bd317723da42538bbd178e027c35486ab0f8a)) (q (ReplayFast.packedGroup 6 0xf6480c80050d06057c33286370c56199c7a280771f5205845fe83030186098c5278ff7013e1ab43e0874b0d82448483584fb202d3d161ec9019000a2cc458a8b250b8619fa5fec66d0cd619943338f4497eb00148a94683800a057c3328bfd0d0643c483b8bf5171217947cf5077816202bc22e90711f52199433380ab02c2009c5cf86330c560f642e95071800a2c9a341c00517fa1f2405880ab08ba19943339071164e3ea40b08027018608bc34190648f9302c4055800502be199433387c909422c9c5f081610bca009c1178b88a0e318ac22e863307b217745fe80050c6a2fc45938b6f17da170c7d48b090a2e40fe27d8a3e949f18ac31983d90bba2f4c5274bfd816202bc055845d0cca199c8cf9071207e3ea40b08027173e16e4244809f0d521ac43e2878f0d221ecc3008b0f15e22ff4019810908620172838d19f08ba122405880ab0cca199c81f8fa902c2009c061822f20ca3da45b48b0315ce0b54084901aa0cb1224002815f20ca027c35687c10d8241ac2f28b6d160e419c575506b961e2bc48338b78a0cb122480fc05916ba2bec16a809f203e425281fc489016202ac002815f0cca199c5908b311ed242e459290ef21f208ac5898ab30462027c01a846d20ca021a79cc419091219fc5838aeb0066042479c47538cce02c4055866502c2009c11780c31f5218dc3158303207e12843a950478bca2bea3a9c489000a057c8238bd3013e1ab43e086c10ea6170c5878af120cf0b54849504787b218ac31985dd091219fc5b68747160d40fe1ec8667015619940b0802908321224255846508d23fd2817cb4520022b3a7fbc3d90c5618cc2ee8bfb16e62c2c2e18746934b26945bc4bd39726170c5ae4a4f96ba2bec3a3c2d513251176002866d0cd61994333826908ba2c745df80771fae058400d8bd3000a1fa45728109217a122425184a9094e2ef45e18bb90706411a22ec269000a19b433586650cce11747fb845d149e09a40028b71207e1d1c5e8906700ae469c817474784d21d1c305506784d21174305860f0b72293c00286370c562f4402b91cf221a0c0c7d4913f162940fe134860b07b21d1c5e84b718cd61994334807700ea01ec559848510462c923a3c2892281117652780050cca18ac31a84a9094e40fc22e8b2716e23ea43a38b08a07f129c244809f0d521f14348906a88bb001425484a70946293c332862b0c6a11745928be51f522c1c3a3c51722f1117622e8489015e02ac13486650cce1d1c7d48161004e2e7c2dc867e9e6f13ec8ac4b9f8c6e18ac0f981fb05f91d1e0028489014e02ac13487470cfe11a4235846d0b722c7c5598609009a2e7a22ec0050952128c24480ab0cca199c22e8b6d164a3cdc5f2445d8952122481f8fa90706106433f809f0d5a1f043a5845d07cd40fe0028489162a19fc815c5c1165d293e13480050cda19ac3328667207e293c7fbcb271e8b01dc7eb816100362f4e81580b2949f40fc002866d0cd6293c5e99113164201dc8338fd697a709a481f860f0b722f4c10a80050cca2f447b48f4500ee2c54592848b227d3d16332903f17a23da402b8a4f04d2183c2dc90b1205e027c35487c50ebe3d145b6915117d13d16002815f088e3d12527d03f000a19941ec848d08322f447fb809f149e1aa43e2875f232e12cc5958be508d201dc231503f800a12a425384a3091202ac3328667013e1aa435687c50f821a44360906b207e2c9c5b88fa902c22c240618aed89f64564576506b800a2c847d48b0315ce414e019810900b540fe00286650cce293c5928be51f52058458380c309f6414a79bcfa902c22c1c06182d522892f4e13480050cda19ac5e990f117122c5c81f80771fae3cdc833d141205702e405f81869e6f001458b8fa915f601dc56d81090066057c25184a9094e3cdc5c6902b089a411e20c84fb00ba40ee1f390339ff21a425e6c0050cca199c58e8b7f00ee2f325e9c26917a62f44307860b00ae0f642dc91cf21362e245ae8b91200b122c8a84bd384d202ac25184a7200a40ac79b8489000a027c35687c10e96293c5938b7117a63ea481b8b08a0570014332866716422f345c15005800a19943338b15179a2d7279bc0050cca199c5928b87179b40ec0b04a4f800a057c223874788323fd233fc68d2319114e5b28bc70cca18cc31585dd1772170c527414f96f23cdc5ef414585f64432002c005028a19fc7c48145a0e21d1c2298489029e00140a286650c6e18ac3338bbf16ce0c9c5b78bcd17ae3da45f0849520f241dc16a830312c52f36002845309122d9c0a7849309322f845e68bec8e8f1d1c8384f9f97ae3da45f04bc9a0662e923a3c453000a2f245bf87472136110424a904717192f2624491b688a70014229867f1f12114a4d9c4f30af5114e0a78453013e1aac3e386cd13662efc0a78145064e445c0a849b3a1e22e223a9d06716f1114e838814f0ea6027c35687c10dde05145b78bbf08a63eaa3a9c14f0cce2dbc5c48bbf00f209bc117819d0ea5053e0028669029e1224246849109163e7c7dc90b50c361244246848b1f3e40bc24481450cca18dc31586670c1609bc84d89b31ed240e45de8b6d06062c1c529c32705aa258a4d9c48b091a12447cf84890c0e18cc31585d88ea7027c35687c10dde05140f08453858644320a7c0050cd2053c30b814517b9) (q (ReplayFast.packedGroup 6 0x1ec43c68489170e2c5c5c18b8d0a560ec42b2424b89522f42002c0052176199c1b18005800a1994333845d163a01dc7d481610052030c2318bbd1ed2119c232824b17711a1e2548b668d07122424991131771118e22e80050fd22c74332866700ee0584572810920e61a443e286bd0d52030c04f80eb09121254279857b1785117622e84630d061a1c3328f6900f60014333875316420584014846708ca1224234809f17ae1aa43e2899d8ebe12d23a9c66500f6199c4ce875302c200a4061846708ca092e24484a108d2027c35486ad0f8a1f043af86c104962c245768bec8ea700143a9499d800a3ea43a9cb310936027c35487c50ebe0014598849b22762c9a343c4a316cd1a0e33284631ed200143418b2116d23ea4573468388c61a0c3328f6900f618dc31586670c6a1a1c7d48161060600a4233875309422c245b78bed0a2e0b543e4c4fb12fd1a1e3418441000a2cc458a907d093644fc34391c707162c7c20991d08d0f0014598849b088241f456c8b148d0719947b48005094646248e3802907163e6458f8b21162a2c5c01b841300be1a443e286eb2056410a231c4630d0e43c45fa845d1f521a0c3e48b0715d600cc0848fd1013e12247dc8be08f93118c34390f117ea3ea43e48a4f013d1f26002815f21e22d4435487c50d221f242f2905315b51f2635487c50d22414c578468788c61a1c7d48fef08c6117434387c9133a293e24b8fb2933b4304332866700ee05840618fa9013e1ab43e086c1210a2bf456f906716bd1f26332866700ee05840618fa91f42405a343c00516622c9424b809f0d521f14348800515a641cc0908b288d07118c22e800502be1a1c8788a4f17ea3ea41ec901916261a0c5838aeb0066042404f86a90f8a1a44804805c8d0719947d483d90c5618d44ce809f0d521f14348800502be3ea47eb81630f921a0c8c085e506da40ba589cbf50cca199c03b816101863ea41ec9019000a057c589809f0d5a1f043608b5117c617948bd8bf697c72b6c79b8b8c96a3411c5874b13960e2bac5f28109161713ec8e44a4f97362dec2f28ba48d0f118c58586650cce01dc0b080c3004e18ac7d483d90c6a2c4c4ce8463161601dc7d486650cce058401380c316260f6480c809f0d5a1f04360868708c611745858fa90cca199c03b8161018618dc315830307b240645278b51210a43025a8d10715fa2f8c3d74a4f961601dc7d486650cce058401380c316260f6480c8bef149e2d447cf4b138cce02c4117906496170f6480c800516622c542e1800522922cba56cc0790cce4712231c45d08c62d9c22e84631fee01dc7d486650cce05840618b0b0af613cc79c8af915b22db408480eb0d861ec43578b13013d3ce6231845d0cd244ac2318665161615ec279845d1fee01dc7d4866702c2436c13780c30b7246fc82181a30de646143c786c516262c1c16a80f0962718dc3158303000a057c225910c961711747fb8fa91616444457c8ad916e6042479d900e961711742318b131fee01dc7d486650cce058400d90db04de00a48df8ae71e722c2c7d24f398c5618d48994b0b834616e48c29043092a1bcc5858aef0f1e0b54084902895cf2c0c79c8ae69fef00148674b1388c611745b3846316263ea4859826f17de3fbe5b68fa5960e2bac79cc2d502123f125f7c38309261994333807702c2030c7d4809f0d521aac35687c50f8e1f0434886810d821bbc5f78f390d0f2be456c868722b13ce6332866700ee05840618fa9034600340198ad117fb0b547d54bef9f522b6c8298afa9627118c22e8005164a2d9c1c18493000a2c4c59486650af613cc002841d07ce3cd45934b13800a2c545958fef165d118e24484a708c63ea45898b0315ce2f360198109201d2c4e22e80b108c63ea458985b91e722fbc8558be0962719a44d2c61b0c111a0e56d8afb171200cc8ae4463800a129c2448b27229e2c8222ec00502be1994333845d08c62c743f48bc700ee058485e802915ca042434185e5177a3da42338bb909123e945df468388c62f341318b7e88c7117433586650cd21a0c4d290f104ca2ff45fa807b08c6119c8ca9140934b1a0c00286650cce2694589807b1ed2119c590802902c12c4e4d2845d0d0600140af86650c6e18ac3338b1300ee3ea40b08bfd0606030c1318ff70af613cc80b901f0bca2db45838aeb03460b5408480ed0d861ec437881e70b7a2fa280fcfa1170d405e5878b9316f20b547db906a9fef098c3338fa9000a057c7cf8fa121362db458382d512d2085c479827f13313e86332866700ee05840618fa9000a057c24b85e5203d3e7e332866700ee05840618fa917f641ac7d090249e8b1abc04f4b13800a199c5908bf500ae01e4131822b050602ca4d2c45d0d0600143328667134a15ec2798b13088201ec233802b00520df47cc8b31162a41f424d83ef0e9e1e3c3799027000a410c58b4b138d0619944d2857b09e60f6422e862b0c6a2c4c7d4851296270f6480c800516622c545928bf50b860e0c87783ef16261d3c0cf912e934b117434180050cca2694220807b08ce00a41be838b1f322c7c598907d0826126c82b49a58c56117431983d90bba1a0c002815f0c6e18d480c8f4520e23ea45fe83030a2e098c52789a50bca2ddc5f2903f160d2696332866700ee05840618fa9161e45ec4d24f4588ba) (ReplayFast.packedGroup 6 0x1fe623689fe8f9300141d88aa088a7009c00e86370c5618d410382fb0a1a040a1d8c00515462a44543803b08da053e87a808681cb001431b862b01ca0c0c1d8915308a6053c3e48a9b177a2d945e38b010bca1fe406483d90cca260c8b284a50af613cc7db80f08f9318dc31583030cce0c9c3e48b6d160e0b544b447c98c6e18ac18183d90f92117416a916f161d1fd6295916d05aa2dca3e4c3270cca199c4b18967089614ac5a885e516f22fec5e791c0829f114c1d886370c56039418180050c6617740a78a9b177a2d945dc8bc71602170c2f287f91321053e31583b10c66177422991530c6e03941818667064e053c5b68b0717d62ddc16a8964829f114c1d891530c6e18ac0728303064e053c31586330bba1f245bc85e5132d1f2633382d516062c3c5a891ae88bb45bc5bc414f8c5618cc2ee866712ce25942f2814e88a70ec48a986370c56039418180050cca2a545bf8b5d15f6032416a845307b21174252857b09e603c436187b10de2080c5a484af833e078222ec66522c62622229c6330c562e0c2ee8bd313250ec631b862b01ca0c0c002866b0cd209a41d8815f163a2c945468b1515e62c9c02880bd05aa117425380b300ea114c5b8445d962a2bcc16a862b0c6a092c59085170f922caa1d8c26901ca19ac3328669076212bc02b83d9094e183c22e91a70af601d41fd84850fea2ef45df8bc515822f04236842d102d1fd633383271029117613486370c560c0c33586650cd2117405e80b300ea12143fa8bbd22ca2efc4118ac08feb199433383270fea2024407880722da111c16a8b6c895f18dc31583030cca18d4125851708ba12bc5de8b6517722f0c58084fb0a5625ec3fcc2cb040e2e9a257c6350c56092c28b8667064e44348b684af16da2f545f282d509f62582357caf9058e2bfa257c6350c56145c333916d0a562dcc5ed82d512c213e45f9445d8c6e18ac18180050cca199c5498a8b15363cc452943b184d218dc3158303000a19ac3328669152a2dfc5c38b5d15f6014405e82d50762129c05980750ffe1fe4229c485088e1fda1d8cafb0cca18ac31a824b1706145c5c684fb0a5625ea072c66b08ba0ec48a986af08a602f40729039101611741d8915308a6039481c83d9095e2ef48b28bc70bca19ac3328583149112be81c89b122a512ae33584aa81cb1abc05e805301ca19ac31286370c6618ac33486350bba203409788251ea2058c82d905d0a1a080c2058561040e16c421b82fb0c2603ec01480c309d60f5423484af064e2ef45b288dd178d12be80c8aa502961b343e38761095d2036357866b0cca20345de8bb916b614ac57b8bc2901b18ac31985dd017a014c3338327106a2db45ea8beb0b8626fc40689af850202ca41ac66b0cca2bdc1938667138a2fec29590148957160c41a4453814e0ec422e866b0d5e114c41284ab094a0fdc2bf907a89571abc412812f014e12ac2b8819a91bb41fc2f28a7490272de41638bb488a711741d889af2072114c5de83271025114e31583b10c66117435789af2072177424480a70cce26e45b28bb9178e0e0c2e1809f0bca1ab422989bd0f82051c3a588dd07d2102c82e4aa5968e41e24dcc32722de12245a2809f0d561f1c3668fa32252052a4d7c9af177a26c619389b8935f19ac2c189af178645bc5fd49af8cca14ac41a8bc70bca292241ac6650cce44e2357c0050cca18cc315866715262a6c5508aab064e17944d88f31207217748d78a9c87631174029800504d20ec405f86af17a2183c0599039002226bc41a8a8c935f02fc029812f104a0fec0394835800a19943338f31135e2a6a357c3b1000a18ac31a84a9094e1abc41a8a8c8d5f129c25483b1000a18ac31a8ad90d5e20d45524ad9800a18ac31a883515411abe1d886af08b920d628688248c1317643044825825e014c31b862b0202081c17d46af895202fc33586af101704bc83146af8a5600143328667239a2a6a1d8c26900a6001433586690d5e057c5928a8d164e02f41d88bd1016640e403a8b710b06121422388248d5f11741d88bd10cd640e42c183d904d2014c00286670d5e3cc48b280bd064e202c05946af8cd640e42c1826900a6001433286af064e2a6c05e883501651abe3328667135911765c3845d1726125c58b86af013e2e4c24b86650d5a1f043a58ad9207215ec5c184f307062f4c1f74ad99726125c5c6852b22e11abe5c38b93092e027c5c984970d5a1f043a586af20820e0c5e98b891f5a0fa2357c6af0f621e3424b852b0acd11760028a95017a014c134845d025e2b645e8860f01660044010807307f603f256ccb87162e2dfc0028a950c6e18ac2548b8d0a56081c0a2445d84d2001454a80bd162e2e1c5bf80530cd619941d891b50166160c5c6852b10690ec625384a90912001404f83b108ba2b6458e8a8d162a0b1c1038b1a95b31224253809f0d5a1f0437784a915a62d945dc8bf920852b4e1618005221a3cc410389590a562dcc1638bb092b32db41638bac88bb122404f86ad0f821bbc055826908ba411458a445d8912027c35687c10dde12a431b862b08ba0bec7d58b6516da2dcc3a9c52b2219119e233821a88bb122404f86ad0f821bbc35587c70d9a12a4002845d064e119c10381e11525119e00381a302a22db42958b7288c72564304445d800a081c54d43b18d5e))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c37c916f043608d4567445381ca119c40b88131016114c5b9460796f645bc5d2414581ca19b43348667028a01e4137822b045e00740d582610c0e02dc05984a70c6618ac334861b0c11181e072882301ca0514334866d00f209bc333822b045e06ac130819d003a001430384a9016602d43fc4607895a0ec43ff86ad0f821bbc33481e30b72269228bc0050a2d12b63358665174214ac2c18a4a88cf03943e4414581ca001433686650cd205145508b6d17362e1c0d18327104612b423384a90aee181c12c8205104b0da45d64467864e2f9423387c70d562f84406c48f013d119e0028aa101761b3437c84670462417c0b1880d15d512b65c38b9b000a2a84336866b0cd2199c12e8ac5046a086c37c87c70d56027c5f08485091a23dc5ea84ad08e223d421a8bca90472e6c1b68b40902f19b4335866904ba060c3e48327102e208c295836d1685208e332866711f20db411a8ab4902f19943338b39157a2e840b3852b1175204e00287f9952e145e1b68a8e828b039433686650cd2145c0a28b5d16be0c9c3fc8813095215dc40b860704b208141b48b62902f2d7c5ae8b6f0cda19ac334866704ba121455c846d046a23da409cb5d064e205c5b947f9828a03945af83b186da2cd20a2c0e50a2e19b433286690762051425485770ff2204c19381a30c0e08c412c88230436081437f878f0d6244b41b48bae8c0f011403a80bb00a219ac319862b0cd2417c04c818f08fe01cc21a861b0bb2181a411c1a3064e19b4334823104b2086c10286fb172a0cbe3e082c7065d1fe625486650af613cc2b0866d0cd619a4333825d090a204c19387f9173a2b1c11a88fb11f2111c47b47f98916208c564809f20b21ab455887c10ff241d2411c48b064e02ec028866708da027c82c88f70d5208d411b87c515fa2d2c3af812f008e12c42058072902712a4332857b09e62e245c5848b013e46e43568b830f821fe61c1841521f905163fc8145064e068c40b8bed0916204a40bc52b136d204e05d809f0d561f1c36686f9043608c482f816315de2036063814a828b011403a80bb00a219b43348b8d17121254295809f028a1aa409a82050f8a01cc12c875f0816456c04c47f98cda19ac33286690cce097424287f9064e204c4068b9d17da08d429588f8902719b4334825d0cca199c55e8acb0a5623e48408205028b18dc3158144901b1994333846d11ee268c11a852b17411fe63328abb171a2e2429587f88763039428b866b0cca0ec4255880b8f920c9c0d187ff0d561f1c37c821b04621fd23ffd12d22122fb23fac0b50cda19ac0c0905e876319b4072866b0cca19a42428183095619ac33286670b061f2419383b10a5626b23e4cb7b0e8f0db459b4517800a2a4c5518a95152e122c19381a3013e1aac3e386cd0df2086c118823504662a1c54880750096145c05b8a89012a031c0b1814a8a2f0c9c3358665049612ae2548af688a714ac25543b18cce2b2c5a18bed02ce11b445c424b8cd6160c00286650cce3cc44d640e58cd619a407290f904960ec45928b1516622acc81a8b27090a2cbc23685bd14110ec6125866701ca01e4131822f003a19a41d8845307b2469c8b2861317b9114e072821507622c348778b4f0076092c8668bbd0cce01e4131822f033a2ee41c18453160203247f8445396ca092c5e38bb90b8618ac31985dd000a2a6c0728215161a2ef4333807904c608bc013801d21f219b433586370cd2081c17d80fb090a2efc097846d030a429446043b18496199c072807904c608bc00e822b046243e487786370c5619a422991a70762145c18190350c261d1c5f48b6d17d61d4e2de8a7a8e8f19a430989990fea2f721d8c00507622a8228bc0e500f2199c131822f003a114c8d3802721f219b433586370c56081c17d80fb025e06148528ad3116d0ec60028aab092e0ec2229c24b01ca18dc319862b0bba114c181851716da2c1c5f58b770e8d145e334866b21f2121403c90ef04c6199c1158231045e145c31586330bba067410a87530f921ffc57c82c9040e2d8a3ffc6690cd6121416a8b0915622c0c23685c314111f2687c82150f92202c8d287ff16dd1f2633287c91301202e2e18bd715861ffe23689748f93264422389708ea72c3c5f89061222a2f7c064880a8a2f40643e444538c56092c31985dd2032199c072807904c608bc013801d045608c487c90ef042a19b433586370cd2114c24287c9017a081c05982fb01f6040c0978571030a429445b88130a2e46945b788bf08da256228bc2c71752170c46944538496199c072807904c608bc229862b0c661774002866515262aac54e8f3114a1092e33380e500f2098c11790f9000a19ac31b862b0cd218d424287530952129c1258b2b16422c745928a8d162a2c9c559845308da0c0c579851705aa13ec4b7424b81ca1d4c25384a90cd219ac87c84850cce01e4131822f042a0014332862b0c6a092c54d8bbd177e2c345e18bb908a611b42958b010a2e13ec4fd47538cce01e4131822f003a473c305424b81ca01e41318667045608c411790f921de092c8dd87c908a61d4c5b68b0717aa2f9416a91868ea7092c3158637060643e4333807904c608bc0ce822b046243bc3ff80c90ea62fb45ed8b571596202e1c1803b08da021c00691690d411ffe334866b090a19948b68b091562) (ReplayFast.packedGroup 6 0x2a1c54480390a2e020c34f87c70d5644b45514517800a08c411a90c11529119e8968fe10d510ec6062810701d105160728143028a3f4c0fe814521e203940028aa1152a0ec42f28aaa88c700a41ea43b184ca01547d480770cca199c12587470b722e7c0138160828b03947d4814300ee001433686250cca18dc3158667060605148008161004e145c1d887e915362d945608ae516fe081c10190c5174e0aec5a790e5059619721d8c0770cca199c0b080270a2e030c05f90010286057c7d483b108a6118c229866b0cd2121423387c9175a2c1c0858aea8cbb0ab447443b1840e0ec228bc667204d119e3358669090a1f245f58b0717c203a4248902488c71994333807702c2030c00d814302be3ea4335866904d202cc24284890952129c22e8b0717ca45145ea445d8a2e4432229c45d0d5d0ec688680050cd619a45498aa115160b54223848512e905160728143000a05143f48a9b177a2d941038203174e2d3c5e282cb033e0ec48608263050a118c5e390cd08cd0ec65b28b7f1f561bcc3c786b1225a2efa0a2c0e500ee199c1d880e5028a081c22980e502863ea40af868716a21fe432e85e51ffe2d123e4d10d16a2111c3e489748ff32d4452787ff0bca2bc406287f88fff2d745c98b9105aa16f47ec47f996a2293c04f86ad0f821b0407487c985aa2d742f28b7888a703940a28269040e118c14290c101ca3ea431b862b0606114c343cb4106d62eb2229d10d1f52050c0af844b0cba114c22e9099166a0dac5b1465d966e0dac5be4517888e25d222ec2c905aa2d8a229caf506d62bfa0a2c14302be3ea403b80050cce2a4c5508a8b05aa051455585e5152a0ec613190cb045d0516002866704d22a8c245809f0d5a1f04377814503ce06740d1822f1529051613480050b72183c2538aa90b822a72072c00501ca051458e8a8d07622c640ff90be87630514072800503fa2a320a2c0e521e2001433686250cca18ac334814515362ef45bf83b1172e07fc0fc865d169e096411989150a562f0c34387c88763001428b414581ca1894315814508ba0c9c1d881ff0cba12b42298687224d12b64128b9a88a70c9c256845306d22ec2256cba108a714ac3fc43b188ba0c9c0a280e521e2001454b8453095a0ec40fb836915310ec60028a970cda19943348667152209641d8475380aa0b9407d44ad800a1a1c7984453800a2a843348aab0c2e114a22ec0e521e205140028a9516f607fc1b48b7c828b03940a284ad03fa0014550916f15550516072800508ba03940a284ad03fa1d4a3fac02b07a91d4e19380bf000a189431587f500ea07ec32e87530ff3199433389b48feb001455180bf0cd619943348667150e1214236880713461d4e79884a9228112b607290f1000a07f454a414581ca43c40a284ad177a2dfc3a987c9978e17948788b7f172e001454d866d0cd207e430a8b4f04b208cc49047538cd619945b384a90b062f0c2958a4a895b051441184ad01ca0514336881321e219a40fc8259149e1fd407290f1028a204c0fc87c9013e1aa43e2869d0ea62ce45a58abd02ce00ec11b80828ea742047d344ad81ca09cc0a288130cd22d9c25484ad134a07c40ff910d0a5640820a2c0e5000a145c072800508ba051407281fd21e20014555916f15290516072824b028a2f845ea8be9091a105c799414581ca09940a284a90c1e16e412581fd0e8f00145518a9d1552122c1c1841720ad05160728005028a145e0fe8a9a88bb07f45504277a13a08820a2c0e521e207f40a2424b894e444a0a2c005152a0c9c12540e581ca0514592845d04ed12d60cf84678b7a3ec222ecb19164e44b4593848b000a2a3435487c50ebe145c85f8b1c84ef03940a28b1d16320db4588414581ca00140a28a9b177a2d9413b845d178e43345df912d096a1aa43568ba70f8a1f043af86c108ce04140978b010c130b2c87444b5800a2a6c1028b4f033e448c7d8445d972e182433284a90aee2efc2458005153602ec89686a90f8a1d7c2338fa7096a063c118846d08b9197e0cf848b225a3ec435485b90f8a183c383826f228609ea304cb65178612543048ba70c6e18ac17d852b16ca001454d86250cca197c4c382cb06162c0409788928c13001454d8205169e067c3348fb10b72182413789a48c132e5c5a78b7f0c0f08cc7d34277828a039413b456784de183a22ed05f158109de59e8379172d0516002814504ee11745508beb17c2124404f86a90d5a1f143e0875f0d82119c082812f026a2c1c4ac90e888cf02ec028846688bb051407282770ace0dbc22e4567974a2fc4245809f0d521f143af856706d22ed22b3c0051556145e05d8051026a119e0ca905b00e6102c25b445d8cd2185c319862b16be17543a98ba288a700143338a95064e17944e143b1846623e213bc0e5104603940a2866b0cca09dc1d8845306da2d1457b8b3f00f2199c05890850455114e072814506da19943348b430a5641ba1d8c66b0cca2d7c5e48ba507622e8457b80790cce02c4252822f173206748d943b18a56159c04f8a350f1909de072814504ee181c229851700a20ec403a80b5016612943a383270c1244b435587c70df2119c0d1845c88cf08842f2836d16890ec607281450c0e0ec407281450c0e19ac3a384530cca2bdc0d18327094a119c3e386ab225a18265a38bd688cf)) (q (ReplayFast.packedGroup 6 0x197482f480b8df61f043778fab058e0db471147e98346014c05d812f01f6030c3f4880b19ce351411a8039101b087437f878f0d4a3ff4041480b83461d040b18f508ff308d41198cf48fd3014c09780fb002603340618021004e04040d18f5102c605ec0bc87411646014c09780bb00e6068c3f48e0305760b1c7d586ef0f821bec10e80bb046208cc04c8ddb03be17cc1de847e8fd3068c1028ddb1c2608cc836821d0b821be470587c70a0e1aac708880d1c191d0619384ad895a052a368ce5f1bd60c9c36885628d9b1b8c36f87b10f8e1bf436691aa8da3014c09780fb004e008400980c3019a357c3688cfd046a00e40b490dd043d1b46029812f017601cc7a8845d881602ec5b5816302f2052c36786d10f821ec43a086fd0442087c0058003034208c47198099040a11a415d81df0b3e0ef41d68e7e88a711742298e791d6e3a84361cdc71c12032436187811d991b0e1658fab0de21ec436180e9021635ba3c0c1a3040a39043a3c23321ad114e2298dfd1cca3a4c6dd83270192068c11086fb0dfe1f043c786c10da61af40a581050316058c84f8e2088a71d2c3f484531bea36c468182d50ff238dc1028e970f021d1a3fcc19f04723fb2229c1a30ff2363466d832708a5201e11a827a8ff30b540d187f90fff339c11a90688ff30b5434347e99cbe37ac6d28cfd064e032411a821f0dfe1e3c369814b0f9305a46af474b8d3e197c6fa8db10e961d1a3c0c1191d591d562fb847e8e97358c0868eac8e8f0b5435e86c30f621bc41d884af840a12bc71b465f8cbe363416a874703463eac37787c10df608741198ddb040a380c0858d448e8f0b54392cfab0de61e3c36280e9018a351232fc1a3064e088437d86f90dfe1f043e3878f0dde1c2436983271f560b5432f87248e6305847d54725816a3e4c82f46bd85aa43a234fcdeb1b4a032472f83270d3e058c0a586d10f621bf411081a11c660814357c3691cd91a7e05a905f0d621976118908688bb117473c8e091d4232146e3865d1ade03240d1803320e61a443e2867d0d7a1bac825800d01d6078c244837d07c613cc775805708131a7c20486910b721f14828469f80b6018401b840b22363b8a32ec1171de914b63e286cb0299117622e865d1cca397c6338deb1b4a0c9c06486af02a2052c296856386da3872296c16300fa062405b86b10df61f0434a86c10ac61a7c07584c30a5a1e047438e850f9610bc36a805d006605ca2b1c6f90f8e1aac37d87c10d82158a358c0750442087c0d0823114f238ca357c3270d9e1b443e087b10d2a1bf411080030d5d1a0e34f832721d21af43e2869120521e3c37f883b0441197622e865d05aa36346dd8c351b620c9c0d182210df61bfc3e0878f0d2a1b4c341836d1b291a0e05b865f032a04148398d348cbf058c0a580c71a69197632e8c4d1b1a3f140848d4488bb1a0c32f845d1cca397c6338deb1b4a33f41938031046a087c37d87c10d2a1abe7438e85022e10bc02e4563813e158c34f80ea88bb0b5422e8d8c8cbf197c341865d1cca397c6338da519fa0c9c11a821f0df61f0436090e90d3f045c743468980ae102232ec65d0d0f0c9c0d182210e4a1bea32ec65d1b611a0e73c8eb71d42344c335c1a30cd308d486b465f9bd637f46738df5046a430a256c4ad0441197663886259f8a045c75645178aee15e42678548895b438c368445d85aa36ec6d88cdb064e068c229c235210e0882226c1151f89112e87b86f288930b2c7e243b19d260da474b42fd864e3eac1ad86ef0f821cc2125c36906d638820b0c1611b4a0b24736416185aa0b1c6e1415f9fce03920a7c7350ea905163e286ca81cb05141d880e5095a2ef2072c0e5028618dc3158fa907620bf40af814500ee00143328667089240047eb816102c6009c00d814f0fd22a6c5cb8ac115ca02ec01c844b21e22dfc2f28235178e020c139824b0d061a8405981f317721f0425485b90e9640dc5e1444b81ca1124800814f15823f5c572803902861fa40a28b9707622e9c332866700ee058401381630c6e18ac7d482fd0cd22d94165844b16fe08bc13786151331112e7d5823521a5053e22480e52002050c31b862b1f520ec417e815f028a19b43348517221a112c223845321e2097422e844d03f2420447982c9169a2b8455f803f029d11360728fa9028a0ec42249001028618dc31582fd02be4434225844708a611743358669172a0b24226445da1e22bf45688ab115f600e411a814e88a703940a186370c563ea41d882fd02be1124800866b0cd2114c226c48508b911261d8814508922cf45d38373172d11260a283b108920db41b48b3a88932ce41b58b94876305140728fa9000a0ec45508bbd17362c1c0ff820516da2d4c16a819f03c21bcc3c786a5089240047eb8ac502c608e401d8082889303940a283b110462ef21d8cfa90cda189431b862b0cba07fc1028303076204d415f86250c56196c19143b187622d945cb8bc5169e3e640cf814302be030c572803f089a3ec40f184490d1111362de85c1178e2ee4253865f177d0ec67d486370c560c0c0a1815f221a113434380770cca199c0b080c307622cd45998ad705aa067c01f81e10d13003434486f287633ea41b68b5f15be2d2c883819f1f960ec2343cfa915ea0db457e465d800a2a6c40985179fae058c8008005152e) (q (ReplayFast.packedGroup 6 0x1ae233ec7c50cf91ce63e287ac8e5f1ce439747198e721c62382c7390e091b6e39c86da8ee31e4c3b8475b8f261d6a36cc7930db10e1e3da83868f4f1ed43d547998f6a1e62342c7cb0d091e963e587a68e6b1cd43d247918e6a1e423bfc7350efd1da639a87688e8b1cd43a2478f8f1e1eca3d1c78f0f451e363d8878c8efb1ec43be47238f621c8a371c7b10dc51a063e386808e7f1f1c39f46e78f8e1b9a311c7bf0c451ede3de86228e771eec31146858f6e188a1c3c73b070d0036342800c8d031a04006467d8cfa003245cc0791ef522de03c8f76902f01e47bc47818c823d1a124c0790491117e03d845e813b01d404e409980ea02622d8c6430b610af632382bc857f191c15f446180f61182232c07b08c907ce02a81f2845f01e4117422780f2089a114c079045108ae03c822a8dff01e4795422d80f208b21a1c667068513ae32284ea8a8b19942a245478cca151a2a4c6650a91150e33285428807015c201410180a60402081c053020501ce0288072812f01d404b409580ea025204dc075013503fe02980fe81fb014c07e45af8c8616ba2dbc6430b6d16ce32185b28b6b190c2da44f18c8a13c2276c64509d913be32284ee8577191c15d42c18c8e0b0215cc64705710d263338348868b199c1a243418cce0d0237cc0771e49057603b815c82b701dc0ad454b8cca152a202c0570809101e02b84068803015c20046f78882057a377c64f1f011b061c88f568d6f015479046ad800a2a82229c0051531092e0028a9a813f03ec6f584531d0e04d47368105016a014403a8e5f0d5208c482f816304961f0435686eb013d092e02880c90d82092c075804109e613dc27c8e7f1d123a0421a8389094a1002354c1351cda39943548163210e087410f8003064a092c1af87c104ea1ab474686b7013d1aa602280b500ea2dac82f8097033217dc2ab86a9043a068471986ab84a619ea354c6f90f8e1aac377809e88a7011405a805100ea399472f88bf00e6058c20584530462026423486ef013e1aa43e2875f09663a12377c0510dd7122405982751d1a1ade2488e8488a7435c00181a11c660814736824b0f821c2c13d424b8216032435c86c101be0c1c87440fb88a6092c07d8e788cc33904102866081f73adc07d83791c4919861b98ecc81f73a840d18e091d6e35bc07d8d13046a00e40b490de81f738246b780c71d42068c75b8075016e1984642803301f6041409890731d9a1a4434987c50f8e1bac37b86b71f56087411882331c82012c04a86d182c60c1c06f40fb9ade38243308c851d6e02dc750805301f6009c00988bf02c605ec0bc86d10da7048477a46d1806601d406381a3177641cc34886930f8a1f1c37b86b7043a037c1188233055202647208663916e077a330cea11d6e04bc45f817900a6011405b812f00e61fa406680271ade2eec3c08ecd057619840918ef48cc31e047668045016e01d45dd8663046208cc04c8e4103be17cc1de85af0c5a198445146638346087437d87c10dde3eac183866310d9092e229824b06de37f47328e931a0e0c9c0d182210df61bfc3e0878f0dde1b4c40b86d11d6a230445c48dd824e0632460c053026203ea1edcc1b02d2302a125c453049637f47328e93064e068c11086fb0dfe1f043c786ef0da6205c75a83db117338846b286cb818e05940a543db80a604c407d80c31175092e125845307b637d463886cb02fd1e2602980fa8d971b2c381c13107611b2e02980fb018622fc6b181630d961bce0908eac8d9741cc34887c50d96052c1ac88728d2b1ed438143db8496114c37985631046014c3c481a3064e088437c87c70d561bec3e086ef0d2a1a14063874102ca3164019809f2086003402f84890b720df41ed840b0806389a3c4c36d1a991bce12584531172068c379810502621e243e086fb04420c9c6268d451c0641cc7df88168f131a54377881718f641cc6b446f38346014c07d8101002600a406188bb1a8a313401984f3034602dc03a80531182088410e8231013211a470683591f561e243798e110f1e141c34c8e0b1c1e107402f48d38a0e15fa460c1a30df61be43e087c70d0a1a5437786ab001a017c821809f07b6102c2dc84890806382a45fc0b7032922ee05b8ffd0e8122e605b824b08a6319c6f58327117204146af8033018e016c34887c50d961bdc0a581630d6122e619380b700a603ec0618d5f0066224c0ca48b78be619ea449c16302961b3c3e0869500b620d60908e86901702dc03a8097012a065c32ec5f704a63ca2125c4530cba37f41258e648fd3014c09780fa8da3030c0a581691ac9092e74981a3064e088437c87c70d561bec3e086ef0da21fa41258eb48fd3014c09990431d8e170475f8ec1013e123c762850702011b46029812f1ea203ec0b180c30e81197622986d10cba1fa40bfc36d1c3d05f60bf867902f91fa6029812f020203ec06683b101762e1410281950fd20d4c15f47e98646196e328865a8cbb1fa432e882303460c9c1108835101520ee1638d0a904b20940b38165198d20d60d18835046a08cc1028cf4906b0db46768825064e088437f878f0d4a1d040008082904b33b40b48d4c8cbb1974411c36d1bad204e0d182050e8e376a32ec1a3064e088437d87c10dde19743a080c3018e204c6b48817858e3eaa409c053026603ea32ec0b502c6) (ReplayFast.packedGroup 6 0xbd612d809f05ea31643a38e231a9a048c7154747834608143a38e1885eb03ec12d809f05ea306c34f8c5f124231ec0918ca09243094c0828921186a1a1e171868692430434650469f83461d1a17ac0fb013e1a7c86c8231008a02dc04c8469020a0814039840b1242256417a830b1f561bd432fc76909710bd602280b7013211a4853817b04a60814039840b175a2eac33182c305ea0bb47d582bb0dea197c3b48027035e12cc07e8501091e3b624acc2051daa36040918f1a924324844ac810b0246373a4accd350232360a490cd691b86043476b47cb8b8212347d8469f8416068c3e590d684b7027c0d1869f04b624563348cec84b7068c48a8c0b046a087488086a518160f6c12d8c1a922b02ec3fc8205122a427c0cd8559030a19dc79e861b114d23ee05d8051034623ea48ac1a3025e19a4685882319b523ee0f09043058616f42e087e91a46346c01088f984ea23de25380b28ff3068c3fc90d684b700e4041425784b619dc12b469f813e068c34f8c59016a011486b82310466429c04c8e190abe060433b8893040a38ac0388f3d1c5a38a430d87c7885a27c234fc09f0f8e1a7a47ad0970ec5094e02580b704a623a60bc80948d3f02dc86c82310466317c0258095013205e40bd84690d3e063c64f86ad117612242478517194522ee826899c8d3f2a7c356869e914309d41b247c7816e03ec04f80450f8e08c4853809902f205ec3e588bb025e23a441188a10bde3cf453f48e98462429c02280b7013205e40bd8edb1dae01c45d58bad1daa10b433d85ef13d922ee07d809f0f963cf445148a1960e2c1433d48938c36228241ac027019a0aec0ef48238596202e7d58fc921d11ffe13a80b28f97011405b8231013211a411981a3040a04d472a80730816394425c87630ec2425c80e81e12086088416185bd064a395c13a835e8f8f436404f47c582961f0e16187c1864a0d7a04fc09f06f238723dfce85085e3a1a3dec38907a51d2e0d080350e0f08748c7805a8e0700ec0d090de8dd7435410e46c38462058c853409f813e1b0a369c2c305c6369408490e88d8733f411a8d5f02d24042357c2d90d530b0c1b2445d82f205ec33d409f813e03ec22e8e6d1abe189471986a9020a012c06380b700ea1abc633803300b61a4c7dd8e870d8605ec04b855703311b0e08280b716da2dac361816302f2038426f8e7f04aa19ea1c7c38f071a18fa12ac04b04aa11f404c46c3809602dc5b68b6b012a1aae12a86aa8d5f04141618051025e36948748f5b0dd63d12354c45d1cda357c3128e330d52048c74346a996d6012c5b6880b02f605e434fc0b70cbb19ec2b1c04b04aa02642f788a088bb0b0c1718da51abe1174633810900660b6602d8fc121d1027e04f82d886eb124425942d986ea39b204fc09f18ce03ec2b18d5f1c66012c18280b716da2dac1ab869f0262369416c8163012a025c32e81988d3f0c1405b8357032a058c0bc82d91b4a1a1e85180cd1ec60d8216cc033018e042402d86910d26404c7dd80e901d6037c147864d055e0b6438d870e8ac700d411981a1043a1bec846805b106a357a04fc0fb16da2dac6af845d1cda158c0bc817b0c4a38cc331809f1b491a0e19283608cc701143f48027019a0aec32f82550cf5197e05b866301311896119803f095d158e5b68d5f214e22fc118812f0d523692257c1a1055a08740e086e90df511761028e3302ff08cc0d090d681f7039407d82c308ba05fc257436f82d2197a0bfc17f06de3a82180c66101f905fe22e81a302fe039407d82c30ffe068c1808221043a0c9c11a8d1282ff117407280fb058605fc25743b1821e43a20bfc3b108ba039407d85631bea3a84638817f1d4218943818b85058603946b18683034e06940cf8e370096202c0b186f30066031c75090730d221a4c0a28fe31f76052c0a681e501c2037c25f86870e1e0da416746878d0a16fc75746839ac607847da86990de641cc6b14625858618946d8456388ba0ec4072856301f5198632c82fa8ac70b0c2b18c851f563ed434c8d6f0da641ca2b1c2c303463eac3768fb5203a1a641108327189a351483981211c1d0ec622e80e501f60b0c25783b108ba039407d82c30ac6387c1b68ea08ac7158c4118e088cbf031c3a0456383463eac376901d0442087419382330cc238921d8c45d01ca03ec16183b1095f3adc6fe86871d250c0637d909703c10be617c863106010ec602280b508ba039407d82c30ac63a843a5812f00e6102c1d884af0dea3f8c3b487071d5609ec25c823108d202622b1c45d01ca03ec16181a30ac604bc7d586ed203a088410e82330cbe0c9c6ed820506d2380a32fc045016a068c7d586ed203a0874118809908d21bd43b48073081612e4779456388ba197c361445d9bd639e472f8e65064e117467e8235210e087a22ece791cbe399407280fb0586117463385631bd61a0c6d2869f02621aba34fcd5f117e00cc6f580c7064e224a22ec0751bd639e472f83271cca039407d80b50d3e0db40228e1d025e3d440398d5f018e22ec0ce836908ba0b7c73647bb891e12da2b5c49d0ad51ee63208f528f6b15747b547b38cce3dba3d8c48d23151eb62178f608cb7190432d47ab82621d4a3d0c7c30f711c7e3e1871e8f2f1f0c3cb400d8f8200323c9c7c10f411dee3e0877a8dd31f0437446b98f82)))) (q (q (ReplayFast.packedGroup 6 0x35944b4874691f7341c6fe8e2102ce1bcc1028e3a8e073a4c6fe8d070e0631dc6b2874702423b0a3a3c30502d2031c01881a300b61a443498fe3212219f47dd8fab20860874110864b0b2208dc19487468e073a4c6838205214238ec0b186f3846e1c0a154c379055119ae23880848553027c25682a91bea19ac67342a9895a03ec0028d031c3e23ec63882a90de6358a154c8fb18e200c45c38b8500b61a4c34c90831f761e8c4c88db105c604c446081011ac6009c00980c3019e03340b480df01060aa41188239064638dc32881df1d5e18fc2cf85ab1d4a10ac2f149918062016c34882d9209a0b0c755849111423ac247dc205214238dc0b1823900763f6a04fcdeb013e397a256c0fb095a23ec7328e9318ee2644710896912cb25947604969823635924b2c0751aca00cc02d869112d202944b249919d261a1c6dd8d65021200cc76380b700ea264402e86911fc6259482180ad101926462198ec292c7258c24680571d7d25a602d869112ca4134056896291f712b407d88fb18e225a46b14983814a0d924b4ceab1bea01d44b48e1f023641cc3488145209a1b2c40983251f3525a603a80b710261a1c5e68db08d0f02dc098819502f21a1a409c813091a015c75348fb91f602dc1bc896892f70e241e7497180560f424b4c0051bad23ee4bd8379020a25a40d184ad060a03ec1ab8005189a375c2b181311bb635146c688fb009600cc83980c504621a44349809521223eec0b1897092f70de44bd49818c8219ea4bdc969034612b418280fb06ae00146268dd7032a058c0bc8d450d0e00cc6c68109018a158c83986910d2642447dd89718442422c06f496f8b7a3d940f14969813e37aa256c0fb095a3994760807500a202d44b18e9303463b1c4068fb092c712242488915816609d4764480d8b7a170476488f91d7d12b605a805100ea03ec2568e5f1bea3aac409880d020a04d470f8d6302ca22668268fde901b011405a805100ea01cc102840b1d5e38dc4068231013211a47fa88138912124405982751d611cbe3978622901b067c13d870b0dd2425c0f185c11d4e10d475280430b42070a256c4ad102637aa256c0590959202e26f80e0895b001404f84ad01f51bf613a860c895b068c4068105095a02d460d8165018e258c4b444ad901a041437e88990346306c06381650d0612b237ec10500ea068c09986fd043a08841198325040a367c801880a8dfb014437e901d0dc63fa43ff816503191ffe2448d8109221ffc6c2480d8346203405a8c1b02ca031c2568325122a25a6052836711330b0c171880b1869203640688991836245608e8ca09133081434f8d55023a394a406c1a3101a087411982310312226462f804b012a02642af8181112719dc44948998312011485380990abe060433b861b0b0e2262406c1a30df6425c0f082c30dfa402c48a880d183524560d186fb212e078416186fd2016081486b82331aaa203634186ca84b70e243444005813e068c0028915000a096c04f80fb101a02944b481a30cd2331c0908d1e92d32594348896892cb068c4b24969a0e6016c0188cc68e0f08d40188706901b001412d8059013e20341088105034604c447d8235198e336c68f80c7006641cc348904d20263f8c33e848901d6410c1be84f309f216e43448d1a91f7068c10e86fb211a1b42406c0fb000a096c04f81a3101a331c47d82c31f563ed434c907312d204241718cda91f7001447d480d846a00c44064969998e047c68548fb81f6066c0ca8559030a0d3c1b04005800a096c47d8d4d024238aa4b2cfe3212207843e1822092c70c942564961864a052a47dc00504b6158c70c804b00b2027c0d180fb1a9a031c83980330d221a4c7f190910cfa3eec0f09043043a08842c882c30c9608c419488fb0e8e0c1410848fb864a058c7ce8094800b096c04f80fb000a23ec4b0811f02423b5a4b0cd690252360a4accfbf1f5523ee08280b7032a05e434388fb021204846e74921a11a017a47dcd35022e360a3a5c4a705eb0e242014005800a0bd43a547f9885e0dd23a3c0df0ff2038217ac2f500960c143a38fb50d321b423a3c563016e068c0f090430586192c36886910d2642447dd821d044208c41928329012a0d7c0b1827511f6031c01980df0cfa038416785910e8d23ee6c2904d09223602368d07300c2360c2178d8085eb158c0d188fb1c7a208c6cf8e5305ea355411880c720e600cc34886930d2e3f8c7dd877d03c20b0c3688013009a040c72384f30a47137c21485228da302dc368809491f7158c05b81a3060a04c447d82f51aaa367c0b18231018e41cc01980950d2219f48268017009a404c7f184891c8e03ac821837f09e616e43448e4e800b00143a5c0590421158e119874a800b02dc00281a3060a066c0ca855902c605e447d856312421a447f181e1058619ec32386410645248605b8563032a05e40cd8559000a41cc574867a91f7068c17a82331aaa031c83980330d221a4c7f190910cfa3eec0f090430442164406f80e10c960ca43fcc2cf0e8f1304390c6850e1d0bd60d1874b043a355437d908d20e5096e04f81a301f6096c17a891503461c843348c0a8e43041405d87470ff2011c039840b0346436411a8d211a1623ec37686f5203a1cd411083250bc216f43908d2291f7068c0f088fb0596336a3a3c2050ff1) (ReplayFast.packedGroup 6 0x70468983270e82441411080c319b61bec3f49097232507060b0803f000a081c0e0817904ee3b346b788231b8e04bc10182c11c820ab4434427d8406390213bc1a3064e1d0411080c70df60cbc6b44161800a00fc0d1816104ee068c13e8d13064e088437d9097040e20ec7d5427d80a2058c0d18075214e08c41c34277990a302c193807504421bec80e90231fd21af42448c3504a3014c05941c1807e068c00281c11a260c9c11086fb20461af47a88cda8383068c8538231043a1bec81190971ea2081c3988dc70c123b320b0c163007e00140b081c1181609f412841c184d2068c0e082c51a3907060b181c084a3058c8538c5902ca306a0b0c1a3032a00141348161058a070464282771949070613e90a682c300147798c9f1a3a07041938f51026a094417c8161068a259a162cd131a4609de193849104ed070664f90a71a3900fe002803f038233f41628deb18ce357c06387c904ce0e841d886908cd3162c2d343b1828a268c0a543a18062016a162c03f18ce397c6f58e79055237ac72f803f18ce070467e803100b639e419386910d3642443b4821f01023a2c74284310971070600280b900ea00fc6338deb1cbe070470e82c5055239e413383a10066357a1d0c05b0d22423480981450742369406487c507610e8602980b3091240f2154c2a90d22016c00080030e810aa6193814521220e8400382208383001401f8b6d1cbe37ac5b581c10cd21a8c73c820f04ce02e486882530096093c0bd809905520a2a351cc671abe031c01983a10d861b3a334c1c1007e319c0028d5f006619a434886a28cd337ac0638e5f202605141d08e7904ce1b4c4b0835e87430c9c0a541c1800a02e401f8c671cbe37ac0b190d11c661ac473680350342016c6af86930dce3eec34880c7055a19f40e081c501c608c41d086688d6300146f58e5f007e1ac473c826718ce434471980350d0e1abc6d246b198ce4344719803501720c9c35886fb0d874234351c7bf00b919a604a804d1cfd12be14f8f62813f020c16686a2807f027c01f8e1d06ee39b21c3c21d203a401c7f442c582ca357a07dc37f07cd00fe04f8e6d000a397c07d803f19fa357c1628039132100fe5b68b6b1abe0b140228267017a00fc2578231214e0264145817902f60aa62f7867a81f7397c6f580051cf203ec67e82a9058b080c71942a983420dbc6af40fb9cbe37ac73c809f1cda00141018e331abe0684063803f0e821b0c257409f840e00161548005013e3ad46b281231d85027e0028dfd1d2639941548eb501f6027c63b82c51c422594683803102ce1c0c02d42cd8dc60632162ce93104636ec16281a3059a341c018805b0d221a4c84890831f76087411b8e3b1aca031c0b4867d01c202141be84db08d20e7c75e804f079d0b360298075016e0e1c2dc82cd1d8a1b143348ec90b863afa166c0b700ea0b34244849d12290b36826869105990e1e8218fb50d320b368398d64858b102c4118dbb00a6068c03086910d263f8c8418fbb1f56410c16682c51aca031c019867d0b221f6c683816901c20214260839f0e760e1c2e08ec68fb701d405b880d1d8d027e00288fb1d260aa404f80fa8f9716e4201409f9cca37f471087cb1aca059445f817d00d63b0c02880711d8e226404f8ebf08361f6c4b1409f8912027c01287dd1ebe1e1a4b1c489093624523e5ceb51cca37f44118dbb1c42068c4cb8d0702ce25a44ce80a71d8201bc76389630f963afa4b1c9a512c622624d2c0fd005210024cec1a300e63b1c4ce8ebf0b82410c7d886ed09364074764822104ea268e1928362933b10d47608ebd08e200f40c6808521061b7a4cbce65117f01440d18075016a22fa4c8c237095d23ee0028e9305523ad47328dfd104636ec47d80fa92d3011c6b28e3b02d21bca47dc12f017623ec1618fab1f6a431c4b480fd0042027a4b4cec112c712342478ebf0a0e3b1247dc0bb00a2068c3f48021117f3b1c406809f1f61224e01f82ad01bd027e4b18ec0800b0aa4002809f1d2e358c0918eac813f0aa40028e97013e0dcc70f409f8552027c1084813870e1cea362c2751e9919a62528507080d198e017804b009a016c6b18e371d4a1a4c063819f055a3eec373868101c60e840e2409f800a198c681809f05523a5c6fa80fb06ae1b140978db10cd2358a397cfc903c91b1633180bb032a066c2ac8893030919a601c8169018e0b2c87486bf0d8a3eec7ee8fb501be03840a6814b03c2079475782ab097e0cac0d385bf0e5d198e07d809f055200146fa86631ac6031c03a80bb06ae19a40f081e50006069c0d288131fd240f47dd8fdd204603a46d8812f117e058c757814d029603842df832b097e1cba409c051091202cc13a8eb10b7a3aba334c0bb1f6a431c4098eaa8cc72e145c38e9705860b2c6d8812f117e05e40bd86630415001604f81a30cd20012312c1670319001615480051c0618946a281231c1d189615480051c060dcc312472580c219768a684b08c4b00146738dd7013e0aa407d8d45016e380c03a8625189a41cc3488fe3209a3eac82184890596363402980b304ea38542de8e128c4b380c6a286251bb6094c05b8b23164a1c946c6812f117e05ec32e472585961c92002c37900091d1e21780610e07423c0c644ad894a1002154c4ad055239946fe8e931a0e1c0c71088fb18ee)) (q (ReplayFast.packedGroup 6 0x26fe06281690296440c07549bda0e6463c10d49b98ff209ec234846d046a14546fa4807900e37e24dbc04f005926d60d08237043526c60d08233043926b624d85bb07d126960658102934712942034893893e224a4cec297132f0d4c15d4991867a205a18ac653062a1e1a4b4c0b90131259e2ac858092cb155427749638ca61e1a48ac4cf0a8923ee1368364917f15bc23048938722100a434c31f1e7920ee159861f0b4d0f5e2f6861a879b0f3400b83d6904b0e2c1e748239f02204e31685b0901b1c6415747e98a9e132427547db85323d8a3e4c4c909dd1f160eb82bc8f7f131c27647478eda13823a0c6390b6216bc027838d079d1cee26384ea8e630a5c15e47238aa61c0a383c071087d1c0e0ab85448de7165c2ca802c850f09fc14346d5869a19ea369c191016505c606e81708da3422436a433185220cc2366c1ab04511b2e2c685ea8a6312fc29846c3892e413235ec075016e02ca358c5510a911abe02680968d47460c827838b1e811a1e082805d085e363a331d0830e9118261c1841f0b7f0fa42c8d03300bd131601b842b00bd061e2ac81868983011404b44af8196056a256c2c901d1112631f81af005a16540ef42d38ac6068c0199073018a1a44349867d1fc642447dd8fab2086088432582cb05a60b542c8908b065a038c39484c10f4110260d1870687c7133c2a6856d0a850f860a0878887bb0e2428384ac876300f42388086872b10b42f043878b8a172c31f42d9a12e2ff216bc2011b3d0b1633b8612855b0e541c9863e85570d4c15c42a98aae11fa13bc2d51f961af20d3c38f079d06962f7861282c33d3c2bf403f85861e22002c03f000a058415481a51ac6069c74b83571bea09e4063803300b61a44349814521063eec13b82ad01be0aac1628d03010608ec38090890656052a162cdf5034e3a5c019805b0d263eec13b82ad1c6e099c0e090d084ef00cc02d86930dce058c0b48d030172198c86880951c6e08c40cf90ae834f358c1338df5034e340c0b48277058a36c213bc26705c60d920d3c03300b61a440a28df504ce069c1628db10d0e09dc70f83250d950b16019805b0d22051406387c505b1069e019826707621abc6d841a5855205846fa803f000a0b147578ea11d2e358c16383dd089236c413c80c70066016c3488693028a3f8c82690831f7607840f28489034e06942de85bf1d6209a416b8d0302d2053404180e1097e08ec382862285af014c03a91d2858b058401f82a9000a37d47508387058a340a168c0bf03290b16018805b0d263eec8418691209a3f8c1008e37033e0f740f182d105ae0b146b14387870e3a821eec19f22323efc0f043b18172058c17a83dc870f02e403a91bd1b62014c1008e371d5e067c88c86911fc641340f184890b7a3ac413480b28553058401f8005055231c41038df518e2080c71b8e97070e0f846b18267018e224c1d886b487c3058c7a883dd9c3e05946b1439f852e0ae21c3cc71040638dc0cf8e971b620b2c7e5860885530584750800518e237d401f82071d2e0e1c15482c7017a01440cf81e10de23ed47ad877d218e1af42448db106d6387c09780b300220084756807301fa102c2798524870f0584750803f000a081c74b82c704d23ac4154819f03c23ed486384911d550ab606388928553080c71b4161807e058415682a886df123c82642ad8da21a447f18fab0586068c848868304410aa60b082a9007e38240d18d450066016c3488fe321223eac1ac82208553058401f8005055202e405f82ad1a26389477981670e8e3bd2197c031084a11c4194c05d21d60212156c1a3064e0ab4110430f8d361da425b42f582620652154c03f02c2068c15482ad04420c9c1948d130062016c34886931fc641348418fbb1f56410c3258d6f058b051416242ad8df6407484690971fd2016c0309043091200dc018840b07ba16e468c82f51a350aa6002803f02c20ab4154807500a6068c6b780c70066016c3488fe3209a19f4821848906fa0f8c0598eeb04d2102477c8507093a3bda154c1a3064e0aa411081630df64074868908d212e3fa488c805b00c2410c244803708160f742dc8e4705ea393a162c0c702d219f40a6808501c216441f184c5073e204a156c1a3058a371c19382a90442058c37d908d2232016c6cf803105590b162248fc505aa3b3406482c504023902162cfc505aa068c01a91190d22404c7f1904d0cfa03ac821848906fa13cc1f085b90d123baa156d0d119b5058601f800502c2099c0d182ad0d523eaa156c2670dda40744d1822084fb404c7ef427784ce42a20e0c36306ca0d3c2574161800a058405e80b9017e31346428c5918160c9c0b382c482c300fc00281611c1231341038d451c060b1c1018ddb1f560ab43788723061d058601f800502c2070413b827d190a0dc462c427d8de609f43798203040e38641b58e3c84ef01f441241c1834609dc0e08c8506de306a0e0c6f304fa068c19387410442030c37d90970382464c3f4427780fa058c1ed8277040e3b344118f511b8d09de0d1832704421bec84b8f510383081c398416182c2070413b8c8518b20c9c162c6cd031909de01f800504ee081c7668e251ade031c1018e4111263eec36f818c84ef068c3a080c7040e35341b58d688383058401f81a3038232143a080c7183507060b0803f0346) (q (ReplayFast.packedGroup 6 0x41409a81310c7a18c428885130d4a0b0c4508255001a01f41298f6900b6068427980c901d61afc7ee8623000a00e41468c1a800b032407586bf210601f4252805706660b0c450821f05a6306c63883db137e022c192821706be09c400242d3819203ac35f9083051a05a4042428d8192308c24b91c8843f129402b8333043e306c2368c1c843f03244df8169064a0d7c133821f18e2110c8e4421f81d61afc8418083239208d42218c76834330d46088c3d184a00e40b48c3708da037e04286c30d39016e318863d0262144c16185111142129402b86a506660954006807d04a63da409a81050062068416980df043e0a3416b846d070a016a16bc0311b7634d46e78169085e43b411b82d6870b1a6c3b48693210600c404281691a721fe469e428d806236d46968db1085e05a42368328843f00c4318863d0a260b0c4508f69043e36d46db8db1085e1244236865d00b9087e16188a1051a09c410f428d846a00c41468d3d070a34aa146c03102d20e74839421f8c7a18c412a88a10a260d7c192821f13e1037e16186a5001a0684169863d0c6204c4288851304aa01f4129836500620b0c45084a500ae0ccc0988105051a0c141ab827104ce037c6df8da109ba36b206fc1051a6e36cc6d3816901bd0b4e318863d0262144c28884a500ae0ccc12a807d04a63da408282d3026218f4318851104aa363c4508d910a2601f41298f691b1a00c4343846d0d361da43fc41a1801a00c4318863d0262144c28884a500ae1a9419982c304aa04140d084090ac611b4245836504ce016c34c869b0e1a1da4258842f100e38022b1c1a10062228425280570666095403e82531ed23854707842f00ba1a6434d870d0ed20d9413389b91bf9102616181050c7a18c409885110a261a9400681a1094a015c199825500fa094c7b482d2873b43ac04142d3914238346fb8e1706ca179413882671bda10246ff42538ada0e741b0834f0331068627980310192158a006c2c31142041427981a1001a032412982d30d3e1a0c8e484971b151a7e24591c88d0700cc08285639f8603aa169c2530c6218f4098851305861a9400681a10192041427980eb0d7e3f743118529026a095416980571ed201d408280c901d63d6c34b91c920e61ffa129c2c30c7a18c409885110a26129402b86a5066600340d080c9020a13cc07586bf1fba188c2948f69026a095416986bd04ce09c480e90230ac631dc6388c6703460d84192821b04a608cc62f46238d0605422b1c2c3026a40f44508497091632aa291c04110150cce03c826d01650b4e08280c909e622840758f5b0d2e0b4c60789c518190b4e83989ec801b068431e8631026214443528513026a003413886a8801b400c1998339058609544508105001a0e7416982670d510e762b681990aa60612006c2a5054e0ccc19c832504aa228402b84a5020a18dc27980750d7a099c1298909005e013431185231826310c6288c41189230fc06281a309be08cc10d86fb0dd21dec00681c3073a1482291c4a5020a13cc34f8a49031e158c02d86910d2e1a6c848877d0ed2148c0d1821b046208cc04d8ddd1bc2377c23487f88a4734fc6fc85231be5158e6f18def1bd637642f285628d3f01d451a462380ea37c46228de51a8238046fd81a3018a10a402e86910cfa0e0451a8dfc85a733846718cb3180633a466f89c305a5095619d836083430b0c31e8631026214442898057094a068412a862319b21a3e133836484a7094c02586290c6e18f431881af00ea0d8415389088c4704c409a86310c7a144c02b8511094a1af41338c2d00660b0c4508dbf04da36b41388da1020a13722bec57d02f6066226ec05b0d223f8c82185bd1b7909566978cb104ce1af20d0c2c30c7a18c4098851111421a9409a81050c5218dc1b2827104da06846958cb11a5a304469e84dd03320d842be833304a9137616188a11a7a18a431b817902f609561c2867b006a00dc69482551a650e1602d86911fc6410c2de8d3a83430b0c35281a106c1037e019907303461a4434990911fc63eec821864b05b61c7434787110e4e0e142b18221059e037c063832c870b163c7b484dd0bca364431180c7070a19f226ecd8d1b9e188c06384dd01c1068645082a5054e0cec1998339064a18c431e81310a26144409a810506ca02a413889fb034236dc6158db51b6610bc248830f20e5068631e86310a22144c484810503421a7a484c057094a18a431b802d072229240c7857d012a3cfc04b469f8096242437d908d20e630a434f8c26921308844d881a31b310686318863d0a26144425281050c5218dc51a8a49031e15f433d84eb1212025c04d802f009a012c1188a4f186a367c0d089bc921311f42fb85ef012a00bc0258909149f179461e8dab1b22373483981a3018e0e04340c6810d2524266e78d9f1b9608cc26f8908949306640bd8516946b015c25283911ed21184016856d012206624fdcc0119ba335c66a907303461a4484882210bca336c7b485330ada06140cc46a58586260a10fc039046a27ec10f86fb22024234352805b010605a461249fb846a3da44fd8c3d0bca30d24fdc03900b61a4c84191a1010611b40b48d8c93e334e46968d37182210bc11a803100ba1a4484889b5043634a40d181f71a5527b66688cb3199203244e2c4912391270e2f28f6919cd) (ReplayFast.packedGroup 6 0x2356320867b03720914117840984de1852141c1b104d608ba126c0a5045e009c0ad424783a209820ccc04f05060982047c55108b2091c126808f00f6199433d864112a6286432088d5081206645718add06da2b5246ac0dd11a92d1611180b2881309b4204801b016526f6137860a81c7010407149b9937a26e22b4c48f0ad12c7631d8b1c962b01d458a4b43817e066a577c03b15dd259e0c789669683099c8d84b3f8bde186a22ac49308a92ce601890ec966f154c59b4b258a9e2c92579c03915e529263288a48801b09cc00642d38aa60b4a58fc299163d0926136824883b70d440ed46ff84d61bfa597cb2f1672026259ec38b09dd2cee10386189673005400b82290162118259bc1570a8d2cd633b86751667055c2a2863d1ec52cc633a857e965f0294053822900561182595c4a9165309bc0594b27837e08fa592c15716212c8e14f82fa89c7036c2714b218c5e3e0258fc34b0681038e26f80e2963b0d0c1a4834d117123a605b88e88d1718ec2ec45bf8b7e1a2a58dc3a905192c662aa84ea8247048c6084ae9817e161256fcadf1ecd1eb656f8ca90f5a32ba56fcae915bd2c5e27f8f948a7b034c29e4b1580a202d43624b13885e12da260c0b509812c462648544961f166c0164b0d831e1b4c2b880fc916f06c445b4b09858e3f62583c043084616841d64ae18ab20d545704b05835207ca581c04d01292c0660f81151a712bfe2e181e295fb1a8437481c295f712fc27043358a7e0572124c33504912be627d80ea95ef1fa41e74af5840216c2579c16b01092bc631c84ee87df1704346913107dd2bbe11c808695db085c7804aeb8ee61c6415a4ae7a09a47243488fce95cb2b945738ae9883a107c20c8f1e95cf2b9402b8ade95cb015c0288f671936015c0288f67195e015c0288f67082a32a2384c6e70e112b862f8867a8def0d7c64146ad8dee1ab256fcadf085e10c478c4adf9e2610cc78a4adb8b2616c2562c6390c5a144a2edc6471589175e2ed862d0bad2b662ad873a95af067c7d84ad3a2e6113a567c34f06c5206605683648f9f06fc2d445bf8016000c2df45a38b16168a331c6630109143e2fa867a815f1f3c2878819015e015c0288cad08323c5a40ccacf103120b680691188f9f2b4456787cf0ca220b2567c05700a210f2414c65306361e1a3e9d11f04f5143e28780af815e3e023e7c7d3105a20a43e7482d8fa620b428e88189053015c02984c70a251f3e414851f103102be05786510af1143e02a8ad31d1e014c6e9850f159e3cf405680a315a2066c717810f06321f3c16a83651dfd2b4e0298dd10a1e13e456781171e7a2b4418c805700aa3a0c05687cf05aa0d947774ad186423cf2567c05700a601446568c3b09f23262287c05300ae143c4164acb820e30ba564cac9024a043c08d8d3095932b246a481151a4d2b26084811f1b250ac638882b0958f06f413c820c958b0d4c7964ac381b60a5438b877109c52b062c985d88d171a2c0f141bb8c7218f40dd4abf869a0d0a55ec37f081e0f9a55dc4b1124324843b14ab9808a02d40394ab5894e100a559c0a7014a183a558c47715570e2c22f453d8a7a3e5a554c34f1e592a962958150954703240784aa1816e05d404a4a9f89a20e6431f4a9d887a0f4254dc0cf0a06040a54cc4a30732118254bc7a70f092a563d2870e952711042f34a9180a603f401080b294f3020453c4a8f8cb218fa546c4cb07a12a2e32983190f0d2a2632c8510950f0c4c4ce4a7f8b2616ba3adc75b0f3520962d885af009e20921e2c6590a190ed61da83c5005929e60b986d709cd118e009846294eb013404e4a539cb239b42f28e768b4b16342d2880d901a1e720edc07500f217d40ed825e94a336e473182d51d65293e30786188e8f0e6c3a34a49815601ec03b862f0af2152a4d8c55713611ede3db8a358ee213824fdc7710f6d201e4038716936317bc4d849f18b4a27b63cc8714938b074c12b49c3851e0ac24dfc5550e7526f611b82331a0926e667782351c7126c603d8075090924262c685a48d0f01ec03b854f0d0d23066928cb102ce349a405c64d1f0d138e25e851b09c51bee2c68217088e17aa375c2b10d7f1c643b9468789921522098c6870df600843c4810301520d7c35f813106421f7235fc68310b104c609886be8d0f1a1c010878902061bac19086828dd70d6440146098926182235fc07500ee1bac35f8d4b02d233aa375c6eb1ba9201e3b884e28fff01ec03b84cf0a911fe6018805d0e4f43ac8d0470381520d7a37dc0210f12040c34f88c1031e1a0c420469f80ea01dc0be46878d0e1a7c40846eb9a8605ac67246bf82ca059c660469f80420c843c446878042040c40886838ca21e1a32ec04d013106e60db81b90c7d188e31f81b91ec5164606491c88ac7118482785511229137605c82470131102619e815a87b7129c203439d808e01ca1c2c5590afd0b5e1f9802c85a7133c381428d8b1a169a129c333016601dc7b1421f88da11ac66141a19996045c658417f816e3322045c48d083216441f6405b8bca05fa006c5cf03e5001600282c30c620d8414c8f8106450016318863d058604d409885110a26129402b86a511420954199800d00fa094c7b4805b000a31346098c4318a600e42f2808b06ca09c41338c41188a068c11a86eb010d022e2368c4e800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c4375483f860a3cf2406c6950f4e09042f382790bf61862375cb3114350dc610a86ca82e305642f785f1088220341b888e30bde19d44ad86eb107e05c4506483f8bda29ba375c5f112490dc60ac85f10bde203441f885f119e0dc40df83a9118a2cc446b44e98dd613a21b8c1590bda19d41b848cf82b217bc5988a00918b037454c828c8a6f036c29b879a90bf05642f88675118920fe0ac8b3112a9203633a89531669201e100861a8d0b0a3c325868482db0a2430d415982b205b42a8857f14350cde14782ae844727b415a415982da15441118159066e20323add0f30c35121e87f861a866f0d3c2a8845902ae0cdc2a2863d068609b4114808d003a0cca0acc16d0aa215fc0ac444995ea1e1a0acc07b0cce088c0b6855102b21d6c0b1844914ce255432d89e301ba28e454584bd0a32201c42f4449877a121c2d790a70c7620fc02b8643077a121c2d785b70c7218b402584488eb705b42a8875b0f4220362bf88d68f43199c1a7815711c9023604681848eb705b42a8875b0afe29823adc16d0eb61544220880d0f4215fc456c58d01ba22b442f48c58afe2462456c7150f4e179c2fd86128f432a2c3d0480d8aa20dc23b6c6eb09c51d7614489ae8eb715442bf89548eb30a3c18382ae89c30a3c18381bf055d11ce1d481bf0b160a3c183880d0b4d09fe239875b0b4d05c61d4808102e105b613f833702da233457184e08eaf012c04e44e182da088c13f894d066e27e4515890d143e02040df8ad504ba11840158017072e02740ef89bd19f233cc50a84f519ed05b613f833702da238c571822304fe0cdc0b688b3115a231456a88e711b609740df83a908c22c6c0158017072e0e2c3cd81df137a39147248771119e12f427a84e0866f154c1a78b3282db2b8c111816d12b611045068925010229bc1d481710a9a29820b6cae302d9090e56d85d703ea18620b6c16d08821d5c19b854d140202041218a5c866f05b422082230eae037419b808104860dc62bf8a5c866f2b545078a05037e0974230802b002e0e5c4de81df13fa354c6ad84f51ab105b6111816d0a9a24620b6c7570446241406e8ad50cce24a448e8981075209742308397071615144de8d731af2050c19b891109ea35b41b8816c82e3037423987590eba1db436d84e702e212ec0a18544848706fc1d482428eaf1d5c571cadf04ba11823abc7570a9a25523abc2230cce11044af898112ae16344a183a911da020423987570f4a179c2fd82c492a72cbc1a78157030923962a286270cf514e614782b28813128c059427f84460974230802b081208a212ec4a30c25088e1a6866711ca254c111827f130214e41a28f63053e09741b2427f945623941118a8312a60d34533895f15c6190c13f8b4f81ba239a13fca0f14e60ea413f8b1b15331e6c3ce87190ee22a64159427f837a0966142825884bb0294058827f08c2097400b8096969b0a140e982589533188427345378ee213a2121cb1b0eb611ca111c223145619045718a1a844723944a9834d0cce2a64320898115c614dc29c824314c2255446b86ef01ba110410a8a5d0d961ea438982250b3a088c42fc8d51315088e111829f10bd16761cc859c9533299c2a6857e8487186c12185b11532184a5a4c21309820982571c54d0da9056626b81590a892b561c8849f08c1254e2a9815712a5271e251860e811f023c1a68ad5069a271a56ac47915a923961a686670aa2239256ac28504b9206e13a86168dab199c36a472d814a029c56a453195ca206a047c08f0a62157c1aa809315c61cb47cb818495c7157c1aa89c78cce239633d86410f4315fc533453195c628a457187a1042a11044ae88e514b214c44e34ae395c61e863d0834d0cce286c2ab898114551e861a6821516921e845a5c5570afd1e865308a670882196c5258a39097e1bbc52f858f0c9217ac3d487a1051e2a2c4c54b498cce25542ab898112bd1cb60138029045e02c48274531828e14c4396833095c72b8c3094b458ee21e6a571c4a304de2b5256fc399071616ba204c26308112b56117802b209d29ee31c862d0a1929c61de8a7e93f7164c2e949bd8ca214322e9c64f0ba5217e32086670c7e2afc32983648f5b037406d885e8bbb134c31f428795be1eb2123c4bf0a623e1427041998946185a047c6650aa2023c1aa81990cf609163208a84833309142a88198848b01ec22d8459048a024c1aa8155050e08bc5718263048d0f2619881b5059d0a1e00e81ab050e0982122c55102ae06667978544811f154404785450c4e06641228a288333023c56a82830aa2151426b86390c5e189c25d891508b2116c03d8441168a2d2412289bd03320f2457181ab0b6a0e6c1de84010bba29144e389f314f60a447ba858f0c9227ea0ccc215138e291453882910baa163453d85eb0c9206625a4c95d048b1544332867b048a186a5a3c3a71ee92d1604785510a8a154433286270cf609148644ae3845e02b40164add860a1e1a56ac55112a7151431386650da9235618389c287930f240ee85b4907f0ef421d408f811e15442bf41998f421ea2047c08f03321b5e5428541850a2cfa0ccc6650aa2150422c8a650c8219ec12288d50c9e159c30a408f8aa219941a6867b044a05641a6808f0aa2116422d807b090e1b5c5a2819900591b5e320883e82db037427486d702d9) (ReplayFast.packedGroup 6 0x282c52a89950752023a169c08d11722a12123c63d012215641a781570e4615242b7845a811f138435f8afa811b0c0c32d8a8305a60c0c046865b0122023c1a7824685a70c0c32d8a2a811f15b4169408d8606196c494808d150a02442f788e30cce176c047895f037e187a36ac91915f5187e3d0809086070c0c30f86d4848f091c52d46d5869e28ac36a8a5b1506091e1238a0e8f07063c2c346d5869e055c4e38015069e02442ac81571679187e04887b30286055c3c1886914ae289425f86d5124a256c57d81bf0ede1dac3b987991f061c642d3852f0c3e1584159896701b622923c1c7b302ae02441a785590cce26042fc88690f0a1e0c50a824713f91e0e261858d0f66055c0a1834f0f06091c48289430c462a2c4ba4785945e27fc48b8a1712a20ea425e81bf11b51e0e2c6890d13f22c3c2238f270f061e143cb828d07360e944ea880d08e210dc7b48f1a8f6702441a7855916d50c0e18187b288b317bc048834f02ae116400e89c68f670244333892910ae2a142f785db12be06fc22c808f0122238c3d0c559152e1e82047c5ef1e96023c25086a28f430d3c3d98b5488b315641a781570f420d0c7b18f7d0ade0cca1aec34f02ae2dec1a1835d08b11d1e2ac858686070c0c0488b371f02194c25f85290ab20d3c2bf85870ac223ec2bd814302ea128429784810e8e1e0a59bc667069e02442ac8b8314512c3e0de81bf129a0c7c15c4a59814e15ea181c667069e02442ac8b83161e0c0c1ae845914b12c3e048834f0ab2199c5bd8b8314b111661a78a370122055c4e38f7d003a02cc22c856f166d2a5e0ba85868c9b0e9c4e746238c9a188c270498b8aba13aa2cdca971e4d0abe4c582ae8ae7166458743b78b3607ac2ec408d811a2dea129cf23076e13ba046c34f02ae133c16985530686271c2a4857306ba00740158461011a094a5b7c30d1155261e1838986965f07240ea8311165d2da60e481d500592d1632b81f10b320fd42ec40918122299a591d0e109612c6e0ea82be94c30a2430c4997863a265a471c5ef11c5297635f84e6930b2dbc1464895912a244e14783090ed91c865a28b1a81232da452e865b130a244c0488a6115161c824c5c9ed0519261614c834f16e524665a2828c91b7236c58d4913869e199c2af8b8314c902460488b7e912319445c2472194961c8448c47ff869e009c59147218b1a262c51c8955037e0a3c261864d0e421d62311c28f0e4102be03d8ffa81230b4c2b080af02ae15cc2a986670a2e0b4c2b9834f0c82133c0ab86510c46154c3ff809108b7118400b8b3c8123154c0ab834f08b602441524371922626141b88890970b0c7c3c34b838bde26025bfc55302ae0d3c5bf863d16d72dac4e346238cce188c4e34b7f8aa6055c3918a19943215225bec7050f390246048818496f7055c5bcc34f11f52dde38886c891ef015c47b4b73863e0aea1b8c309066f06fc19b4247888e0ea457d82470ede050c3d383711ec52dc62ae84f1057e013c1c783d096df3e0c3ca4b6d855a1a222d4cb450b512da65b48a668aef12942bb4b6b802a2cf25b4ca6513af17b44118807900e3cf245cc6311f01222e33388b890f3222c4eb851b10f12d9e250918289a3134431f4b659f761d22445c5190a3e222a597c34f053228dc0168b2f015a0d9458f4b5f967a01340c24b5d8c621e1a47dcf6311f60d0a3b6c0db0ed92d6e250846096a319545a84b578bda2b6a5a9c5ed0b6d2d461fd85d8967b06040c280b701312cd60ec85b68b6b165c0e585b496672b8c4364a19894215e200cc07700322cca4f0c9e114312cbe59a8b2e946f01dc01189c693c3278428c8a36966b02b41144b3386860d1403c82a4965f0d3c152802d1647054c4e342a5854a0a9c0164af580ee01d40c24ae3860e0c3443848b9868222e431f4adf87161182554c55d09e129c632b81f10b261752537c5d90baa28d62538400941b17cc53847c98c8617cc47143038ca60a7c1a78341068622dc0a983028dab29bc1d48a0c88cb0e2c232425d8be21b52047c08f0f9209748c184a3146a29fe33a8612946b1f24047825d146a119212ec5ef0ab609748278a35872e2cf23e4c7e9011d0c6e2a787c886070c0c591831b01f9271e7b1834304da08a2375c5550afd088e216842708363c0a0ccc597039616c20b8c5ed14fd0566111828c811f023c37589c70332056433385ef02e2286a047c6eb0bde023a502c5ed0c251bae0ac918303321bac12e4a018bda2b7c23249e38c6217624e3c199145526f61b2834091b728d43cd48d7897e174e06e8a78870b0c344324199833219d42bf81590332299c2f784650732460c2518f690ba617c401580170bda077c1c5895514ba17bc2f88919037e280452f83a91c8a39342dd8e4a8333056433383850c82066446d85570daa05c20ccc3850c82066446d88d711c7199c55443858332299c1c288e6915b01c421e4199833222b40ac8667150629840b8c25d02e2460a456c159115a2b7c12e904e915b236c0cc88e302b2199c22089bd02e2297454588ac937b2d2c53349af91e62444073886692a702040b9419982b2023c8c1828503312476114834091c7056433388db011e238a472c0d910dd238e4af895502e309740b848db82b2233e12e918290bf1d6c4e34171a09e1a8c2ab85831302005c474415982b2)) (q (ReplayFast.packedGroup 6 0x190c58d8531112215742c0807511c505f64cd830712bd05de05a8098801f007c007817112f60b14533400f8c8617b45338b1b003e0c14169880d001e0c8c30d85ed0c8619941ae8b1b0ab21d040cc8281077205f40bb8f71125a15221dcc2890502026441243238bda186c32185ed001e08ac5338b1b14020c8c336801f060a0b4c406828110ca05f2191c91906ba080c35642d394ce007c162c7a105a508ae2db85b10b2a0f3a007c5ed003e0c140cc8643001e076459a80490b62083c109863304ca07cc5338b1b10c9007e00f83d6829717b41e58b34803f007c2ae85ed029605c456d8593077207d453389bf14de18bc275414b8bda236c140814b14ce007c58c862f0c7218f42d881f50402245a0bec5b70b5e07d41008b328297007c2ae85ed02962bc42d7414b82fa007c1dc814b14ce0a240ec80990aba236c2c081cb050226fc58c84cd1eb21d1c29886d31062207428e87d682fb052c00f82030402114c2f6864314ce0d7414481d903ea06f446d822b013215742c0836102c626fc0be81770202228a0a5c2810512007c2ae88db0bda16dc2d883cb0cba165c0f9814b0b02299a0a5c32300e6083a00fc5ed0c3617b400f85af0c5a18ec2db88db050207d41008917029617b400f85af0c66190c0b88a6706ba15642e68281011e0b1442b857e829717b400f85af0c66190c46d85b5166a16dc0de8a6706ba173414480990402080c116814a90af15c4307414b86c2058c0be81771da231f476f8e991a1a3b3c6b58e05006210ac02f8327018e052c7ee869282fb05f443a88568b9b17b400f85b70402080c533818f0281007e2f6801f0c35057e2e6863e827312fc273401f803e299c46d813902be19b4432401f801e007c1e748658f420a0414485590bda190c3a3836310ca16c431d862d034e00440b048659ee207640fa8201079e0be4012838901fa2c34453482582fa01dc5aa415f8ab217b4321867b0c6620940af41398512299c2ac85ed027207641e78025003e058242bc17d1592050c4324139851219741408a671ee2236c2f6864315b616c4319863b0c5a165c1ae81a703e601241078323031e05f442b813896ab1564059856f0b05215e0c785591596215a4bdc5ed15b6164c0f88b5503b225ea5aac6570bb1236e32185ed11b52cde26484cd1f2d2cce31d862d122d2cbe2cb8a8e964b0a7c45f44d18cb213422c0c18f0b0205f429e84ea8477085c11d4acb8ada24540bb8580922b15b448a4ac9959231545658c14963f2a542f44b1b8cce0d3c1ae4ae380ee01e47b14a8f8bda16c24dcc9b91d2233fc11c8e34925b01ec571452f86b224b20aac1550a5d08ae131822a8a8f133c54745178a2e151a587c263044d2c0655986148cd700f43354afb835608b2451cc7d1c0a39c474c8d6b1d9e37140849104823f0a6415d410b9602047c0858c3890eb032c3c4486590ea228c4368865042e0f22571c38b00592a5e06280ea95032a0461c811b1b2d2a06083810918b508762f2821c94af471c0724a55872e117a521c0fd05fd28de13a860e945b1294201495b92b624a2513c9c906b2266a180c30105f102b67ac802d015a293a512cb5b0a91236e333834f11b527fe32b89230c7d27e63d285e8826f0f8409b499585fe2616067863e9303248c17d495b9506085c4e445dd8cb21772495c5b10c760ae2493c5b10c760afa492c29b053a00b2491c2a11245203602a80ad1019248e151802c92330d7430a8f8901c9245e1b182fa921f196426982a30c7d238e2ae8f2309d5236e33d855914cd22fe32c8f90917303dc17c48a7878a1964452c63d05f522465b7895e90af3e5c0be480d80a61ffe1b182f88a5f135c2a2435d8ab219ea0c8c34f0575023e0c8808f0a3e14644474191942a222428e89d4811f276c28d887c803b02442ac834f011e0a7c51b835d0ffe17bc2c3857f032214bc0ba89c7003a3d3a3ffc08f0f672a2c542464d894a10f21aec29f06b90dc61b88f4a88b3289c453851b1485023e0488559069e023c2f788e30b0e15fc314845911f605d4297c48506e31a8c22b8f54811f2a14493808f0daa0242047c65b0c9a2a0451480910ab23e042c3857f0c62063c2b08b7906ba050c0ba857b094212041cd895d037e0a343ca879d1f061c641b8808f0a5d1e860c787468273269409c464d8c9a2244542478587e610f2326c299012215641a788fb057e055c32680b10e4715ec2bf464d86ca1b3458f461f9216243c28d886484a71e24289408d811a02442ac8253097718f42754253811a1914048878511c619343338559069e19ec12987231506257c2c6861f163213c43d984bb0736050c2d387951f06296c297856116611e163918a848c9b02441a784c902ae271c015864c8e47024404686d596422c6235fc9851e4d19362ac8b25117e152230fc1bf125117e61c4840485a72b8c16945db8b1a179a057c4a3015d116e108839d04150b4e599830b1255094e04682530c8a0244471834f05320afc15d8a370cce075410281c9163218bc7918b7100ae10f2129c08d069e024432285590cce19ec2fc8299069e0afc15d87ff146e02442ac8b1b04a6007c59742538392094c5b4408f897e12f4516408d811a22e404782d2848f0ea4326408f8c52238c14f8299048e28ac4af808f14b624a40df86d506070ea4507408f9246) (q (ReplayFast.packedGroup 6 0x210c3fb83490c6218ec22441db84ae01fc04482850fc2211a044c07900ee02240ed8b9d040e18ec316834704310226054802303e601e410182070112204c3e68803109e1fac408884b02621c0c10b8359172236bc1658e5a811302a4050828b0bda16c431d862d011208663c380a906be008c0f988030fe22044425830706b22e42044c0a900f201dc1b2834880ff210c12b807b00ea01e403b87130c2a200c42787f7068a04c440886f706b2311c6368c07190a30c410b821909260e0c06480891e8a3fc4223900b00fe05321a2c80300ea01e403b87cd068a0d3441787f10cee1fac1838adb03ee31ac602823518e51fde3f0884a8c2b095c38980ab01521fb430787e1108e17b430a47e1815202ac307802303e62f043f087f68fdb02ac05489fb0fda17b430546f780f201dc63786f718951fde2e087f68fdb164c32785d915b607dc3c3471390b22154402871310421fb2389c35910a201d403c82171e0233fc748872904721c4c71a875903ae1fca42ac81500f201dc1a483450c6218ec33b8787040a16c2410c07500f2271212bc25710422162421c0a906c91a2e318868a905f175c03c807706922c744f148219e7a21545df8b3a903b32dc2d08cc28fc701ec03b862f0fc62922400c5790fc715342a447d19516216212bc2570fa21f8c12b88010bbe2a2c40e48019516210a3f1ca8b1095095e3e882570fc21f8c3fbc0a90156183c054802303e631a42dd8f8110951f8631880a900f201dc1b283490fb7214409880a9004607cc05580790c1e1f6c3f087e38b8221323f0cc610bca31a23edc0a9004607cc03d8c85186a319c5c182d50ff91f561c18493082211bc56983e88fa31bbc42c434d80f201dc1a683448f9b01e403b834b0fb51bde1938c8284ef02a41b1425784ee216432787870c9e01e4637807506420c7c18c86f703f607dc3e88c7504ae317411987cc8def16e403b8c4b00f231bc0548011004631942ec81a3208618ec376901d0faa31740ef8231068e439c37b47d580f231bc0d18077189601d460480a9046e26d487383250ded1f46010831906421e24619807918de01d40fd81f718ea095c62e82330fc2039c32d87e284ef02a4050802500420044011884d178a2f0c3e887d506420c643c481f3186631942de8c9d04ee1fdc62b819b13622a723fbc113192d09de03c8c6f034600843c48c3300ee312c13b88a119051f565e1802106420c643c487d5100230cc073865b105d1f4603d80751812324c645846f0902008419083190cb61e243e887f71042039c6194bc59086177c40ec43d10392f0e3c380ab0152008c329860f03e62f0664e85bd18c92efe05580a90dde183a5dec07918de01ec6498c9d0bca213c4fd884497770a142f8861a94ff29fc2bf4b7d84822df42d34bb9831e239a5dac0bb07392ec62b6857e975f01dc0594bad8cde186a5d5c19f03cd2e963388ba501651cf67fc873c8cc7236c2368662975311b455d4ba792960c1c4bb481b8502206a1e5c31707952e962b8857e958f190453347379196036c458437b8e1e1cdc3ac8ac706f5114e18b845297470a040f68210974319c43378160973f14c43094865808221921cbc3970a76413a4b8c01512e12e760e985f50b6107060e0802c8a6312a42984b9b8c86117423e85f50cb92e660189160972f15342ac815c82ef01140bb4b9584723d925c9c55d09dd0e7e188839e858f0b1c0f24b919d96170473348a58c5e22925c6c5c10d192e2e137822e971307c41054b878ab613c25c2cb831d163c3c2e18f1c97072e0c74085bb1d192e0e2e085bd1e21059e6658d4702ce354257ec8430fd606fc3f8403b807608e457e8aee96ff00941e84b7b819203aa5bcc1b9044d2dce250853f15552dc62508aaa96df00c402e432d819e040a088c2930659041e0838111197d2dae3a286a696ab032c07e4b4d8176066a599c49f07221a22346c68d22620fa258dc41509612c461c58b5a961b19dc30d42b181b60ac2578c0dd13852b2607b813e8fa71f4c02f47f5809e1fd40ef4abd891612ca500c04f03bd204e18f81d716ba0ae433b88128f8b0c743e2497b924a0aea493c34b057d16662cc83ff0bb10e6631c85450a920e645ad445f8942117a3c5c565029a3f743c549198cf213aa409c8130f0d113e269851281130e0c24986b31fd2053c80e9083089e086c0a38088922f13dc54b491589322af246dc49307060f9a453c0c70299228e065833490cb0dfc207885789be0eaa418c54f1621209687d83ac86870d3c1a1444d85961132406c107152d1f5e2ab85868afb02dc2be44838a9a24520aac55302a9047e1a5811e8903120c33a84808e8f10943a0c03700b91ab658d80908c6708d468445dd8aaa161a2e6c351039e0ae22dac5af03320ed22cbc0dd052916061a8867a8a6309a48d84487890e184a229c071079703dc09e4109821635ac63e81091b89003e2f6800f07730d4c0eb8926801f14c42f6800f0abe299c4d881618c360a240b0432380ee01ec2a442d381f2144c5168510858b195c0f8826181f20bfa0e0c9230bb9069e07982fe815b0a043028618803f18bc31880d480330d3c03b80790152070400c400f8bda0664321800f06aa074c1428b4d15b616dc2d8826100f218cc31d862d0b2a01340d380ad0036238a007c01f14ce17b40cc800f0296) (ReplayFast.packedGroup 6 0xe544208cc4872b014405d801904e202cc66484a7091207f430c8ccb085a12dc3b187930bc60e542cf85b903f220741c4843500920f4c20289bf13bd1cbe39780ee83cf02f40288203196e333c0cf885503ce1bd46648735072921de205842b08060e246614869894e02ec02880791651215600c85c10b7a331447c8cd090a709cc66884910c01214666884910b721806863878f0c012136066898490973efc02f46a58d4a33023e0caaf155a122c246848f198e331466685051665086e11987c10435211e21986910ebe01840938cb50f7605fa400c50719991cb62478f3288cf049c030433d89223322174c8010af5093602b833d094a0ccc1268cc70a7e1cb2126c4a50666332c19e811308ce058c12641418b7a333a036c205197d019e02880bd0165001602980f700ce0504664848d0916123c2488cc5198e3334668807b166614c40028cbc80cf332409980f700a612342458491198a331c668807b07222ccc360806d0cae173c0338980828305041728cb917fe03dc08282c30912332c5578aad02820ba416f8cc9091a10bc662806116da1a442dc8fe303c901b6244807b091a123c2488cc5199a33441c8840100da1b121c7c38f136d21162e08cce90832104664484389f2332a420cccb107b006405d80511082002c1c18cc7108620f425188450b8232e413980b2908b02ec3fe848d07da13cc27c8cb1025e2a441398fb11971210e4048cd090831ff44208cd10e9f16ec4d6874f0f460e52420c0bb0ffa123441e83e907ce170427984f909ea32e46588ccd04e604bc2548a90907b41543b187fd233120de2e081e284f708cc13d483396da3312410c4a1072d204e6678813199e170c24d85e10f3e3fe47f18820905f170c24d9055212e20861f4881780162bfa40ac809199d204e20d8cca8e17006466745cb891a33222e2c53f1ed111360ce81a3197609b41148231199212447d343398b7a09267d88ad71f4e06740d18cb7046232ec1248991102e0ce44e3429f8b7a4742002c5b9094a015c2e78cb9199e00642e280b3199202ec5ff8431089a331c14f8004889b122c8e8429f81760a7c21f4005894a015c66780190b8a02cc05d8bff0b9e32e45578aad0d82141c27f8cb1101e06841c3844d1f8a33040028cbe8b8b173c65c85b904ea09bc6608cbb0346410c7d886f5212e1da438585c51992122c1b4827b198e32fc11986c1196e141c102880f17fd17162058cc9091612e466384d988d22b5214fc5c50b9616e45578aad09b209d41b28363053e18fc29d8b1689b30e2c25084d9196614fc82744d99982173c65c838b09422abc556881309b22d6a409ccb1101e032416a8bff03ca012405d84350de210040398f5b09e6041407544d987ba171402b838b00f60efc1dd83fb102627fc067853b09b1204e0818a9b019a0e1a407ccb1034246f2404c417091a20243b184b6901316ec20b87930bc11ce639c8600900b106466788050e9e1a645c089ac900b16ec3d185e08ffb105466547f79996106c66747f397fe1fb620e8cca8fcf228466847e58fca323c20c8f088fcb10342098ca68fc701a421f47e190fe0c344a047df91e60d6447e450589fe14140d947db960a084a3ecc7d9046e08cc66c47d999a608d46ce47d18a6622222afc55f08fd1ee610f8d768f5b1eb46c0846f19911eb6238846b198d1c4e490869e8e07043c0774701891a105425b46f7809e0f52228c46b0d3e17943b0914b08a11a7e2358abc8d0b10bc30ac4b7229a0172304c38b07a5163e00483e68a6b14d47ea45338f5a2394459451781a2056a23ac4df081e21da224c97906b226a21bdc9ab06b225fa1afcb6905790d1e2118f12868b11d42998b70862707c410842ab86a6157457a423d86261cc210cc0ab0152183a0edc21700f601d403c80770102340c6708447028e203a0b3c1d716ad02260088023050a077a03fc665015601ec03b85168033006405580250f72216200cc1671516210400c87cd00fe0dec0b38a8b10220c4414b85cd0fd6212c02c81db03ae213c10982ab042e09e404487dd047a26c4040882683b70dec425807f00b22f120b3c0190f9a059c434881082cf0dec00c807f00b20d1442c80a90f9a0d7c01181f3015601ec03c8077063e083c1a381cf02ce1e1c32887e30af6183c5c281db1cf614ac10c87e4868b02a400c87cd06be0dec01181f300fe016442587fd063e0d641078345039e1f9c10b884486f7006442c834d863e1e021a2c07500f233fc018807b00f23a843048e9e847b163c03a8079047a340438085bb13f1006603f801910b1059e70385c11bd1006600c8321068a059c3f94345815201e403b896306ca2d741a44167864202a41b18a8b102a01ec03a880506b20c1c7668ecb1a12107c2498b988033059c34f80250022062432d8a8b00323cf47c083050c9e1f8c40a8345068f0d6440243458152008c0f98059100a1fcc4288833107a21341bd858f04af130c342416781420654010816704ae2a2c3c4425780b21f640908a8082cf1f643ef8075004201dc0b38129022e049c4608d4906321e2210cc809042e20da0edc1db0b7a16ec72e41db9d521704730407f8fa201fa044ca8b10a501fe12b807f0fda216203fc1db0e06095c03f8089015602a430787e10fb62ef20edc257014202a40ed807f051617b4044807900ee)))) (q (q (ReplayFast.packedGroup 6 0x68407640e980da32c406180e90443215441e41e583e61a2416184f31545050616c86ce81eb0b540f0406d818600a40658cb303ca01b4668827504de330465d832701ea05046628921199a158c6638aa5092a3faa0a0c1e500da33441398cb9028209bc65d81a3108a078a0a0c1e500da33440658cb304ea33041378cbb064e02c406180290dda425c7ee8981207903d60f2806d19a209cc65c826f1976068c13a8cc10162032c65980cf019a2abc55685b9070e33144c2844b03c501b60f2806d197a098c1328cbb197203d437681410b72410a0a0c1e500da32f41328cb9019632cc1338cc104c632ec19380cd0692333c2de89c081eb032c65981e500da32f41338cc104c632ec19382651972068c05880c3005240747ee822102a217944bf406d845233140368cb902822ffc0658cb303ca09c4660826b197602c405280c3005207bc3d88689080640f47f980f5081642340b18ccb00c2049c0ca8cb4845301b465c80cb196607941388cc104d632ec05280c309363fcc0b1836d06d232d417a8cbe828307940368cb904e20bdc660406d83ca08a4666849d045e2ffc0a08ad7227a32dc65d826d19822c24036422f845e1134667422f853e333a114c33d045233041178bff05ef04d4174c36d196908be81e81e5016200a41178cc50fda20ba117c5070d1210042dc840b23a108a619c8cce83cb0794668833d05ee32e40f28cd102820bdc65c80cb196608bc7a2900b05d2331c1148cc1018600a47ec82c306ce0c940a88529209d0ba60f28cd1092e08a466080cb1966033406183e9198a0ba407c8f6d06ce33341928feb15490ba61f48cc503ca334424b8441045e08a466082f71972032c65980cf018600a434485b906ae0ba466643e983ca334417b8cb90b860fa20f2c22f0452330417b8cb9019e03340148aaf155a28dc2dc8387198a333c1f48cc708c211a44508cc90586123420b84b311ea07921f4c2f71972124c3fb868c86af3f647a282c320160d9c1928aa4845f0bdc65c822f1976068c2448357198a129c66881411f610d5e17b8cb9045e32ec24482291982032c65980c306ae334425484a3199a331c7a290c720163ed455287c31f550d5e24485c3227908be24482f71972032c6598f45218e40f48058fb520aa0d5c668822f093e331466485c3102e12243fe83e8845f032c659848905ee32e47a2900b06ae334481e90550186009c663822f064a2a9466684a5198a170c1c187f707d10d5e06180270952128c6668cc711822a92114c0cb19660334061802706ae172447e900b045212a42518941199908a647e900b0b92032c659835705ee32e406780cd004e2abc556896b0b720e1c6628229130b030c0148327227a26060a8849312ff14a48278cc692d7183c2e44941998e2a9419382288ac7158c1ca49218a0e0e5247ec5c9019e03345578aad1e8a23e46668cc9091a122c6628cc70a0e0e1c59948f9891e3322114c2291975172666882f7197205042e447b1819a032c24e849b092e33346628cc71eda2cca2e4c0cb06ae0bdc65c80cd004e08a465d854b867a44f2114c22f157e08a217bc2f7198a1ec41788cc105ca32fc664848d06d232f40fa81fd0ffa14ae65b915f17fd0bde0658cb30f6203340678aaf155a0bdc31f80f9005217245998689198e1294666854b0a562a2c52d47b1819e03340138aaf155a07cc3d88cc511cb17242e8863e91830c9411747b1955a2abc06780cd004e07cc0af8cd10d4b205466440f1908603c2083c10703fe2ffa306c7ed00c1171e0788f5d11b5057e2e3815e8ac7128c2b144ad8b7212b40f58cb8895b124455b436b84e600d465f8ccf003210c4460805f22821a4405f82891ff2404c65a812506d632c425680090f6218321b5ccbf196a1a941b58cc08d4b0bc44c144ad997e12b435280e89183129c1198cc48f6316e42e787b1198922ce43f8701198921fe20584d9097121a666387ad15791cbe25382690e16019a2c8c12700b9018e66780630722331c1c48cc306fa332424087ad091633242118135139612c43b190fb160e32dc10189cd049b20742c34063945a332c0318cb90b9e33446678cc9092210b4799406380c6332409a8cb5145a16e4252840109e6141c6588869198244f42c88cbb049a32ca031ccc9094a10042838cb109fe13cc51685b900a22abc556849109163344663838700f621a466086c504ea1cbc161836700c60a92434c2d50e5d215609a8cb50226332a07dc40d01f521067e08060907b06845ff479f88621e7a40ec6750c351e7e24791608f0307ec65f470989ee332a226c43119910e562538688858f07d465b4233891a00d40f3c431061e017a09ac135072a33040ff81fd197e0da465e41359996332409a82c7199e006405d8051107a33142538869197602cc1638cb9199e09d41348cc1197a079c1028369197d079e0d18cc3196e2074021823304f61c240e14135858e32e4667844d025e04d40388cb1197e0b2c664883d085a33142538389156a28d44208781197a25ac0f388b8858f333c66582c7085a3322163cccf197233442de82c7196e227437a87350bc111366658049199e02ec0398435199220f466242c7999e32e466885bd0406081465e8cbf0bc21e7c7f182c703c611346604841999e006405d8051026a32fc05982750f270da46604395999e) (ReplayFast.packedGroup 6 0x106402f4053999e018c5ff80530b72041c02980190b7a17046688cc504d223da029c06317fe034c029805500ae32c465c8cc5083e04cc09a87fb05aa0b2c6608cbf040232dc01a805f0d2203c43f3413581a604cc54588488267018c5ff80d300ae331420f80551972014c34581330586195c17f8201196e2eac01a884a8267034c40c806317fe015465c8053101e3302069c13319a200640318bff026a057c65c85d70282466c0598cbb04ce410c66086f11fc6442c3c6869101a6018c2268bfe82bf04d40998cd1003245040d8815f19890786082878882bf057c16341b18912006c1fe8cc9036200bc2568f588363018c5ff81e7199104d60318bff026a041e65c81f5196e057c66281071991057e0318bff0466332209ac13319a200640318bff0282466c0598cbb04ce410c66086f11fc6442c3c6869102be331424d813482bf018c5ff887700c62ffc069c061020a034c0d0414180c62ffc2448135198a127c6649005198d04d620f85be826700640318bff04d233240598489094e128c662867f198d019e01683890722330c66384230d3d018e667801900c632f40998067091207f465c813519a21cbc664815f198904d6667801900c632f40998067091207f465c8203096a32da099c063197a07f465c8ccf04d2098c6688cbb0b7a152a031ccc9026a32d40318cb903fe0502031c063196204d465a801b06da0dcc6608cbf0266428a031cccf00c63314246815f882e2e32031cccb026a32d4667801900a210b43968ccd00c601bc799849119a21b141b68cc0829f12240d481b1196e181c65d405b997a129c24f8cd1198e053c0d481b1196e016c65d414f893e331c00d812517fe04d40ff8cb502830dcc65f4125886212247fa9161043e00bc1c48f58820f03bc666848f03ea32dc01a81e7199d03be25281070e1603ba083cccb085e129402a8aaf155a041c34485070a0a32c40d080610d224234809812503ca32cc03b80e901650496139903119a1041e1c48cc3006e0e446638ccb085e1c4a077d141017e32d407781250f0103be6678cc903f607d465b843100c24234818836b19a103a6083801b197a050465f80e9020a1d4c0d040e98d2242440a78cc101de32c417280e881df1a44848814f1982404c0538aaf155a03a416182e705ba03bc27984f9106503a605280e903e61f040bf82e8829f02940fb8cb705c207cc35b819d043632ea0a0ccbd00b2029405180a100362abc556830502521f6c1b48cc105e20bcc175813d0f0e21ec10981e9071e10fa083d10f196e07dc65f812900c103c67f18ff915fe002c4d6403f8036423484b806103c2041401f81a081a7006c07e878909e6141c1618ccd06b615ac17e83250a52034a074cb05105a32da069cf97196501b602a8691003202cc13986c319a1006e0748cc50b96050400d8cb901d203b4662401f908a16fa00dc0f1199a034c1358cbb04e633440368cb10d66053c00d903d204602c4061801f196a26cc8e49157020d006e00d8cb301d23314294853f08aa331a00fc06d196203a46628843026a2ffc036801f1961034e00d8cb301a603440368cb10186009c5578aad028208bc668815f03e60b0c3d74151900a33120a0c0e9198a01b44218cb081e3006c659814102a20b0c01380f1197209c40f98aad155e034c068815f19a208be07486a519890506660814102a303a466280c300da4514658414181e232e40368cb101d233141648cbf03fe07dc29581ff0fe503c60368cb101d2331427d80ed87de333a00fc0c30342472200dc06d1962006c65c80ed05aa3304161801f06c903b60748cc50b9608ba00fc0ed19a2006c65c806d0286007c65880e9198a030c058827504de330465d82d5064e05041178151093214a4666844f0af503b60748cc50036204c65c401b828603b400d806d196203a4662826d19a203c41388cc1045e0b2465f81ff199e2ffc2dd914881e301b4658814301da006c0748cc50186009c078426d80da32c40a180ed003603a466280c3004e09cc078c1f3058603c200dc0e9198a01b400d8021004e122424d849919a2333413981f301660a8c06a84d709a62962076ccc903e203b40748cc5102a1f9a076c0ed199d08be0748cc500da32c406180f190861eba076ccc101d233142e5806d01d216e46588cc501863d147ad80f100da32c40748cc5059232fc0ff914917fd03a607685b9045e03a465c85cf0c023342074c06d196203a416a8cc101da16e411786a904da44f465d429f9992123c666422f891203a4161806d196233242458491198e33441178cb905aa08a64508cc081db332401480ed0d1201b41148bff0342100c20584f31962030c075c84101d508a601480ed0d12100c20584f300da32c4061843510aa330c07586c70ed221fc43440ed80da32c4061848901da4724110c221196103b60368cb1094a1c2466640e980da32c406180e90912129466687090f5d03a666480e900da32c41148ccd1996018c0768bfe80c704d40318113196903b601480e90802332c03680ed1eb60684217869700c108a601480e9080213cc0368cb10186123c3d740e980da102c0748f5b0d2e08a45ff81a100c108be03680270922123c6688ccd001a0a8c2e2839701a908a607486c70ed2102c21a8cc91986332c459886883c3017c00181e081db01b465880c309e6)) (q (ReplayFast.packedGroup 6 0xb76297892e85b322c4186885c85af15b45a54103819a040a141c63b0c6218dc31e81b905062e2c2ea42d582b61522165c559159502362cf808c81f7123407d42a98bde0aa202fc03100bd0b260978b4c858f19542cc429f821a245a149c4f5122909ee0b288a684e715542784271854626520c8c299032109be009883484db19942a3426b87120e4c27742498d821212121c0b70d5d08ce4c3894e845f00a43c44229869e0d5458742218a7e3d5210fc26f0d99086e2f6860307f2090a036c06d0fca107420a840f191901b6036821b0852108464a421b9e0610bc645406d80da3c12104c43f04b610f20fbc293101507ae23d8b5a83cf0cb427541e5875212f406c8a7880db01b478941e186021e220d9cb9f0c3506c643c89d111061474508418183021f6466b412581ce0492087ce1b1b46043c63141af828e062c1ac8f8f0da204420d4cb5d05710686223859b0bcd060e01e83ab16d60212017c02f0ba9055e0d0827503060d8c0ab84aa83072b3c0c141a18aa6156485640f995120f1407c82d6830301f43ec8d9b047236b20bfc0a50329057e49b815192620ea4499414f816e026a0a0c11d031a3ef429140d381a6123481d41358ae21612099c31d0aaa13ac31e84cb099a0d7a095c567146e0d02092c0d7061204ac5bb89c282470ab420240ef8caa07c47c888b901ee2c9431e86370c5218ec28885131f3612941ff80b313fe099c03280ef0411042e2518ab0821317bc79441078b6a066437983b5166903c61aa818081df011c09e40ed86a2073c1cf40e981d2036406d88ae81d3232406b894880ab01ec02a82730811030603d84a10165006e084801b018234c40908c2e8183045c0868c148147190c287406d8fca109464b40678c8e1602031c3bb170d016e1a982be80a71ae4070403f82860cc2017c63b0c5a0bea00fc5f503a62b6a00dc10b023204a4091400d80a2238a002c47708c90006002801f00c62ffc000801b005e05fc248800d19a232e44078228805f018c01780c1003d00be00d8001000a32c400f806317fe02fc19e8cc9196a3344006810f197222848de8cc080370004161801b19720014658806317fe06847e2401b999200362e58cc500c62ffc2478491199a33442e780ee80070a644934001801a000c65c80051962018c5ff900f005e000401b80352036330c65b82c30035000e002806317fe06840028cb1003e029c0318bff209a40f48078ae70d22425c00184f300c2078c20583df0b72101c662401b8352007c05280a30142018c5ff801b03e616e4016892d0712331c66290ab199d00361108005801a41346648005091a123c4008cc4801b1a4400f800d017e32d4664806317fe332c2178466801b332c0318bff001a10cc667400d800a014c6628507199a018c5ff800d197200fc3b187bb1991014e0068cb9000a13cc02986911ff23f8c3fb884503c6002c1f5405380c62ffc00d80530f120414306405380c62ffc0068cb9000a13cc00f80a30142006c5578aad0cb2014c666850119961074887805f00c232dc01b806d035e0e3c6614053893203b2006c053198a018c5ff800d003e333c20f805b01d2332a02dc01b03e21e22029c06317fe006c006878905de001432c801f014e2abc5568503055a332c4728403081603a2006c005003e02940318bff155e2ab407b8053198a140c2858507199606cc66681f3001a16e46688ccf093a1ce44234053820a018c5ff80530d221832029c01f00c6006c02987ab0181014e7fc800501ee014c66684992099014e00284f3003e0294031801b155e2ab4280850907c206cc0bf87fd03e612342dc83ec800b33240318bff199610bc00d810301fa0014082830f00c1007e664806700c62ffc00f8cc3006e10948b0401f80ce007c6628389207a041c65d80791992007c6628057024a014c20180b304de2142029c12500ce007c662805300b632e409984050b7203c41248cc0826713cc033801f198a1acc3c884a5199a15a466441079992019c00f8cc500b632e40318bff227a431c81e85b90f1e42340838cc3071204944498ab5198e33442f285fe824b018c5ff805b1972102c01f4107806e109402f40f180ce016c65c806317fe006c7d88fd900060b0c16a900f03c232c2036c06317fe006c08281290f120b7c65f4067999223e4666805b1972018c5ff8067101e330400f8cc500ae12442458cd1198e01ec3624067803e331400d806d00ce03f2036c01f198a006c002810300cf141c14f401f9992016c65c806317fe1064246801e80b7018c5ff805b04e63344664815100ce016c0298cc904d632ec0318bff199e10c407881ef196e224c036406780b609cc6688053199212441358cbb015201540318bff081603c465b81a9102a33146678067199a03bc2dc885280cf018c5ff801b0f3e4134017875f00cd03c601a805f0d321c3413d406d8352018c5ff805b04d632ec1398cd1016202a402a801b198e179403684c51986013c0168389198a107c2dd81ef13d1016e664805500a609e40318bff199e006421880b301e2016c662880919a2053c25484a303e6333466382c3020e32c417282f10f2632fa083c4fb0b8e236c00087510d36034a078c06317fe333c00d80f1198a127c66381eb024903c62dc848900c62ffc218880919a2128c6638f352319014e0298cbc81a7) (q (ReplayFast.packedGroup 6 0x46407f8a27022a01bc10181950499046600d8545150a0b040ea83610262094c2018a270cea0454101861a81ff09bc07f4115822a04642e44131857604c413783f301fd0e7614285f11691006e2a2801b073a16d405e824d0cff3cf4542440d881a3ba200dc2bb0c621e1c15d867f003622aa33fc29d0f11151e21289f4889719942a3412988960aea08acdc9191204547674119823204a461845459e7a299a0f2ca47141e29cc51581e511cd10ae50c8544873b0e7416042d380520b4a212c689085610cc213842d1919104e352867f0826109477646a59dca320420c8ee08d1b1eb43dc8d748d1310ac3448429084232a2344cc91085e3c2a2dacbb5058110ae2da842b08461094657442b994e10ac78f4681946a184a33fcc83081a321a324c64918c507f60fe868a8cab195473881171b45195609481151b5116f632a85bd0b823b4a32ace6b0b7639da324ce6b083239ba31fc5ed125516d67868f090862323a2d4ce3119f608dc72c459b94460e8c50542e3852e195c1714581806600c400041e3833e2e540f143fb934e085c483425387f6195412982ba88cf0e9c2d48b46830f196407b818685a30b442c342a996964124154446592ca1bac58b843686d313242da838b0a9108ee1b4823a84bf01e403a825e86e317bc23242d78aae191c2f787d705ae2d2c2338361032619ec2b883710b36295a232c5570fae0b5c5a5819308ca0dc20a5c5ed0332052c2c0437f8bda0dfa319c4a30a1118b62cd84808c1b1f140eb863b151d181e05382088b6b13245128830898b2eec542437f861e2cfc0d2875b0512128c05940d386fe034a198c33101d22212201c5b505c90fce318825307e61312132c26503e50d76323835c844b125c11281ba85cf164c1734137950e04da017c265005d0a0e314828285570aac201410385da040a228c48b08a10036024800c81a710640694601966e13aa2ffc0b71735179e2468b1a81530284054828a8a6717bc4d88532899b18f426684cb09760af22f2cb3f0c0614221cfc0a9073d135e18e84d68bab01c4383878507a9093e12789688b9f0c7408f45cb828605ba2e4cdc1022e31e22e3cae114cd170e21e843f07ea0f522dfc7db042116d65598a6088070d4c20182bb07860ecc26245b38b6a07542d942538c7a0a7412945b586a60b022d9c35309ad0afe3198e9485370a6c15f459b802e025209bc31d0c8e265c1a98637026d141628285d48b3314442c244d38b262b041c48a6e85a7134c169459583b2072c0164581892e2c622b9c4a90a22160a1aec35306b915ae2aa84a90afd0ed600c83b50a0216ba2b4c3950c250b4e32c82d285cf16541734563834a17bc2b1830e8913199c244425b915a1c1c12d84a5094e29fa2b3c1a50bde217c18745638bf62a4a2a5cf7f121d151e2a6867a85c70bfc14b82e3057514f62f7830e878f156c275855b092e0f1c278453b903a15fa29ac0190bde14ce5a581b30fad14c63f4857a862f019410740ef862e03ba133cb3308750836027820c805f195c1338269005d069e15181a68a5f09c45214339894a02ca11ec1d5047904de14e8136830f15b419c4137831e061c570810902ee04da12cc5f106aa0962033c55700cd0d664d0835912d906e60dc822c8a57125c2754517842e1b2a288c0a70329016e2ae805b15522c640278a8c8a1f15743c143578172026a092c18b0249014602883568a1701445d7439780a20e5a1b9c05106e50dae028836a838301440e041d180a207420b0c05102c106ce02881b28a1301443ae413380a204ca060c05101811416028857281f3014407c40ef80a203ba1c7c051071d140e0288ba48a03014437944ef80a22e8226bc05112f513560288530820f014408344d180a224b2262c0511249130e0288922897701445b442a580a20a921dac051076912d602891b08667014419944ad80a22d02255c0510d79127e02886d2893b0144362449b80a23d3a059c051016500b6028802c892f0144791448995c20232186c4e3061a2baa033c5f700cd11fe25e86490b161eda0dac1b509c1119617b84650129119e2ab85ef1696161c1b880b711d20bdc232c0171ea905260a48ff0848f274c12389e488ab0674340444f8bde3d02226c84d01f9016e25d805a889718f458c43e78192015a0a6c48d07cd015e294814c80a32b9402b8051087a207a204c39b0635101606d88d488070d4c5c9863d05750ffe27c8e70867f18fc19f8b7887df3e0431685b287d711b48d043e98982429c2ab875482bf057c4a383a3127d0d1e2088346878b3c3478c840d1e3d0eee29d84a114a90e7e3e68362872f19642898ac50c6a18f40e0c4d103810e4e0b1833486e7199431f836b89ae0daa078c18f0ab203c21b5c4d500590d9e24884b686bf15345d840eb822e03aa1adc6ff1f5e0bea1abc07916550d260cf883686830cec28b42e785ce3d2219ec04907a90ce62678510866303a442d80dd10d50c9e4bb88710a3625f2187c5570613186c24280b905ed0c06188899c85fb14f429a84ea85ef1214581847e8343130c0a381a082c319e433b816085eb2dc42bf42f389462aaa178c01116fd0bbe14283d685d714cc3e888cd01ae2532174c355213d0b9e5168ac483a3071c0e8802c85cb06542c342e185c21cdc06c80d712950b86443885d01ba21b216fc65b14cd) (ReplayFast.packedGroup 6 0xa5c3e24055811a009400d80ed0122015202dca0311b2246c51d8a6900b6279404083df1a0102360888687004a023400d4111804a006c5458111004a006c0b0865901da0a5c3238f8d0e6219b40e481d706b604fc539854b02620e3c54f818b02cd0446012801b022205820c5c303145505b64ad86ca82c3009400d8315004a006c076873103ae3e3433b8a8502c205b407f8a6682db2bec1e68129119e059a094c129048d059e5418a5b141e111c4ad8ea482c3009400d80ed027e023202dc05b14d904fe42787dd10221fac41381db107104de2d3828d0b1629da099c01503e502460eb80908263191c7c687310cda152c25d408d899a023208ac289160103967e680e48223131c04640ff8cee19e407f410983ea2c3207fc61304b615cc243409b81e61ffa048c003004a1cc2046c9191f1900961888003811a006c18f8003026600940eb8a270bda06640b38b5306c208b41dc81370ace29d449488e712b6283c0408cfe811b2eec09940258036000c012831f144d00960998bbb026604dc001836100360c7418f8305139222ac539899b1252023401285ef12b603fc5418a0f0e521cac38f87a703ee1b2c37d8a4708820242046c01b063e266c18e88ab0006272418288e712b603fc54187290e561c7c3d381f70d96291c220808d01230f8c52d408d835e051c06c811114561ca44df871f03ee291a012c35d0496081c30d4003826202340018299069604ac058802502120a6a001c01b0266000c1008618811b006c3338133063e191c09f85c7027e04cc3e6864701221ab404686050c06184424f824c811b04cc14c834b01361f342eb808d14c20fe405680b2811b04cc14c834b0136175c09f80910ab2006c18f8167063a0454163826b011e0234539413f82662eec099829906960584302813f13790586099801b063a298409b861302a719d4172413f8d9a000a09bc01b063e299a099c01b063e2a12098c1cf00050456001829906961f3425d815311f5042636689bc813707bc45b89bc80d70efc3f140559156239c494818b03c9009605882531239006e00d86770cfe04dc012807100aa075c5ab813e80ab006c33c8025026e01c4084867f0a8a058400889b1080616d2012c1370cfe183400d834b0cfe04dc2a28f3d13ea19dc33c835306a204cc08a90a700ca01ac09883cd144e0d840128055013606e40948ee108363b9a098cf410c120bda08ac67f0a8a3cf4012805500360d2c1a983510266289c4fa83610cee026c20985670799026e1ed861280ab009400d834b06a60d4433f81370266151479e8a2713ea0d8416b83cd00aa429c0948a730b363ba202ac3cd0a8d009600d834b06a60d4433f81330a8a3cf451389f506c219dc01290a700aa045457d844f02520fea02ac01b06960d4c1b0867f026e04cc2a28f3d06a2289c0c880250cee0af41418055167e0c3c36081fc80ab27d41b08129079a0fea012c01b06960d8433f81370266151479e835306a2289c0c889f50cda19dc3238055056e0454209868103ce00941fe813080ab006c1a5867f0266151479e835306a2289c33b82bd02da083c141809b034a0154187409b93ea0d8409483cd013608dc49441e78ba20ab4340419186a20d2c4fa835305ae04a41e68ee71dd210b4772413f83320992099c1370cfe04fc79e8a67136204ca09fc67f0322006c33c84f105e204fa0c8c1d7151e18ec15e413f899a13aa04dc16d013504de00d867f06a619e433b854505a2186a08ac1d703aa0f341e9838b061d042639d81e7027903fe4948a8313922bb44cd405b9376085c48d401b8036064400d85450c8e19fc1b0826f00b617bc08489b1089603942d9838b0551016e16081d7039e151400d867f026e09bc07f855915f607541b0805b1e7a0aac513824f04460aec59e829d1f2e22ac08a81f9040615fc29f813f064e187c18582bf14a1093e00d85450ab219fc02d8f3d144e0b040eb81cf026e09bc07f836105762bd42d983f50d1607e408a88aa80b7151400d867f0582075c0e7813704de2bec79e8361144e016c127426f8a8a19fc29985450582006c15d81d5039e156431e8631053a0a2c7cb8b3c849f0f344fa808f04dd088e127809902ee088a11bce9d1c7e08dc688428b8ab20c8c1f1856d0b660e44286425381620d92111c0a50b7d06e6778840d1df904fe1b0813f1d72345411a8ea2835309a4145413f86c21f7c77a8efb1a2a11b4482402b80d6064c09f401b8036173c01541318a120842033c1310446019c78584151e0d04c61e283471e12105c78240678842103c78a402b8056073c0d4802b0b9a18dc53380670056073c1ce8a84825304c41298a1c805719fc79e802b03ae18fa015c67f0a8a0d8400d83f30c8e00ac4d881090bde135c33280e508ae1a8c51390a7049500ae00d83f30a8a04a433f802b0b6a27d41e6836114e6289c09881b915f60fea0dcc131176e191c15c863d0c6206e41fd45b58baa096a2cdc5df02623444503891f0102237a015c01b0a8a04a41f9802b080701c42e1402b8a8a04a453983cd13ea289c00d83f30a8a04a41b081311dd2006426b802b045a0fee4ad8e9c87e70754160426584260994107426f9dce3a8c2cd813107f6094e1d183a7140504c61d283a713ed04663f582171021006e08f8f3d098a22ac16081d70036151454282c106c2))))) (q (q (q (ReplayFast.packedGroup 6 0x6f40e4857f0a9a15645a5814f0272009451580dd11860e8c45e4025812206f42bf85590dd62d2c2c28189004a07244fa8b4b02720e8c50741398afe153452d86eb012215fc2ac8b4b0b0a04e40b3cb4f145504e60de85590312059c3b98139004b232c0b882b50e2e1b640b981d3004905c600a8ba682cf06f40c486db0e320ad41598015051e074c0b8414f825223645268a1d097e037427387730e320ad41598015051e2632048c1c90afe15342ac86790cea1bac5a585fb029e208c5a9822b0b622b6c59782ef0e963dc4048414f8afe15642c2853b15d2053c5688194829f15fc2ac8b4b0b0a14ec142814f03921bac1e6854d02ce129c28a81cd0a11024602485890c7629ec143809113b2273c45e89dd13de06844cf416780ce2d4c49c89e5139e22f4480812902cd07265a5857f0a9a07442c28559073607240c986750dd606245dd861b15a20a0445684a701661f7441387f1105620e446b87ea83a31c1c0e441cd8fba209c3f8882b01ba1a320e4c57f0ab219d42c2861b051206520e3c53f08bd070632d809d169506ee001895e82af2c540ab41ab9db611b46874199842e2c7c14a41878832061a0c8c1dd039a00b20c3c58100b905c645a88f112a625ca0a5c07b0bda0f5c31986128247124c81e41198ad210ea08ac1ab0006077a084c1bf0cd1041e0df8291042e0a3415787950f3a4224382823b065503fe245846b216d03e67c58ad90d5d03de8098ff909f612642c78af881cb268c2cc8406815f2c84276409182ba271a034c64500d214ac0f484eb00cb18bc0c3402b9cd61264739401580ca00ac00a408d8232213a032c003024500560018014805f19640c840158f6600bc1778014805f0c1400a814b005e06ec084402f82960054048808d0bda04540cc802f0c360d7c3098107050202bc00980e501f100be00a808d0bda06640a580911516003c4df8567005e03fc16980f70c860f2c032802d072e0e242d7414b802a0c1404685ed029605c40e08106829702340488a8b0296096c448414b802a02340a580911516003c1bf895f148e003c5158377125227d425e8a0f11ce0e8c2e9402f8fc200bc18282d905c2071a0a5c0150122052c046c3050119005600a8a8b14e5071e0408001214e0d5c3ab8212838300a43218657043628340f8859308c2039413841bb83b207c416384c3058a16520b8c65702e207c426940ef94562a0c0778a0e834f14dc2d14123824622420c8c2a304c1061e31c863d0a5d04d61d3893c802b0054091c65315b903be39081b880df01bc3034015802a01fe0018890805f0e144754015802a00ae4148858802b024441480150b3e0c14015802f00fd00ae0158bbb037501fe229807e805f000c0e081910e0e00bc3fa402b9052000c4af8305002a02440dd80ef1052167c09a8a7d1252162c0df812301ee061c0158a5b025212fc2d3879b0ee2139c06e8bb9027500ae001802b06e104d64148a2a81df20a400180ef026a257c2cf812914562a0c5238929037e0a343cd8771168e27d209ac5e50349048e4fa8a4714fa177c2334071920606fc49d406b8ee2139200ac1a7060a06ec2878071078e005403581d1026a2c62038c305034e06ec0388555137e048c2f882850fd21c8c2b5861680e301c437585dd03262e8c19c88ac8247069c4148645060a26fc0e381e903e2072431786350c7a125c0918065050e27d20e4cb19034d071e2cf80030aaa2c6427884cb03920c5c1e841bb90522a1209ac1c703d2089409a41a79052299a09ac1e903763f1c452402b80d603dc015818f026a2b2403281df016607b445c8b251fca082a035c2a103d222fa017c071062600bc32b81f1034e14cc456806b07f2182c28241d18bde156c3eb8b4b03260bdc25085308383195c0f881a7168a07440c840ef83e222e4592827701dd03e605985030ae20fdc07c8a7b0c7a07020ebc2670abd075643a8789054e0d0a0e7c279167d07264b88a0083730ea427341af8636119453341a98102111c690419183e205b6038820e82cf06fc0408cf082c3036c186415b8a9e0da209fc98b13c104de860833e82630e04228411f93da1f3a088c31b08c904265ab8b8903e229c410780bd035103fe07b82e681db050c5af409b81ba2974578405b8e4e0e82012c9f70102242a00dc081088e09fa001c05b00360d3400d80030cae0a5c01281f105f60b8c33b809a8037000c545801b0602000a00dca85000603b400d856714cd01563ba84fc8037009400d830100a90276326820881232a2c533408d92c62a1202dc025023d0156012811f004a0444046805b00a90236545801a80ff096c542405580aa0444012801b052e191c7c687310cf207240ea8a8501fe0424048807f05fe02341b94091804a006c7c6873102220154542810901fe19e4317809d01220be204ec62f004a006c08880551f1a19e41b180b1026200a42308543013a15e2098c62f0cf2056c215809d81fe2a1204dc36304ea184c5424091895e10aa046c4af07310156012801b15160094088805500b7191c00d829704da133c3328f8d0e6219e40e481d70a96167416a4055804a006c076811100aa02340488129047a02747c687310cee19e40de81c9150a2bec084805b0262152416a84af0136206c17c413186d60e7c452405b88822ccc02d81370f2a1e940b68a828123) (ReplayFast.packedGroup 6 0x398c6ae80b70d9e02ec118823501a639646f381b7044e05a40638960817702dc35080a5014e12ac67d80bb18c600c404f8e6f07620fac0438e691cda11a455540b79aba029405384ab19f602ec6318171211a2dbc050c1211ce1027e294809f0142379c05b81dd19f502de29480a11bce027c05b8e1b02ca3572050c09f02c6049c1a08e670142074467d40a1813e028463180bb01d5028673780591ce6123c0f9409f8142386c05d809f19f601640d08e72814339bc02c8e73091e049c0508e670192368c05e85650f221b940c681131ce102f602c81b91ce502e62388b230cd50286050836d1cc602f463188dd1ce1028602c8e73019a39ba04fce6f00b239cc2478127017202dc7318e1b0142032404f40cd86de1b72064c0cd02060bb427987890aca04143c886e50319028605b8e1b016a043c0c686e1211a07e202cc1710142386c02c8e690192318c0a787410d2e1b8c0c68173014203ae0f78e1a8193028470d80b519f607bc02c8e691cde02d467d8137024e0324335869d028a03ac081834114b2368c1f38de681d702f405080ea826f058c02c8e691cde04dc631814f065e05ca09bc16300b239a40508e1b02e239bc05e80b51cc633ec238866b0d4e1da41ba8e7702ae027a02cc0591ce103ae7318e1b013f0db4733405980b2318c05a8cfb0142386c0f7805918c604dc73780eb0142386c0c686df2106016463180b519f602f4731809f010a06b4236838b1cd904de05a8cfb00723572075c0a11c360324093863b0c622d845b18105022611346d140598142386c02c814f1ce207e434b86e311ba07bc0ed8cfa81430324093863b0c622d845b180bb18c604dc0758e690142029c05284b51cc612ac67d80bb18c605c473781d908d211b4736838b038e379c0d681dd167106b609380a5014208c411c82351c6239640d6804f054a089a0ecc17116de1a4c84180310ff2021406981dd1bcd03ae05380a5095633ec05d8c631cde03ac6f381d9065e07760b48d5c83b302ec0a7cc630192049c31d863116c22d8c09bc105089a1952075c0a5014e12ac67d8e6f08e2028425a8e630176318c0b880d303ce1fe2069c1270c7618c431e80a516c208c411a8136819339bc27980c91cd2034c0758c630e8e1a447fc901301f639ac2838da3152e3572075c0d309e602d405d80eb19f6386c73585071b46053c6ae40d381a602ec70d80eb1cd6141c73881131b4503ae0648e69016a33ec737847109e603ec3a4908303d1034e27980c91cd239bc63180eb1cd600dc06940eb8a0e1952064c4f31cde0764246848b1cd639b42838e711b46077417c80eb18c6195406440eb9cce0e2409381710142012421a82a506b10326093863b0c6218f40b880a7014a02845b08c6303fa386c25584b519f6398c01880eb0fa6032411882351bce04de09b8e5883fb318c0fc86910d2e404c371915716f6237406183931bcd07e6631817100c1077673781d9091a39ac2838da31ce213cc0b8821318c619540fe86c70efe14920ecce7103b2084c63181dd03f1084e09386310c7a028402482130a260e2415284c31f39084e05d8e1b016a33ec02484f3024e05c473780a105da141c7358d5d02d600e43318e6d07160a947ce41f983b2049c63181f90426368c17680cd07c1084e73781fd0d8e1da458941fd83f2386c27981270e062dec16182551bcd07e6279812702e2029c05284ab19f62dbc348901303f2368c5bd8de706760d8a0fcc12705da260a0ecce6703a233ec0ec8e1b0176318c0f9c03102e245820ecce6703b2318c05e81e586da398a0ecc1d119f605c40188e71201a16420e8c0b9016e398c1b68e1a824f049c0b9c1d119f5049e0ec80a1014e02940938e1b096a398c0f28c6302e207cc0b987f883ef122c73641d983b239bc234846d08e239b45888e6883e707940f8cc6303cf39c40eec1211ab9049e0f28c63006239c40ec81711cde164409386930d2e420c37186251bce07c473481e708d211b40ee41f183ca318c738803102e2164434990831cde11c40f341e5816a02ec67d8e1b03ca07be0b58d5c83cb02d467d8e6f03ca07b6734847102e219ac32f86a683cb079473580bd03b205c40538b6116c60e2421a8a2d080213fc1c3861913e5079605a8cfb0176386c73881d91cde079473481ed08d211b4736838b16e2071c2948de703de09ec6ae41ef891a3faa0f6ce6f0176386c05a8cfb1ce2179c3b0908303cd07a605a8cfb0176386c0f3caf31ab9079605a8cfb1cde11c42f3876321f621946ae41dd96e639b20edc0b9042107660ec8e728343076c0d08e6c83b702ec63180311cde123c0b88abb1cde029c234847115be39a20ecce6f02e21cb20e9c4f51ce1074605c80b504210736846805e837313dc73841a198c600c4737848f02e22ea20b9c231047208d471886cd1cb105c67378e7102cf10b473a414f82d609f44064139886639d208dce1b18c6046c6ae403f842a00fa06ac51102fe142c12880d48253130c33040918006009604880250afe19d44034025812206f40e4857f0ab21bac5a580250b3e04a44af8139118627dc4628a0a8273257c3758b4b039200942cf8129012206f42bf855902ce04e40a781b90c3a2a642d3414f829e1e7438c82b5056600541478976829f0a3451141398ede1dcc3cc8719107500964af86eb0122)) (q (ReplayFast.packedGroup 6 0x35740b481710185014e0538e711aba39bc004816302d2379c0298da30172123c27b80c4816b39c46ae800b00b204bc0398013009203f473487bf08e9029e7358d5d1cde00240b181691bce014c042cda31aba002c0428e730a7e0cd40148f54810b123405f405391463d0c0658b970afd013e6ae803d82d6002201cce711aba318c019800b1cde123c34240098012318c737803d0012318c0298d5d009e031c6f38e6f0072002c1948b6f08d211b48468e6d0716071c739848f2079013e0298d5d0072002c042838b02e20024631832916de11a43498fbb01c2136c053820f009e10f41e740a79aba00e4005808502e2002463184d90651002602981710012029c21a89f2815b0e2c57b8514814f029c2348e6b00a639c4042838b015a13d45ad8e72815b39bc735848d1ce205c400584b70ec61dec29240a79cde39ac24681711aba00e405340859ce239bc0b38d5d007239bc736846d010a1a9c3b48abc80a707b473740099cde357401c800b1ce202b4734842109be19ac05a86a10012014a056ce711cde357401c80ad1cda11b42458167014d02b606983891ce239bc6ae8039001605c40568e73091e029c342846918c61454024843515ed02b606981710712016406080c318c610d405688928187357401c800b16de0ca42348515038e14a40618de681a739c47378d5d007201f40058e6b082a1234053846908da39b41c580d31c3603641a281c707762dc46f384eb0a5203a463180c3030d03a61c5814b067903667378e6b091a39c420a800b1ce613d434284b718c61d8c3af905501ee39d41f68da30b7a024416440d380161c041668764800b11dc02c86af1f160164026847707160f5403d86af0cba034c00285f502aa064428085b081a711dc58840c9882a39c2062cd5d001603148e440c39aba05a4063852d0d2102fe0628b0a817b0a4c5b28522817701241e78e750a6a27ca05bc46908da0f3c0268cfa814b1d1c8a680fe814339c46ae84df0016063c0808963110d027e01b8590808f002c2058435008e318a045cb6116c61aaa041c46908ee07dc25840698a5215ea023c46908ee39b42458724805f109c73a402795a206c2006c4f309ee10042528e72801739bc04f8d5d014235740058da3021a39c2005c00b020a2ae40528e1b0592102c0ba800d1cd6123401384f3090639d421b8f351cd6236c1f68e6d021616f2013c105020203f4014800b020a01d40528e1b02f62ae45b18069001a2d8421b802182f205ec33d85ff08fa0cf2006c00b014a386c0828b6116c607c47388d5d021a368c7a8817502f605e416488d3020203f403280290afe129433d857b03d61522005c047001a002c6ae80a1020a029470d80fd004e2d845b1810100ca2d5402c82031ce22a2c16481950ab22c640c282e9045216a430f400b99f6029470d8105001600343c480210176029470d81051aba00e443a8de702d21e24061802700b200bc7338ff31cb2098c04181d5032900be3c4802104a612b2005c4f3001a002c7348cfb014a386c0828659005e357401c809f02c639d400c80b7095a2d0c34180bd1cd6022c20b83b70cc629f473684a30b7902f634185711cea129c1fb8e7114fe1f1a05bce75003233ec0058e69001a027c0b18d5d007200bc279810503c20a840458389025239c4024812118c5022e73a801900b239ac20b86631cda13440248c63011616f413484a304a102860508c62813f029470d8105010f01640ca400d801a011e6d18e71021a3572006c00b1cd2084402c810508b610d4735848d1cea082c7388049008e000c67d8d5d007200342d685ab03962e741e083b50196379c0b480a708da39b4043809f1e7a0f5c531409f87820ef42ac8f3d07ae2cf422c82cb05e9021e1eb80e8801b029470d8059020a065467d8105001639a4108805908b639d400c8d5d007210d4735848d008e058c0538469010e03f4013800d08c5021e67d800b1cd2011c02c81050422116c21a8e6b091a357401c80a708d2082c0528e1b09e6198c736838b0dee1ed439d4047820a0164205845a807b10bc738400b801600ee2118e74801733ec238803d0736002c01d8047010e01ec736848107020eac00180bd0fdd021e6318471007a029470d80bb1575011e0058c6319f61d1404f403b8016318c7318cfb039a11c4350876323422bbc1ba8231046a38c473b821f1cb1002e67d8471007a021c00880471c62357473a85a1016e398c577803b0d42002c41240b788e200f40528e1b017602dc87d83af09be39c205bc4710ec612c2043c0a51c3639d400c8087017633ec10180b71c6102f606d8d5c817712442478e7709aa39ca05bc5a108e200f405b866b0d421ba487d8b07075e357400580db038902de25887631aba43ec06c83ae810f000c67d8471007a0e6c0528e1b020a0164731820b016e379c05d84b30ec2420c335808702c608c411a81971cb209cc08a83d70662357205dc48d0916123c7358e6d0173171473940b788e212e43b0908303ba19aa05ac471030502966ae811d1ce1020e113823121ea020a04fc69b00bd0166052809f19f602d408d809f19f602d463180591ce639bc0b8848f2239027e6ae8e6f00b239cc0528e1b091e05c401c816b017239a404f80a79646021204fc09f1cde029c234846d155639b2052c127014e029425580bf19f6) (q (ReplayFast.packedGroup 6 0x10d4039812f1b46003473a842d13b6007c23680b701f233ea00fce710012004c21a8389000e386c02c804900e604bc6d1800d13b6007c4df80ba803f002400984351ce20e240038e1b00b20124039812f1b4600344ed8005004e39cc51684ff00421fa41e787bd0d6215442f9801f15421212013c009002610d473880071c3601640248073025e368c0028e6d1cde122c6ae829f0d8e1da425840218aee0022009ce711cde00147368d5d001639a40208381084211ac26f83ab0e861df42934009800a39b40048e6b0026236c3a6877d001614947384013800e386c0178e6b081602d432440099cd639c400480071c3600bc0028e6d092639bc20a802118c604bc0094021800e386c0028e6d1aba002c01980a500ba39a434d8769096211a4236824319f5004e00380871c3500260098c6302c639ac738841d0042002467d8e6f009a00e473440219ce2004c63184f3000e386c0178b6116c60084013818f020201944c5808e804f39ac738841d004e00bc0678d5d0066058c0038e1b000a39b473583830016002467d807502ea379c73780c7007201747348691071a19f40ce802c804f39c44c58027027d008627980131cd60084017800500520cb44d2803b0aa6152201dce7109ea39cc27985748053001c70d802f00b213cc0098e6b1ce200840cd8c63083a35740198163000a39b41c1800b01e600a40048cfb00ea05d46f380c708720e3402e8455005900a60b18029001233ea014c0071c3639ac73884f51ce613cc00281750afa15242ba402182c6001c70d802f16c22d8c0c78559020203f4004843900ca00a467d84eb0bfe117423e83d48027058c27980071c3600bc02c8b6116c604bc08080fd00ca004c014807305922c6421b8009004233ea01cc0051cda002c3a3869b0ed21a7a017cda31cd60014736802f2046048a017cd5d1cd6002c1ff8a96800f002c02c804f19f600e4734800708d21abc0b1818d0dc200ec737804f19f600e47348059000e11a4357804d01320d5401780051cda2d8c1c480b707a215740514007800e39bc0028e6d092a22ea01dce6f1cd603240028e6d07064154737803d029900e6017804f19f6001c73780051cda12546ae800b070211ac0528c630076000c020839b09621d8c3b290fb0dc60eac0c680dd02c60fa449a402f800e39bc0028e6d092a3574205802f1cd201041c0846b09621d8c87d88571ce100be0178e6b0816013c67d8e6f1aba016421a8e7118c600e40238044805f102c0278cfb000e39bc0028e6d001601641c1804b1cd239c427a814d0e9a41543718763005e0632025c0051cda0e0c0038e6f092a11ac2588763007a41540a6404582c61aba01ec1d3000d00e60198591211e2372003c0051cda001c2458e6e800f39cc0038e77095200e47338059009e33ec03a80b304d20792003c007009e33ea003ce711ce60624003813918c600f47374007800e39a4737800b00b21acc44c8769005f058c04186ae800f39c40178e710072399c0028e6d0096318c1c08d5d09be0104005903d1fd21ae487d901d075611a42378cfb008a13040bb816304620db42918e63000e137410e8e58809710a4806809e807339c46ae800b1cde00e463180330d0900e67388e6f00b239cc0278cfb00ea127473b8189007a00e473580051cda0e0c3a78e748073016403a849d1cee001473684a500720ccc72c83670ece04c43c78e690bfa0e2421a87ca807b39c42058421082a2ae47348e6b07ba04ea01cc00500b22c541998a52805713045708176800b00f467d8039008a00140158e6908ee10d4056402b8056058c0298de7009639cc6ae80c71ce2002c1cd84df0a462aa435a86bb20261dfc14f8da31cde10840a085211c3613cc0508a1a805700f467d8039008a012c73980531bce39c46ae800b00b2025c23b8e6f1cd2108426f85271aba031c00587790eee3eec8098523053e05946d18f511c35001601e8cfb007201140258e731ce2357402c8e6b09ea001404b846908ee39bc73480fb0e7a2192002c04b1ce639c473584f5005635740298de7018e00f467d800b02c602f4734800508ee1e2c2948e7505e616f42eb888d12ce28ca01cc04b007239ca025c057007a33ec23b847b009635747188e711cd2137c5c38e750b6e3cf42d08a1c8097015c01e8cfb009611e4045404b9aba00f467d805708ee39a47378b8708f611a40298de7018e01645b08b63009602540b1808508ba386a025cd5d1ce2137c0208421001601140258c631c621d1c349873f1f760ebc07181bf10c605b447f405780ae005c5ad4057962239a42508d5d00a6379c063803d19f639c40058059012e058c29186b5028a015c8c140859aba39c40298de7018e0502029c03d19f6014c739853f09422ac47348e6f1ce2021423482210842357426f804106fa0e441d58e6b21f61d8c2f3408580a639cc29f8b6680a739bc01e8cfb00a602140ba8e1b001603340c6408580a600f467d80391ce215846ae84c108ee11e47348b8709be15fc4634053807a33ec73780391ce2123c6ae800b02c6130423484771cd2137c21084b10ec61dec293403d9aba014c01e8e1a80a735740298de702d20022029c053007239cc0538e6b1cde00240b188a30109029e02980391ce60164631807b014e379c29f800902c61be40ae88a301a204f406a40a78722) (ReplayFast.packedGroup 6 0x145428a67035e177401883c30766062400e8027139213141528929007a02042d38b7d0f361e7413c86d90e0a05bc11f861b0286085433b8f62804f006c53380050dd615540d7801311ce001c507802b00660c9417e8a83162201b40328069028e1294705401d813229ca009c007141e007453380030026257c0268a85004e2eec01e401b94ce006c001895f1392001c5398a0f010a131449481071505006e262801d000e006c507402794e60014018804e803700145398031000e2a0c00d8086800f299c54285410006001401c80070ab62a142f78b4b004e0bdc4108b1880732a0c03f88ab000e29cc4af8929015600fa003c1bb14ce017401c803b125229cc5418007007f01f4542403b803a272201cc00500c6007401c88ab0066291c04685f70ab6024c124802b150a2f6402b402b898a00aa01cc55d0c0203c2015c02b003a2724002803f00c6283c0dd8a73125206fc01d82cf0e2a1e9c34a829100560074541895b0b1a0abc2d2804b0a2e00e459385bb0fa900fe0dd829114e624a40df803b15060abc04a85a4807700ac02e8a6680571314015803a807b24a403b8a728077239c4948a0f010200145398a6700ee1554018803d00e22a0c2c6828d04fe2df43cd844106f21b642e5803a807b29cc0028a670062006c541402b80561b5c5398a8514ce24a403b8a830b1a24243ca87a50ac500ae36b800500c602545428a7314ce069429e85fb08822a0c2ed858d0f5224a43cb80770b4d0016542803d0006257c5338a2b00f60014009876b0ee629cc8448719007e2724262801d125202b4015403f94ce00145398079148e2b0c2cb82cf1156239c0de81bf1252096401f80f081331634541407b94ce01e452380991ee601ec473403d94ce28ac0028a731776000c05488ab12be24a403c803d148d02a61cd80050e0e02ca03dc51b00f5026606e80b680f301e405a8a66811f30746c3808f1b11022660e8d89013235f2014c02914cd013e1578a82803b0074533402581b602a200ec003003a29cc4af805d017206fc5078559009e0d3c54180251456062c0ac80db0f0622aa012c5591506143c01888ab02b20abc012862104e603b435f406d80e201b401d896501122b7a00ec04f003902e6494804f809e299a05bc4bd09cd02d60028a728167008c539405f80be008c23f40ad969e257a055c95f01ae239a012c0710049006e2c6892900ee283c00d88e6810f01c404384ea815300ac4f68108814f102c1d6406188160182052c40b0bc5028e20585e0808f105c02340a18832011a04fc431008d026620f8046812f108c02340958822011a048c51f008d023e2198046811b1474023408b87be011a01dc549007502262b7803a810f153c01d4085874a011a033c43700ce011a016c02d008d020e0da8aec80fb06fc0ac802b07361c54227869500fa073c120407994ce000c542835f007601e44af80830a6626fc51584bf01dd020e4df8a2b01b6037445587a111cd01ee3d088aa80f32a145dd892900ef06fc0dd406588d2111c032803a8033170c00c401d803a1f2453940758bbe011a038c4c9007501b6418803a80d7000c4ab406582b60c6a027c559009e2a1202fc519008d01763d0807e80b701ac38b402b837e0ad2006c06d00190026004802a80b30024244405780122b82029c0091115013e004825c809b257c14889c88097001c0cc40498dde28fa018c39b074a04440234023874e011a00cc43d087e08241f883d4802310d42fc4009848a00245d6400d8876011a004c6710c5219cc320866f0c8e189c026807700f201d403d801906462b8c02780110462097c0fa8203165a2e3c5668be717662dd455380310012204400681a300b6111422181488023191c02680110046190c0ef804b0091013e02680790cde19cc3148ae3003219041008b8f04be0232026cac709de0912025c2850c861904323801901122bf45ac40498ce619bc12f80a8808f27d437789eb13ea011c4eb89f2808f000c49d89e713e6011c5dd8070808f279c2c589f515162b4432d896d10fa276c3ac89130e2a1c3c4ea879904ae169c204803a808b05441d28134808306fc4f88758807b06fc0b0403b9496296c36a8a1714b6000c4a8865b15162b445178895131100e61678a950df500ce4df82de804b035c4c58024805f047c19b402d850e17e42124029800a2a12013c1930bb900963f488d08043186c3098f3d0dde081c04e8090803f2eec43340158dde0702009c01502f9003e0488a7e801b00541194007837e16341488217059e0f24157871500821a543d38b270bd217ac0b4846f01bd0016003854d000a161a003c01f0bda001c30983d7095209a43078b570b2607d45a8800c800f001c2f6800d801a02ac2bd400787ae001c32d800f05de15c45b3850906ae0082006ca590935001e3eb8005802600342f6801f0366186c03c807500f600644d88003040207d410180051006209c3f8830703563b72002c2c3002a3b7463f8edf1a1e3a6c002842f000d007e2f6801e804300643f587dd109e209c0d48838803f024430940138bda28145df81b3012100360018a05004a2d5c2f68a05043206ca005c5ef06110026082883f00fd001e4ac805e800b39bc73a8d5d000e318c01980051cda002c24584310c29001e00480071c36001473680591cde39c400980490712)))) (q (q (ReplayFast.packedGroup 5 0xbac0234045808614cc00e886f001e00ac0228043000a01dc02c806a80ef001c0218005001e00a41e6801d10de00ac022803105ba0d8477340399776010a007c955008600ac0188039007a00fc5dd8015004214cc318800f114212a433b8611013a0144095804f02ee0b744dc88ec80e30014021c01d008500ee003803b1199010e4548003000e257402180db145101160038091011a2512021c043008900a60038028808b000c4ae4043808600c44cc4043800e28a446a87170ee2138c0158a44802b184c59880130029001e003804309d500960228024805f0114017406d808a026a034c04509d10196022880a80c701141584061808a1db2009cb3b002501760ff801280af081c009404f840a004a026c0450259012e02282da808f00040258047013e3062025cc21014235fa024c0490096025c04a8eec80973b940238ee0809339f468b8e4303c63aea022c305002500164eb80048043008400240439642001201fcf810009006e32880048033193c0024015800a196c04e4011800a196c0244001800a196c6c480050022004c19080151afa00641028001086a355c0578d7707de16846c38a31004e225a00cc08f000a00440258d6700260c64190803d04121ccc1298d4f06da35c200ac3d9007e004c0ff8205000235846ab85c106921bd439a80a2802300140098319064200540ff8d891ac21bbc6c380111afa170451f84f9020234da008c005002a0004377801303fe35841028d57033e362459980111b0235dc2d0838100860064376873f0dce029c0e184690f5a08c40bb4019800a0054377801303fe35841028d57033e36240258319064240b46c58395094e08bc69b80f51ae209d452786fc8003001400981ff1ac208146ab819f0096359c6c483211572000411c896f1b162e5444e88370b720f6c6be4015800a012c009831906421b5404780150dde0114104801b003202c4099404b800a196c002801306320c84080800500260c6402586911a6e07ec6b082011aae067c7f180f50d1e35c2025c0130402355c1038c1d006a449404740459b1230742cf8d87011e040469b811700c21a643d180a4807f10f4044403d8dde001201dca1b14520014001894d006225e401684f315a200cc444808d024900e600286ef00dd00ce00286ef004201bc0a9403195160012016ca150057196c0024029808a057a013c51b1435006e00c820d087d001e2aa8a65000a3cf401986750c36006c10380068037001433a861b1e7a081c00d401d95a2001200dc0051f02193c01986750c2610f4253820880273cf40024007800a3e04327802c800b00a400988e714e6001c50788590036) (ReplayFast.packedGroup 4 0x39c03186c90eea013427e83e5207a42348928035006e016c29c40139136001c50f851b1479003e00380710026003c048808d0056284a009c071003a226a007c00700e2287c000800d00e2003c0158a3c801f192c14784bd01ce022c0318054801b00c4038898f006200340038978801b16e4006839b00460ea400c8012801b010c5dd800f007e006c018801d00020034018801d10c2146c477400f808600c400e85b90002003c00b854100320e6c00688f28033010c59f828900ae17bc2a0802b03ae10ec08c8b330c59005e018801d0002005c00683a912e9005e0218031177623ca009c03112e9003e0218001003a00c4011800d00ea069c005400d804a21ca005c01d003d0016011806880032554003800f0086001400583cd008a00ac00e8001003203940334001800e010c002800f001600a41e6801d008a00e4015800d0d820bac02980011af6429c04f8c16801b001c0218005001e002c1e68045003a003402b8ab90026186c33a80470b0601245598073002e2d6c029c007001e010c002800b079a0074022894305d61a32024c0070086003c002800b079a0034009803100ae00744508b0d1572017402780390b721a2c2ec80490c72014c16e4047807a14440bf860e8017001c00e8045007200ac021800f0aae2cfc00580570d82)) (q (ReplayFast.packedGroup 3 0x260038043002600fc31585b9005601bc0068031003a222401380e7177600540108533039224343088101013a014402780090301004e003800f001a007400080131112010c00b858b0c9612f4147801d0c461edc43383a90a82220200bc02b003a223a009c0430056003c006864b006200040098017080a1c3c38d801b06f628e4015801d00b200ca00dc02b051e00c400e804b14722eec0198059135e26ac0418a408027001c021802b001e0004006828f0062285401d801300ca1c7438884e100332eec4864013800e112402c8a1a801f001c0068071003a0004007802b0026226c51e8a1f002f036c325828f097a) (q (ReplayFast.packedGroup 2 0xa3c007800900ea001402f80070b16010c0208018800b0014003802c800b003c004800d00020014007800900ea00040068023005e002c021400581b6024414780048013001c007800d008600040158009142a28e45dd8533122211cc4fe40098026003c2c5800d0012146c25e8043003a00045dd862310cd) (ReplayFast.packedGroup 1 0x1e800500e2001c5358a5f000600040218031002214cc4c984bd14120a3c1d4806100da227c3d088e0800b000c0024007800e2882002c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34261 : (runProg 6 (evenMask 217) (s34261,get4 s34261 0) p34261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h32 h64 h74 h79 h84 h96 h104 h108 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s34261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4360 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1813,Z6714,Z1813,Z1813⟩,⟨(R (R (R Z2850 u23 23) u56 56) u63 63),(R Z7349 u108 108),(R (R (R Z2850 u23 23) u56 56) u63 63),(R (R (R Z2850 u23 23) u56 56) u63 63)⟩⟩,⟨⟨Z267,(R (R Z4858 u63 63) u127 127),Z267,Z267⟩,⟨(R u84 Z1215 84),(R (R (R (R Z5870 u56 56) u63 63) u117 117) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1972 u104 104),Z6848,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u79 79),(R Z5256 u60 60),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1392,Z6200,Z1392,Z1392⟩,⟨Z2228,Z6975,Z2228,Z2228⟩,⟨Z3527,Z7795,Z3527,Z3527⟩⟩,⟨⟨(R Z701 u74 74),Z5483,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u1 Z1666 1),Z6464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7158 u74 74) u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4520,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5782 u63 63) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1829,(R (R Z6746 u74 74) u116 116),Z1829,Z1829⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4898 u56 56) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z6008,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),(R Z6870 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨Z561,(R (R Z5307 u56 56) u117 117),Z561,Z561⟩,⟨(R u84 Z1440 84),Z6268,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2264 u48 48),(R Z7025 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3579⟩,⟨⟨(R u1 Z817 1),(R (R Z5531 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z6524,Z1720,Z1720⟩,⟨Z2576,Z7216,Z2576,Z2576⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4668 u48 48) u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z6766,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7533,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z5007,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1340 u74 74),Z6068,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u57 Z2091 57),(R Z6892 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3425,(R Z7718 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z5371 u60 60),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1495,Z6328,Z1495,Z1495⟩,⟨Z2339,(R Z7057 u74 74),Z2339,Z2339⟩,Z3635⟩,⟨⟨(R Z885 u20 20),(R (R Z5580 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1752,(R Z6588 u108 108),Z1752,Z1752⟩,⟨Z2623,Z7248,Z2623,Z2623⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4769,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1128,(R (R (R (R Z5849 u48 48) u63 63) u117 117) u127 127),Z1128,Z1128⟩,⟨(R Z1920 u117 117),Z6806,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7577,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z462,(R (R Z5050 u63 63) u127 127),Z462,Z462⟩,⟨Z1372,(R Z6132 u74 74),Z1372,Z1372⟩,⟨(R (R Z2157 u46 46) u58 58),Z6920,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3471,Z7769,Z3471,Z3471⟩⟩,⟨⟨(R Z651 u79 79),Z5422,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6410,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2401,(R (R Z7102 u74 74) u104 104),Z2401,Z2401⟩,Z3690⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5691 u48 48) u60 60),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1776,(R Z6656 u104 104),Z1776,Z1776⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),Z7319,(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4392,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1017 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1817,Z6724,Z1817,Z1817⟩,⟨(R (R Z2873 u117 117) u127 127),Z7364,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z4867 u63 63) u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1227 84),(R Z5960 u74 74),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1977,(R Z6852 u108 108),Z1977,Z1977⟩,⟨Z3325,Z7620,Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z5274 u56 56),Z548,Z548⟩,⟨Z1397,(R Z6216 u104 104),Z1397,Z1397⟩,⟨Z2234,Z6992,Z2234,Z2234⟩,⟨Z3546,(R (R Z7808 u104 104) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z758,(R (R Z5487 u63 63) u127 127),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6476 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R (R (R Z7165 u74 74) u104 104) u116 116),Z2507,Z2507⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4562 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5787 u56 56) u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1833,Z6751,Z1833,Z1833⟩,⟨(R u121 Z2953 121),(R Z7474 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4902 u56 56) u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z6024 u116 116),Z1288,Z1288⟩,⟨(R u71 Z2023 71),(R (R Z6876 u104 104) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,Z7672,Z3382,Z3382⟩⟩,⟨⟨Z566,(R (R (R Z5312 u60 60) u63 63) u127 127),Z566,Z566⟩,⟨Z1464,(R Z6280 u108 108),Z1464,Z1464⟩,⟨Z2295,(R Z7039 u74 74),Z2295,Z2295⟩,Z3593⟩,⟨⟨(R u65 Z840 65),(R (R Z5550 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6544,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7223 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4702 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5819 u48 48) u117 117),Z1107,Z1107⟩,⟨Z1883,Z6771,Z1883,Z1883⟩,⟨(R u57 Z3032 57),Z7543,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5018 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R Z6088 u108 108),Z1347,Z1347⟩,⟨(R u121 Z2115 121),(R (R Z6896 u74 74) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3433,Z7722,Z3433,Z3433⟩⟩,⟨⟨Z618,(R Z5379 u56 56),Z618,Z618⟩,⟨Z1499,Z6356,Z1499,Z1499⟩,⟨Z2346,(R Z7072 u74 74),Z2346,Z2346⟩,Z3644⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5586 u60 60) u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,Z6604,Z1757,Z1757⟩,⟨Z2655,(R Z7261 u108 108),Z2655,Z2655⟩,Z3875⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4795 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1165 71),(R Z5855 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,Z6817,Z1924,Z1924⟩,⟨(R u126 Z3197 126),Z7589,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5193,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1377,(R Z6146 u74 74),Z1377,Z1377⟩,⟨(R (R Z2162 u46 46) u58 58),Z6931,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3491,(R Z7774 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z657,(R (R Z5430 u63 63) u127 127),Z657,Z657⟩,⟨(R u32 Z1611 32),Z6424,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),(R Z7131 u74 74),(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3696⟩,⟨⟨(R u84 Z945 84),(R Z5698 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1788 u3 3),(R Z6668 u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7323,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4416 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5754 u48 48),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1821,(R Z6731 u74 74),Z1821,Z1821⟩,⟨Z2908,Z7385,Z2908,Z2908⟩⟩,⟨⟨Z291,(R Z4880 u56 56),Z291,Z291⟩,⟨(R u57 Z1242 57),Z5976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),(R Z6861 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z7634,Z3351,Z3351⟩⟩,⟨⟨Z552,(R (R Z5284 u63 63) u127 127),Z552,Z552⟩,⟨(R u84 Z1422 84),Z6236,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2238 u108 108),Z7001,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3564,Z7822,Z3564,Z3564⟩⟩,⟨⟨Z799,(R Z5499 u117 117),Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z6488 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),Z7187,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4616 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5796 u48 48),Z1076,Z1076⟩,⟨Z1837,Z6755,Z1837,Z1837⟩,⟨(R u121 Z2957 121),Z7491,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4950 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6036,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z6884 u74 74),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨Z3388,Z7677,Z3388,Z3388⟩⟩,⟨⟨Z578,Z5352,Z578,Z578⟩,⟨(R (R Z1472 u30 30) u61 61),Z6292,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7043 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u65 Z849 65),(R Z5562 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,Z6560,Z1739,Z1739⟩,⟨(R Z2608 u116 116),Z7232,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R (R Z5831 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z1894 u5 5),(R Z6775 u108 108),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z3047 121),(R Z7552 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5034 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z6104 u74 74),Z1352,Z1352⟩,⟨(R u121 Z2123 121),(R Z6900 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,(R Z7744 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5396 u63 63) u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u126 Z1544 126),Z6376,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),(R (R Z7078 u74 74) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨(R u84 Z902 84),(R Z5665 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z6624 u116 116),Z1761,Z1761⟩,⟨Z2659,(R Z7284 u104 104),Z2659,Z2659⟩,Z4008⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4811 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z5861 u56 56) u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨(R u126 Z3205 126),(R Z7593 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5220 u60 60),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1384,(R Z6168 u74 74),Z1384,Z1384⟩,⟨(R (R Z2188 u74 74) u108 108),Z6951,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3503,(R Z7780 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5459,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6436 u108 108),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2432,(R (R Z7140 u74 74) u104 104),Z2432,Z2432⟩,Z3713⟩,⟨⟨(R u84 Z952 84),(R (R Z5705 u56 56) u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1792,(R Z6688 u104 104),Z1792,Z1792⟩,⟨(R u126 Z2813 126),Z7332,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4486 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R (R Z5772 u48 48) u60 60),Z1041,Z1041⟩,⟨Z1825,(R Z6741 u74 74),Z1825,Z1825⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7405,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z296,(R (R Z4886 u48 48) u56 56),Z296,Z296⟩,⟨(R u121 Z1268 121),Z5992,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z6866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,(R Z7648 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z556,(R (R (R Z5297 u48 48) u63 63) u127 127),Z556,Z556⟩,⟨(R u84 Z1429 84),Z6252,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2244,Z7010,Z2244,Z2244⟩,⟨Z3570,(R (R Z7828 u108 108) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R (R Z5507 u56 56) u63 63) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1704 65),Z6508,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4644 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R (R Z5801 u48 48) u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6760 u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2961 121),Z7513,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4968,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1336,Z6052,Z1336,Z1336⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R Z6888 u74 74),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨Z3415,(R Z7701 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z5361 u60 60),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1484,Z6308,Z1484,Z1484⟩,⟨Z2330,(R (R Z7049 u74 74) u108 108),Z2330,Z2330⟩,Z3620⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6576,Z1746,Z1746⟩,⟨Z2613,Z7238,Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨Z141,(R (R (R Z4732 u60 60) u63 63) u127 127),Z141,Z141⟩,⟨Z1124,(R (R (R Z5836 u56 56) u63 63) u127 127),Z1124,Z1124⟩,⟨Z1899,Z6787,Z1899,Z1899⟩,⟨(R u121 Z3060 121),Z7568,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z453,(R Z5045 u60 60),Z453,Z453⟩,⟨Z1363,(R Z6120 u74 74),Z1363,Z1363⟩,⟨Z2131,Z6906,Z2131,Z2131⟩,⟨Z3456,Z7756,Z3456,Z3456⟩⟩,⟨⟨Z644,(R (R Z5413 u60 60) u117 117),Z644,Z644⟩,⟨(R u32 Z1554 32),(R Z6394 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2390 126),(R (R Z7091 u74 74) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3674⟩,⟨⟨(R u84 Z906 84),(R Z5678 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z6640 u108 108),Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z7307,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4842 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5866 u56 56) u60 60),Z1182,Z1182⟩,⟨Z1959,Z6839,Z1959,Z1959⟩,⟨(R u126 Z3209 126),Z7599,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,Z5227,Z535,Z535⟩,⟨Z1388,Z6184,Z1388,Z1388⟩,⟨Z2198,Z6956,Z2198,Z2198⟩,⟨Z3519,Z7786,Z3519,Z3519⟩⟩,⟨⟨Z692,(R (R Z5472 u63 63) u127 127),Z692,Z692⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6448,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7149 u74 74),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3726⟩,⟨⟨(R u84 Z999 84),(R (R Z5716 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1797,(R Z6704 u116 116),Z1797,Z1797⟩,⟨(R Z2821 u117 117),(R Z7339 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4364 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1008 84),(R Z5741 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,Z6715,Z1814,Z1814⟩,⟨Z2857,Z7356,Z2857,Z2857⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R Z4861 u48 48),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5871 u60 60) u63 63) u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1973 u104 104),Z6849,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3320,Z7615,Z3320,Z3320⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5257 u63 63) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1393,Z6208,Z1393,Z1393⟩,⟨Z2230,Z6976,Z2230,Z2230⟩,⟨Z3531,(R Z7798 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z702,(R Z5484 u117 117),Z702,Z702⟩,⟨(R u1 Z1672 1),Z6468,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7159 u74 74) u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4524,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5784 u60 60) u117 117),Z1051,Z1051⟩,⟨Z1830,(R Z6747 u74 74),Z1830,Z1830⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7447,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4899 u60 60) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z6012 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3376,(R Z7656 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z562,(R (R Z5308 u60 60) u117 117),Z562,Z562⟩,⟨(R Z1443 u96 96),Z6270,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2266 u60 60),Z7026,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3585⟩,⟨⟨(R u1 Z823 1),Z5534,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z6528 u116 116),Z1723,Z1723⟩,⟨(R (R Z2581 u54 54) u58 58),Z7217,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4688 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5814 u56 56) u60 60),Z1103,Z1103⟩,⟨Z1873,Z6767,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7537 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z5010 u60 60),Z387,Z387⟩,⟨Z1341,Z6076,Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R Z6893 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z7719 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z599,(R (R Z5372 u63 63) u127 127),Z599,Z599⟩,⟨Z1496,Z6340,Z1496,Z1496⟩,⟨Z2342,(R Z7059 u74 74),Z2342,Z2342⟩,Z3637⟩,⟨⟨(R Z887 u20 20),(R (R Z5581 u56 56) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,Z6592,Z1753,Z1753⟩,⟨Z2632,Z7251,Z2632,Z2632⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4774,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z5850 u48 48) u56 56) u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1921 u117 117),Z6808,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7578,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z464,(R (R (R Z5053 u63 63) u117 117) u127 127),Z464,Z464⟩,⟨Z1373,(R Z6134 u74 74),Z1373,Z1373⟩,⟨(R (R Z2159 u46 46) u58 58),Z6921,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3472,Z7770,Z3472,Z3472⟩⟩,⟨⟨Z652,Z5423,Z652,Z652⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6412,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2412,(R Z7112 u74 74),Z2412,Z2412⟩,Z3691⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z5692 u48 48) u63 63) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1777,(R Z6660 u108 108),Z1777,Z1777⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z7320,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4396 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5748 u60 60) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨(R (R Z2875 u117 117) u127 127),Z7377,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z272 u5 5),(R Z4869 u48 48),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1232 u96 96),Z5964,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u7 Z1981 7),Z6856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7621 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z549,(R Z5275 u60 60),Z549,Z549⟩,⟨(R u32 Z1400 32),Z6224,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2235,Z6995,Z2235,Z2235⟩,⟨Z3547,(R (R Z7810 u104 104) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u32 Z770 32),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1692 65),(R Z6480 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z7166 u74 74) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4584 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5788 u60 60) u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1834,Z6752,Z1834,Z1834⟩,⟨(R u121 Z2954 121),(R Z7475 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4903 u60 60) u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1291,Z6028,Z1291,Z1291⟩,⟨(R Z2024 u104 104),(R Z6877 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3384,(R Z7673 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z569,(R Z5325 u60 60),Z569,Z569⟩,⟨(R (R Z1469 u30 30) u61 61),Z6284,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,(R Z7040 u74 74),Z2310,Z2310⟩,Z3594⟩,⟨⟨(R u65 Z843 65),(R (R Z5558 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6546,Z1734,Z1734⟩,⟨Z2596,Z7226,Z2596,Z2596⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4704 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R (R (R Z5822 u48 48) u63 63) u127 127),Z1108,Z1108⟩,⟨Z1885,Z6772,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R Z7544 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5019 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1349,Z6092,Z1349,Z1349⟩,⟨(R u121 Z2117 121),(R (R Z6897 u74 74) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,Z7734,Z3441,Z3441⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5380 u60 60),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u126 Z1533 126),Z6360,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2347,(R Z7073 u74 74),Z2347,Z2347⟩,Z3645⟩,⟨⟨(R u84 Z894 84),(R Z5656 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,Z6608,Z1758,Z1758⟩,⟨Z2656,Z7266,Z2656,Z2656⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4796 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1167 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1925,Z6819,Z1925,Z1925⟩,⟨(R u126 Z3198 126),Z7590,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5206 u60 60),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1378,(R Z6148 u74 74),Z1378,Z1378⟩,⟨(R (R Z2185 u74 74) u108 108),Z6937,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3498,Z7776,Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z5452 u60 60),Z663,Z663⟩,⟨(R u32 Z1612 32),Z6426,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2427 u15 15) u63 63),(R (R Z7133 u74 74) u108 108),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3707⟩,⟨⟨(R u84 Z947 84),(R (R Z5701 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u3 3),Z6672,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7326,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4418 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5755,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1822,(R Z6732 u74 74),Z1822,Z1822⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7386 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z293,(R Z4881 u60 60),Z293,Z293⟩,⟨(R u57 Z1248 57),Z5980,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1990 7),Z6863,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,Z7637,Z3352,Z3352⟩⟩,⟨⟨Z553,(R Z5289 u56 56),Z553,Z553⟩,⟨Z1423,Z6240,Z1423,Z1423⟩,⟨(R Z2239 u108 108),Z7003,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3566,(R (R Z7823 u104 104) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z802,(R (R Z5502 u63 63) u127 127),Z802,Z802⟩,⟨(R u65 Z1700 65),Z6492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7192,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4620 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5797 u48 48),Z1077,Z1077⟩,⟨Z1838,Z6757,Z1838,Z1838⟩,⟨(R u121 Z2958 121),Z7495,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4951 u63 63) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6040,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6885 u74 74),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3390,Z7688,Z3390,Z3390⟩⟩,⟨⟨Z580,Z5353,Z580,Z580⟩,⟨Z1474,Z6296,Z1474,Z1474⟩,⟨Z2323,(R Z7045 u74 74),Z2323,Z2323⟩,Z3610⟩,⟨⟨(R u65 Z851 65),(R Z5563 u56 56),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,(R Z6562 u116 116),Z1740,Z1740⟩,⟨(R Z2610 u116 116),(R Z7233 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4724 u56 56) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5832 u56 56) u117 117),Z1119,Z1119⟩,⟨(R Z1895 u5 5),Z6778,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z3048 121),(R Z7553 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5037 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R Z6108 u74 74),Z1355,Z1355⟩,⟨(R u121 Z2125 121),Z6903,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3447,Z7753,Z3447,Z3447⟩⟩,⟨⟨Z631,(R (R Z5401 u48 48) u60 60),Z631,Z631⟩,⟨(R u126 Z1545 126),Z6380,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),(R Z7088 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩,⟨⟨(R u84 Z903 84),(R Z5670 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1762,Z6628,Z1762,Z1762⟩,⟨(R Z2660 u116 116),(R Z7287 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4022 u48 48)⟩⟩,⟨⟨⟨Z189,(R (R Z4812 u63 63) u127 127),Z189,Z189⟩,⟨(R u71 Z1174 71),(R (R (R Z5862 u60 60) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3206 126),Z7594,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z522,(R (R Z5221 u63 63) u127 127),Z522,Z522⟩,⟨Z1385,Z6172,Z1385,Z1385⟩,⟨Z2189,Z6952,Z2189,Z2189⟩,⟨Z3505,(R Z7782 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5462 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1623 32),Z6440,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2438,(R Z7145 u74 74),Z2438,Z2438⟩,Z3715⟩,⟨⟨Z969,(R (R (R Z5706 u56 56) u63 63) u127 127),Z969,Z969⟩,⟨Z1793,(R Z6692 u108 108),Z1793,Z1793⟩,⟨(R u126 Z2815 126),Z7335,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4506 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z5773 u48 48) u63 63) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1826,(R Z6742 u74 74),Z1826,Z1826⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7413,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z297,(R (R Z4893 u63 63) u127 127),Z297,Z297⟩,⟨(R u121 Z1270 121),Z5996,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),(R Z6867 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,(R Z7650 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z557,(R Z5301 u60 60),Z557,Z557⟩,⟨Z1430,Z6256,Z1430,Z1430⟩,⟨Z2246,Z7016,Z2246,Z2246⟩,⟨Z3572,(R (R Z7833 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5508 u60 60) u63 63) u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1712,Z6512,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7203,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4646 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5805 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6761,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4971,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1337 u74 74),Z6056,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2083,(R Z6889 u74 74),Z2083,Z2083⟩,⟨Z3420,(R Z7703 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z5362 u63 63) u127 127),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1485,Z6312,Z1485,Z1485⟩,⟨Z2332,(R (R Z7051 u74 74) u116 116),Z2332,Z2332⟩,Z3627⟩,⟨⟨Z859,(R Z5575 u60 60),Z859,Z859⟩,⟨Z1749,Z6578,Z1749,Z1749⟩,⟨Z2619,Z7242,Z2619,Z2619⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4748 u56 56),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1125,(R (R (R Z5837 u60 60) u63 63) u127 127),Z1125,Z1125⟩,⟨Z1902,(R Z6789 u108 108),Z1902,Z1902⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7569,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z456,(R (R Z5046 u63 63) u127 127),Z456,Z456⟩,⟨Z1364,(R Z6124 u74 74),Z1364,Z1364⟩,⟨Z2136,Z6911,Z2136,Z2136⟩,⟨Z3458,(R Z7757 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z6400,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨(R u126 Z2391 126),(R Z7092 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677⟩,⟨⟨Z908,(R (R Z5679 u63 63) u127 127),Z908,Z908⟩,⟨Z1768,Z6644,Z1768,Z1768⟩,⟨(R Z2664 u116 116),Z7314,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4076⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4847 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R Z5867 u56 56) u63 63) u127 127),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z1960,Z6842,Z1960,Z1960⟩,⟨(R (R u126 Z3210 126) u128 128),Z7602,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z5231 u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1389,Z6188,Z1389,Z1389⟩,⟨Z2207,Z6961,Z2207,Z2207⟩,⟨Z3521,(R (R Z7787 u104 104) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z693,Z5473,Z693,Z693⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6452,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z7150 u74 74) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3727⟩,⟨⟨(R u84 Z1001 84),Z5717,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1799,Z6708,Z1799,Z1799⟩,⟨Z2825,Z7345,Z2825,Z2825⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4368 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1815,Z6721,Z1815,Z1815⟩,⟨Z2858,(R Z7358 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R Z4865 u56 56),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1221 84),(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1974 u104 104),Z6850,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3321,(R Z7618 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z546,(R (R Z5267 u63 63) u127 127),Z546,Z546⟩,⟨Z1394,Z6210,Z1394,Z1394⟩,⟨Z2232,Z6983,Z2232,Z2232⟩,⟨Z3534,(R Z7799 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z703 u74 74),(R Z5485 u56 56),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u1 Z1677 1),Z6470,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7162 u74 74),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4528 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1054,Z1054⟩,⟨Z1831,Z6748,Z1831,Z1831⟩,⟨(R u121 Z2950 121),Z7455,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z6020,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),Z6873,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3378,Z7661,Z3378,Z3378⟩⟩,⟨⟨Z563,(R (R (R Z5309 u63 63) u117 117) u127 127),Z563,Z563⟩,⟨Z1447,Z6272,Z1447,Z1447⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7037 u74 74),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3589⟩,⟨⟨(R u1 Z825 1),(R (R Z5541 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z6532,Z1724,Z1724⟩,⟨(R (R Z2582 u54 54) u58 58),Z7221,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4696 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,(R (R (R Z5815 u56 56) u63 63) u127 127),Z1104,Z1104⟩,⟨Z1876,Z6768,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7539,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5011 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,Z6080,Z1343,Z1343⟩,⟨(R u57 Z2100 57),(R Z6894 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3428,Z7720,Z3428,Z3428⟩⟩,⟨⟨Z606,Z5373,Z606,Z606⟩,⟨Z1497,Z6348,Z1497,Z1497⟩,⟨Z2344,(R Z7062 u74 74),Z2344,Z2344⟩,Z3641⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1754,(R Z6596 u116 116),Z1754,Z1754⟩,⟨Z2651,(R Z7253 u108 108),Z2651,Z2651⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4782 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1922 u117 117),Z6811,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7582,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R (R (R Z5055 u56 56) u63 63) u127 127),Z493,Z493⟩,⟨Z1375,(R Z6136 u74 74),Z1375,Z1375⟩,⟨(R Z2160 u58 58),Z6923,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3475,(R Z7771 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z653,Z5426,Z653,Z653⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6416,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7122 u74 74),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3692⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5696 u60 60),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1782,Z6664,Z1782,Z1782⟩,⟨Z2735,Z7321,Z2735,Z2735⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4404,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1819,(R Z6726 u104 104),Z1819,Z1819⟩,⟨(R Z2876 u127 127),(R Z7383 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z288,Z4871,Z288,Z288⟩,⟨Z1235,Z5968,Z1235,Z1235⟩,⟨(R u7 Z1984 7),(R Z6858 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,Z7622,Z3328,Z3328⟩⟩,⟨⟨Z550,(R (R Z5276 u63 63) u127 127),Z550,Z550⟩,⟨(R u32 Z1406 32),(R Z6228 u116 116),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2236 u108 108),(R Z6997 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3550,(R (R Z7813 u108 108) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z780 u8 8) u15 15) u48 48),(R Z5497 u60 60),(R (R (R Z780 u8 8) u15 15) u48 48),(R (R (R Z780 u8 8) u15 15) u48 48)⟩,⟨(R u65 Z1694 65),Z6484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R Z5793 u56 56),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1835,Z6753,Z1835,Z1835⟩,⟨(R u121 Z2955 121),(R Z7477 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4936 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1302,(R Z6030 u74 74),Z1302,Z1302⟩,⟨Z2031,(R Z6878 u108 108),Z2031,Z2031⟩,⟨Z3385,(R Z7674 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z570,(R (R Z5326 u63 63) u127 127),Z570,Z570⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6286 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7041 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R Z5559 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z6548,Z1735,Z1735⟩,⟨Z2605,Z7227,Z2605,Z2605⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4708 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,(R Z5826 u60 60),Z1110,Z1110⟩,⟨Z1888,Z6773,Z1888,Z1888⟩,⟨(R u57 Z3034 57),Z7545,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5020 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1350,(R Z6094 u116 116),Z1350,Z1350⟩,⟨(R u121 Z2119 121),(R Z6898 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,Z7735,Z3443,Z3443⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5381 u63 63) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u126 Z1535 126),Z6364,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R Z7076 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨Z897,(R Z5660 u56 56),Z897,Z897⟩,⟨Z1759,(R Z6612 u104 104),Z1759,Z1759⟩,⟨Z2657,Z7271,Z2657,Z2657⟩,Z3984⟩⟩,⟨⟨⟨Z185,(R Z4797 u60 60),Z185,Z185⟩,⟨(R u71 Z1169 71),(R (R Z5858 u60 60) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,Z6820,Z1928,Z1928⟩,⟨(R u126 Z3199 126),Z7591,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z5207 u63 63) u127 127),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1379,(R (R Z6152 u74 74) u104 104),Z1379,Z1379⟩,⟨(R (R Z2186 u74 74) u108 108),Z6940,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3500,(R Z7777 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5453 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),Z6428,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2428,(R Z7137 u74 74),Z2428,Z2428⟩,Z3710⟩,⟨⟨(R u84 Z948 84),(R (R Z5702 u56 56) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1790 u3 3),(R Z6680 u104 104),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 Z2809 126),(R Z7327 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4420 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5760 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1823,(R Z6738 u74 74),Z1823,Z1823⟩,⟨(R (R Z2926 u116 116) u128 128),Z7387,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4882 u63 63) u127 127),Z294,Z294⟩,⟨(R u57 Z1254 57),Z5984,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1992 7),(R Z6864 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,Z7643,Z3353,Z3353⟩⟩,⟨⟨Z554,(R Z5290 u60 60),Z554,Z554⟩,⟨Z1424,Z6244,Z1424,Z1424⟩,⟨(R Z2240 u108 108),(R Z7005 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3568,(R (R Z7825 u104 104) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5504 u60 60) u117 117),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1701 65),Z6496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7196,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4624 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R (R Z5798 u48 48) u117 117),Z1079,Z1079⟩,⟨Z1848,Z6758,Z1848,Z1848⟩,⟨(R u121 Z2959 121),Z7503,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4964 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6044,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),(R Z6886 u74 74),(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨Z3412,Z7691,Z3412,Z3412⟩⟩,⟨⟨Z589,(R Z5356 u48 48),Z589,Z589⟩,⟨Z1475,Z6300,Z1475,Z1475⟩,⟨Z2325,(R Z7047 u74 74),Z2325,Z2325⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R Z5564 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,Z6568,Z1741,Z1741⟩,⟨Z2611,(R Z7234 u108 108),Z2611,Z2611⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4728 u56 56) u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R Z5833 u60 60) u117 117),Z1121,Z1121⟩,⟨(R Z1897 u5 5),Z6783,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z3058 121),(R Z7555 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5040 u48 48) u60 60),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1358,(R Z6110 u74 74),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6904,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,(R Z7754 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z632,(R (R (R Z5402 u48 48) u63 63) u127 127),Z632,Z632⟩,⟨(R u126 Z1546 126),(R Z6386 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),(R Z7089 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩,⟨⟨(R u84 Z904 84),(R (R Z5671 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,Z6632,Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z7298,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4040 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4824 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5863 u56 56) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1955,Z6832,Z1955,Z1955⟩,⟨(R u126 Z3207 126),(R Z7595 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z523,Z5223,Z523,Z523⟩,⟨Z1386,Z6176,Z1386,Z1386⟩,⟨Z2194,Z6953,Z2194,Z2194⟩,⟨Z3506,(R Z7783 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z680,(R (R Z5463 u63 63) u127 127),Z680,Z680⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z6442 u116 116),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z7146 u74 74),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3718⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5707 u60 60) u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,(R (R Z6696 u108 108) u116 116),Z1794,Z1794⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4508 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5777 u60 60),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1827,(R (R Z6743 u74 74) u104 104),Z1827,Z1827⟩,⟨(R u57 Z2945 57),Z7417,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4895 u56 56),Z298,Z298⟩,⟨(R u121 Z1271 121),Z6004,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z6868,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,Z7652,Z3372,Z3372⟩⟩,⟨⟨Z559,(R (R Z5302 u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1434 84),Z6260,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2251,(R Z7022 u104 104),Z2251,Z2251⟩,⟨Z3574,(R Z7842 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z811,Z5524,Z811,Z811⟩,⟨Z1715,(R Z6516 u104 104),Z1715,Z1715⟩,⟨(R Z2556 u117 117),Z7204,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4648 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5806 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6763,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2963 121),Z7525,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5000 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u74 74),Z6060,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u57 Z2086 57),(R Z6890 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7706,Z3422,Z3422⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z5363,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1487,Z6316,Z1487,Z1487⟩,⟨Z2334,(R Z7052 u74 74),Z2334,Z2334⟩,Z3632⟩,⟨⟨Z864,(R Z5577 u117 117),Z864,Z864⟩,⟨Z1750,Z6580,Z1750,Z1750⟩,⟨Z2620,(R Z7246 u116 116),Z2620,Z2620⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4749 u60 60),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1126,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1126,Z1126⟩,⟨(R Z1918 u117 117),Z6799,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7571,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z5047 u117 117),Z459,Z459⟩,⟨Z1369,(R Z6126 u74 74),Z1369,Z1369⟩,⟨Z2140,Z6916,Z2140,Z2140⟩,⟨Z3469,(R (R Z7761 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5416 u56 56) u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1590,Z6404,Z1590,Z1590⟩,⟨(R u126 Z2393 126),(R Z7097 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3679⟩,⟨⟨Z909,(R Z5685 u60 60),Z909,Z909⟩,⟨Z1771,(R Z6648 u116 116),Z1771,Z1771⟩,⟨Z2665,(R Z7315 u104 104),Z2665,Z2665⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨Z247,(R (R Z4848 u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1209 84),(R (R (R Z5868 u60 60) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1969,(R Z6844 u108 108),Z1969,Z1969⟩,⟨Z3317,(R Z7603 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5234 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1390,Z6192,Z1390,Z1390⟩,⟨Z2213,Z6965,Z2213,Z2213⟩,⟨Z3522,(R (R Z7789 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z699 u74 74),(R Z5479 u60 60),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1659,Z6456,Z1659,Z1659⟩,⟨Z2484,(R (R Z7153 u74 74) u104 104),Z2484,Z2484⟩,Z3729⟩,⟨⟨(R u84 Z1002 84),(R (R Z5724 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,(R Z6712 u116 116),Z1803,Z1803⟩,⟨(R (R Z2848 u23 23) u56 56),Z7347,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),(R Z5745 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1816,Z6722,Z1816,Z1816⟩,⟨(R (R Z2872 u117 117) u127 127),Z7363,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z4866 u60 60),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1224,Z5956,Z1224,Z1224⟩,⟨(R Z1976 u104 104),(R Z6851 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3322,(R Z7619 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z547,Z5271,Z547,Z547⟩,⟨(R u32 Z1395 32),Z6212,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2233,Z6986,Z2233,Z2233⟩,⟨Z3545,(R Z7801 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z704 u74 74),(R Z5486 u60 60),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1680,Z6472,Z1680,Z1680⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z7163 u74 74) u104 104) u108 108),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4548 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R (R Z5786 u56 56) u60 60),Z1070,Z1070⟩,⟨Z1832,Z6750,Z1832,Z1832⟩,⟨(R u121 Z2952 121),Z7468,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4901 u56 56) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z6022 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),(R (R Z6874 u104 104) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,Z7667,Z3380,Z3380⟩⟩,⟨⟨Z564,(R (R (R Z5311 u56 56) u63 63) u127 127),Z564,Z564⟩,⟨Z1461,(R Z6276 u104 104),Z1461,Z1461⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7038 u74 74),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3591⟩,⟨⟨(R u1 Z827 1),Z5545,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,Z6536,Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7222 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4700 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R (R (R Z5816 u60 60) u63 63) u127 127),Z1105,Z1105⟩,⟨Z1879,Z6770,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7540,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5014 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R Z6084 u104 104),Z1346,Z1346⟩,⟨(R u121 Z2112 121),(R Z6895 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3430,(R Z7721 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z609,Z5376,Z609,Z609⟩,⟨Z1498,Z6352,Z1498,Z1498⟩,⟨Z2345,(R (R Z7064 u74 74) u108 108),Z2345,Z2345⟩,Z3642⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5585 u56 56) u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z6600,Z1756,Z1756⟩,⟨Z2652,Z7259,Z2652,Z2652⟩,Z3868⟩⟩,⟨⟨⟨Z182,(R (R Z4783 u63 63) u127 127),Z182,Z182⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1923 u117 117),Z6812,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7588,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z503,(R (R (R Z5056 u60 60) u63 63) u127 127),Z503,Z503⟩,⟨Z1376,(R Z6144 u74 74),Z1376,Z1376⟩,⟨(R (R Z2161 u46 46) u58 58),Z6926,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3489,(R Z7772 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z654,(R Z5427 u117 117),Z654,Z654⟩,⟨(R (R Z1605 u79 79) u127 127),Z6420,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R Z7123 u74 74) u104 104),(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩,Z3694⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5697 u63 63) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1787 u3 3),(R Z6666 u116 116),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7322,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4408 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5752 u60 60) u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1820,Z6730,Z1820,Z1820⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7384 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4875 u63 63) u127 127),Z289,Z289⟩,⟨(R u57 Z1239 57),Z5972,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),(R Z6859 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3339,(R Z7627 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z5283 u60 60),Z551,Z551⟩,⟨(R (R Z1418 u20 20) u60 60),Z6232,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),(R Z6999 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3563,(R Z7821 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z797,(R (R Z5498 u63 63) u127 127),Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z6486 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z7184 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4612 u56 56),Z35,Z35⟩,⟨(R Z1075 u117 117),(R (R Z5795 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1836,Z6754,Z1836,Z1836⟩,⟨(R u121 Z2956 121),(R Z7483 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4949 u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6032 u74 74),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z6879 u108 108) u116 116),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨Z3386,(R Z7676 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z577,(R (R Z5339 u63 63) u127 127),Z577,Z577⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6288 u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7042 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R u65 Z847 65),Z5561,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1738,(R Z6552 u104 104),Z1738,Z1738⟩,⟨(R Z2607 u116 116),Z7229,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4716 u60 60) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5828 u117 117),Z1114,Z1114⟩,⟨(R Z1893 u5 5),(R Z6774 u104 104),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u121 Z3046 121),Z7546,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5028 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1351,Z6100,Z1351,Z1351⟩,⟨(R u121 Z2121 121),(R (R Z6899 u74 74) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3445,(R Z7737 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5395 u60 60),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u126 Z1536 126),Z6368,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),(R (R Z7077 u74 74) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u84 Z901 84),(R Z5661 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,Z6620,Z1760,Z1760⟩,⟨Z2658,(R Z7279 u108 108),Z2658,Z2658⟩,Z3990⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4798 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1171 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,⟨(R u126 Z3204 126),(R Z7592 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5213,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1381,(R Z6160 u74 74),Z1381,Z1381⟩,⟨(R Z2187 u74 74),Z6950,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3501,Z7779,Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5455,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6432 u104 104),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2429,(R Z7139 u74 74),Z2429,Z2429⟩,Z3712⟩,⟨⟨(R u84 Z950 84),(R (R Z5703 u60 60) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1791 u3 3),(R (R Z6684 u104 104) u116 116),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2812 126),Z7331,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5767 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1824,(R Z6740 u74 74),Z1824,Z1824⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7391 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z295,(R Z4883 u48 48),Z295,Z295⟩,⟨(R u121 Z1265 121),Z5988,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),(R Z6865 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,Z7646,Z3355,Z3355⟩⟩,⟨⟨Z555,(R (R Z5291 u63 63) u127 127),Z555,Z555⟩,⟨(R u84 Z1428 84),Z6248,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2241,(R Z7007 u116 116),Z2241,Z2241⟩,⟨Z3569,(R Z7827 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z806 u79 79),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1703 65),Z6500,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z7198 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4636 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5800 u48 48) u60 60),Z1082,Z1082⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6759 u104 104),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z7506,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4965 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1319,Z6048,Z1319,Z1319⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R Z6887 u74 74),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨(R Z593 u74 74),Z5357,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1476,Z6304,Z1476,Z1476⟩,⟨Z2326,(R (R Z7048 u74 74) u104 104),Z2326,Z2326⟩,Z3614⟩,⟨⟨(R u65 Z854 65),(R (R Z5565 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6572,Z1743,Z1743⟩,⟨(R Z2612 u116 116),Z7237,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4730 u60 60) u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1123,Z1123⟩,⟨Z1898,Z6786,Z1898,Z1898⟩,⟨(R u121 Z3059 121),Z7556,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,(R (R (R Z5041 u48 48) u63 63) u127 127),Z452,Z452⟩,⟨Z1359,(R Z6112 u74 74),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z6905,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,(R Z7755 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z635,(R (R Z5407 u63 63) u127 127),Z635,Z635⟩,⟨Z1553,Z6392,Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R (R Z7090 u74 74) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨(R u84 Z905 84),(R Z5673 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1764,(R Z6636 u104 104),Z1764,Z1764⟩,⟨(R Z2662 u116 116),Z7301,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4839,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5864 u60 60) u117 117),Z1177,Z1177⟩,⟨Z1957,Z6833,Z1957,Z1957⟩,⟨(R u126 Z3208 126),Z7596,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z529,Z5224,Z529,Z529⟩,⟨Z1387,Z6180,Z1387,Z1387⟩,⟨Z2196,(R Z6955 u108 108),Z2196,Z2196⟩,⟨Z3517,Z7784,Z3517,Z3517⟩⟩,⟨⟨Z681,(R Z5471 u60 60),Z681,Z681⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6444 u116 116),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z7147 u74 74) u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3725⟩,⟨⟨(R u84 Z998 84),(R Z5715 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1796,(R Z6700 u108 108),Z1796,Z1796⟩,⟨(R u126 Z2818 126),(R Z7338 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4510 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5778 u63 63) u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1828,(R (R Z6744 u74 74) u108 108),Z1828,Z1828⟩,⟨(R u57 Z2946 57),Z7428,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R Z4897 u63 63) u127 127),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u121 Z1274 121),Z6006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),(R Z6869 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3373,Z7653,Z3373,Z3373⟩⟩,⟨⟨Z560,(R Z5305 u60 60),Z560,Z560⟩,⟨(R u84 Z1435 84),Z6264,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2257,(R Z7023 u108 108),Z2257,Z2257⟩,⟨Z3575,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z5530 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,(R Z6520 u108 108),Z1717,Z1717⟩,⟨Z2560,Z7209,Z2560,Z2560⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4666 u48 48) u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5810 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6765,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2964 121),Z7531,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5005 u48 48),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1339 u74 74),Z6064,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u57 Z2089 57),(R Z6891 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z7712,Z3424,Z3424⟩⟩,⟨⟨(R Z597 u108 108),Z5367,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1490,Z6324,Z1490,Z1490⟩,⟨Z2336,(R Z7056 u74 74),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z882,(R Z5578 u56 56),Z882,Z882⟩,⟨Z1751,(R Z6584 u104 104),Z1751,Z1751⟩,⟨Z2622,Z7247,Z2622,Z2622⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4750 u63 63) u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1127,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1127,Z1127⟩,⟨Z1919,Z6800,Z1919,Z1919⟩,⟨(R (R Z3120 u108 108) u128 128),Z7572,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z461,(R Z5049 u60 60),Z461,Z461⟩,⟨Z1370,(R Z6128 u74 74),Z1370,Z1370⟩,⟨Z2151,Z6919,Z2151,Z2151⟩,⟨Z3470,(R (R Z7764 u108 108) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5417 u60 60) u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6408,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2394 126),(R Z7101 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3689⟩,⟨⟨Z915,(R (R Z5690 u48 48) u56 56),Z915,Z915⟩,⟨Z1773,Z6652,Z1773,Z1773⟩,⟨Z2669,(R Z7316 u108 108),Z2669,Z2669⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R Z4857 u60 60),Z265,Z265⟩,⟨Z1212,(R (R (R Z5869 u56 56) u60 60) u117 117),Z1212,Z1212⟩,⟨(R Z1971 u104 104),(R Z6846 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3318,Z7606,Z3318,Z3318⟩⟩,⟨⟨Z543,Z5248,Z543,Z543⟩,⟨Z1391,Z6196,Z1391,Z1391⟩,⟨Z2226,Z6973,Z2226,Z2226⟩,⟨Z3524,(R Z7791 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z700 u74 74),(R (R Z5480 u63 63) u127 127),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u1 Z1663 1),Z6460,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z7156 u74 74) u116 116),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3732⟩,⟨⟨(R u84 Z1004 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,(R Z6713 u74 74),Z1805,Z1805⟩,⟨(R (R (R Z2849 u23 23) u56 56) u63 63),(R Z7348 u104 104),(R (R (R Z2849 u23 23) u56 56) u63 63),(R (R (R Z2849 u23 23) u56 56) u63 63)⟩,(R Z4356 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34261 ok34261)
