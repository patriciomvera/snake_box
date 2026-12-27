import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35286 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 16644137080) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668906183) (lf 15704342580) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805324288199) (lf 1103503966308384816) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112709673787525) (lf 3457381) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 8412724189696705167388) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324327) (lf 7453277316283856453644) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 105557411561483) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 1117009263874179112) (lf 12819308723) (lf 12819308723)) (node (lf 14564368585) (lf 9150593983432754987092) (lf 14564368585) (lf 14564368585)) (node (lf 1693419988264583272) (lf 972878684917268506) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223397517) (lf 12886040640) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325103) (lf 1035951066443415596) (lf 12819325103) (lf 12819325103)) (node (lf 123710025179345) (lf 666609718919331852) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 7010555475006696325162) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 837755296490553372) (lf 12013887651) (lf 12013887651)) (node (lf 15772262603) (lf 9371864826031473524794) (lf 15772262603) (lf 15772262603)) (node (lf 57731273498665) (lf 134705073340484) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187979) (lf 3342703) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 9372062967922403770396) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1638486) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144045712428351662) (lf 828750302298767380) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954848892909928580) (lf 13422878764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974287270038) (lf 1144039658134208552) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122060556288154) (lf 1026943867054456918) (lf 122060556288154) (lf 122060556288154)) (node (lf 2105589) (lf 999900283084193824) (lf 2105589) (lf 2105589))) (node (node (lf 8117414157133615939724) (lf 13691347020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744801) (lf 918836583665713204) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 134702523662358) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 972874282441408560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1035913683047710748) (lf 1368103) (lf 1368103)) (node (lf 121510062301387) (lf 9371954898024021098554) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030211084331) (lf 1103512766159634536) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 139277) (lf 3391869) (lf 139277) (lf 139277)) (node (lf 12819226791) (lf 426024) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 8634031101774372962380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 116553870114827) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276699) (lf 136347495333932) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1144042956669141078) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 7453277329477995986980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819112095) (lf 123154362794070) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 954875276826345524) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 909817292937314340) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391773) (lf 999910180299456586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 17717067780) (lf 3359063) (lf 17717067780) (lf 17717067780)) (node (lf 57727649128485) (lf 8265060165114212745244) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 8265096213702441074752) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690218) (lf 8559955859918876213260) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 936845490254913676) (lf 136348502523915) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12886352016) (lf 1116998268757737512) (lf 12886352016) (lf 12886352016)) (node (lf 103367511432038939215151174) (lf 9371972922318135263308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 6272613645666841002010) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 102263641784378) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956063) (lf 1008918473160097836) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862815) (lf 126459138850916) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249018081) (lf 8560081975002093977638) (lf 17249018081) (lf 17249018081))) (node (node (lf 87046201075363972919820304) (lf 1117015861950873696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468220762757849154) (lf 126450683002932) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1099008067021611172) (lf 1103512761730449446) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 1144050653854679160) (lf 2885984291) (lf 2885984291)) (node (lf 127557309112518) (lf 17046683700) (lf 127557309112518) (lf 127557309112518)) (node (lf 131407143526567) (lf 134703463465030) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8486529180390187106332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525584) (lf 1026932878649098316) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 110621361574202983892762670) (lf 972878683977744396) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801187861) (lf 9060401192) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 126450683002920) (lf 12819308695) (lf 12819308695)) (node (lf 16711950553) (lf 125358553464916) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 7969903251635556663322) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914386186381) (lf 13422878806) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866527) (lf 1035953265466703916) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345490593) (lf 765688910721662988) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293449) (lf 1044936280029069354) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 29139809902627) (lf 85767678689308) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634004080183119200394) (lf 8486457139288823463994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004648) (lf 1103500669249847366) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 112155286667304) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 15034024032) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 6493992585651732906004) (lf 974931) (lf 974931))) (node (node (lf 152837887868951) (lf 123151745122315) (lf 152837887868951) (lf 152837887868951)) (node (lf 1581241) (lf 1144042956669141032) (lf 1581241) (lf 1581241)) (node (lf 6510321741) (lf 1117015860944044118) (lf 6510321741) (lf 6510321741)) (node (lf 2007277) (lf 8560262115688654241824) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 12482723892) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 1103478676466827296) (lf 6913024067) (lf 6913024067)) (node (lf 3277077) (lf 999903583229689918) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368627277863) (lf 8633913981795782049820) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 121510062301325) (lf 128655343566906) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261609002) (lf 6051198665889813790732) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (node (lf 26941189365801) (lf 1008908577555300392) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974708232082422267924) (lf 1026932871938097228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795))) (node (node (lf 118759605059732) (lf 9328836660) (lf 118759605059732) (lf 118759605059732)) (node (lf 855787295844221082) (lf 1053944574500093996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001999) (lf 8486529217773582450784) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204310388959) (lf 8781442902787499622436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 1106006) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 13690830900) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1103512761596231716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178785) (lf 999917876880851032) (lf 3178785) (lf 3178785)))) (node (node (node (lf 221195) (lf 3277145) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 828747003226963980) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 85770967089180) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 136352864600104) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348821) (lf 9371999943915899535436) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 7453223280784909303834) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 1053944576715079738) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 1008922871206674476) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 136354743648356) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954589) (lf 15301640203) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511682) (lf 139646433148980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616103) (lf 1103492970789290026) (lf 61029942616103) (lf 61029942616103)) (lf 3391789)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 954848888546983964) (lf 6644097059) (lf 6644097059)) (node (lf 12175202411205714526218) (lf 864793388808405050) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 134705074077790) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 59926403915789) (lf 9371972895929856196636) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 1008922878186094676) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 7453376395475658784780) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981059645083369476) (lf 1105960) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16577405079) (lf 139646433148968) (lf 16577405079) (lf 16577405079)) (node (lf 14832787611) (lf 126458065109076) (lf 14832787611) (lf 14832787611)) (node (lf 9445854496202495295672) (lf 7674593220167616217120) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506840682645) (lf 128656283328618) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1144039658134208556) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 134699570200588) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 909828291610361904) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 10469343260) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688581) (lf 9371900854828492554298) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 1103509465611436106) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 360488) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 15436677222) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 7969786154746709934100) (lf 1007667) (lf 1007667))) (node (node (lf 10805764245) (lf 1138732) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 105557411659820) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 15301640278) (lf 6241755165) (lf 6241755165)) (node (lf 1941693) (lf 8560036937906308562980) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 1026937269984591883) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 1026926274868150324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1103473179177041956) (lf 15369789635) (lf 15369789635)) (node (lf 3293463) (lf 122058139484228) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 9150449837458353291292) (lf 15503581351) (lf 15503581351)) (node (lf 1062963875027697804) (lf 139650460008506) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407546245323) (lf 828743704692031500) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 109964048203816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 1144026463994560588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 8191102048734865047574) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 1138740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 1026926274868150316) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393488019486) (lf 9371972933313251541088) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1153061708850118878) (lf 999900283352629284) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1318945) (lf 136348770959446) (lf 1318945) (lf 1318945)) (node (lf 55531042021381) (lf 1026937269984591924) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 134702523793446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 1071978769453793374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 116558702215196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 8634085138372831739968) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 6493992581253686394892) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 1026906483658555403) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 1026932871938015272) (lf 1466515) (lf 1466515)) (node (lf 1549291054346977364) (lf 1026937269984608340) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130791) (lf 6494019610548032061466) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 1116994971229945914) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 1144030862041055276) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 139653412798566) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619))) (node (node (lf 12953329821) (lf 15435874315) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173379) (lf 1117015860944044084) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 134702523875376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 1053928081825529884) (lf 15235063971) (lf 15235063971)) (node (lf 13893214411) (lf 13423296570) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 1103490773108179006) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 11068532857727317475340) (lf 9150638988642703196188) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 1117009269243183188) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 6272586620770541846548) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10537312389) (lf 139647037456424) (lf 10537312389) (lf 10537312389)) (node (lf 16577454247) (lf 1117015860944044072) (lf 16577454247) (lf 16577454247)) (node (lf 14966939803) (lf 9371999948313946046548) (lf 14966939803) (lf 14966939803)) (node (lf 1007725) (lf 891813892027105312) (lf 1007725) (lf 1007725))) (node (node (lf 121506572181645) (lf 136352864723064) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 1144042956669141036) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005191840) (lf 1044912087619141644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211535) (lf 1044936280431722544) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3293511) (lf 106501) (lf 106501)) (node (lf 125355399856260) (lf 918820090991247388) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 8412724206189379584058) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 1103509466550960216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 112155286732840) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 17047289982) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 972878684514615316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942551) (lf 102263909990452) (lf 14563942551) (lf 14563942551)) (node (lf 11585104751532957843482) (lf 5771788332) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810589) (lf 1117019159478976598) (lf 1810589) (lf 1810589)) (node (lf 69826438225983) (lf 8191120070829955956772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 14228217940) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 116561655005236) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 134702523777060) (lf 15772442819) (lf 15772442819)) (node (lf 3244315) (lf 972886383511928902) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 1008916278163537948) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 8633995066380284166208) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 7453151215494289850380) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 12886352046) (lf 1008911876090232872) (lf 12886352046) (lf 12886352046)) (node (lf 52232775720983) (lf 123158993305676) (lf 52232775720983) (lf 52232775720983)) (node (lf 958517) (lf 8191246163922941165590) (lf 958517) (lf 958517))) (node (node (lf 102815008792731) (lf 109963646132282) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 112163608428588) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 9371999954911015813216) (lf 15101321423) (lf 15101321423)) (node (lf 1148553160883421374) (lf 828755801064947750) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53330676293661) (lf 1053965465221333003) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565911115702276) (lf 1117009263874179124) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1099008067021611234) (lf 1103492970520854566) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3309863) (lf 8191327255104513048646) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 1026906483659030556) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 9150611986836148224064) (lf 14966972619) (lf 14966972619)) (node (lf 15906726093) (lf 7010528436916257636364) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161207443) (lf 10470121500) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 1008922871206674472) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709622493385) (lf 1144030862041071700) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023655) (lf 7453277323980437848090) (lf 2023655) (lf 2023655))) (node (node (lf 10478164982626875817996) (lf 105562176667712) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575583) (lf 704556) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517664) (lf 9372063010803357253738) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 8560145025396877279270) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 15704342539) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177416278150) (lf 1117018059967332404) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608643239) (lf 1103490772168654896) (lf 128108608643239) (lf 128108608643239)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 17046757502) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668971721) (lf 1117021358502264884) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805324288167) (lf 1103509463866605616) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 8634085118581622439964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 139650862661696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 101164465553420) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190509587) (lf 13422878760) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416606375) (lf 1144030862041055272) (lf 12416606375) (lf 12416606375)) (node (lf 16711885013) (lf 9371954912317672259668) (lf 16711885013) (lf 16711885013)) (node (lf 1693419988264583256) (lf 999900282681540634) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638235) (lf 1116998269764829248) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325087) (lf 1053965465221333036) (lf 12819325087) (lf 12819325087)) (node (lf 123710025179297) (lf 1103472078054785036) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211529) (lf 7969786166841337839658) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 109961632120860) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 954865381355978810) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 134705744511044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 3490021416) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322158224) (lf 136352864600150) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9372022478413690945710) (lf 7453205263087864905748) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 112155286667275) (lf 1237015) (lf 1237015)) (node (lf 1107986675349635222) (lf 15435874344) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 120960373571738) (lf 1035951066443415638) (lf 120960373571738) (lf 120960373571738)) (node (lf 2105581) (lf 1071957877122252832) (lf 2105581) (lf 2105581))) (node (node (lf 8117414155484147122316) (lf 1117004867103031372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171377) (lf 102260353220660) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 1103509462121775126) (lf 6913040483) (lf 6913040483)) (node (lf 3178773) (lf 8560262124484747264048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 1324083581899038754) (lf 10469408796) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 130306155323595) (lf 8634103149472806371386) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564976683) (lf 5534689831825006821388) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 136347495333928) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 116561923440716) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 8191327227616722354196) (lf 2023651) (lf 2023651))) (node (node (lf 14564139169) (lf 116557561364532) (lf 14564139169) (lf 14564139169)) (node (lf 105015911211163) (lf 139646432870444) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 16643981398) (lf 14832803997) (lf 14832803997)) (node (lf 141304358953183) (lf 7969786163542802956324) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14966595743) (lf 123154631229526) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1008918473160097844) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 1103500666968145956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440925) (lf 1044946176573243466) (lf 3440925) (lf 3440925)))) (node (node (node (lf 17717067792) (lf 3408215) (lf 17717067792) (lf 17717067792)) (node (lf 7046766629) (lf 8412634117704157593628) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 8412670166292385923136) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458493610) (lf 8781316788803793485836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 85770966990876) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 116561655005224) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 126457528238156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 7453205266386399789082) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 102263910219834) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 13690830892) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587343) (lf 128658162139236) (lf 17114587343) (lf 17114587343)) (node (lf 17249018049) (lf 8781442903887011250214) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625756967207516225552) (lf 1117015862219309152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1468229558850871362) (lf 128649974693940) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892455) (lf 1103478677137915946) (lf 1892455) (lf 1892455)) (lf 3195179)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 3422855203) (lf 85764860084252) (lf 3422855203) (lf 3422855203)) (node (lf 127557845983430) (lf 1144050653250650164) (lf 127557845983430) (lf 127557845983430)) (node (lf 127008828350631) (lf 134704134553680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403964965) (lf 8634103132980131954716) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791076880) (lf 13691846732) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140203773485287) (lf 999900281742016524) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801122309) (lf 5771689995) (lf 46732801122309) (lf 46732801122309)) (node (lf 16577454265) (lf 128649974693928) (lf 16577454265) (lf 16577454265)) (node (lf 16711885001) (lf 9150611997831264501844) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 8191264180520473935898) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572230797) (lf 123158724870155) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 1053967664244621356) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1103478675124649996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1008892084880769052) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 8634031091878768312378) (lf 1679437) (lf 1679437)) (node (lf 1621361843598311464) (lf 1103503967784779846) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1302667) (lf 3252619) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 116553870049320) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1035953272043389028) (lf 5839151123) (lf 5839151123)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 1252047977422446610) (lf 125351036813323) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16711688377) (lf 16643981352) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1144037459110920278) (lf 6510321693) (lf 6510321693)) (node (lf 2007261) (lf 6494001601647080685604) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 1008922871206674443) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 1144016568389681204) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024035) (lf 134702523744288) (lf 6913024035) (lf 6913024035)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368627269666) (lf 102265050841116) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130306155323533) (lf 9150639005135377612858) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 6124985642184786214924) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (node (lf 35737416622125) (lf 1053944574500093992) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 1053954470104973388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 6493992586751244533782) (lf 1859763) (lf 1859763))) (node (node (lf 118759605141654) (lf 126452897726516) (lf 118759605141654) (lf 118759605141654)) (node (lf 855787295844155546) (lf 12482723884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701911) (lf 8634103170363527299168) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310388927) (lf 891813892295540772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819095703) (lf 704523) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064261315) (lf 1144026463994478644) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 107598678076773038304280644) (lf 1103475378334548006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 1044953873154637912) (lf 3211553) (lf 3211553)))) (node (node (node (lf 352267) (lf 3342681) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 9371864809538799108124) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1008911876090413120) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 7453178237092054122508) (lf 7315742821) (lf 7315742821))) (node (node (lf 5570224147) (lf 109961631989771) (lf 5570224147) (lf 5570224147)) (node (lf 3959840787) (lf 954875276826345512) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 136353133035596) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 6272640667264605274138) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 12483354682) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 1026937269984591916) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690051161) (lf 139653278580836) (lf 53332690051161) (lf 53332690051161)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 12953329823) (lf 15301959780) (lf 12953329823) (lf 12953329823)) (node (lf 113812943986883) (lf 1026943867054456884) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 1103503965905731626) (lf 57731273252903) (lf 57731273252903)) (lf 3440941)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 85767678656540) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8265006138411358617658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 134705745166440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 126454307012636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573321) (lf 1026937276695609428) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485231) (lf 8191264172823892541452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 327691) (lf 10537312403) (lf 10537312403)) (node (lf 12819259559) (lf 1026943867054456872) (lf 12819259559) (lf 12819259559)) (node (lf 14832722075) (lf 9371981933915436531796) (lf 14832722075) (lf 14832722075)) (node (lf 1040507) (lf 8191102054232423186464) (lf 1040507) (lf 1040507))) (node (node (lf 103914654638221) (lf 1638535) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 15435874348) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345375905) (lf 909804098797781004) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260685) (lf 936849889374634032) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1144000075715149852) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1008908577555529786) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 1103509466014089296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 136347495268392) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 15705112682) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 855785094202769428) (lf 811091) (lf 811091))) (node (node (lf 12416376981) (lf 139647037456428) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 13422198828) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 1117018059967332438) (lf 1843421) (lf 1843421)) (node (lf 1810621) (lf 6494019616045590200356) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 1035944471588290644) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 12885426228) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 1103475378200330276) (lf 15369789603) (lf 15369789603)) (node (lf 3326231) (lf 127555697705028) (lf 3326231) (lf 3326231)))) (node (node (node (lf 90169886736517) (lf 3260753) (lf 90169886736517) (lf 90169886736517)) (node (lf 1035923583015338118) (lf 918844285615964188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 9372062984415078187066) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407546245291) (lf 7010429357724455305228) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 918839882200645672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364884) (lf 8412724216084984234060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991349) (lf 828759098526138390) (lf 991349) (lf 991349))) (node (node (lf 10404098780955983101962) (lf 136348502523956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685107357) (lf 1053947873035026476) (lf 12685107357) (lf 12685107357)) (node (lf 12913288357932668928030) (lf 8634112177562782056544) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1153061708850118846) (lf 1044936279626416164) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 35736342749213) (lf 139647037456470) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953868503918561476612) (lf 1035944469373550644) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 107598678076773038304034852) (lf 101166210834470) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211559) (lf 1071984267011932264) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1400971) (lf 3375457) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 123158187999296) (lf 14966989007) (lf 14966989007)) (node (lf 7315693613) (lf 7010501415318493364236) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 1053928081825431563) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 13690830888) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510676) (lf 1035944469373567060) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2040055) (lf 828755800259641370) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521685) (lf 1144016568994218042) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405471) (lf 123151745466412) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332555800609) (lf 9372063008604333998182) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260675) (lf 1044936279760633894) (lf 3260675) (lf 3260675))) (node (node (lf 15100813469) (lf 1117019160485757030) (lf 15100813469) (lf 15100813469)) (node (lf 927851487757353094) (lf 1144037459110920244) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214782563847118798886) (lf 101166881923120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 10469310492) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 8412634134196832010298) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 1103509464806129726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 3260783) (lf 647199) (lf 647199)) (node (lf 11068532859376786243596) (lf 9371999917527620468764) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085524113) (lf 1144030867007455316) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696983726) (lf 7453178241490100633620) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295474325) (lf 139646432772107) (lf 14295474325) (lf 14295474325)) (node (lf 16577454231) (lf 1144037459110920232) (lf 16577454231) (lf 16577454231)) (node (lf 14161633435) (lf 136353669906516) (lf 14161633435) (lf 14161633435)) (node (lf 1007709) (lf 909828290536620064) (lf 1007709) (lf 1007709))) (node (node (lf 6936696433977169445004) (lf 139651399606398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 16643981356) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 1103478675661520916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244303) (lf 1071957878195994672) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3342663) (lf 172037) (lf 172037)) (node (lf 125355399856260) (lf 954848888547082268) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 8486511182484352008250) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355080093896) (lf 1044953869060997208) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 116553870114856) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 8265096220299510841420) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 999900282278887444) (lf 2023669) (lf 2023669))) (node (node (lf 14564139159) (lf 13422878772) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 123151745187884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 1144040757645852758) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 828759099465662500) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 13422477364) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 134701180813348) (lf 15772442787) (lf 15772442787)) (node (lf 3277083) (lf 999907981276201030) (lf 3277083) (lf 3277083)))) (node (node (node (lf 145138219352068) (lf 3424597) (lf 145138219352068) (lf 145138219352068)) (node (lf 57727649128487) (lf 1026930676673052700) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 112163071557696) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 7674512144379207122956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 85770966892555) (lf 11879587985) (lf 11879587985)) (node (lf 11879694480) (lf 1026926274868150312) (lf 11879694480) (lf 11879694480)) (node (lf 48934106488855) (lf 9150593979034708475980) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 8781541974282720559126) (lf 2040053) (lf 2040053))) (node (node (lf 10671595675) (lf 918836587893719098) (lf 10671595675) (lf 10671595675)) (node (lf 35738356244527) (lf 116561655005228) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114603743) (lf 136354475212896) (lf 17114603743) (lf 17114603743)) (node (lf 17249067257) (lf 828759099599880230) (lf 17249067257) (lf 17249067257))) (node (node (lf 53330676293649) (lf 15033491552) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 1144030862041055284) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1103500667102363686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326247) (lf 8781623065464292442182) (lf 3326247) (lf 3326247)))) (node (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199679471754) (lf 1035913683047989276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 126456722931776) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 1116978478555529244) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 1026937269984591912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930389) (lf 8412724220483030745172) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 7969786158045244817434) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 1008911876090232843) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 136347495612460) (lf 17114341567) (lf 17114341567)) (node (lf 12986944727638820388896) (lf 139654620758136) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251))) (node (node (lf 12953329809) (lf 15704612970) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1144039658134208564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 1103496269726875696) (lf 135805726957799) (lf 135805726957799)) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 17046683659) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045382) (lf 1144042956669141044) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 128108608413863) (lf 1103512762401538096) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 3539301) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 954875284611039308) (lf 1712209) (lf 1712209)) (node (lf 13503584176538449985582) (lf 891813890684928012) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801122323) (lf 116557292929064) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416606359) (lf 123151745466408) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930377) (lf 8486529211176512684116) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988130267224) (lf 7453340374375221149722) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 86322065875085) (lf 1144019867529101376) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325179) (lf 15033172012) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 747674512212148236) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227913) (lf 972878685991010346) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 918820090991181852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 8265096210403906191418) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738601) (lf 134706147213380) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 102258474057768) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229187940496) (lf 139651399532630) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007735) (lf 8191075026037589147668) (lf 1007735) (lf 1007735))) (node (node (lf 152834129715218) (lf 116553870049291) (lf 152834129715218) (lf 152834129715218)) (node (lf 1107989974287171734) (lf 15704342568) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810525) (lf 1053965465221333078) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 8191246169420499304480) (lf 2105565) (lf 2105565))) (node (node (lf 8117414157133615890572) (lf 116557292945492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557105825) (lf 1026922976333217844) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 1103509462390210586) (lf 7181475939) (lf 7181475939)) (node (lf 3195157) (lf 104465953226814) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794660253730) (lf 1144000075715215388) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 114912724082829) (lf 125356808634426) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 139646432870440) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 9150539935839179931724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 8560262109091584475156) (lf 2023635) (lf 2023635))) (node (node (lf 101165808402580) (lf 9060401204) (lf 101165808402580) (lf 101165808402580)) (node (lf 102816351084699) (lf 864793387331960876) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 17046683734) (lf 14832738461) (lf 14832738461)) (node (lf 141304358887647) (lf 8191147092427720228900) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671579287) (lf 125351037157387) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1026932871938015284) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 1103503965503078436) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490077) (lf 999913478834339920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 7046832169) (lf 8633995046589074866204) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 8634031095177303195712) (lf 6375989323) (lf 6375989323)) (node (lf 1062978719843958954) (lf 7453160222693544607756) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 85770967023644) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 13422477352) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 128656551526476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 6272631660065350516762) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1008908580172857402) (lf 12550627475) (lf 12550627475)) (node (lf 11732417495893935505438) (lf 1144026463994478636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 17114587295) (lf 9150639028225121796196) (lf 17114587295) (lf 17114587295)) (node (lf 17248821441) (lf 855785095410728998) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805829789) (lf 1035953267949748324) (lf 10805829789) (lf 10805829789)) (node (lf 1468229559387742274) (lf 704564) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 57731273482311) (lf 134701583466538) (lf 57731273482311) (lf 57731273482311)) (lf 3260715)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 837755296490520604) (lf 2886000675) (lf 2886000675)) (node (lf 127557846040777) (lf 7527136375461634375738) (lf 127557846040777) (lf 127557846040777)) (node (lf 135805726941383) (lf 134704671424600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918820095555379338) (lf 3342697) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 26941055082509) (lf 125354795368476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060496) (lf 1144026468960944204) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 131407411994831) (lf 1044936278015803404) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 123151745089547) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416508055) (lf 704552) (lf 12416508055) (lf 12416508055)) (node (lf 1117015867454554312) (lf 9371972926716181774420) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9445854497302812229816) (lf 8560199061995336056858) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88521223348365) (lf 125357748445284) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 15301640236) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 792710508485935116) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 101166881472560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 1035913683047645212) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 116560715481146) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 1103509465343000646) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433739) (lf 3375481) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 123151745122344) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 15302459492) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 8191102047635353419796) (lf 1007715) (lf 1007715))) (node (node (lf 1237139) (lf 1105964) (lf 1237139) (lf 1237139)) (node (lf 2039993) (lf 17046683688) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 1035953265466703958) (lf 6241820749) (lf 6241820749)) (node (lf 2007229) (lf 828753601907441700) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 1008922874092453972) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 954868679756480564) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 134700912377888) (lf 15504023779) (lf 15504023779)) (node (lf 3227927) (lf 108863999754308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 7527136358968959959068) (lf 11745419427) (lf 11745419427)) (node (lf 1062970472298815690) (lf 9371999934020294885434) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 109412288167125515646877738) (lf 6272559594774731063308) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 663569) (lf 3359103) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 12482723880) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237781) (lf 13690912844) (lf 121510599237781) (lf 121510599237781)) (node (lf 1728691) (lf 828752501456273430) (lf 1728691) (lf 1728691))) (node (node (lf 118759605141652) (lf 1105972) (lf 118759605141652) (lf 118759605141652)) (node (lf 846779546229620890) (lf 1144016568389681196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001951) (lf 125359358771296) (lf 53332690001951) (lf 53332690001951)) (node (lf 140204310257855) (lf 936849888569327652) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579351) (lf 1138774) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 116554004594740) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 1103478676869480486) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 1071975470918910040) (lf 3244321) (lf 3244321)))) (node (node (node (lf 614411) (lf 3244383) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 12885606464) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 6272613637970259607564) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 954848892238331932) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 112155958018088) (lf 1532083) (lf 1532083)) (node (lf 66526963769431) (lf 139651667968076) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 828753601236353050) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 12482723851) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070832476190) (lf 1053958868151468076) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690018385) (lf 128658296356966) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 936849888703545382) (lf 3195139) (lf 3195139))) (node (node (lf 15100813471) (lf 1144039658738401380) (lf 15100813471) (lf 15100813471)) (node (lf 127007083520195) (lf 1053965465221333044) (lf 127007083520195) (lf 127007083520195)) (node (lf 56631493189671) (lf 1103509463463952426) (lf 56631493189671) (lf 56631493189671)) (lf 3457325)))) (node (node (node (node (lf 9518817198302440800260) (lf 3211583) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11476967587) (lf 1008892084880736284) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094859710474) (lf 105565599039546) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9076870068535266394310) (lf 134706147819630) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (node (lf 11068532859376786292772) (lf 9371981903129110954012) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085556937) (lf 1053958874459881556) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 8560262104693537964044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 1138728) (lf 14295408787) (lf 14295408787)) (node (lf 12819259543) (lf 1053965465221333032) (lf 12819259543) (lf 12819259543)) (node (lf 14967005387) (lf 128657088397396) (lf 14967005387) (lf 14967005387)) (node (lf 1007723) (lf 828759099197227040) (lf 1007723) (lf 1007723))) (node (node (lf 121506840682637) (lf 1638411) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028272) (lf 15704342572) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 972854493581082636) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11074289796) (lf 837755296490618908) (lf 11074289796) (lf 11074289796)) (node (lf 59928820162629) (lf 1026922976333447226) (lf 59928820162629) (lf 59928820162629)) (node (lf 136355080093924) (lf 1103512764549021776) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 139646432804904) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1117021363871088746) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 101165002424340) (lf 811059) (lf 811059))) (node (node (lf 14563860629) (lf 139646432804875) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957909034) (lf 112155286732844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810645) (lf 1144039658134208598) (lf 1810645) (lf 1810645)) (node (lf 1153055660864929980) (lf 7010528450110397169700) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6375596059) (lf 1053958870097805396) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 1116998268757737524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772475619) (lf 1103478676735262756) (lf 15772475619) (lf 15772475619)) (node (lf 3162395) (lf 130854232637508) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 954873082634993692) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 13423345728) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900137643) (lf 666609715228344332) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 954868679756480552) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269854716052) (lf 8486511192379956658252) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 958565) (lf 972878684648833046) (lf 958565) (lf 958565))) (node (node (lf 10404224882845128286218) (lf 139647037456436) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12953559197) (lf 12885426220) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 126458870415456) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153061708849987774) (lf 1071957877390688292) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 35736342732817) (lf 139646433148939) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953940561512599404548) (lf 1053958868151468084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108474425509) (lf 134701315031078) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227943) (lf 8560262132181328658494) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1663115) (lf 3408225) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 9371900838335818137628) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 9371954901322555981888) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 828753600296828940) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 10470088732) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1144026463994478632) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297302) (lf 14227783764) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17114783975) (lf 7453250302382673575962) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521677) (lf 1144016568389681163) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200686117051) (lf 125351037157420) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332287299617) (lf 136355146301546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 1144040758250029158) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 1035953265466703924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777123) (lf 1103486374122078256) (lf 131407277777123) (lf 131407277777123)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1144000075715117084) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 8633995063081749282874) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 134704133701700) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 136349911810076) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 125357748158550) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1076488969238724782) (lf 8781343814799604269076) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408773) (lf 3490021387) (lf 14295408773) (lf 14295408773)) (node (lf 855785096216887446) (lf 15301640232) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122060556353738) (lf 139652204838996) (lf 122060556353738) (lf 122060556353738)) (node (lf 893021) (lf 936849888300892192) (lf 893021) (lf 893021))) (node (node (lf 8117288054694580748428) (lf 112159514869836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 17046683692) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397715736690848) (lf 1103509461987557396) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3260687) (lf 7969849220534656024624) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3162443) (lf 303109) (lf 303109)) (node (lf 125355399856260) (lf 1008892084880834588) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 123157785346106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355080077512) (lf 1103512765085892696) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 5771788328) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 8412670172889455689804) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007267) (lf 1071957876316946452) (lf 2007267) (lf 2007267))) (node (node (lf 12416458901) (lf 13422198795) (lf 12416458901) (lf 12416458901)) (node (lf 105016045559979) (lf 128649974415404) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 15704342614) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 7010555471708161441828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829787) (lf 1117009265149542484) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1638452) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069)) (node (lf 3293467) (lf 1071965575314260038) (lf 3293467) (lf 3293467)))) (node (node (node (lf 17716871172) (lf 3490133) (lf 17716871172) (lf 17716871172)) (node (lf 7046766631) (lf 13423050780) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 7969660049559096819724) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 9060024331) (lf 14027071633) (lf 14027071633)) (node (lf 105564995960976) (lf 1053947873035026472) (lf 105564995960976) (lf 105564995960976)) (node (lf 47834326425623) (lf 9371954907919625748556) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 8191327228716233981974) (lf 2007269) (lf 2007269))) (node (node (lf 102814874558611) (lf 954865384644313146) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956091) (lf 1638444) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321375) (lf 139653010145376) (lf 15101321375) (lf 15101321375)) (node (lf 17249067233) (lf 7010555472807673069606) (lf 17249067233) (lf 17249067233))) (node (node (lf 10625612834976808796176) (lf 15033171979) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 123151745466420) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099005867797004452) (lf 1103503965637296166) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408169) (lf 8560262138778398425162) (lf 3408169) (lf 3408169)))) (node (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981793255562) (lf 10469687324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972615) (lf 128655746220096) (lf 14966972615) (lf 14966972615)) (node (lf 130307833233612) (lf 828759097855049740) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 14161240211) (lf 1144000076319801372) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 1053958868151468072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272277) (lf 8486511196778003169364) (lf 15101272277) (lf 15101272277)) (node (lf 66528440295513) (lf 891813891624452122) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10478164982626875768844) (lf 12886007872) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200686117039) (lf 139646433148972) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025212113) (lf 666609718516678668) (lf 123710025212113) (lf 123710025212113)) (node (lf 3514795) (lf 8560262118987189125158) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 16644104312) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013063) (lf 15435874356) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777095) (lf 1103500667773452336) (lf 131407277777095) (lf 131407277777095)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 17046790270) (lf 2617548835) (lf 2617548835)) (node (lf 118761216090310) (lf 16643981364) (lf 118761216090310) (lf 118761216090310)) (node (lf 131407143526599) (lf 16443179076) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 702640716170477700) (lf 3359079) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 1008918480139583564) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503584176538181550126) (lf 909828289194442764) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29139004465157) (lf 116553870016523) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819308711) (lf 125351037157416) (lf 12819308711) (lf 12819308711)) (node (lf 15101272265) (lf 8634103163766457532500) (lf 15101272265) (lf 15101272265)) (node (lf 136904835801273) (lf 7453376403172240179226) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914386186389) (lf 116561655005195) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866543) (lf 1144037459110920236) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 1103475376589717516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260681) (lf 999900283755282474) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 954848888547016732) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 8412670162993851039802) (lf 15772246211) (lf 15772246211)) (node (lf 1621353597059760168) (lf 1103496271203270726) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 105557411594280) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1053965471529648224) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8781370836397368541204) (lf 974947) (lf 974947))) (node (node (lf 1252047977422446610) (lf 5771722763) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1107989973884518550) (lf 1117021358502264872) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321749) (lf 15033172054) (lf 6510321749) (lf 6510321749)) (node (lf 2105533) (lf 8191327234213792120864) (lf 2105533) (lf 2105533))) (node (node (lf 1302559) (lf 116557561380948) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1053944574500094004) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 1103472079396962336) (lf 7181492323) (lf 7181492323)) (node (lf 3227925) (lf 972881985465417790) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368224616482) (lf 8412553052910864777244) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130305886871693) (lf 126456320278586) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261609034) (lf 5903624713299868942348) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 954865381221548072) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 9371900864724097204300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 6272586621870053474326) (lf 2023603) (lf 2023603))) (node (node (lf 118757994446996) (lf 5771788299) (lf 118757994446996) (lf 118757994446996)) (node (lf 855787295844221098) (lf 918836583665713196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 1144050653250650198) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 8560081973902582349860) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819095707) (lf 125353654517846) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1053954470104891444) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1103509463061299236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522845) (lf 1044949475108126800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 10920940892388331929636) (lf 112160655638556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 116561118134336) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 6272586616372495335436) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 85764859985931) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 1638440) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 9150639015030982262860) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 6493992588950267789338) (lf 8121147479) (lf 8121147479))) (node (node (lf 6862900449933387776138) (lf 1035930177937129530) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732696719620923932718) (lf 116554004594732) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1144037465621381278) (lf 9371999957110039068772) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1157564758855778496) (lf 101166210383910) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 106113677910173) (lf 15301927012) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468229559387799623) (lf 136347495612468) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 61029942616135) (lf 1103490771766001706) (lf 61029942616135) (lf 61029942616135)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 918820090991149084) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 7822284280641524072506) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 118759604838488) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918820095354028164) (lf 3359083) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926672416781) (lf 9150611967044938924060) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858317001) (lf 116561655021652) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407411994799) (lf 1071957875780075532) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 128652189450280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16577405095) (lf 136347495612456) (lf 16577405095) (lf 16577405095)) (node (lf 14967087259) (lf 8634112170965712289876) (lf 14967087259) (lf 14967087259)) (node (lf 9187586568371679461560) (lf 828753601639006240) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914654638229) (lf 126457260073062) (lf 103914654638229) (lf 103914654638229)) (node (lf 9371810785588751483038) (lf 1117018059967332396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345441489) (lf 101164466003980) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 29139809902597) (lf 1053928081825562652) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921869) (lf 9150539925943575281722) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608659657) (lf 1103512763877933126) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695883) (lf 3408249) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 125351036813352) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1117018065336205412) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 828759098391920660) (lf 1007699) (lf 1007699))) (node (node (lf 1302679) (lf 360459) (lf 1302679) (lf 1302679)) (node (lf 16711688377) (lf 102258474123308) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 1053967664244621398) (lf 6241820701) (lf 6241820701)) (node (lf 1941725) (lf 7969741127546529169444) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 1026937272333533268) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1008911876090232884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772459235) (lf 1103509462792863776) (lf 15772459235) (lf 15772459235)) (node (lf 3277079) (lf 118759604551748) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 7822284264148849655836) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989769868) (lf 136351925076026) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 109412288176132714901618730) (lf 6493920523659648335884) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1116994970222805032) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269854716114) (lf 1117004865827684428) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1108019663920054450) (lf 828753600967917590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269787) (lf 425995) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 918839882200645676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701855) (lf 9150612004428334268512) (lf 69825498701855) (lf 69825498701855)) (node (lf 140203773386943) (lf 972878685588357156) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966841503) (lf 136348502523990) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1008922871206674484) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 101166210785318) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277089) (lf 1044957171689521246) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8412724209487914467392) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 7453205258689818394636) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403094675) (lf 85770967367708) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1008918473160097832) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 1008922871206690900) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114800375) (lf 7453232287984164061210) (lf 17114800375) (lf 17114800375))) (node (node (lf 15944730714125) (lf 12483387450) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575611) (lf 14227767340) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 136354877866086) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227907) (lf 972878685722574886) (lf 3227907) (lf 3227907))) (node (node (lf 10805813393) (lf 15436144742) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 15033172020) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 1103512761998884906) (lf 61029808136231) (lf 61029808136231)) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1026906483658653724) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 9150449853951027707962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266394278) (lf 134702925643838) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253963) (lf 3162479) (lf 253963) (lf 253963)) (node (lf 11068532859376786292748) (lf 128653330300956) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724066449) (lf 14228717652) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452463) (lf 8191029990041315360788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525670547) (lf 136348502523944) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819161239) (lf 15033172008) (lf 12819161239) (lf 12819161239)) (node (lf 14967005339) (lf 9150639019429028773972) (lf 14967005339) (lf 14967005339)) (node (lf 1007675) (lf 101165807730720) (lf 1007675) (lf 1007675))) (node (node (lf 103914386137229) (lf 1638539) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1117021358502264876) (lf 175926223028256) (lf 175926223028256)) (node (lf 8302034753247350751392) (lf 1103509461450686476) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162383) (lf 999900284157935664) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 15302172834) (lf 109961632186396) (lf 15302172834) (lf 15302172834)) (node (lf 44535388872717) (lf 12482953274) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 999917872384557144) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 105557411659816) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 16644636792) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 936849887495585812) (lf 679987) (lf 679987))) (node (node (lf 12416458903) (lf 102263641554996) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909018) (lf 116553870114860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810637) (lf 15435874390) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 7453250307880231714852) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 14227767307) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1144019866924613684) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 792723702625468452) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 909835988728627270) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 109961632464924) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472298815628) (lf 7822338327135587500096) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 131407411962059) (lf 7305577262904345001996) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 105558888153128) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 8634085144969901506636) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 999900282413105174) (lf 958549) (lf 958549))) (node (node (lf 10404224882845061103626) (lf 139646432870411) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565801365660) (lf 1116998268757737516) (lf 105565801365660) (lf 105565801365660)) (node (lf 12913288357382309134366) (lf 128657893703776) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 1153061708313116862) (lf 8191327236412815376420) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53328528777233) (lf 1026943867054456843) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940565910645915652) (lf 14227767348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 1103490771497566246) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 1044953867785797700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1008892084881113116) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 125357211287616) (lf 13893198023) (lf 13893198023)) (node (lf 15906726117) (lf 828755799320117260) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 10469212171) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 116554004594728) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956297300) (lf 1117009263874195540) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2089207) (lf 828759098794573850) (lf 2089207) (lf 2089207))) (node (node (lf 10478164982626875818004) (lf 109964048203787) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575599) (lf 128649974693932) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 139653681234026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 15704580202) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035937878814244998) (lf 15301640244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608643271) (lf 134701986119728) (lf 128108608643271) (lf 128108608643271)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 85765396987932) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 112162668904506) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 134704670638148) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105864873607178) (lf 3309935) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 139648446742556) (lf 3288719403) (lf 3288719403)) (node (lf 941365585509941392) (lf 128656283091030) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1144045712696787118) (lf 6272613642368306118676) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117108525670533) (lf 102258474057739) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287270054) (lf 1117018059967332392) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122060556353690) (lf 9372062998708729348180) (lf 122060556353690) (lf 122060556353690)) (node (lf 1711434936395595868) (lf 972878685319921696) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8117414157133615939732) (lf 13690830859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 1144050653250650156) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746396616225063072) (lf 1103478675795738646) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293455) (lf 8560145030894435418160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3195211) (lf 565253) (lf 565253)) (node (lf 15302172804) (lf 1026906483658752028) (lf 15302172804) (lf 15302172804)) (node (lf 100344827939109294114897932) (lf 9150593969139103825978) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 1103509466953613406) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 123151745187880) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 8486457149184428113996) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007251) (lf 8191246162823429537812) (lf 2007251) (lf 2007251))) (node (node (lf 14563942549) (lf 116557292929076) (lf 14563942549) (lf 14563942549)) (node (lf 105015911276715) (lf 426028) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 1117021358502264918) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 7305703376888051138596) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829783) (lf 1144030862645379156) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 139651399532596) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 1103492970386636836) (lf 57731139264549) (lf 57731139264549)) (node (lf 3326235) (lf 972888582535184458) (lf 3326235) (lf 3326235)))) (node (node (node (lf 145138219352068) (lf 3539285) (lf 145138219352068) (lf 145138219352068)) (node (lf 3288670245) (lf 7822338307344378200092) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 954868679890862144) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690250) (lf 8191020978444014092300) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 102263641554955) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 12885426216) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 125358016593996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 8781623039076013375510) (lf 2007253) (lf 2007253))) (node (node (lf 10537361555) (lf 954865384912748602) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956079) (lf 954875276826345516) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 9372063005305799114848) (lf 140202833862863) (lf 140202833862863)) (node (lf 17249067201) (lf 7969786164642314584102) (lf 17249067201) (lf 17249067201))) (node (node (lf 10625756950164884652048) (lf 15033524320) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687948871) (lf 125351037157428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260004) (lf 1103509463195516966) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457321))) (node (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064422538) (lf 1116978477548617756) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16040714439) (lf 9150639008433912496192) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3489988619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 14227767336) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136903762026697) (lf 123159530176596) (lf 136903762026697) (lf 136903762026697)) (node (lf 13872496543863466164312) (lf 909828290133966874) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88521223397525) (lf 12885426187) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117023) (lf 1026943867054456876) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025212065) (lf 1103463281961631756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3383707) (lf 828759099868315690) (lf 3383707) (lf 3383707))) (node (node (lf 15101075617) (lf 16643981323) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035271) (lf 1144040757645852724) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 972874284790382640) (lf 131407277777063) (lf 131407277777063)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p35286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f463e8807ea2b70ae416f47a9913a1ea28acc1f1076d418e035812a8f2f027c8318796a23b038c88e515790621e028aac06d0eee44ba8a9c05707fe18141fc51518856127a872d0e503c5453e1df9122a1070a9c841514d81be20d28a5c42b09414526419883f917a20fa41ac073056602f22abc7390aad1e6e04f87970f3622ec4558781106a451e02e9145800e0f828a1c0d7227d45065918b250d022cb289fc057056a02f2866c1b300d2433289ec0a9227702ec16d51398b7a08e289bc03900fd44d61938137063d1e7e04f879f226721c444f8686a26302a416f511f8196118c88f512f88b60efc1f1512d858a1a7a895c2bf0d3d44a6854805e8f431e8404f512781da0482892c0a5016e0b6a891c645082d44868548850a23f099485f511d89be04aa88dc797013d4466199836ca22f42141225115816e1a7a453c8c3114e1ae2889c359064d44461fe84a2a21f095c886c03d00b5442e83e8062a213032412c82a10fb1441e01f805ca20b0e4c16a51038ae2122a848c1a7014a02dc39c836b07220b7a3ecd0b110e21f64121800f000a4242858c7890f6242c2880c73906d5206644e8818a1ff1eb43dc482d915620b241dc81d107543f61ce82de8f7b206c43887bc8fa31f4404f50fb809e43e610a82348f331e6404f50f7a1be0e6287ac0d705ad43ce86281dca193014486450f1818201ec02e90efa1521e42876c0e9024909b6035826ca1b31b4c86c50eb859e0e62870c0db074e4382874c35d0729439e468880b9186202a872c7ad0f99438e06d82de8f2b215c40e8794a1c30ad416f4a4180de035c52050df9162208a86ec70121b71c7c45788c311811f7e45187de8efb1df442e44a5894a15e286cc6e30e0122c645988b0a1af1e7c04f50d590ce21ec46b485991862162869c6d905ca0bea39fc6eb0a961cfa868c2e505f1433e23a869e919b233c46690668f4b1e9445e8782a19b03a409550cb88ea02f2864c213046941ee05280ab20f5426636c9098a18702a434f509985ca430a3f1c09f21321f8a3f0c8bb0fc1431e10685ef04951f5645587d4a18b1f34854c8ab0f0904ae04f90a90255430e17c9051066d20264678808a17b1b6417c90650e011fd63f187f505a51e3e45e878ea0ff41fc169477f8efe1cfa544c6d30efe419a520c04f010d1dc604f879b0ee21f5412447d18f2e22ec3c64779945a29041198a888eef20ec04f87790f411dae3e887d90ed61ddc3c08839217943063cd809ea17f027c3cb879b0ed61dc43c08835217b429c02f50bb877642e604f83e30f3642de4558834a16b083412250b3877e137c1f450b180b6000c09247f5917a1fd2857c075215b11bc05e50aba152027a3bac775013d1eb645587aca1531eb4455879a8eeb1dd43ce47f98eee1fe2853c00707c5429602782348f5722ec3d550a384622cfa850c03d0192427e02d907d813e41f43c047bb913a1eea3d7c8310f911dd63ba87af0249423684687d0a13b06c4092509b91761f423dbc8bd0f6d20c645d8830a13322f43cc5097873e0e3a84ac7c903bd424e3d7889d0fad4246092805b211f1eac846c8bb0f01422e45e87a4847f01cc11f50898eee1f62843c8d11123230c44850858fb2027c3bb879e847f0af413f4237846e007411f5083841a090a840c2d120ff027c3f9907d91761e5a83dc04d010d41e63738b7ca0ef1b8c39e90759fce1bfa839c01f006608d2838c73d0eff23343bf88bf917e1c7a7f4c6e31fd141be05c838ea0db1b7c2a084cea0a34144404506b843a087c367503f86aa151481f477d8efa22da834c08308ad419e3719054a097412c4045065915e1ffe46187fe8ef722c43bd88230729418e3b59061909a122282fc0bb0acd417637986db0ec60cac386505b843200d282cc04f0471415e0ec8396a0ab1c4c39f480190020e5c3bd8822a0a72334828c8cf0ff9413e17d901b8e3e406c40047038da61c0a454c8a90d71216e459885aa09b1bbc3a9504b919e22b2824c1f90b3d21864678860a08f0d241a582f304f941164598800a087151404181f70341410611182bf04f940fe0fa80830341400e35e9002a07b0d5439a503b857a09ea81cc2bb04f940de33d844ca06b19e4819c53708421132818c577094b22c44598876893b127405484a4a05f1b742ec872f099d40b63ad870a842f085c10a834ca0570d241a68073042a0af413e5029842a09ea813cceb0c3e338a388c7610e21204e45d881287e701641f95025906e408e44e87aea0430fd42fbc5f70c021b3a80fc0af016a00d280ec71f10fe406e45988c48433085c10c86cea033016423b83f2a02f120405e4ec38a7a114a74bcec31d2e136c75f50158de21c3a809c53d08ad404605180b10405403e36d8710a01b1b6c377870ca017161c23984a2a01302dc1014593874e0b7a2c6c2b90d4116162c9858d0e6915f62c2857d0e69401e38f83951182230c41050058d7e400e1aa90018a8a1cd27ffc6531ffb0afc13f4ffb843609ea7fcc6d30e0217347fbc8af10fb230c43e4ff5852a3fce38f87ed1146231a7f8c53d0e693fbe07980fd033d3fb6249849b01793fae36986e30e26186430d861d0cfe3fa6380873d1fcf22b47f2c8cf11993f8e7f18cff09d6349a7f1c4ed09de33d2258c4af096200d27f0c6d30e061aac17c4fdf8cde2c9237fc6d30dfd) (ReplayFast.packedGroup 6 0x485601f80cb04ca017a909c5b50cbd48460628433008a01fa907c53f0349483601f83e32417455c02e52098572481e23a869ca40b071407a8166a407179c341459d8a0e165e2ce87250b2d480615b82daa3ff0e4c0d690f2a3fb06dc09251fb81de06f40bf8166a36f19dc8db51f982ce03f428e51f785b602ec24f51f588060c928f9c0df05b53a8e2dd8ea2a3e311cc2b351ef806203c407983fb0c0f181c30686cea3db1bdc3a843c5878a0f0c36747e380d60aa419987e2a3d7423412250eda1da424c12151e9856e0e748f343ab832a0b841d2c3ab074a1cd28c7c47107e9443e103918f221d479e06f82dea3cb05b40ee51e388be21ea8f0c055039602f28efc6dd046d0e8e1d18734a3bb00e421b91db80ba4766877807ca3af215c24551d58cf219928e9c5af0bb147261c783532391474615c82daa2d301548b451cf8b0e080a8e6c33305521ed43f091cb001e09ca8e5c333036605428e4c2ed0699471e1ce82b705bd0dce1b980bca38b0adc0e7915ea02f073c80b51c38d421a7c8e0c5b50cc946fe1dd83e0a303072c02a91808f97077c03e878f0f9546c624091b0a37b11f41fd51bb854217a43415017858a405a8dcc47d07f146de2d786648f231e9c3c851b5a242121a8d9c47d07e546c63a7919ea35f0b9419a51ada1a2414419a51ab886e01f28d4c47107e5469e84d9082a34b17f41fd51a3824e1126849824a802b408c00a419981b206642248088a28b21ec3d087811076451402f51a189be049a84ac87b2129467e16286a0a33b1304087519b842e08d28ccc169024143fe09390ff02a5465e4388684a32b178c1fd5193843208f28c8c0cb2211463e3c0909b048546361dd83e2a31711c41fd51898896022a8c3c2c522e311fc05e51618e9e159a8aac6790e69453e38f9137904a0e5a891c1b510f5447e02d911ba11e4272884c461091140363ad900ca20b1e043d581248feb0a7c14282090fea09ba881c8c510f215da192c7070c750c7618e86c706491f4603387d08eff1c4c3bf502180b24082878c0d309114336036911ea167118c8aa50a18356428284cc0cd090d41de22f91029fd30a8c8824a8980da448a467c06d229d155e236855691970ab486648c988ca42ca463c7131511230e03390f091831c4c7f448bd835645c245dc05922c122ce0d58126915706ac88448a988ba0f8a451c067226d228638b9098913f1c4c83b464f8e2a193a325c7150c95193638a864c8c931c5432446478e2a191a2e7c6d50b9d174636a85d082a301a40a8407f80ce01fa137c06b04dd054e034815282af01a40ab407b80ce01ea209c06d082505560348154882301b4208441580da105203ec06700f90bf636c82fc85f71b6417d42ff8db20bfa264c6d70991132e36b84ca898f1b5c26342f98db20be2139c06b04e5105e03684168e031b4c380473b8e261cea19ac71706690cee38b833a86731c5c19c43378e2e0cda382c6d30e09131636b84c48e7b1c4c39e47418e261d02138c06b04e1174e36a85d28b971b542e545cd8daa173244ec8b311512196459886490ff22cc43f489791862302424c8c310911fa646187e88f83230c3e0476f91561dba3d3c8ab0f4d21ee45d911a8ed322ec3b4483d9176225a413c8bb1079209641388249023209c4084807904e201a3f8c8270fe11f1e41387c690f321ec43c486790f6219a42ec87b10b9212e43d884a8f8b21ec3e248939146224a444c8a31111220645188808d73233c35c488f919e223a443c8cf110d207640e88a0911b2074446486b903a21aa42bc81d10ad20be40e882e90e321c444f488b90e2222a437c89d10dd21a644e88688f9f22743e7476d917a1db2415c8bd10551c7e465871e918b232438f48c191821c7a452c8c70e3d1dce462871e8d73229435c40158ee600523b7c76f00291db63b680148ed31da400a50f3819243ca8c2c33303660aa41b2509d81d242728bdc1a922f5454e2389152a1a31b64868473f8e261cfa820c073208140e60399038a07701cc81d502d8db640b2388c6db0e21405636d9014a05301cc814500b81ba402a047c06f011d022e037808a8bb71b742ed442980ea10a2129c05704a50a0e039828284f701cc13d427d80e609f213fc07304fd3fee0398ffa850301cc14047098db61c22268c6df09a13ffe0398ffe87eb01641fa408980de0222043c06f010d0236037808c8bb31b742ec45e18dba17822eec6dd0bb9177e36e85de89ab1b7c26a44cf8dbe133a269c6df09a51c2e36d870a8e1f1b6c387470d8db61c320b3c07102cd0fde02c83f687f301641fc5019878240628c1c75d0e69460616290caa2ff1f340ee517d8cf61cd2879d0f300b545ee03480e702d60542751c5b900691fb6401878591461fb22c2c78511561fdc882419d889616120cdc19d0e66066a737ce6f02da05ac72c4e6f9cde05bc75151798546033c1c982d0a1db06cc87643fb80b20fea8bbc58322eb070c2b350b1a162206e438881a876b1c9439983ae875b0ed439383ac908f207442347b591761ed28b9c067018a0a34021807aa2e30394092516f86520b7a8b6c0710392457a8b5c2311ff145a60df80bca2cf084c11d47e38fc609ca8b2c32907613ff60398ffca22b11f430d479d8172445204fc79d013d458e283859ea2c3037c23880bca2bf037c8aec4730179)) (q (ReplayFast.packedGroup 6 0x15c02a837b0639451e3c38837228d4e7e32d865d0c290d960d683648ed71dac122539d8d921b34112539b8a7206929ccc207272f0abc12253958a86133a9c9c3e3013a09129c8c487225344a4428538f905a21029c6d01f07e94e2e23f83f4a71316d433353878c0a4bba9c2c0a9014e1d3c35153838dee1d4a9c0c2a5018a4302800c35320014dfe0d880e9024d4df61e486cea6f70a9c125528d830a4a329bcc1b7024d4dde02885dea497492c382537390221b3a100c2010932166a408c47b0cae0f24214480f8eba1b9437386e11392273469b85330ab61d543a8835907160e341c2867f0d2a1a2c61b80bd1a7a204438e880f095a33d4297852d26e5203e35586a70a3e14740a7840f066e203c32348118a661b9c36988110cda333424c81fd0b35204635586a50d4e1c7c45f8811111e0cdc323814f26eb103c2905373999a29f424c937183ee4d8294fc351253d4dbe02b8253005602f29b6c3510e694dae37a8750a6d31b9437f518b8816462c20653678d6a0bf29b2c5a50b954d8e35486ab26394d8629f859aa62f1bdc1bd9316a6bf070495d535d8dc61bfa949c52725254d6e398872f0342067c026808aa50f16bc8db92870cbd4d662108454a68716b49a153579096220a9aac5a70c8d4d4e339822d059e0a6a9a8c4fd24f5470603a80732381406e36c901aa69f3d647b586451ee94d363b1870aa6971dcc82282f8a6931d8c281870ca3d747ac02f53479f123a341438f98a68b142438653438c5e17629a0c22d0ba54cfe16d83aea57b4af42bc527da4fa4a5a99ec01511794cee0ff83b6a67307fc1d8533790ba131299ac52d24694cce33f873c9d3314cc74c5331915e1ffc869532f85f64cb640388b90e05495e0809256a65713e426753299102200a990c35500de01c499053278202068a992d04521a12796311862513c939fe14482851cfd406e80d90d0a64722bc3ff90d09ce739cc1438f3c9d3f16942e64e9980ea01c42ad85209cdb01cc74c8e6d02da05bc74f4e6d9d3201bc0398e4d02d639b2990c53f03f2068292bc5270da613bc462877310ba495a98dc07500e214d498d531f8a521dca98ec4c705f6217e403885ea63712b42915319803200ac11a53178ebe1d522fac5f50d9d203e449880ea62b229444085ca9d3301bc03980711cce3b840b88e98a437118c90d5245a48a1922989c717112d4c464fd866f12614c3e3128914a61b27ac33589fa9e03201c780530b8072017487788a2a61307c41d8530780de01c429f930583e60682981c77d098d4c0605680a105b5497692e8772a5ff49f42624f0191721c0275cceb91e0205bc74452fd8576086c12952fba20a441a97cc2b525dd0a4636c87ff112e0a4417f52f78442088c36752f58e4e1c8417992f38d9e088c1a652f180d60a7c86b52ef8426094a976c56725d7029425052e988ce0efc2f783e8a5cf01b4232887aa5cb09947b952e3855a06ec86052e1838e0d0c0b352df8dd21cf296ec0db25b7070405e52d9874e0b6296bc0db25ab070c05e52d388fe0fe2968c471093d4b3e15990289fc30e5c41088230ffe22c47f052cd8c3e32b2466c8cd11593fde7fb87008ba316942e852cba57602f4038834ca59310bc2168e54a58f00e414388c2a417482c1f052c581ba035472d52c38c8a1fd2960c645082505460d880e902a14afe8908488a57b21e4462519d8092467295dc073057a02f295cc6790cc14ade26084f08f4b13043d2805ca56b03940748e448f4b1e94087444b889612822bfc57f032a080a959c76d0f0509b6143820d04d94ac6104828904d94abe3ae8750a55b1be436752ab8152029c3a7869e84df0a7c104828504dd4aa623585e707c54a0623b9280a15706ac8558128a54f0d0c81d52a586b209a41a352a3871e0d048e442e181ae022a16cc2e1014e0b62950d04510454a7e1b782ed068d4a766038ac10c4a2fda94dc3b7238a167a94cc5a30b994a5e25484e9098d4a4e2549292a52b21e446b529389d21cfc263885b11a54a463b18734a51f14ec267528d81de059a938d271099d4a2e256906ca51312b42675287857e40a2942c4810d414a0e06c84a0a5030f041fa527f81b2022a93ec85d118949ee29a84d4a4f319ac91b46b390b221f42e586b3098949de29683cf087949d60b081a2a4e72294449864ca4e31b242ec526f8a8e147a930c4eb24c2131a936c5af0cbd49ae0fc83b0a4d30d641a452678a6e108428e52658a72498e0b0851ea4c3217492fc8b70e05497642d84c6a4b71b8c381525987aa20ac42752579162131c3548702a4ab16cc2d88034a45f14ac917525389de131c08081a508ae0744242857aa4a312b428e524f8d8a1472926c6e70e06492e86f839683ef07dc0f480bc82f704240bd52498fe20a62923c4eb2469491644988a4a4870d641cb52418f861f1c458923f8e3e1a94381523da1b61bfa91dc2e5067548e610a827ca46f01b40359228a46b436c3815233a4561f0a918c74d069148be0348067245b07640bc522b91621c0a914c5a50c99489e23d869ca44b20e485b90892182002c122522380da119c43d522180de035405e521f803608d281fc545207e0d5405e806f0341487629b8522a39f03748e7521b877e48661f1915700bd45760e180dd22b9232626f88c9204a049a90bc17100f50d96151839306c9) (q (ReplayFast.packedGroup 6 0x514ea298a96a8af06f410154538cd62a32a1ec66b1a1149ce38a866b24e550de26394358d6e0bea939c5a524e5507638986e32469505e86d8704a81727dc33589e6974f1c5c38a8ba6a7eb13bc2748be6a7231c4c38a8c04a70313b491a535997ee19ac6005349819a4e42920c6d324811f8e0d987e282230124088532b88d250d28a3c0cf28391f2e06187ca9cff03348a34e739cfe39ca976c06727014b7606982d4a5a303240ef529788e64bb2464c1b9119144661549118a40711ac90150ed855a43b28f7c47f23dd42ce06690b28087010ca0552878e624a1a936c1b502ad492629b93588897036422552378c3e32c28d5c0c72355485e06f92d08aff070c2bf51dd856e4b728e7c041242d462606391dca0ef034483b4fe9819e3fa2544c4671511233e23188ce8aaf06ec2ab50c78556431a461c0391185230636988c0a09b14ec99550418a7251aa7fdc53528ad3ce622d943c9e6f0104a0b45d18cd61742772c32f2691370629392969b27070c8e74d8981b24622451c0c1114527663af9452925319dc93648f38bf250da478c75b27e9066602681989097196482047e78eb6413221ec2bb1ff510ee033806b11e6239c91b88f0842f518ca39808a82f3253c36c866900da019c03589d90cee24bc4f4823305321fc40bc82171b261c7a10bc17913b219dc4f4894f2492019c036866900d624bc11982990fce2024a32896d085601a410b8ef51e6e013c0b0808e842f05e44ec867713d2253c033806d0cd201ac497823305321f9c404946512da1fc436c827920b2370438f417993b219dc4f4894f00ce19a4035892f04660a643f886d90caa05e46c4871e82f3276432a867713d2253c924806700da19a4035892f04660a643f7884b087a26541e789b70fce2024a32896d0c7e1cc403481790a323b9410b905882f301b40338669249201ac49782990fde212c21d84850fce2024a32896d0f8a10aca2d892928d201a4033806b11ee023c0bc804f0ae23ce2931c42900660f1c9318280a8e7007400f947184fa02ec214546f8e5e1c8c3a887570d8a0d0c28f546d8bde1daaa35c1610a4151a6398872f28cf058428f86cd06995196034806b2475516e397872328b5518e05380a904fa00cc21449d993f227644a754618902517e15f80bc93b31b6438a8669125e2294033806b0f0a0a64115891293af1b1c1a349ab84660a62494d2490e5e19a4036806700d6276433b892913ae08cc14c87eb0fde4114425843d079e26ac25684d328bb040417f545b89f21652a2cc1f926c1515e0b0943ea493492433d899ea49327a4334806700d6267c33c89f9125e48de91b823324922252a2ac2ed063d4fde27c93f6a8a70dec9c14111898204423cdc79b0002003490554518b5e19dc2ed544f81961daaa26c6cd0645512e847805ca8930eec1f2544781b202328bcc28522f14f0e23d82bf0cb61a723b5d3c30ed54dee106937aa88b1d743aa4fd380a204827c4cfc31fa619147c45443a886358c3388ce4a88719b43358cdea88314ec2684d738dda1b9c3758d72a59b1be42d68614995f04249494cab995e4b346554239842a08e2a1fc4ad0a3d41d637190750e7550f61de842d082150ee2fe938aa073086c81c404b8096171c1ea51eda3da0e3a34dc6790b72107c32f46998d3202ec34d543983e20d543af83b0a86f1b0c35e86c920d60ad4129543580d2135c0da8777237d270633885ca935327044d484ed1349270627784eb138150ce2508406a863168c30f8701115e21f445387190b954e5e2f79396a85f15140d2541d82e25072a16c78100b550ae39d94299fce1c0a3e5c0410f95509e3bd87048b1f111493f458b8b16163c39a5425865a273aa11c055029150860dc91a0a83f0d6418e541d851a01eaa0dc1930e69114e29b8452a4bf1b9c270886724bd50662c08146a82f05c4061807c821f043c3d387b88f9705c43e5541580aa051a3c8c04101861e42a09c5d928231b24269540f8d16186aa06d0230251502e146807ea74716449d154098b5a17621d4c85909910e8e1d483a2a80f081c12154058efa1c12a01c80705fd50063738702a7ff1c0483282faa7fb032c12c82a110f604ac3c0800300b54fee1069116a16b0a9c85a510f84ae443a9fcc8cd21b14fde256928ea7eb1bbc38453f382c20bb41a453ab8dee4eaa996d32d21a5084635582fa841f084410786b8a7e320dc85b90232182002409353ef8e6e159a9f6c5a50cd617329f5c5ad0bb54fa647d81d913054f9e31e863b27cb16b42ef53e38166028c16d53e1907e1f4a9efc2ad0fb14f763ff82fe8f2305c43c853db895a14d426953d98a82134a9ebc6e30e754f56210865ea7a70d7483353d1877e10429e7c8b710f24f129e6c8af27971ffc17c53c984624342998d3310e091e4603e8791021d4f1e42c8875278b149c2bc53c38026001490c502d8dde40b29d8c35327614ee69dc850b13254f0601f805d277f0f549dec82b0f054d063399340a69b1bcc195934ca77712a426253b9a0ba1bcc05980b100ae0154196870d02960c74191875b20220e3c19f92a2a41b0eec90653b7a6520be29dac82b07a54ece1ca882511b14ec629c8161033d4ebe05980a305bd4eb629c8734a757015c02a838505da0c9a9d4c25904ae3cea9d3c05900ae4e962d68618a74702d405184a2a743) (ReplayFast.packedGroup 6 0x2e524fbc52b0a522992083c075083a355ca91871d0a6a12b426784e709a610ac6bb8a97020e19ec0a089f6aa4714d42568a97298314acaca49f793ee31f494f811d026a527cac08034a44f530491354798eb6548a913c75b0dde51ac3a88387244d275e1a894790ebe275aacac4d3099e0404273948eab27358c3398b94ab23139cac2548fa91e1a94358932eab1f43649e5cff9115e1ad49e5558d8d564edaac5c04d010d562608084e72b0f52cc382558582361352ac1cb990ce6359a994d32902ed5176a2e927aa6531f0c3e390450e3e1ac417e52338a5605dc91993290f8555b636c87c30f8e411438f86b105f505de2958176820f1b8c0ec95310e0622bc45c87c1104a48b41cc828f020d2a2e5458a2f2ada2a62ac0c24d07020c72abfc32d28a955f61198231155955ee8229366aaf3046c26955778df216dc3675575846608c45594bf597f6191c5fa5573a0720d1aab5c6c90d8a55aaab8c34d06920af413e548f8da6523aab7c6d3246955b6371823329f555ae127861aa47b1b4c91e54ab83b252aaab4c4a50e05559e29a9288a91f54243b993298d56523a82bc703044e52ca3e8c22b1625174699485d0820f07643718703115e22dc45c87c110f220940bb922d0af215ec82b810708be153c06387d0aacb0bb41c08346aac7558c5348529150d558e298852b19b5334e66985290a56298a50ac5311429334e6698531150128f6ab18bc30a6228f2ab1c5290a5628e251fcbc50a6228faab0c535095a014426952df859e401a323c6810c8e421c96f555f8db60bb437986cea93f527c13e555d86525152aadc6d9112d1dee3bd8700aab30bb41a74ff78cd63fdc9b255578c8e421caa755558ce6225a99bd36511074cdc4414aa7846608c455350698a8a41a280ed01d26c9527e2d9949eaa97201caa552ff879e4bfaaa9c1d11fc155463729508aa9f1a04374873aaa9b08b47fc554b8d560be2aa4c66d2a61551e2758d2aaa8b035404355438d761af430a55419cae51be26f8e5ea6971b649a5546984562bea931c72f28d2498c23d946e93af0dd44eb553f84622ad2a9ec383257554ee2a5873aaa73058c1c4851f0d8a1d52443c887115954de44485f0a487074492154b186921c0c1ac94b1115954d61188aaaaa67537c67d5329a6520bfaa98c7130dc65422a97c54b0efd54b61a9853702c2147c36486cd2a5740ac2ef54bd844e52f2a4cc54b29314bfe36b92feaa531c0c457887d0ffe174426182feaa330d4c0b09518aa4f020c0f781a0aa4b40e4a2a55238dde1d42a87c6e52a1d5486027808eaa3f13bca84546783fe16629bec53906a6519a1e3c3c726f9500ea01871eaa3b0d44948551b89d613bc69046478b4e1a043234cbb8cde19b459a4423997651cc10b903924c60d4c0b081a10846407c28f81a304421b14098813d0645546628f95178d7e1cd2a38c35105da0dbc1a44cbb805e00c4a384a6d89de29860848ea694bf298465d8a5f0a5229b265dc52b0a6232ea530c52d0a4e14bc5304c57809e0222527cc570a62293a8a7c1d9229d54562778ea6a98f11bc2ca4ea7a6c6531a74ece9d1d4e05b47315513896a059428f551188de10a2a87c61f0e0154361188afcaa170e1437b8754a86b50d426555098db248d29e3c54b278e3702a83c3c108ee10a289bd067226e23624ebc9d70ea954163358896aa071bac3bf55018e2a169433594ffa03a1732a7ec46f094553eea598702a9f32034a7bc6e3245553d636986d517f153ce3ad946aa9e3280c4ed854b139153be9f385e0a9db1b4c36c8952a7031b9c9c054eb857a53a60e3838ea9cf053c91d54e582020beaa71c4970179538636d87610e6943de87b8702a9bf13b467852298cd648a2a6ec1e5017953661c294d8a4a7151445788b710b221e492954db8eba4daaa62c7150b4e1b9445394c4a9b31bdc3ac5051a0a246ba825c35d21b2412c8d754d7899621744415065a1a6419486c54d58dea186aa49d49311a5534e2758c9e9a4b13bc2758d24a9a313ac65054cf89de32a23e8c35f0fa15336829873ca99713ac5f254c9844e177aa63c703286f22bc3ff8859286d4f369e68704a46748cc0bb547986ea51e2a44c7132911531645787008423225c3b988af208a0844380547fa8fe131aa61c10905fd53063169408a97f2a5c0848d14a97b411417f54bb8d0232c2a5cc6811aa952de3408d10a96b1a045fe4c8f89da323aa59d3dd115d52c67f2873ea95f4a841cc54ad81a61e5a8b5c62522d552ae1cc90df0e0150a625494288477007c11d54a98d761cd2a3cc75f28f14a4636d9290a94f48ec82890d0a94b2334381464f8b4e1a0432754a386ba30daa50c54b0af1527e10a85dea93b4d7437f949b8dce2fa2a4cc73f252a4f12a4bc61b0c2e18c41f95495816600d2a14c10924c31b9c9304ebd900e0bea75dd4290e7d2f8e602873f17c5235644988d50e793ace7598ebd0e723aeaa49c8b121b1524654e81091a35523e82282faa91b1b4c36b8bd8a91706f405e5489912e22bc86c54878bd641d2a42c329063922861ae88a0a9071c4c44b88af26b9520645786fe9d433adc75085711d7551fe42f82fea8fb1b54939417783b205daa3dc21b05760a0aa3cc7570eaa1bd49e1547782120764750547587fe186c31a546b8dde1d52a2dc0ef0241328e27784e91945)))) (q (q (ReplayFast.packedGroup 6 0x9415e850b08465734aed856708fa101a211c53902c2108c29055c18a7205841a992650a465734ae055e58d8a1c8caf1c32d0e1954be6868cf10dd654baaeec52716dd407638a901c99330d4c0b085390a160bb4379832d2b8e55c41a683490e1a009415e83830e46549ca718c99017954965a1929316714ede5ed8bd50c8e2f4a223c16106a6487493284192b9a159a1c4c75b0db640042a2835302c257841c486cd2a4a4874932834b00ea111c2b2838703424ee40f780bc9d3f08cc9db8e9eaa4b0bcc19f95dc87131514af083532b8e55c41a68349004a0af41c49524abc3158c20c8520a9c7123ca71517180b245c2aefc3c507f5540636a9500a66f0f3c99b55dd8fce0afc13e55dba4fe45740d04fe78e063f9c39e55d98dea1d4aa0ec6d32839575e1678ac08e8f13a465042f585ea2d843a355d38a8e0d64a79552b898e49a495e55138b5a4dce33d85d8978f0cb438747478e8e2f1a823d5c10a451d1e1a981610e8e19ec176952a978f0bd4196835302c24dcc17a82ed0de6411c39195d30e1a04fc5e34b61870a48ca17acb61180e0d4c0b0922705e9495e294852717810bd6a89957906a6058417a8b61291a14e49b98547272229945eb925727222f5c29384ef2579574e1a995cd26b656ce0548566aa2755e417a8b6117da1c545e78bc30a5a523453295d2a8e7225c468873aa4af074492b819ea5eb0dd497a4b6186a605845b09473244e0bd4a894d798e261c546bc5513aaf2346c1a981610a720bb41a4957106b20074a0281011af64a4c6a1547396c2356a9e7c4790851411e1a68349057a527a5b0c16106a6489c5b050318a5a33625b0c35302c21d1c29c82f52af24dcc2a38b6114ca411c1ac903114ca57544638d1ca08f0d4c0b095cd069601cc82f904696c3544c66c852d1aba2d840b0853906a61c4c463835906960d2436682e30a4651cc8278101280940c627785270db256cc753923f0202201c0cf81d1279e40c29b9c1610a724dcc29055d58a52330aae9d24717b9574610a94948ed31da441483d4a0631c1481882f8ab9f16b42ee4bc786a62f1a923c6e7248d544eabc8cfea063089ca894cc1a0621c0a65dccbb0cea19b45b64cbb998219bc5af4bc78e8e40acab885df003a1cbca024b3d99762f1c59e5405833e068c06a808aa55b1b742d692ac992332142948c90a46b48fc40382f90d621aac91a4b61a80a19b43378b60a80b335c33a8b82a6ef1ac417c53299a2a19bc5b744c9a80a13223a3c6cb0b6655c23a1c2cf07290bd6acb85450cf60d4c0b093292b9e1d1c1a4834b0d9a1b2c17a80730a461d0c04293770345573e1a98161265257342a2867b1946159aae6c0ab2b35328e2398c9988321132010c071004256f2647cca91946323c64c55cbab720d1aae4c025044a09d405e55c780e200acab855c58da6225aae1c47908f651e2abcc5432af1570623c8566ab7f2b043118bfca82f1b4ca0b4bc78cea2f1aadec349069601ccadc55bb80e201cc1a555b985e60bd401a55b780e201bc0d155b58b66089297ac34b069201cc36392f4a09f1b64827523f917248faad9c6b10d565422abcc4ad2af15256159827ca5eb1d7c1ba904706960afc3a9474382c20d4cacb841d0e861d1c97a9495208d56c61a3884b0d9d56be3af83750ea9403e36e82f30b661b3a197c503065e403aad6d5ad0cda19bc5b255ad973219d467455ab9aee19bc5ce55958a865652532ca650cda19bc5b155a99aea19bc5cd55a78c5a1c3aad2c5430236568e28084d4a9cb129c35b94e4a7674ecc39e555d86de5572ad0c22b05f1567e3378b84ab3b186430b847f07e5566e05b81cf208d566633d9342ab2f1b7433d9000a0eb152c2769074a9cb53942694219843208d2919c6f305da0d4c91955958a065612083c353020e56060b09226aaff14e40d1819f042e1064910552d80ea11dca839525aa4e02f2993c6d90ee62294822878505fa0a6403b9326a4d304040e8819ea44f0bb41c2834893af0bb41c28346820f489c2a2810713ae564c6ab8d150a4e49a2a8ec50b202949a61a986d91aee1c4c0b088bf0a3e34f47f286cd24d21cfaa5fc6f10a8a05849be841d0832147c81c912b0d92525a9e3c8210731489e29c842326f9275e0839373278e275c6ab922713ee29945ca94bf152e339463e807903b255b40be52278cf6489c68a8527152e29b46ba53c7a6e6041c6ab93c70db234544fb8a652a494f1e6ab9373020e14dc33d952d1a2a35dcabf8d752a3a2a5ca5f8c7d03b234f427493c6aaff345438e84ef297e3a9aa96cd57020e4dcc68a85270db25496a5f8d770e261dcc42d8dc11a79548e2d695138c3a17729b9c53926fa108c994c67b2a5948ce1a390392afd2a6633d85de820f12b429a8ffb0a3e041c6ab8a992b26275c0a784d3099e040454b92330a0614ac36c8d65172e31fc11993289533041c6ab89d71ff614d4256851f029e1b7ca918a6513ee4dcca89959515314dce3ad86ef28d651e41a09372aa4714d425689d71ff6147c0a7867b244e2a5ca89cd752467133c27384d3020248cc63e4a8ba53e0dbca924107895a14d426781071515530614682fe9517140c6ba41079ff614d425681071aae564c26984cf2982139c08086fb15162a6a083cffb0a6a544c256851f029e041c5328d5713ee5652532cce50cea) (ReplayFast.packedGroup 6 0x41c29f835326091d063f4829888470bd45f6944316f6346c6bc84231a7e339c254852d1799108e1a98161069a40e41349571044600cc1a483591a36041c29f84230a8e15642148523094e1b146bd87410cfe1a046b78ceb0c2e14b430e933697db2fb463a415986a60564ae64c998dd62ddc39d4c75820e14fc1a9816106920d3415e8bd50aba07a482081a1088a167465b4c05845a2bfa601c83f109d1416378850497c70d4c0b08be3069114163b085050c621c225f6d23317c70e041c18bd586a6571c08381612ae2410c01280bd083215648204bd383e6167a5e6cd1725fe339a5bdc353020e14fc33e94e08ad712548b143878932124405e42f5820e1d741a995c70a7e05842ad83492ae254e48209519070e009493190432bc202f2083c56b297215ac08382f516f635945ea8bcd0a4e2f4c6834bd589da34ba5e6cbcd17a70bb469c4bcd85da2dec2b582f51a0e34bc25481e51ace041c6b2835302c214e41a48359293249a49304b7b85da07945bd8bd31a72149c2b582f506a62f346868cf102c21b8ca584bd39a720bd42b58b7b179a07941a981610a720d241ac8bd30cde2dac5c88b75252649a4a4c4bd386a60584ab8802506920e0c1c0835903ca5704253834d0a720bd42b58b7b179a1b4c38a88c52a5e21742638101033e55fc0e8927320812f36a8d94de97071b4c9c04b7b85ea525c2b5c2ed0ad52c5608d88c78a86134a39ed58d0b9915ae2b5873d2b4a32a239ec8c70ad61cf45c182330ce62dec0f28d590dc6563c3128b148e7b2e7c0f285a50cd62dec463856b06a605841a4834d06b209a439e8bcd0dc645ac57c84eb16092f36aa38d028e7b14e45e686e30e792f365c38c751a5608cc373877e918f15ac5f6856b16762f345e986e3118e2afa5e9c56b03ca2fca5e6c56b020e2fc25bbd0d509c5231e2d2866b1809224e37194a48ad72e7c2b5487f8e7e53dc469474d8a4e2f5a39ec7030b8b22bc45688911fca48a4833840f0a8e14822b5cd391806224c3a686e30e6e0d4c0b085392b820d24ab8834d0d8a1b241ac83810706009413490390ad615cc39e85272a6219ac5bb8b530a961dfc2e293f88e7b15cc3718ebb16cd15ce27684ef16cd15ae29c81610dc60d4c33982330e7a149c43f84ed0ae615ac89b8c5e90ff1dfc63285a522d62b523bfcfe124d253ea39ec2330ce614e40b086e30e261b541a98c990ee6225c3bf86b510fe23442a3854b0b9a1cf4290861f0cfe54b430d8d36912734e460187370e9a0d4c0b085392b820d2436286c906b20e041c1889316722cdc276949924d25492449c35302c20d3481c82692ae200941a483590a7219cc449852724ae2f545e695270a964b2c3a084190cfe1a04290911517a5224e39b87130daa225c45288c711a2224c2a38be326ea48a2601cd39180549ce2a392bc8e9b05843a68b7a9ff70e1437b8b5a9a7305843a6c35306921b7c2568ffb2b821d342234c058c4a5532601cb7b0da6079417a8d1d0a4e13bc6018b992b064edc6024c0396f6079468e84ef0a4e0d4c0b0834d04d214e436987150cd61dcc939885b081e148c82084a70a8e54aa5bdc10705ea35a40838d5b16f62e7e0b0947096f7041c0f294bf0a4e54a436a8d7906a6058469c834918060d645cf889711a21cfc5bd4d3983ca1b34ae04c03820e07946bc86d52a5252fc293871f0fe205841a9834d04d234e46018c7f264e2c9a69cc16106a60d34ab8801d06920d6408395290daa07946bc94bf0a4e1dcc42d85391af634e421194050a8e04049498ccf079e1dfc35484ca9a73041c0f2952906a6571c0b08349069a09a4ab880251af6088c81c8359205614e436a95270706572420c921d2082151c80b847d0e8255ac34095031a7154fe3f48820aa5319cc3358b96a97f041c68d54b985ea3532a4bc1071ad151f63ca8486a76f08cc91a45d1aa5212f425f85d0970300ec12c91fe83cb0d4cac04107820e0bd46a6810703ca355a5b0c09f10de15425adc2ed2ae651521c4c085285d079629c81610cd6041c1a983892b822d6c36486cd2b8e0d241a6957120560d6413490392a4e0794ae484192082151c240847d2ad622543a08d5c912b52e46ae41e582c20d4cae086cd069a40e4134834906b2571c29c93b709661b2436281070cd602e40f2959b16c206842908077081e48a444a87f113562e1c3238b80871314e436d82f506a61d6c39a83890cf94ede0838beea10f08cc843476f8ede119c4208410a10f54fc5a147418c92421c3a0532784660b3c14a52f3ab2619bc3358b8c994720fc79c4c9984664c9a5fac11b0a06134246ac8d50c9316943244b61a256525a083cb61020e2d6e29c816106a6570436286cd2ae20d3400e9039280a108cae6856701520cb4045832302620682223d2f32ae1041e29c816116c20d4c22386c50d9a0d3481c81072b9a159c651832d2bca0c8c09c8135033d041e1a9816116c2111c3669571095a14e4a93834906b20d341348025094e326417a8521081e52fc20c935f033e06840808077020e579c5ad8bf52bb613a464e4b5b8a72058429081012bce103c5ad852728f92d6e91488950fe24edc4d58b5aabcf56ac337932925262de25fac71517ea1b64aed852724b9576e68686471a09041e0838c0099332d8464c853902c20d4cae086cd2b8e55c41a68349003a)) (q (ReplayFast.packedGroup 6 0x499449b44ab81ca12ac27149d38dee274aa42c16112970d4c1a445e5ab9a53c42f2889d1351237e32d84288bcb1794a78889d816201540118329290a0dbc0b381f1023605122f2d4f1029e02c437b88df1296276cae686e100aa008c2f28329290a0d641b7905502ce23440f8880b028a57bc0808961252625723d7c4a90a4e22bc45688b710b23f9443088791b824eec83393d709c215dc2bc8109077606b423587ae8bcb274c4df85e529091ebe06881dd0f5e0f8a2f2c4a90da61b841ac86f906de27d44b9871705ca57bc40688b110ca227437f85e509c153c6ae688df016a02c437b85670d8a147c29a85391352008c00b81210a4a252c4ed8055290a0d64194814503a215e443a887310b23f9483395e913a5521602b80552909237e37b94f091b7236ca32926511bd03ae07580e5098d50ce4c486c5016a028c02c84e7135241b4a1955ef85ca0cdaaf6c6690bbe27b2af5c5012bd3276c02a89bf1b820404084814503e223f2ae3c4a909c1252e37b89db128a02d4058856712aa152c4a5805906523eea4a5c9db128a25542a580b50162159cae684ed1296015c02a8ed1128a0ca4ae3494ba90e1be44a554878bde521aaf3c0c903ba4316862805cabcb149c02c80571ef63f64aed88d710f215dc4cc95e1890a101aaedc6e10e7617bc37c89f2ab9b1bcc4fe55c99412152c4e755698a4e13bcab455c780b2015c7b484df1ee157062809566a9eb015c02a86cb0d860c8aa72c71705ca1ae2a60c7ff0e2e0b9435c88970a4a5392959d2b300bd4c0e98186fea95f016402b80550df254e4365832693c326a44dd84e913c151ae3089326a28f01048a352dd854a4b7288cc1b322311dfe29c877ea8b314dcaf04bf58a862fd2324c66b0c910cbe3b1832ea8631d94a2c53658cd64d92021c0c50085492633c9248a42f0ffc90b457f81aa15fa8e7c0c3239d4f1e3ad946a9acb14e46b24c4d8e2631329a2c6d929e9482e3798761065a4d12848c2b12121114636a9430875703641d5444f88a21cbc2274e7f8fae1e1c02d8005048922ce73f902311660044001920a851f0a3ca604291a95e434a147c719051e0a449e354c1912e1dcc410904529820e62aaac6d52aa94a562bb929520a956063ae85332b0151ae3778751058a51aaacdc6f50d2e1d4aac9d2090ead563e06e90caab1b13f4a20558588321472ac1c2b925ad0dfe1bf837d0179519e27e9466ab03156c2cd535d83b214ac2bc48cd919a4d72861c0a7218555fea8182daaae701bc03a8454a39301c403a852280430d4c0388073015602b48e48020aa9b1b2c3618320aa7b1edc3c1460f8c1e1b3a648c35503f2483a643cc910a4e14b464355398df21862889c529170535ce01a815d2b791dee889877a9a7735cc69d54cd86ba5334868553584d60a52a94c2e52a5154be08d9350845f08bc86854b9845652e2626c7170e2a31325d5c71717553ed614291ae98b319d43378c589f4b01c4039834c9f2b1c9c0d24f8186ba1d0a662cf811a0214a46624f818a4e14b466d4f359f0a3e541438e889cf33e947d887391f6939ce7398f811cf20a3479a552d839e0d22a95c527160554a61ae8336aa4f149c2bd4d6582be3592a92c5670a41540e15982b90cc146ae02291aaa9ef0854140521f805e487aa41c6d329055386004887aa9bf0394093480190020be2a6ecf9504b23dbaa46c6d92919534e18f94c582760c9a8e5c2c104a51ef607391cb0f7a4462a5fc35d072d414e82990d0a9731d0c95090d0a94f14e4a534fa79f4e3f2439c8fcca94f12d40af94a729634f3c29154a78a72445428f842902be407aa52c15b0a3d52762f7920ca0a309ac82854978df23e7c367549380760172a21c67505354ea611594a6a4c7498c9d48f2ca8570b3c14954058456099a9dbc22b21a14e0619180f90d9d3e7e1778f9ea6eb015c0598ebaa66f07340a553358da65312931c25f24c53e7e17880349ef33e7c12c8f78a64f0b0c1294fe78dc63f9a873c6e328553d3e7b782571e9d0ce61ae905521ce0ce2982cf9904b23dca97fc54706e54b2e61890d117b549ce366831e8b2f07cc2cb52699f4e3e541c98f1e866b0d7419a5263a7523d6a930c53902b6148a919c53f29c148a607880f30d9d458e0f794dca26f099412e8f5aa22b14e428e5051a1a20d74828496586ba25942a58960a1ab4c8c86c47e3841a1f8a75dc05501620e3c18e4d65896a147a69dc6e51a7534fe36984eb26690dcea4993d686e30dc41b94d39a4ca4104697c4b308512f5615c875284eb1b8c36a8ff7097a52220f4c2f509ce0bb4083835302c207a4821834d2ae20d2424880252a7907a61a98161069a55c40f4827517a93256a698c9483d3041c1a995cd03d2165a68bc6e30dce35125bdc2332b1d1dfe0b0852285eb0bd43bf81070a7e561246ac5950b3e157c0fb477f85ea13f408345d18c4a2b9a17ac2f50b8b041c211c76503f20d4c1b7916485eb0bb49798423020e14fc1a9816105ea0d24ab8834d16f60d641118269207201dc3bf88d50ba2496c45785c50fd230044d58b948ba330245ce8d771a8a08cc37385d091ab345ca988c010dc6171446a949d0cfe52d430e8d2b8df2185a68bc6d518124edc5ce477f98ce34745b78bd704661b8c3bf4c758e261c5468c4bed8c4a2b7a211c2ed08452f36119953496f7) (q (ReplayFast.packedGroup 6 0x23be13b810691cb06f403880dd2159238e0de8166832b0654a0d48e18382425a46dc03b01ce05ac06481532a7a0172025c42d0095235e181830f2bbd234e0dc84d929bd22f623491be913b01cc15d80bc90eb118c1df83e090e7039c0d4815290cf10cc8ed47af84fe09ec111865e8f4b15bc0d792d0874300ec3d2439b87420e6c39a46e1877613041e945e58cb644aa2bdc5af0cc1138619493a089bb14d4a1f44cd8a064032224c50b20190f76869885f1b81083e065805e83b71b9c9964015929a009c10780151392076c27389db280222bc3ff84490282050c1ee899b123227d41948501137e149c53688fd2762266c05980b1071e25cca5790d10c5e08c44f643dd89ce50044568fe500b2015c2a5873f21ce0d6433f83dd06ba531436582ed0c36259a224c027041e00544e481db09ce02d4058856713b605040a1844903b6050c0a084e713b6500445787ff016602c402b8055133624641948501137e149c53688fd27620e3c4b983270e2e43443658b83044e08c4af6444980ae01542a590e7099a3b4478984491d59133602c80550bde3c9476c8ebf0893032445e803b28950f762a586e709ce016402b87af07ba240c4c7861b0b6a16b42d08991131a19ac8b543dd80b2015c28089051366186c2da85ad0b4226d44d7943d22d5076e27381db13b65004457885907ba57ac4cd43dda80222b47f2805700aa11220edc0b300ae01542bd8eba802b238c10780b50162159c01389db0166015c02a8015020205049dc8a09063a0c8c1ac86cd05da4a4c1c789bb113a133428f4015841e02d40588567004e276c1ee93b90286139c02c805700aa53b450495c911c2254c4cc85011376149c00a84dd065206ac4c181db1306266428089bb0952149c37588e109ce245c2f2873f252a234446988d910b221944128395059a03ac270845d0ee917964c1805706b20d74a6282ed12e1137625486eb00b2015c02a84e319323b4476c886308d617bc0648859241a4eea00acea51e263c94764803b020a00521eec20f09ce276c02a814503a24ee4ae484dd07ba26ea2bdc2ed06451376504805700aa149c2bc88731fca1126a0f873e841f01542f281490bca02d4058856713b6016402b805514061c4c37086d30dc6219c92d88ad1fca15ec2a5873f1fb23dec76e8e97055a1374a4380e5036e049410784488af71b84501886713b6179493d89a50a4e262492d88b710f2016402a814703a257842bd48678dc2179493d89a88dc3276c2f28867139213a49dc86e090cf280c2f280b50162159ca1289db00b2015c02a854b27723f647bd8edd1d2e38dc470803b01ca051c0e880150dc349ec4dd401589ba1bac2a587130a4e15e443a887310b23f9410793bb0e7e0eec00a91fc8bcb179450145ed82c21b341a445e5820202d4058856713b6015c00b80252ace27242a593b913c23dec7e4813d1e4e03242f282ad221e08d47ab45e58a96224c94989ba86db149ca8a40278de6276c013836d09da50ca1b6c0270bca1b144ed85ed06da4fa22f6c5e5004e17b480886f7139e276c05a80b100b20154ae485671d92136c79245ed804e1b141b6c9cf09ce4e544f040278dee009a185c6c70d8a058493283532461009e47285e5004e0db446d93b911c253b44ed86e114121c4c18588f51376149c25484e110c6219c4328859112e235c43b93bb20aa1cec2bc8577086a0d7c1b0846107bf076c3cb43dd8a022662185c5e5004e236c47793b91332140447288db2772009c2f2836d016a02c42b383dd0df227cc1ef805700aa3b444778a0912a623844ed89bb06160d641af8361063a050c0a08f131d5a076c0828774861752649498f7703a20404185814487bb239446d93b9004e28244a994ed13b623d44dd84a90a4e1c4c47086e10df227cc1ee85ef0bda1cec64c88d111ae216445388791b8203ac173857902164cf247ac5e5004e236c9dc89990a0223be05a80b10ace4ee450489db06da1b1402c80572bca3f647bd89bb2bb6235c43c935d272a23ea472c02711c74ee44e748db8de6009c4ed86f72b910db69dc8982804f179401388e313b625e42a586f71309009e4a688e313b6009c29285350a721b8438188af0ffe0db453689a50a961bdc4df436d8a8e236c477402793b6238c4a686c50a8e147c0a7802703b2276c2a386e10e0622bc40587ff06da236e2a588da86db1b1447a95ef06d9009e471854713b625343708703117220941cb80270a56239447ac6c513a60d741b648e593b6238c4a6854b0dc21c0c45787ff0a8e236e37b893311f90db6477926512c1009e37089db0e0622e44128399116e21e42bd80d3072e0a8c0dd845f0d8a151c45787c11016236c43d87810a3e053c28e80b5004e1e5c215842906da23d49168177008201721b6c63f0dee1b142a386e113b61c0c45c8825072e0e6415181bb08be034c45787c11016236c04f88190ffe1b142a39265054606ec4b2836d11ca43443fa923a91b748bc46d48e98a52225a471c9db0bca02d405886f70ace25f437b88e911c61bdc3708703116e21e49ae88fd115e1ffc499c91911cb1b149328973276e24ca471c6e10e061bdc47488b710f24d7405980a3002e0094449835d12aa238c49b88e492ab1b14932896a926f0b3c11582d7046a3d12474c6e10e0622dc43c935d0d8a2554474889306ba) (ReplayFast.packedGroup 6 0x27324b4c7170e2a25a2498c93109d613bc4e14931934e13b44d642dd89d654c211ec5372ae601c403a921d0d9a14dc05680ab01420064039802b0e461cc433d95b7069a24c411e896f1cda07fc74c898105ba281c1c7835d1ce539b605680ab01421414101832906f64cfa4f2c079021205f247cc4eb129123b625484eb098d190e98d806f00e2066c16b864313ca23b44dc8fa500de01c40cd86d3015e02b44a889fb11f2042438a8e6d1cde14bc74e4643a63601bc038819b05ae1b4c05780ad19ee25444fd88f913721c547368e6f021214bc3218e9d8c8a3a7434f8e9913be49f44e64f418cf63d02476d31b13ca3e9416b86d300ea01c48e08e710e5e19e433f868b0a42268450385470e264f5c46888970a6214b447649e593ca0b5a74dc95b03b62672737c07500de01c47378e9b1dc605c47354e9b80ea01bc0388e6f1d353e9633491c126193d062a095729e7b14fc8c14f338a7613e426a49eb93d64c3c16bc2d71401141605780ab00ea01c4a9242d785ae02bc016850507f53b9e15487748a0b02bc01682d707e61bc428280af015601d4038861d0a1623c438485670e4a1482282c2d7015e00b450083f30a0a0fea765c3511f4939c603a807327111dde295914e85af280448a94c5014202b416b826304ca01d40378065003201cc0158071046a531c79d8f411dce3cfc7388f3304a60c341838463077e03042f18ecb1e7a0f8c0d882a90eed531e05680a1003200ac16b82351e55531630e934c9e57097413282631e55528e1768fa4a90f1874196902c9ce701bc0398e72a83f39242e38e54a837159c2998522a82301cc03883852ab1503e0b681dea74302bc0558566a6af189411894b321b1475e2a094111531467e38a866d0a62225a75ed3651fee22143558ebc950f00c4259921d137f26fc28e4a7394e6149c543501d8e3a34a631293a09a4314ac2938a6e99ef01cc03a91b6999f14ac44b4b0f858a1982580c47b233d2bb609c832085ef521c17b86db1a850bde17b84ef283d29fe06680cb1bf5091e1038257048d29de68582311601295e02e87d1a3ae1e2a368cabf17d608b459d42f785ee2f9221fd57d0fa22dfa17bd4870212506c395872105ee284c53f8cf709de08c452b8a770ad6528a17bd4870db60bdc2778d4285ef040439584e7290e12fc260941b0dba1c8421f8ccf1a42167c698810109ce05340a3830d290e12fc25d84c128361af435d86db0da208c45878aed0ce22b9417b9489203a50f45848b11281e2c2a667c6dd199e3486abe8d20999f1cac36e87210db6333a21fc72d0e56069403b86dd0e421b6c694843f199f15ac31e8e22887f1b7469884e70e561c842cf84850db610fca518cce887f19c421f93570ba5528e39e8671199934a636e86db1a4234a439e867316e5526635a82f8a90f1b7c67a54818dba1b6c31e4cfb8dba1b7c67d8af904622f3aa36d15710e938de22280d91c6d436e86d950ea77319cc9dc45cf83f2166217bc5a30dca1c0422888af05ee21f42e7544f840e0a84122543fa2ae0182414c831105150f61ff8e22a8671e3c03e5425819a441a53fc6db14fd33de36e942517bd2f9e335901c94ff2f9c36d86df19ee042453f5425821229e2a0fcd2717ca07cc0848a7ca8372c3436d8d430dba18946984cef83fa167a370c0490dc12f7639586bf239129de36f8a7717ba042467753e98df20c9a19dc2e504d60cea9e5c23121a94efe1a285172b614ee6119873c8d671acca4053a184621cf29ccc68b13b14e3e2409582a67b1a2ca3c52d18842410295ec48108f2484a949c1c92a593d8637a868b0c2d3cc6798825904ae3d1a798cf3104be3d82173c2e705f507862b881e0a507032c14f809ea4e71cbc39881a096f71b8c3398b7aa4cb1b7c29a873496ef12a4375873f0a9613a45bb404182e20104061807b0cea3cda918c3bd08264e3c1ea522d809e49fa8edc481225945ae33d85e0a26303bc079851ea25701cc15f958ea1cb0ab412450ad8d8a49ca84bc46b28d9415601f83bd08664efc7ec501188662d8a7ecc0c100bd3dee34c869d09021d527bbc47107f13d5e3af837f0ea93d162a084d49e4f165406e85989e4b1b5c29788969e2731b4a518d448c3f187c7898b2a97f32c7c561823315652c8e115822d17f1187e7928b1d0c3e2c8a792c6230c4a3582789cd690c4235ba4f2c9e51229282601e8a089dbb09940314ed9807a0172768c253061e41aa764c03900f53afe053849e9d7703a40a94eada5ee09ea752c1c7068647e274bc1ab2bcd399e97b903a9c6f11bc24f4a0984be016a4fac3bf08c60f8a4f9c03900b927b605280b9093d274e27e8329029926fe0e48166937701ac0348e66936b06ac8728124936711dc1e083fa935f17a49cc87db111a189a4cdd22507c626660068013222d264615c91310b1923ce47992f90bbd263e3378682931b11b423085768af719dc2bd498988da1a224c2c4212439260e299855b0a3d25e668684fd1aa125ce2ac94c70a39259e297956e8e7b259c353873c92cf4f2c3804965821214bc753496188b612224aac52b257921fe276887e8e771b94340873a87931b2428f852307924f3a0f5c1eb06f20eb249bc4270a3924ce40390d092330ca40f883ac922f141c2cb49058da614c4a4448fd888a4a0a47dc2a1289d23d6592866d15e5))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc3438e5f1cb639640668e6f0a9e122a04cc21b1c9a084c724802b004a443c3088099258e395a887c21b1c9a084c7248033005600944c08e5709be136c72f8e5d0902405c3a781cf221e45dc9fd80e0abef0644af995f5a306394aaf9c2a30562393c73180df08ea44faaf8c4db024a39740d595ef8286391aaf6c1b7298945be8b78e50abd7036c8b455e988b60ef420955e5858611fc34e55e1801204924d7ce49283e26ba8c3c1910bd617a472b91871cc5092e1998156801f06dc8d190c102561f54007824aa347002400591a2a14306acaf040998bfe398405f803d04c6017c3c0878901321fe47278209853e0a14169409981be396c04c845d08c2395c3088e628133036c72380df1cb602fc3d588310bc601ac1048e571152004485080990552394c18b81251c854286850887b2bc3390c0d683171ca5082606f8e5b007a49e42f182270f021e2484d888b0412392c3028e6104c6507c313420984120a9c12b8244abb7423402f510f81be396cae680bf221e392c05395e11cae576c12955e181b6391c0d5806b01be396c05f88b309be3b6472f8781215221eca6282ab1ca646c473155db806602a41fd55cd88b61174ae4ce591366395a887c2a7221d4c2e0d7930b1c8d56de05f8e5b07fe3b7473055b1839e1d3c32d941aab1f0044009812721260912ac1c8371072408c8448127001e0912a06d40d106d55f60a6953d86520b62a92ce5f2a4a135ca378e5caa5b05a40b355259cbe20c456880bf07c200340038e5100ba0c3418490a91c964b8c729551581be396c05f8e5529e3441ca76c781104e3ce2a63c1ad054621eaa62c06b05524302568d46f15a2529609b8e50a8df04ec728542da11a09228a6c2a1054e393c8a68e4ca7f711d43a785810acd2b4622c8d7f029a0c3418883050612392c72993fb15a2097472d8e6108ba118472b8e630bfa577a9fdc09508b235fc0a68311060a0c247298ad11cb6117472b80632bbe1e042f1942c95a3391c09780551cba4fec05080a701be393c0a68393061a0ca41968e4b04b22b8456b84ed15b23fb456853fb825e015404a84591afe05341868311060a392c9fd8e572bbe0f142f191a907fe3954730910704ba1e04a16d09b21c94fee04a809d08b2118c2358e591cc601d405e82bf05723934727820d04b24f3e1219397a11a018a9c4c257267f39441868e4aa623016c987c03f1ca94c361868e42a617393c069825f007a017c3c0909b2616392c1509406a617393c069825f007a017c3c487f90f0220c43fd85e325e2398c240847b1cbe396443a84df09ae390c982c1391cb94bc6727825f01a60a9497e82d3050a393296ec39d1ca14b1e80b946ea4fb0e9c7285279819a017a939c0d3091548767d28e4b01a6226485b887108d61fec2f192fd25de393416092f11ca6480e0db91eb9c8647061868e508ff71fec4545183860e39428b3d09d1c89445e3d09117108e004c20b514f80d64fea89bc06b00da393472c846f257544a6124877121360004a1650f18bde11ac85b87d507c6004c9cb4fa581a60abc798c259212d3cae28c8e58935b17a473989ac84b711dc02c85e904b64aec72690b521361e04773d2151ca93b060dd81b31cbe3a7628c8e449d373f8c5954e738002002c8f54e6f80da116c3b84e6d8122018a69fc7d91c8533ee3fd83e299ef146472281b30362263e72983171c85223e97e8e4c8fe71fcc447826525b9223e13287f30bce0a94069845d1afa360416987fb07c620e485b888b10e22144313862b24061a1c4c790f1091614a4aaa88bf11a2223c93c90c106c2153c83347fb877639523f9c5e7054a034c22e87f70fe61fec85b883d10ae4aa41f392030d0e43c424583b9077e152c31f842b1cb24f3c72f45fb8bde0eec23583e88beb17ec2fa4c9d8ce619c45b24c8d96060d745634c6981920772528cc6914a204245da4b198a725292583c54508992b6e56d8ec10866396a56dc437085a396255bc0cd2252258252bc47f14ad29de36e916694af51ac308803307f5281e0358ee693f706344ef49eb81824c2a4efc04d0241273621689610c8a270e427883f08252586216896093731ce464649ad855e09743b849a7819a295a4d0c2f712c71b6c36f89a112c613a42768bd892c7268436d896319f5268636e86db134233ec2758d4f04622c624d0c6dd0db61b7c27484ed14ed267657d8b1f09d62c1a4c0c47f07f525be2758c9c92c713ac5f847958f2a12224afc4452a0d256e09593f100220f824a1c9391ea6095c7b9493984ba098c79648f983da1662321d1372609141628280bc85bb03ec0b342d79e563cc211ecab7154e2b6a0edc6750531043e0878152832301d40378029003201cc038823d0202064498d812124e614e40d0852306a61b2433293112ae601d4039866512d20b5c0ed82dd0c86257c27589628c870b9482789b909d614b44ce42dd91f2250a0edc2d705ba254416b81db1d36523c29689a685bb257c49c895b0a5a3a9a148c6e71a7d064611e80290032064498d8120832308f409e813f03a2040416b807500e601c40b481f3032207c408d818f0a4624c4366834d12a201bc039898112de0a4474492c71f0908f6321823d26360b5c4f58cf712a226e44d089fb0a5a19b44d68e99140e0b744e649ad934227ec3368715263626e429689df1706) (ReplayFast.packedGroup 6 0x69c157879fa18242a484841bd843a396c066804b1c96069c0df81bd0382235c72141cb843a396c0258e4b034e02e405b845d0f3e390c0e581c5039a06fc7298e451cbe391c15680690ae20344860809f10f642dc40c884d090e266c7318cfb0bc61a8439b8e5515b64f0cafd499b843a396c0258e4b0f3e390c0df8e4701a211740e28e4500d2069c0e58e53055a430485490b70bde232e853805c8f3f087472d845d0096392c0d3879f1c8e034446584df1cbe073c0e488d79ca6391495a82ad2bf9232e10e8e5b0f3e391c40dc45d01a222ca3cfc21d1cb611740258e4b037a070c0e08e451cbe394c06684df1195164e23488d71cad08760258e4b034e0874730879f1ca607040e581c7039e391c7218e45256a397c06480691036164c72b88d71ca247a47278e550542096401f909e91af11b42328e63135a39622c9c79f1ca6071c7228069039e397c0e58e430096392c0d380b708d2137c9fe859290370ffc72a8e57007e512ca10479f843a39840258e4b034e02e405280b7055a1e7c72181c5039a06fc7228e5f1c8e01a4064881b1c9e266c50687c911ad28360d392e710f6396423684691cc6395c1ff89ad878250ea4cdc39123cd206e3cf8e43037e391c06481cd1cbe0874730804b1c96069c05c80a504b20e4c40d88d783c615a42b784a30806397240dc79f1c8606fc72380c9038a391403481cd1cbe012c72582ad034e1f243e7887b1cfe11a42f188d71cad1e7e0258e4b016e1e7c12c85928f3f012c72581a7016e4f7c0658593a3e6393a10ec04b1c9609742c980c91c8e06fc0de81c11c863914729821d21da408c002878700c1164e506804b1c9609740d385931cae17ac4cd82ad1ca61e7c40d4593935a39640258e4b04ba2a9472f8a0d0b2642468838e548b2701b40258e4b0f0242a43d592e30b26394a4d6c04b1c96097450681a720323954031803f0f061e24415888b135a398c88f82a705423934727865b2122482288fc04b1c96069c84f80691c8a071469f49ad84ba0abc4d650918bc639541fe8e5d2a0e10ac24a959921220854a0f86292a360f62848c0b704f9360697b8282941b012c725825d012a2a9472f84691cae28346bec78100c52a960258e4b034e07340e78e4327be394a506d09b013a012c7258a0d0bc60922506c0950096392c0d38a0d1ca6235c72f81cd27be390a506c1cf1cbe235e23289b31cb1206e0d381cb038e073c72192b52342397a3e3c2a505a908760df81bd0439164e0e581c7043b459c721404ba382012a04cc60504a5012e721804b034e087406480990b2604a43cfd0230f0e018a1f2c45f213d087672381c11ca6070c72f81bd1c8a012c10e83e51cc6427423682b10f624b1c40d80cb2121087672381c11ca606f4722804b017202dc05880ab1afa360410e821304363924726834f066607b48b18ac9141a14ac0be87c70e3e0a2c5524099809603243cf8e6307ca084c10d8e491c9a00f402d87810f121eac3fc80991ca645e4aff4099834e071c04c92b5024d1e7e06481a72c0a1e7c0008003007a1dd472482a5055646ec72791871c991e7e02580c9034e1e7c02d800922091e7e02581a70192447c84f8e450562071c7294593809602dc72e84d909b6397c72b81c9038658347228e471cc203249c3911f007a3922025c1a7016e012c97792fd1c925824726825f2712398c03582ab1c9e390c728960f060e479c46b8e5b1c8e573406681bd256a1dd2025c04b1cc2069c2f185ff0c0a398c72b846b0b26390c0e581c5039a06fc7298e451cbe391c158873900d203243cf4593809639842ff8e630c0a395c23585931cbe073c0e1946aac1f394412f8e4f074e0e74a35c8d71c8d164e72b84df0bc6069c09487b310765802025c0a5016e09947288e4f061a0c1c721804b0b26391a1f2c0b704a617fca3583e51cad58360e681cf0386583472143e59cc204bc72183e509be397c0e781c32c1b012c72343e5816e04bc72182530bc6069c09487b3204620ec3c38061000e0f92b05d4491ca95826724825f2bff57fc727455589ae22f42aa960790de20dab02c46b08c2119c72b8e5b1cb2580e1fe9018a1234244727560189be0f9aafdd1191c99235e0258e610192394c05c8d7f2376392412f8e4f1ca257fc73195fb1cae181446b55ff814a4742afdc1a7056211acafd84df1cbe072472292b52bfb01a43ba55fba7e242ac03594e1801a39341f485e325f946ee0258e61019202dc9c392ef1cae178c2ff8e6308d61e6e9068e548097032472981a72376398c02582631c9257f472b879b1cbe072495a95f8809746ec73180c9034e5384724803d223e016c72287810f0607243d5882b1cbe04a409284df09b2004472b8e5d0c224b4c4d983fd1caa39640258e5aa9c346ec73180c91ca657f472b879b00c6397c3c081c90f56459a504ca091c9146ee06495fb1c8a072472f846d2376069c72a910725f653843c050b181920e4c13290b106d557f605b861125dd1e6e06481a7014a02dc26f84690f360a8c16d8e4eabf703a40d395f9a5f63952963c0e900d2069c3ba51bb81260aac15882a51c9a394c72781cb038e390c72291871c9200f4131911ea30f0e0c967425b80b2064405e92bb053a0b0415b8e4d1c96393c1069187048a1f6c40e91bb0c8a096c72c510f855e097422c847d08e2)) (q (ReplayFast.packedGroup 6 0x120423d87a11cae397c72c884724da0efc1998557082d092e2a987bb067a0fdc07a8e4503664704725806901f203dc003802f009635fc30785e30c0e17d472b8e6104ba092c726827d0c2618fc32d8e5f1cb211a488b424b8366038c125461384fa196c345941a8c1f154c3dd833d07ee03d472281b32382392c07c80f701c600c4017860f0cb23964309827d0496393232cc031067a260472b83f701ea39140348007036603dc07c860f0f42211c2a98819005e0efc32c827d0d46393439b91188cb318fc20b46138c7e196c3f18e4c8c1f183c72f84691302395a307cd7f1302395c30984631cb1154e19e83f701ea39140d9806901f203dc0038d7f013e154c22e845b1cae396430389b28aa700c407b80f9067a1e1c07a8e45036601a400391c11c960fdc04f80290046012c22c80bd0aa6397c3eb802f1afe396c8af8e4f04b2183c72b84631cb2184c2f190b51c9a196c13e46138d3a1a8432b87490d9d183e6bf86072b6e4e2a2a9cd7f08be11a472d8e5701be181c9c595b71c9d0fde0118029009602fc06680bd08ea396a19ec0f51c8a06cc8e08e4b000e038c0118029005e012c731833d017e033405e8e5b08e211cc2378e571cbe39642f7873907ee135c72e85531136210c4c488cf0aaf18fc13e8e4c8aa7033472d84731cbe02543dd886f02a6154c0eb81391c8d0fde97496070aad0cf6731833d01ea391403480070366470472586090f42211c86b88710062183c72f83f70bde17a472b8e61136643cc72c89c31cb50fde39c8007131218fc1fb460f8c1200c48de8e572382392c2f780f51c8a01a400381b3218242a4305d0b71195182623584672b910cf673180f50062008c014804b0bc60cf436186f507ee182422c846d08c211ac72f8e5b1cae159c7f691a88c1318fc2f18e631c8a06cc1ac8069000e00c400d8023005e435c04f88710f761f3c34487391cbe182423c92bd0cce1cc4ade827a8c1306cc07180230052012c05e85670ad207f40ab8e4706ba078a1fbc0f51c8a06cc8e08e4b000e00bc13e8e4d041a0ccc1fb82730c8a3964304914f04ae487c724433d9cc603d472281b32382392c03480f901ee001c071802f1afe1b3c2da827d1c9a083419983f704e6191472c8609067a027a304c031004600a4025845908c211ac2148e5b1cae538c8d443f781c61f9419ec7bb02ad027630586130d9d001e19e8e63000e35fc17883f7096a02721fbc007053a00bc129438f85b20dbc13d433d8562394c8c180068637049c8128874813b18243074007853a00c400d80230052012c72582af055a0a841538e631ca6393c72683f71cb60c6c8ee80bd1c8e0e3cadc8343067a001c8158e4925561a7c34e803d04ae397c3a58571096a178c04e80931afe1b3c3038e5724364d2472c842b1021001e72582a71c9a0ab4729838f06860c6c1578e63000e397c25a95b0800f392c1538e4d055e398c32d8e590c7e0ab4729838f0686391419882a11c9e00a418d802323ba391c04e80e324da1ee43df90a9108e105c0038cfa871f392c1568e53054e3934017903a8637008c72583f71cb60a9c72682a11c9e0ab472982af1cc6024c14e80e3005e012c6bf84811cbe266c88788e1071e0a0c1788e4707220e7432c857127020c6c4da8e42a21f0abc731847b1cb2120472f802307ee396c1538e4d055a394c07183310686391493687bf108e270e79c8e5493370abc73182a71c9a0a74017869104f90fde1578e63009611d48a643e5837206bc72194a51c8d0aae22f80cd1335081601983fb136626041fb845908fa39647318e5f00da0814725821b1c9a191415584011cba3954964856d077a270c84c42ab8436393415582131c92397c0668e6104c600f41f2898f837206ec4c7420588fa397c22c820523423984122c5e9055e097412287db10ae207488751a18802397472a92c90ada0ef401f90992692213c12b883f1c92104c10a86451c9943ce1ff91a8a1630bbcab5957694af118423584671cb6395c72c80751175282637b875129b21c9439381a502cd0dae39b8e47035602fc0508e4f0586012c0708e51060e394caf9839321620dac73088170bfe42a49778a08911f06ac0718003256a54b48794011836e03348da8781215220c43d58125001200448d08e6314ae395c22e88a9298a178c44751b5819a42428d0c461056243028c3ce4d00d61e0443d8e5122cf394c0db8e43035a447e09b8e46a1db096410745fb8bf63952865c2b9219539fe1dd846b0bc60f8c41d878b007e33ec7238e7f1c96328c870c2591c9d39fe01f83bb08d6178c1f1883b0f1639fc72790a78196017283fd4c51c9939fe01f8cfb21c2391a67dc0c900b9328e96c8e50954b0ad416d4a0d855a015472181b7275e0e441b5881710321eb4af0809e935b4bf472548d780d60a1483f421da7e20f820e5cca3109d06f6844937a8097087472d80cd0096117c72f81cd0392390c722909d20461e1c848404b843a396c066804b00d200040048e45038a071c7218e53289647f2025c1bd1c8e087472d80cd0096392c0e58e6104ba2a9472f80630f16215c83b41cb837a391c10e8e5b019a072c72b804b1c96235c73185fd1caa26b415682a71ca639340e793c31cbe441c56d8571236926b672a821d1cb603340d3899ba18242a488348d7843a396c066804b1c96) (q (ReplayFast.packedGroup 6 0x32c18b8e4310f606c49538e44824f209c46740fd835e4b9a071c4691cae0ffc2c9402981be432a007ce470052003c9f18e4e8053027402580290572457a04ec0070056006401680750322396473084631cae17f41ff938c801f015c00740299c8e393c01480950136116402580bd1156392c04e8e5307260dac0718569136a078c00180f78f9a42a467d40e388b2012c2b3409d88b2012c3a7856702465062014c2c3001f22ac7254007813a395c1788e45000e11a42318f2b1cbd001e00380e31c8d001e04e8e570aa6392c0148023024e398c07e8e5f271e393c0de88fb0bc603dc721800707ee003c18c8165228a06dc8d88e52837b049c73185531c9603f472f80230052038c723938f21c1038e00781271cc6059407e8e5f06320fdc07b8e43000e038c0d5812a824f03f472f800f06320fdc1788e45013a395c07b8e430046049c727916d1cb606f44598e46837b003c07e8e5f024e393c1fb80f71c86154c7258319000e027472b85ef0d45049e04e8e570aa6392c2f780fd1cbe003c18c83f701ee390c0038023005209641f481ab1c8e45747d28e5a801f0fdc2a98e4b013a395c07b8e43000e049c2c28e630bde003c72982b7057a393c7268259216a1f6c41d85fa824f0fdc2a98e4b013a395c07b8e4301c602440658e4f05720acc0938e631c9a1ec42f781bc8b0b0fdc07b8e43000e038c16282bf1ca639340db906287ef154c72580fd1cbe027472b83f701960c6472782b90566398c72685ef26f64f8434443f7813a395c07b8e4309b639742a98e4b01fa397c1788e4501c6008c01483f7035606dc7238e530c1214647318e590bde0efc2c2915d1cb622a441b90232be239422c2c583014e02ec8bb837d02be515a1fbc0fd1cbe0bc472283f701ee16147214799a10a4dea2a9c0fd1cbe154c15d8e4d0586398c0358007056a393c06580f71c860b0472981b70f42211c344c2f11c8a027472b8519119e39622a9c0f71c8603f472f8319000e038c2a98775036e57d2304c4810e9e45da2a9c0fd1cbe0bc472283f780da3caa18cc0230052012c05f80cd017a11cc72d40fd87ee392c2a982c101ee390c0dc809d1cae137c1788e4501fa03ec00380e31afe1824095806b00da393472c834328f6197418c86ce8c1300bc304455387ee392c01785530196393c15a86098c12178c12945539ca6154c04e8e5701c603dc72194210f5a0fdc72581b909be0bc472280fb000e04aca628e4d0576059473183210dee1ce44ea4553813a395c07180f71c8650843d9883b0f5a0fdc72581b909be001c2a9812b298a53822a9c2f11c8a03f46bf80cb1c9e0ad476885e30c110fde3448e4f013a395c1fb8e630bde154c07b8e430372137c00380e30c12468c0954553813a395c07b8e4301c60acc726855328411a8e0078e531ca20e7487143f78d12393c07b8e430372027472b84df000e038c15c83f7025605961788e45005e01ac0368e4d02ca3962344c0cb01ee390c0dc809d1cae137c1788e45000e00bc12c83e90bde398c344806b00da393472c82bf02cb196c0b282828d1303dc72180070372027488e8e5687d348944cc83e88cb346c472f4609813a395c07b8e4301c6008c014804b017e033405e8e5b08e611bc72f88c91cb10bc60a780f705e212d407f458581c6001c3ba415788e2396a07cc03f156e3caa04ec09d08fa397c07b8e4308b206e42388e5b019a038c00384771cb201b43ba409d80620fcc04e90230f0e161472580f91c9e032c84840f9805e012c07c82b502ad161604e90230f0e1ec484480070b0a4244727809501f1155e2ab805e8b0b09648768557800a090a04ec0f71c8600c40258d7f0aae394c2c28091013606e40d581b101f2397c7238e451c9e03ec07e809d1c9609641fd86090c0e396c9628e6307fe096c7304609800e00c40258d7f07f6178c30382491cc61f6c42b881d09161a1c2b493ee813b0b0404e458581ee390c07181248aaf03dc72180e323f9092e489909e81f303dc721800701c600c412582b9056a0adc1598e631c96394c72681b700d603e486080cd1cb60fcc1ff8e610bd24dec84487b123f9154e849937a849703dc721800701c6008c014804b017a02fc06d8e47035604943ba902300021e1c02e409d81ee390c0178d7f037206c472f8e450a2e03ec04e825282af295c731861104a503e63ea919526f503de12580f71cc60ae472782c31c9609641628e530196001c728813700c6161472340f78aa6092c07a8e4500d203e407b80071afe155c72782b3056a393472581570fa618242f190b504ba398432c85f71cad196623587990192328c723460982ae03d4722855300d2001c30487990c4f3944064911e82af03d4722824b0aae393c15b8e5305663934199855301c61edc0ab4557a67e09642ab46139fd2394a307d30f213d155e018801b005e155c230846b0c12396c72b85e321e639547309215135e1e2444591390c4d155e065855301ea391403480072182092c05d80310aae43c472b455787f6178c3b84553849602ec05380f51c8a03e407b80070062008c0148091013606d40d481b31cbe391c729901723ba0b047318e4f1c9609642a990971cad154e0258d7f04b639842fb83fa8497092c19ece5306123942125c0f51c8a01a400380e3005e06cc19e83f70aa61eec125845908fe) (ReplayFast.packedGroup 6 0x395c72d845d019a0c640258075227e392c14183a31c9a0b7c8ad8e51056e398c7299167298a1f5486343a380964ebc41a42838632012c03a913f1c96395c22e80cd048a0e8c73182b9017a00941fa8e4d0cb61794141873706ea283472943f588ba0334728839d1ca6459ca6283f18faa4dea1d1c45d019a09141578e51074e0e747238e53035a1ec472691870c16531218cc0bb22dd0c3e96e8e52855735fc1d18e5085531f947294245848a0b62123c645090a119c01f8adb246216f431b4245954a392c2f181251cc2474416d8e6301760a7415b82b30bde393472b8e55007e091431b83f525020ee472c82471cb6485c1c7867b08a9091e23380cd139909160928e6107fe396c0668461230e06f667d81bc82af39541f282aa824b064409285e31086091472582a925f2189c724803d02ae395c2f38e6300be11ec24087811cb2397c41888751ca2137c9864157856a18240ab4245824a064402585e90bd6398c72b82b922e10596123803d2bb50496728812502ca02cc87e416580ae392c12e805502ca394c1568552824b0644025881d024a09744218e4b1ca244fc187830d060e11640b28e55048a483472b42459caa394c731847d08ee11c41f78e5f0eb2113c56d89b8824b20747318191009609140928e4a848b091440e8e630322012c89f845907e2395c4478e5b08de11ccafb8e591cbe0efc9548837103201b415a898f217e03240b28e47062e0c64871488f9caa155c01f886f90761e2c93c43f1800e11dc1f88e5910de00dc127901e90df0ad40c8804b1176081472d42458322012c1228e4b05520ad497c8e490c4e21bc72b88bb0c12396a438d06b04a521be01e84592436017c72c878108f220c472f960123d5091640e8e630322012c092c245106a02f47268125108f4e5c85a4245855e064402580bb08b2189c3b58e57117611f423b8e5b1cbe39647378245036a06ec1068e451ca639341a192cf040e3922313c62702c920760c8804b0572207405e484384ba098c72592f91c91207602581910052396c23d8e5908fe395c897883b0f1646d23f2c39f1c8d1f8e8b08e528f7f393c3d8c2b305b5087615290c0801b11740d584db043a00344ad47a182ce391210ec1ab09b608722abc45d23190bc672b8e4b0542033422c8fa51cc611ec2408e591cbe01b417890d710f642243c0855685e306bc0dc8e471c860bc443a883b0f16018a351c2c71cc6120472f80cd08b2084c10d8e491c9a0a7c98588d68d13393c065847f08ee398c72c82530426086c7248e4d04c24b0a304d2f91c9200f430484771cb202647308263040b2adc72a4099840a0262304c60900964dba1b2c47d07f6033401983b90782395472c845b25fa4c9c72689cd1cc50aa60258609227d004672883651c9e0ad4154806b2142032402b804b061a00447218e5b0d1242ac50392b500e245b445d95408d13037c15a804b08b2295c89f809d1cc50d9685080c921220e4c3c0868910260cc41b24689800e012c3c0878710261f3c8c28c692a5a3912309d0a11c9e032c02591831ca60e4c3098e51061a390c988888f2209184e065833106ca205c85493108c13037c2fdce5b1ca2004618683071c8600447294593861a05322aac259019642a403145539c8606dc69f436b88d60a94065836b1c9a01ac1fb8f311c950fde72e83071ca60c3472184db036e256a1b5c2a501960dac97e860887d316bc2ef426f807a0a94065909700be392c3c080570fc2012c152826f212e393444e8e4a86d7425c4d640e381c639842f183e907ee393c23a8e510aa60dac72582590542032ca16806281c70fa41fb8e4f1cc211d4728855306d6392c12c80a71c8e032c350873723ea397403187890ff2164c1ff8e571caa3fa472991b11cbe038c0d7856f0aa9164e196863a86d7029c2ff86a1061a0dac72143e988ea3984025859307ee393c1508e610bf639442a98e47019611d43098e5d08061c1c251863b0b02178c2fe8e5f1cae038c0d783e909be04ec72146139cc20fdc72785fb0542154c72380cb08ea012c27380630f121fe472a803f0c263fa47299415017a1a2403881a91c891a2623a804b017a44dc04e909e8c270b1430945fb88ea012c2fd460984b2392a2a9c475009603742a985fb84b2164e7258585858617fc9b7455381ba032c23a858500c639343c087e1234e392c16185528b0b037423a804b00e60afc895916900b2390c72b85931cba136c03191570b09164e20193a28b0b21d472c93c30bc6582a2a9c04b00ae17fc44e92ef0d3a3934724863f04dd0fde15c91f2871f127c29e84a28633394c1c8910085e3135c98241658322032c72780cd1cb6012c09288bb1cae03247238e4302ca136c72e81431ca1059672181910196393c0668e5b0096049445d8e57012a024404981651cbe457c02b8e4b04ba17acac7958307c5059672181910196393c0668e5b0096049445d8e57012a0244a0681652c02015c2f58e4a837b49f472341258192391ca528e430196393c15a8e4b04ba0ae473185e90566393485a909b0f021f5c8118091024a000c0304165809602fc0668e5b0322032c72790cb1cc622ec05e8e5708de4aa41df8e58824f1f8402582c102ca393432281271cae18149c38e4904de393c129802b040a22ec72d41658582119c10d8165071e393a0b2c21b00da)))) (q (q (ReplayFast.packedGroup 6 0x393409280111c960964841908d1cd9027609380031cae091404e8e591cc6000c72b847100960164093820d02ae4aec72686450022392c009812504b242d43e9883f093e10ac20a420d813a3964036820d0006395c09382458bc63dda106c013024a004472582a104b2032c3b841579ca606ec0d68e5f2016391a093c09d1cb201b473180031cae11c400981250022392c15082590196012c1ff85550c1e39843fb88990bd2096c3e3868706c2394a04ec0031cae26cc00881251cc6027472980131c960a8412c80cb0bc639cc760860e813b000c72b83c108e2004c09280111c960964025825b21e63982009c0031cae016409280111c960a8412c80cb0096116456885531ca64aec72680131cb602740938e6308ce395472c803f2502016c1ff87811cc2426c2f490b48027004c72f81250022392c15080cb04b22b442a98e530006395c02c846108b6398c72c8075202d049e02580031cae016422c81250022392c15080cb04b22b442a98e53257639342f190b521361e04848409d8026397c09280111c960a84065825915a2154c72980031cae016404e9016802704940088e4b0542032c12c8ad10aa6394c0018e5700b2012c22f846d08ca396c7318e59058a42ba001c01301362b4400140138022392c0098e5b0132049412c88fa813317bc2f580e31cc5000e0098e5b024a004472582a104b2032c0258e431ca202642f181271cc611d43b584691cbe003c2c381570fc6096487287d72136408c3c09379000643b20abc4db02863972093c1250022392c15082590196425a04cc1250022392c15082590196026473185ef08d627c43b840998026396c09280111c960a8412c80cb01c617ac8668e592786211c726401387b604940088e4b05420964065804b1f4a0bc422e8e630ed6178c0098e4d00e60afc05e80551c86026446e910a813306dc72981b90cb1004e0088e4b041a04940088e4b0542096406593ce802304940658099053a0b0c15d82c11cc63934729806b0026396c23081271cae0c3c724921d0022178c34386830e72191472f8e5919ee42ec72a4011824a032c04c829d0586398c15d8e4d0026396c0938e570fe63984008846100d6394419283f6824f00440098e5b01320aec72682c31cc6049c3028e552502091c72c4127802209bc092401181320b0c73181250026396c15d8e4d00d60b04729829d00221184065930f048900460928099053a0aec72680131cb601ac1328e61024e004472b41278c0a055c1b28e5e8023394404c82bb1c9a0b04729801307b6101c00895ee802702641618e63024a049c00982651cc239441ff84031cae395473f836a80270a741618e63057639341608e5305a6032c16a8d7d00d6032c3f08827107a21ec34281bb03660d8c72f8e4504e614640098a891cb10b5614e82c31cc60aec72682c11ca60b4c065846b08ce11b472b8e591cbe0ffc7308e55242a1e043c487f91fd20b5472383911b2605a48e68e9c85a7032c035863f1caa00fc02f87810f121fe41698fe905aa09ac7288e47072204dc72181b710f611b472f85871b26041c566430f807a097c02f878904131fe410442aba1523b9a093c125024e09be730826515cd049e09391531cad049e09380990586398c15d8e4d0582394c09280111c8e39440a1836a848b480c84f412781320b0c731846b024a032c2f18e55007e0eec90c8e511cfe395204cc057024a032c02580991cb642bc72c806d048a395c0938463077e099412f80e31c92394473192ef060e0c3415285e31ca6390c0db90b8848b026472d8057009611c405e802d0322398430283ff231d049e04c8e5b00ae049402581271cbe11cc44e80bd1c9a06440718e630c8a09bc72492ef1ce2243a0dec42b0825049e231806d0132396c02b8125019606f473080e31cc60a9409390bf213e178c01e92ef1c91049e0dd8e53024e35f20dec1250096064405e84751cc6179c15283e52199026602b8125058e012c04c8e610322099405e81bd0d12395c3f98e63090211ec72f8e59131e47ac26f831b10ea000c43741bd9cc2049413281bd1cae0fbc57341bd8bc6049406587f31cc611ec72c912f10761e2c76e4099824a35fc04c8e5708ba06f42f185ff0c0617e473182a5048a0a0c12f8e491ca24874183830d0d0e394c1818e430e721b3c0db8e5f2166145472c4283a61e49e2122c78110621fea0dec0991cae0494163804b25de392401e825f24f21e243fc92f104a61a8c9b740998c0a0262092ce4f024a39840de82831cb6091472582b50c0a1822122c2831cb6393c0de805900960aac122846108b6398c72c82b900ea02f2122c30f0f7e3934153806b0506396c0668e4f048a1e62187ce511c9e471c8b342aba276393a154c03f156d0a0e727804b024a39840de84710552392c14182d885530ad4302936e8507049473081bd08e20ffc0718e630096016441a8e4d071e485c21582450556110c72c8e5508ce19141de841307e221020dec245024a395c14180e31cc60b6472a83bb1caa00fc23583e310761e2c0de42838632395c122804b1cb60a0c72c83f51c9a01cc41a913f1c960e8c02a8e43055242cc156830e855306ac0db82a887eb395c1228e5b05063964897883921120fd49bd8e4a87eb395c1228e5b050639648978833107e0c640928e61009616144678e628507) (ReplayFast.packedGroup 6 0x33de375953a950f10745434ccf8cde54d2655c6252795328e035928293a707fc4e949738a6625ca4dcc02f137107a62de81e885eb16f417a417b8a5e05ea634c25925c9317e23193d0980710b4af4489b8eca226a2e7c7650b9d0c9624d832486d70cb41b54adb8c225792568c0df22b52ade3a791da954b01bc8a14a898b6a3d824f9c0c113e523f601c8fd8917b11bc47e45e588f61792439c4d7117907ae0b58872805b0ca40f54019805a00624dac6fb1369080629e82008c271d743094a738a6a4942262c18d098926ee03389ba84eb19ac13a4a57a8ea18f2506c6d7248d281e1a98d72939b1b6491a49c38da648fa228c6e508a126e600d94a68f7b06cc3de49ab8cde3a7a010c6731355006600c8020936b1b8c69d456b8a7a15aa4d7c2ef2aed26b62978a6c933714e4a8c42018eca08024ccc65f0cca11fca2f498f80a2416a061c0c3281d262615a92d692b7119421685711e72300c84c490f850e3b2247dc05500e207147f648e1838e4aea46ec2bf0cb648e246bc6c52899233e29e867b092a1132359c529079e13bc35948cb8a964a523b4c5032bc516ae2d185ab0ed123261a892f48c1f1d7c30747a781f2177a252c4a5280112ae25486e709de149c3819569115e22b445b885910c221e447693bb09c612ac2bb80490356043406887a722fd17ee1aa85fa91674bf41a34225849e0892141c7650a7e0d5494d8282915314fc82448a58da652222e7c53f0b9d227623a809a913714eca334899a1be52fa447c6312a392206316934c90df3c9c24f8594908f543c45794c11159210e6b786811ae9016e060803900b61e04094c7ab0372137c094483d8b4e1a042f94839835e06b4466483380f214c47f9829a903b08ac1168bf690331b5436b8c928ff719d466747f78cca197c3f9c2bf0d411f9690f8fd28fc709e411247d986a60584ab847d78dde3b923e3c6d724b9183e30787548f7f19e480047b18da643723d0c3750c1e56ba1f4c67707d11e7e11887708f37117424447718db2229438f8881100e1dc23ccc673046621f43ff8771a93217323b5c5a10d4e4ccc33046ad841a1b244c246a3a646496a344c5272a3d1a1e07c86168d0b13b4a00468389d2090a32cc35d0e7d189e0d581de840b16bc106867b07d2492410a804f0409184e37a855f0d2a1d42307c75f07620ebc9c78752801f119c007460b878a0fca304c53708ad180e3b2936c8bf70ca498445f98dea1d5204ac8330f060f8404a805c87af098c2e38061277a0f5a07bc0f70f49172e07383a08b0b1194208455d81724baa2aac1a1009a067a0d1c051009e068a2a9c7730d5a172a262c0d50113013404443f78aba2c621fac67927a90fc6277923c87cb49542ee43a390fa1ffc9b385cc871f1b64803436b8a161bcc3874365879e27021b1c6ad1ff10cf60288148867714ec2cf432583fa167218dc6a5282d0c6603a847925a90c463918731075d0bc624a901285ab0d441d842d38d8a1b3419042aba64e1982141c76506aa49aa13ec2e50cd608cc19d826b135605bc17e4273852609be3f682f884b7139c9ca42498cee474a123c0e921fd0916275824389520f3c29684c4843b073c2b3420d88424752102c087014e036481a827c83df29cc297852b1a01055e33c8106824f1c94391844d08aa049606c808681f31b2c361831e81c7117c0dd887a81370b1496d4099819e087204bc3550765012e3928f94802703448f1400f877a4b02005ccab246e32da004c6990d4211ec3324007888a0232002c41b0cf2484a001c0050006392c15082ad1c9e394c728839d05b1000e00280030142012c8c18e532be617ea002c0070012395c04d80051c86000c05f80a90016392c007846108b6398c72c83c10fb209748d28e60801f001472180031cb64b1406f8e471156393a005c003001639240078e5b258a037c7238e4f04be184a007c0091cae117c2308e5f1cc618441b2400b8006029c0048e570426001412986111cc61184b0292c5028d00260028e430006117423584691cb64b14731800f1cbd001e00480072306392a003c0070016004c00180051c8606ac72392c50372397c0d88e45000e03e472a4013800e000c05f910a801700147218003017e025c3ec4007800a390c00180bf04b2393c06d8e470356001a004c0051c86394c0db8003017e001e3cf8003000a390c05f80092bf1001699f80131c9e001472b800700962b4400180bf0152090412c82a101c617bc04c8e6301c207f40f7813700c615543c0909b2a4a090c2b3800b0e9e1bdc8608e5328aa06cc3d040e38026393c1508259000a395c5688003017e1daa009c33d0006036c72380051cae2b4405f81ad2382392c00985e30bde398c72a9515220e396485493c320fd004e00180bf0f350016a378ad1000602fc0548d7f000a396c96280df1c8e0534727830d06120c441828e4b1ca6577c12c82a1035a178c894401189da13bc62f40058022001472740118006036cabe4005890a000c16394a501c1000e0098e5b0006395c09280111c960a8412c80e30f02426c1218249000a178c4d982051cb1038e0098e5b024a004472582590505027601f92788027004c0018e5700b204940088e4b0542032c0258471013a038c0c880bd057e3934035812705564302093c09d0006395c02c84710096038c0c880bd057e)) (q (ReplayFast.packedGroup 6 0x1d1c64b41d7925a325c4b881e503ad25f629b8421041a3a9429049718e361ac43578a5d177a042498e496b8c76176a49bc01520c624dc01a495d8a661d742ad89210d8a499c72246578a66156c36486c30a3a195c4844959a082266c32a937c92a70d4c93a492d895a14d449684d2929b24ec367492d925a25162819566927f1bbc29a84fb124124ee00a8ea2925b24b449cc4ad09fa4a3a496c015263604044968f2b03ae12b436f86f705da1b3a496c71b0e2a1c646008cb5194e327c276948e924300542ad8e99202e2422488c1fd2b0124262ad92ae920714dc8aa48ed8e2a32ca3bdc68b26d51dd629b84210cf2499c2909005096a059a270c37b28710b5e2ad875d0b31075e38b8c18829316d434586610e464daa05ac24f1a5502ce06f913e81470eec1e940598d4a1abc98140578eca4ce202acfb91ede17bc7e64015802a264a00bc1d70ee9005602a801709c2005202ac01706520522013c2571ec500961a993f280470d6437b8326802f23b44c9897d016a02cc0518059002e009402b86f7004e141c16f86a1004624444a689ef140627243118e5f116a1f7c02a8235125a08ac16794050bde3cfa02ac05900aa0dcc76f84d709b23b6a011c023065a27f202bc023065a27f447689ef122225f402b82cf1259015e4be8057129a244472f88af0ffe18743bd95a11259015e4888017004a08d402b93af05ad23b64c986f911da18bc9d348ed8046240c37c832d00b2015c48889fd129a23b4a058fdb0b6a3fac50149039222264c1ac94af0c5e015c02a93e905da008c19689e713fa25344b588ed1956502c7ed8a0291db279c69489fc8ef7015c02a82e30d561dea252c4ed0949208e048805c8efb1d74aec46b3a11e4dfa058c6710d65008e011897d127623b405889a50dce26a402a877d028a040449f8015265a4eac4ae477d83a224fc4d48027104502c64c980b10146015428094230296046c101414980ae015428381490ef923b602a89930a0e052c0f98e5300ae01540a4c8d7251d008e481802312a605244ed84b70efb264c28389208293008c02a852709de05240e88145128a04043be414980aa015c18e835909de008c4be924d1289008e4c9897d00aa008c08088ed004e05240a284e703a224ec411c05700aa0c74191835905c60e5c400924b1046089c49c88b12802242249dc90313f923b608085072845008e25b8993120623b4011836d13b6248602a8920804725f4481899311da1b5c25b80550046273c0a581491ca607444fd816903e6276c4f085271c1e3a2414788c2924324840a548ed89ce23b475385270a0e276a476c9cf0a0e276c00a83dd275625c23bed4010efa23b2490c1f31ca5240e02b805511ae53d4aaf9375201a142c4be805500ae235ca7a955f063a0d6449d8959120652e449045958a7616527edc05900ae16d434594d48b570fd436492668b5316a42d54edf80b201547ed84df1dbd427e13c834ca12755749024ead8d9e0d1475647a186a20dd4add87a0a05f197c33282bf1d5935fe15e8d7e8e1319ec2a0941289ff18cc27f87090e461c9493847698de61da25b9c6c30d8a13fc8174b698b66084c2ed45738ae62dcc2758b689cdb10bc45146d1a85e1514736443f887e1b42848c0712915174665b85d1195920a621b80450776155c41483d49cd7019c0368e6aa11b01c483f508989d63472843cb9d059e320a1f3c46b07cd42161678b9a902b14ec26a47b78962134a199c3bb08d642e20aac1b322320ccc40a87b702a9420e3ae959aa0ff1b3c831c4b5096600d282dc4eb18cd412627584ef1609409654b866d14cd2fb663b8bed1901122e230848aa03f03cc7e94e578b5e395c3fb50178eba51142cc889d0b2940067e985de942b14a450a4757814a029c2ad91ed0ead314e389871718a53fe67f18d5b1a8613a468d4ff39a9a34c42a58d6a9fd3315452e81d919513f663a285669f4b1b6429781092805225644a8d569ca33944533852b19b1237e23d88de9f2b01cca304f6180d2448a798c4d926fd0d060e3834105b93cae2dc85bb1a7d3c9e1ba8351068d3bc6119901a9dd7421c5628c89845a08c45a14a558a6214b452a4a5b991214c452d4ee797d213ac5ed4ee588c252b2770c46b24193b763a9938f0ea93b46035829f21812f4e397872317a5210e4218d7a9d9346fc01f943e9d8f317c8a488749d8319cc3388b629d3f1bdc2ad94449d3b0e2cacd4e7f8c16186a739d06d0d922a62738c5011e8939be280928a97cf1b545f34e6d8e62115a731c26105fd084636982109cc31a2c9094e5f8dca188c3804e5d8c5e4faa72dc26121d13966018801f0241394e00b80231ca5395e34792129cab0ffc2ec47ad8f5a1f32729c12102911eb63d6937e9ca314a42988a849c9f34742938d5c91573bc47708eeb11563b1a726c7330e62177c1f483c89c9753e4a9448999132496a724ce491859391e7238c009c93292c0848ba89c8f29240848c2a9c8b25cc437485f9022147217ec85f05f9224e1ae88929c8716bc39885d894c32a345fb8d0914c235a26c0c14f24dd35fe36386c10d9a36024dfc9bf0a4535f63738ca09ae7140480c83f308fa29ca69fc115023a00d2061c1a90185227606e889c907b1ba441e4d3b8f7e041a136c2a104d9236e0d488da81ef00fc07b4d01839e4fea006c0d10019) (q (ReplayFast.packedGroup 6 0x286c80b93f715fd168e3098f9f0b450ea631281f320c6189436984eb0952170c1d494010e36040445785bf27622b32846c80f1a2d0ea638194fb265e22bc2e386b7075116fe3ff82e521a216fc4535083a4864ec22e1d401115e21642e1507fa62e12044ec503f8df6174481f88d50c4a2c5c83f95c115fd41fe37d89ad253940fe46a8625162e286c81f8b0c8957152c25550718e2e555281fc8d50df640fc94e44e18652138281fc4ed0dce1c0c45788590c4a40fc831d5a515fd40fe27685270b874eec2e185c7139933be0fe809a929719d441948d58df6174446a894b1a624fdc54686fb1a1213ac2978a608b47141c3ae85a3096233ba490c53312410b561b782d4a02f14bca1446878df20adc15c86869cc7434495090e891ab1bec46a861e8eef1d743bb48d58322252c7318f9f0df623542e84e639a62252c37d85d105062c746b58c7717ee252c0f9952f1a1213aca0088af11721ffc4128e5b188a00949d883590202398c1ca4e5b9cb61a8a141c3290a0e0a0a804c55b2b0251141c684b091ab1d7429f850711aa168c258494b929635325acc24f2a71252e5fb8b1d16b234c44a58685188a22bc17287ff2b422e324a5c2ed06a60584913894b1ad60d6443f4fe986b200927b1c6970d2a02f249fc37b127d34861ae8fe696b3353437d85d12b822d62653c71320e1326e38987151acd310e38a8c4299271be430b953907de1a7a263c37901790bf6254810905fa131a642c54b09da439a5accd21151a34245368bf6950334245408b591a992a06690852f15012d6637d84ef14c1295639784ce9447288c2988b5892e725cc52a8c8486e30dc4653496f8482099a47cc96f192523b64768c9a812f1d940fc8096908f09a43b548098eca4cea141c1f926420a0c2e7468f8d1a1a3c05e4281a5ee0a02324c37506a21bdc98b89d9277e4a7a2d1c56111f113ee2d186e50da6211a122c26b0c91002e00584fb0fae13ec7b1824514ba14ac654827d8ab64c5a122c4fb177a3d8c52e8cb7195a091436a81d70e3e201c3f888bf10121bdc4ec83290f4230645ae827d19661a2c86d8cb0927f1bdc194860e91e33dec3a944fb9ec6002c7f484fb14ba14ac49f8ca889f713ec7f488f10c3a075c6568bbd15ce09143cf4fe9977a32dc65685d11d474ee45ae4cef99de02f23bbcea30ea113ee62a800b195a405c12284fb1ec61b5427381d720123fa43bb8ca8a02f32b400581d7201213f465b8ca1195214ac1228b82a0133d8c52e4fed814e40227f5d201076139163af839f1c893b36769825f1d993f6e1bd83b29f3f0e2c8414f958dde3a8ca3c499b8842266a7b1c00b095a2c540054f579ffa08fc3ac4f3f8d163ff273fc6c90d9a39fa795cd3903ee02f406c920e91ab14fc46a49558dce1ec23bbc9552ba61dda3dbc0d70119005600a87b69de300547ca4edf802a424276ec01521193b6e00a907e9d4b005483147a1802a1e82751c015202d394e00a8f2a931f00544c74e45802a3b724c4c015131134fe00a8d3e933300544cc489d802a2272470c01511c10a0e00a82828c1f005430743e5802a0f9218cc015063134e600a93709a5f00548574029802a00a204dc015013534ae00a94969957005492a4505802a1412653c0152b950dfe00a837e91cb00544724ca5802a4e3a503c015140d327e00a916286e300541b84387802a0e1a52cc0151f3d294e00a94e294070054adc49fd802a56f24fdc01526bd20d600a883493df005496b49e7802a4aea4f0c015244107de00a81f69033005481f4683802a4572329c015238902f600a80bc896300547f64035802a00d2228c0150961002e64b88190016194c2288cad14ba32a45de82450212075c462885d1b823282329d20b13c1002e4f0875b0db6002c40c81d70ca634ec6438cad13ce1a0c64547bf8f3e2b9a329c00b06a627849198cad0ca61b6c3ad87bf13dd25662ad89588ca70e144eb86530fcd27be2ad90412b8634e24f0cca113c232b44fd824513dd27ee2938ca893df27846478cb70dce075ca848bbc93cf19c464549e18016276e3ae855b2a15273e2ad926691ab00543ae88d48f7f1efc0f44933926622124e4c55b130634bc29049c182120f724b9c52f0a5a294a4b8d24f1211002e0058c9688a314bc2938a588017002c60c8cad19522d74339852703ae3bc45de400b80161bbc22885370a1224824b3d1f90a411146005881903ae32b464b8c8b12e214b4228868399521dcc42d8683194111463ad850912e5002e65b8cad192e114498b8c97195a002c228c55b19421b9c2e88ca90a4e533c0eb923d048b19cc5ae400b9afa174464b8c19195a09140058ca90a4e533c0eb923d0cd219ac659842124ce398425384511961002ea688015101e1d7462a899703ae1bdc484944506b20b141c683872b020744925800b0c261dec9b88cb314ba19ac4b349738a66156c4b94245848a325a4b9c92110de1b144b94245995a20640eb8c8b196e25c4296877310b6091465049a9802a1bd43098f56910714b41e780b10d4e1aa444189c0934b02dc05282db0059266e33c8e6088a32ef437282e5217a172422849938b6a1a2c33349718ce232b24aec65d0699023e047804f07d117b61a985ed0efd24b6a8190f483af1c4c0eb8cb891db13ac65247478902159a0ebc8ed03ae139c4ae892d1952) (ReplayFast.packedGroup 6 0xd1c0998137189a2b545698599034a151c58886fd0609026e57183030752432c649861d0a0e103424986770e5e19a4acc82270322014404d832913ca051c956880103e607b409b8d93211e12c41c090be9003432c1d48c9306062b8c11395990cd219dc283805101360ca44f28147255a1bf400e861d081a48b4398872f0e4616b437c8599034a164c28b86172ae22b54569867f189a0c165098b03299a2b1a0a3c32905c60bb41828c4d028e2b5456981d103e620024f2c09b219601441d48c9315c61874181850708160f6c33b872f0e4619a4acc8c8d255a129c4f283a90b5a1be4181861d0b32164c2a386170cfe2c42646c305028e279656a81d103e6279204dd0cb00a20ea46498ae30c3a0c0c2839599081a48b433b8493093619a411385ad0df2064419e814d22d207440f981ff04a21a1c30b90a11ffe026c6269205063e0b8c7448ad515a620065098c8d10013a267448f351d72230a649cae326860ea2509c4eb1f4a284a588d0e724be2c42571c3a915c633f256ec96514352b5e57f84eb16192b569c88ab915760a4455e49e593ca2b54508caeb0a62284256ac965143b14b450749e5a83a490457a8b03156a279450e4ad395ba2b4c56a90df15ad2b165628ac095c719ec3348bbd15c62b12594c6f9049e02d464982c5063d2b165798b2d15fe14b4a98479d8e5e568a181c79d197e0ea418184e7160a18745948a558bba17843648a5486072b143ce8cbf060618742808b29a0e6462a562c3a90c3a1e7465f83030bba1784364872f0d4714042674303875218741248fdf044e1e74181862317fa34444b286a3020e2a4a181c79d06060d647f34303875218743ce8cbf06062ca42ec8fdf044e2da43348ac49fbf0ea430e879d22d651445b48fdf06b23f9c3118d6d19c635c4aa48bfc9fcf2cb48a08fe69fbf0ea430e879d197e0c0c660c5dd16531b2c36185b10e07534c8c546898e2a2ca2181c79d0d12084c12980bb060632fc30e84090f3a41cc1fd4689875218743ce81910d12472c00e802f07c91a261d4861d22d651442ee85e10d963302181c79d25fa0ea4242868906060c1c7ef8213264e15ec3ce8b6906521c0a5b4cc250c4634442938d548e07089c3ce8b69044e1e741a78347029e1c0a5b4c6a316d13f7e3ce83a90c3a40fa73cc2b523e5330639886690f3a2be497e8347136a4332344c4850f3a0ea430e903f25f2084c12991cb014e02dc05d86890941309658b852715fd1a8e3118c4717fa1a8c6b84b69958a22867ef8ab08d1318741d4867b0f3a4dcc5b485b1197e089c612918b00a2159c09c83ad0df61d9c3ce89b50c3a0ea433d93730d92092434c86dd0a6e147c39a814f0e061c7438d88a10c462ff468886891aa922865968e791d66130c57f4703936a1c0c4579049265256ac450862314db35b43378b92914322841a98b17158229b450d48a1914233042a58b0ca0931b4c44b89cd272140fe8b585dd0b66094c681c0a70176128265fcae70c4632c23ceccbf21ea1e7430e85010819235682490b28f3b43d465f861d081a139c1d4861d0b5a17643978249197e43d4acc86f9081a10241f7950711aa185c3ce912d0ace534c366851c958b2734a0e8ac491ab43d465f861d081a0ea42d685dd044e1764398872f0cd20924acc824f207208d4864804f1a06050c1838303034a0d1c52f8c4d11a9340e1d4861d0b5a177412785d90e62064487a8cbf081208d4027825107de10343918d03025e04e418b80bd07620b640704d03a1ea32fc30e8409075216b42ec85dd0322093c11a824904a20fbc11386692b3240fc52f8d03139a507487848d5a83a340c4e688d4a1fb19a44e64c878c3a17649b98c86a1eb432c30e83a90b5a1be4839959d049e08d4ab090cb075233f437d8c8f177a089c33d8c878cd2321c4e650cbaa460ea2691c2510d3d33f667e83a8997f18741d48d230b5a32fcacc8cfd0cee128405390c301ba324c96683fd0bba164e8648593028d348e2388475259933f62d68cd58c3a176265fc61d2a26127256ccd3f2b190aae97e82aa91432b6455f88a115912be657c8cbf0a4e14a43118aea95f32be4865852d0c463352582cb0521ea13b457c4b0589de13ac6918623160922ce39388b295f333f43118af8a1eb33cc3118af69a0750744e68bda98d70ca41bc812f063930960c8861d16d204b46554c23984613b46124c619a0613b467c4011802231ac2758c60a1e34e4446a4b698d961b0c1918b69064143962a5935c96d32da48e550e1815202e410150df8e2a0a422b0c6f7071a15843aa4fb5a4b622e441288af10160d743518fb521d143760809082997f149c2948cbea1b704243e35083a1060092474c67111d1435e2998734988714c465e48718e2e310a169c2d310e11ebe3d78662a19b3134ab7433b89fa07fc19d47338e6626fa865c5270a5a2bba863c0a52b6542fe12893e8a1771b7c25686ce97972f2c2948bf2a173147439586cea1672bdc2768af8a15f0e2c05e50ab87020e0c05e50a185da424618f832307024782847c4b3096a10a44718520a0c71504267854115cb12bc69f84d488a71be4ace84af251d020629b84530a3a02047524ae395ca13ac571503f993e04640a24be988e2182a46aca0d17d1170e08c8a588b7f073c05e43a98df623542e8903f253a1894586908d0752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f62147c6d9051d31be29392528aa71b542a943d7807a0f5a1f8c52707e1318e1528ee490cf0114433443ba8a610ea1b1c71906c5318606794c6802706bc009416584ae0592157c2af212d07860d781e0988f1c5c80d45db8cf6176a621c6c51cfd1c0e3668703130530de71d9416983b35642938d18983734342938d50979f3134a0b4bc38e2a31d42758d4093ef006ca0b485f93ee217c2988cd697831c5c38a83251b32292403c8c1c9747149c5894b878ab6184c3ae94db0d2e34e25b4cd090c4a2bfa2b5c76503fe15aa5a4c6f512412ca608093da94772ca451d852d14712ca6297853117812c465068be4942f285c2988af09613564c1d946898e261a22582c53115192be62768be4950b2a14538852b19fd2a16293852f15092bbe6928d1495c7342456ac4eb1a612b4e5f784ef17ad2b2e666866d1a792b160a680ed0295026e04d8cc30a6229c2549c05109a92a2622886a295073184277954694eb058c53a85210d9a4a4a53ac1630a4529be38b8715159529ae613852d18352876637852718c523d647a8a1c949f546ca994a4daa0e102a50ecc4314dd283e507866d143128565b28529170d284e92b8bcf0a5a2f0a508ca1114ea14b45354a118a5e14c466349e5949e14bc2968a4c92e72854577852b141d23d6297852d14c5238e3378d6686e30d441b8485f93ee2a0a419ca110a5e2872130c53304c1200637d8c8e84c31b0c13047d9991614c452e47038ab60d04a2246fd987214a460d45ed8e2e1c54624445384562b9a1d4ccb30cde2d7204dc52f0a5a299a00dc01b2b8218741d4801b197e16b4229809b0dee41ccace90c927b5114e00d845307510c9638b871516910986364855b10be24220d2c6e70dca2f82070c981237a1d4200dc09b0322098411381a506b20dec1c580e1003632fcadf85ed0dee248480484e72aa5006e1d4809b04c2069400d80e10b5a0e2c1c681910c260c9405e44a79c920bfa192c6f70c3a41cc11a82130ab60c94ace40e19fc6006c13082270752064430e921f19560384adf8b690e0507f657f86231a210386130801b046a084c0c883a9243e32ac839809b034a0e1411386f70c3a2a24ace959914ca07f200dc09b034a0e341c5837b06b2098411383a90322187400f8249003632fcadf85ed0dfa462c27389cd1fc214945b481d10eba12c420491bd0b35006e1d4861d04c2092404d81a506f60b64027801b070a0e341c58227032216b42ec93730cd21cbc0fe8613017a1ddc27384a7177a12c407081f711c627223bbc6f71241129e3bb809b04c2089c0d283850752187412485ad26e6176433481fd0c261cc43978051009e0e2c0c885a3094e25ca3bbc261044e0ea430e85ad0e0743f42ec41fd8da63f8c0fe8ba7028e225c457940117c906960d282612b7e1ddc65f809b0dee064430e9073046a296410987028b271bdc2c94777997e089c04d86f70752187400f824923161bf43bb9445237a1604204477789ce2da44e646fd94da188c450459386520c7a0fecfe3028e27320d2c3a903fa56642d6826101361bdc36e81910c3a09242ec86690e461cbc39887550ea6566c2d1923920e619fc34a89d70b26327c0d282351a5629641278517063e0c9c099819e834b013c02881a48b273f8c130822714be1b4c4e68c01174e55bc35386e7248a2e8c1358b38894f327c0d241fd977a0ea42d68261044e026c37b81910c3a176439187310eaa1d4cacd893f243e41cc16c86952b3a093c01a804f094e158405e81fd01c216042c944a787523f8c643426181360ea430e9451219632fcadf916b0dfa0d641bd85ed04c20e340c8838b09621bdc28381910c3a17742f084050b621cbc8de877684c3129c5828af9139a270c412839504c22bfc59287152aa2283458446fda19632fc1d4809b0c3a514437b85e10e4623c43a982c31981194e37b88f10ea60b0c19345ed95be188c63d44a7894e188c47a44a79ada19b467143e5822e047c1f24493975230246908bb288a7064430e85dd0bc21b242d885b30e5e34fc26943038a7e0c0a182c2ed0fb10c0e3b2903c828f051caea8cfe828f149c81840b58e261c546bb409b8c3a0c0c04d80b5197e13e482684af231502d61d4809b060613f49fb85ad0a761874a9184532192135204dc3030752026c31180b51a2235c438981470cd219ec67182911a6d051e371862317fa32fc1d481910c3a34dc275940112ca22e45498825050614fc0f98c7b1cb6311c1a981612106155408081131956051a05ac3a919fa19a433b867b016a2f5c5f2939105222f2205ac3a919fa19ec33b866901360c0c36981910c3a432c1139073094e141c05a840d05b2126c2499511060a330c6338d1d1a2a2dbc3899051059e20cc6168a71215617b2182c4a70a0e089c68b86d30ca613ac6668d450a5a1c4c1824653a9f6194c26189cc8ca709947d044a7992e32840eb829119150c1680d87731f4a30dc8228a7d05fe07cc08093b0828f415c2ed409b813632fc18183a90c3a141c0a385b12315051e1d483050cd219ec0a3430599aa0ea20a3cad7158902d6398872f0e460ca40ff880907621664329859e8137432c1d48c9320e619dc398872f0e4619a45719599044e16b418186dd03221874283840d0816124c91683db0136296469590f9046a129c12780b5165219fc896832927d2) (ReplayFast.packedGroup 6 0x299400d8d588f6f0fa46268a650036423491e44d1876a0fa43db83e9076a13448c3801b14ca39448e2929f292a40e40198c6b227a159c2148a7291e731345328f348bc30ec439885df0bc223cc07c47b78ebe0dec37b89d905723dea268c3e914ca0ed426887b700361bec31d8bc11ab3026ca0b44d1876a0fa437d929f292a16cc8b843b5876a0d5437d832929de1c8c8ac43b59ab23ff48dd837b13b20ca41da83ad06224fac2ff831d215a04e409884d0a377356400d83e9212631348dd8a65231d46ee37d91bb29dd3ff66ac85ad06523ff41bd83110bbd44ae1bd8f5e9ffb35641f4909314ca006c626912b23764f946ac422585de089213fc6f9207209fc7fe8281017639fa849c6f905da0dbc94f94712072424c9f44d598df6356439194ee9ab33564865c355065245621f2d1710d920f944634d5986520fa46ac875f06f61bdc4ec88f10f4f0c4416187a69ab3356449c89b50df60fa45328329003625ac62690caa38b313479ac9b52479356619486fb1e6a143400d8d5892d70d441b78b5b06221b0c4b54f35a3763cd42f051c186aa20228ddc73110130ca44044f5f83fe0ca41d64f2f942608ac86a424d849a3d7a55fc6f905da0dbca3894550d9e17fc28d865e8c1f0dec37b860e95773cbc1da41b3957e0fc455d410f8a522292023d33121a248ec8d7804701ce06cc08751b5962e14a45794b63820e0c9453286d3170a4c7c5b151a78cda35da8d2cb3f0cea2f228d1c10923434d8ca1b86fea32b0424108518f9ca2505a8c6c62f2b9d1fee369801b0e0a22bc3fd8a3d282e1c541f48c008ff71c645f78a43167e1fec5e45187a0a20cea674c6d3112e520c38a8ce885bb0b7482351859e6a51428c1c1c9017945fe21083f50fee11d4226517781362292690cd2118cd45c631d85dc968f2d1c2988a20955f1b8c38990d90f6222bc55795550ce22aa28b7c3cf16e92abe557867515e1457e8af8b4aa2db57745c24aad955a149c5555085a10a2caa8b5c7171859453e8a79416a2d3294c22b499399563b6a0a4c5b50d9e052428a8992870f16041c3916787165112842d0851901458e14a953f0e851a4e349869101790b8602782e0a2c3330c33a8b6ea2bf19d460f5153a2a62c721bec75f06fa566a744c4ad04c23a228aec4b10b3d1d162108537130a1484364874507e9456e364865ea2a719c4579514f80361c5c38a8059185545367f1956e98f32ac433a8af2951f353c54781d918f145262109286a28b02e40b3512fa25e2e6a8a1ce99177e24443458fdea2770e1c7615139843a49a289bc6650cbe1a4c8144c4b8e2e1c54625423f9ffa08fc3a9512f8cea33aa58cc565163144ae52f941699c311ec4b34c9d993a3382894cd4109d63462891d4d1192d42268448d449a5b1b9c3728d2ca23f1a9c4f1511d89021fda88cc4852069445e092844c9a43347487a8d21185939ae735844ca21f319c2758c6c9a5731143398b4a986709a43564c23984613ac2778c32939f307c2968c2c92fb156c32b89cf12fa34aa61cc5271871442e61e85271859304e6098527181d33866708675172116ae2a3867f0b550d961e794d706c9284650894168b17162c2c084430a3943368668b9aa20b53f422a510182c214e487fc4b3084e148a87ed0f50a4e225287acd1d296e3452878c71328e532f665e86710ce62d7a1f5c3c107d61fda65ecb6b0cea32f2873c67923aa09ec32f50df8ec21c324f1c6d529fd274666c84ef198526f649889bd13c613a44e85047a08e147a760cec1171a19d466f50cd8ce635a2865ce51247942fe06f8473093d42ce03c9442a143020c2514b0986fe2c2284bc6790bd140fe80c92d3125132ce81f8cb28bd3150422a45e78bce17a42f58fbc8bcf3da42f38f749ebf00243304f2f81b655fa13dc2bf04f532d665a825704b23d0a65acf5f04be3cba40dc4df103532567968e7505123d62414cc9519691806300860a8bdf17bc414508f862a051282bc0c903c5414606f91f6a09314cc4e4503fa97632e281ec0dd094140c615c869ca037047c9ed4887910e1c02804ca270a622d7a7f3c5a70d02553c26b85f09fc307dc2aa4fdf8ac21bdc29989db0ab624244b3847b085227240188166977f1bdc48449118ac2184c7cf8387122202f22d0c00b177d13b637384ed247904762d094c8822b3d048eb8a99022a04746554c6f945e04245b645538e0222bc458887d0aa50b5e29982d696fb12a46374b7196e213ac5be4d359a1a13ac69a4bbb977613ac5dc4fa18a0e566446784951cd53cd637d863a9dcb14b46764eb98cde2cfa6c0c96514cd2cee59b8527167505de9ae8d8102ed3a2637a87030d9d39ae4d984069cb7156ca6d4e498e2a1b4ca824d998cf64f9c8b54d7f895a52c426e4d6d80a208e26b3c2cf16f1356631d8fca9aa3100c31e4d39823e045c6554d2b8d8a5112692c52b282d2cc638a9416954f2a9c11e822d1661345e3378b54969f19b45a74cfd947a225a66bc4a9266933561dd92b290cf03044334b879d322e1a663c6d9233d1a1e15a868699831b64a72488389de220a245c0d30915243e060890e86c71a941b141e181a20782381c6c70e0522a63b288a886771d9419d49538a72254a5b9c63316e52a1e29b8a86937300c44dc45618eba158265fc5b126e5324e0348e6a991b0cfc6bf4c87895e)) (q (ReplayFast.packedGroup 6 0x377a067c07100ea1482023c355275900b601682dd022616b4016801b0e0a22bc3ff86f9095a14d449c90bb09a62c54171810105f61fea016c113231a448c089918d02260fa4016831b0b5a006c36e85df0e5e1cc40238705115e202c0f2827f044a033c0a389b90df21b740f98f9f0ac2184c9838b871d3e272405e89cf01b20d649cd814f066e04641718992819f00b4089831b07d216b42ef801b008e07940678a6502ba505c4e685970649033e016811306360fa42d685df0e461cc400d804703ca29947cf85610c264c1c2ad8f2b0202453a023c3b5060a051c38288af0ffe16540b485690e0a22e441289cf008e01ac1f2889906ba43a44498839019e2304152846d21290c1637c86dd05da041c1828161255a07cc127935b0152430c73f43b594ca0ed22cacd1d0a5a2f2457a8c21276e2d921f2cc7d04d62d5218dc113231a448c00d811307d24634532809b0769044e1f2831b2b4a165408983e90636006c38288b1020e05745328b63028e505c4e68597845629ba2cac1131fc50f9637d863b0b2a0c6c98d83e48b2b46140898a650df6006c31d8c8f0df614340a38c3682bb284c59e8ba7282d044e18d811307d207cc0ae43c98eba1d44903936082bb2efc74f95810716481a089c31b2a5e00b408983e9189a29940ae84e7063614fc00d81f3136a1ec41e485470b2e166439185df0d9216c4a889114879326d438088ad1fca16520aec3e9022600b400d87a706360f246908c4d14ca505c29681f30a0e2f4c24d815d26b50f2600d83e9022600b418d853f0bbe34846268a65282e14b41e4815d829e307c5e08bc91c96316a089c7a707d20c6c01687b681ff0d4c176815d022604b47f780fe8f6f00641a982ed004a05841c18381069a12c42838bd3293d1e9e016801b07d2299489187a7189a3484a0b852d19151e9e1f486fb063614fc0b083c922e116564e78bc120ce4f4c82d8f12808f273c5e080470a5a2f248258c5a808f1c14457880b0ffe011c5eb431b8f6e165400d880907d20c6c463885f0cdb17b4a0b431b8cda1bdc18d941105da12b485d900f0b621e9a2cac5950cd922a64b4941690130fa4532466d8cda1ede2739567063519b61f4801b0e0a22bc3db866d14ca2022336c31b0f6e00b41f4801b0e0a22dc43c866d1152231e38a918e9153300442f8b29291d19b633691a718fa2b2c81290e51aad20267288ce88f6f0c6c9fb8c8b07d2006c38288af0da61edc6bb919f153d1ede37d87b70fb250723dbc66929dd1e9e69f93da8d5331645a78b528d1304049a845e18e261c546a0459f8e2e1c5461544d18952330218dc3e900360c6c52f8a6509a21a9435887150e02300445793ff0ffe31bcad08b0b1436405c57e431b863616561f48fde89a31ec437386e517c229ec8ca8cf286370fa400d8a65063626d438088af01361b4c44b88a517850c6e1f48a650036026c18d43b5a82e1a94268431b86360ed2268c1d724790ed691e94830e2a4e4463a91a315350ace05d906e805b00b48c6802d076a569415944238d9234e446343b585661384016828307d2006c08389b5076a31345328a83184615cc46a8f2f22990ed60838c4d14ca051c91e42b3805a463401695c105660dec4da83b514be0fa41b7801b0bc2297c2cf42b3805a57041da8fe3005a0fa419482b3084639743988311260224fa211d07f13b21bdc3af83291ef640c43d342b3805a463421183b514be0ed41f4801b11e613441948351253e0acc97e8c6b215a0c7409c913d05b60ec42b394630e4a1472268c329075a0c4409c954d0bbd108e1da8a5f005a006c211862f1cba38ec334941688470ed452f83e900361b4c2688595189a26d437f88af0846225a2cac32906a2528c94f92fd063a04b4159913d292a57ac00e8121029913461da8a5f07d2006c36984d1189a26d437f88af14ca225a268c3b514be0fa400d929f25fa26d465a868909a248f21dac02d27ee16541f4837b076a006c04d85e18b9e229484445cf997613ac5654595805a16547af43b5805a4fdc1da459f989a48f4211ccbb167a108c0849024876b00b41f4801b076a0dbc1bd8c4d14ca026ca41923d0d521b948c68d1317fe436c54a43b5876a00b42cac765065207fc1d887311cba17821dad12b0769134665d8b3d141e042421143b587d2006c5328f5f06de31346ac402d8df60ed40168c8f05bb139cab3402d876a00b41bd8f5f0b2a448a016c3b509ce00b416e84d10f6e2002268c8a9217e173a16ec3e90b3e13440169125101216b437c909305b920261da84e709a21bec404459f89a200b42cac53b0eca0ed4273930120a244f42ca859f13120e7c1d3831d215a04c4a2044d1a2460ed2016c4d1005a0ed427387b78652046c0f8814c805b0fa41da84d1005a24e437d87b712d616b437c82dd895a14d416e90ba92d71bec27388098c7629523dbc32905da25ac25692ac89a30ed437d84d12382323a268c6fb076a323c37d83b509a2139c194880903fe052c9028e4c89a30d444048c8e876b0ed427084d0876b1344abc83b4884732ec8d08b3c876b13441f48a6500360ed40838147179d0ed61da84d120a2108ca1885470eca006c2fd8359119a1edc5e0cee51a3913461da84d126021bec49f873129dd134626883e92126299400d8c4d231e2f048c383b497830fa42689093189a) (q (ReplayFast.packedGroup 6 0x19e44be8083084244ea16ac2ed06de2bb416a49a986aa07c41c4498999422ef465c8caf14b91e9e92487a7214240d2092c04f024925e65f893f517b1224e37b889283db04bc0f6814a92e72a742988cea92d7140c82e45e98a82445c2f449698cf2499c21088468f6f1c4c3db494d884240d492490e7003a04923dbc2330f6d164e17786f720d6164a276cbef175213b45f249378842439a482c41b0f5d1ede36a87b691eb54ac58d44ed8e2e13b2479cbf30a4e2f6a466cc650a4e31c2465c5bd154d231ea5a8c00913f14a467b8cec870f158437b8386913334fc9ec4893870a515242fc6791d86197c8ea80831de1057e364893b02be2612423d11d0cbd20e687788fc90671fec2d5c3530b921b242d547fb8cf215141a987fb2a2e17223fdc1610e891f8e24b90688c37186c20086168f6f1dccabd89e28f4f19e405d841b0ef21eba2b1c5632b091de633c841b08ea2c1a1f5c3ed07d51146228894c8d2b158c34a936a8e8f1a6c95c827900690e2608c83888c4b020c92445c988421dfa2d5c54508420fd49688a750e8d12462a2842102b61482100d32103f21d941aa9431040226a42488b08847700cc11d45a1846e02c22afca430a5e2f5a2a9c89f0b562332269d4531aae26b468a44cb8ce62cfa1f2c23114310a0e1fa92670cfe4bfa087c02d021e337c130c4d3005a043c1308cd317ee006c108810127b6132a130c02d021e2c14016810f003615a426988a50aa6157c37387b10e2e1684108901702020f9437b801b021e00b44ed826105050f9645283e512f249ea2d0cbfb13b62e922afc01b17be0844080810926a233c22a9c01b114a29e454886e70f621c5c4ed8a4689f70bcc3d344cb8df62b8c530428385062e921f2c8a51a1a1f8c5fd43cf8ac21bdc34987512706157c85743b5879e132a087c3b507ca134c0878d2912e613ea087c10f1791134e0168ec087cb24e41dac01b076a28ec9dc87b6876b043c00d802d1d820f941da93b9042204245af43b5876a2ae21f2c7fb14710c6e08482ff0b9250d213fc6e717c9043e087802d00165704269810f04fe276c52f427f84fe006c33893b91a5220e213fca3b0ce2006c1f28552821f043c13f831b00364ee4298852914564fdc511431b8a6228f4256904d146d09fe18d8832821f006c058802d04fe189433888a5148a2edc2d0810f0d4a1c0429a84ad2ace4f6c45788b7209a139c08087c110f205dc5f9427f803609fc00d8671114a34a42a983cf1605189633884fb8036224a27cd04b06ba211a269c671003613ec69484d30dee189427c8a3d04c3098438190ba89f319c469484f88c4b19c418d815d0aa608b41e78b3689a719c469484d3148a3224298815c89f719c400d802d15824ee439e862510be1b7c44c84fb118e14a42988a2b1d121de2463c6711125226600d93b90ce22d1c449cb290421217e00d93b90ce21edc41cc553079e2aaa312c01b0ce24ee43128717107214c45054839a772229483c87b08c4b28844828b4c89a719c44828a4284ff19c451d88a504fe154a1dac625166a0ed426946a784d20cd22a9c6d30aa61a9c352931490132cbc51a807917411fee9dc8a248fc7042410847b7a01214b42978a248423084435286b127fd052637a81488f4f16ec3f1477d8a6a35fa02cc71b00b1174e33b85d2844b16dc1124757895e41b227fcb7309fd1bf63668edc84b7096c6474081814202022c9c37b0b251926324947085fb14bc17e40cf819e24da345c75d0ead174e05d8e56866f1bac465430f81960c3a058c0b10ebe0dec00d85fb066d16c634e8f7b08f6120436291148b2b1b9c58643b58ce22f2219bc02d076a0cdc76085951a52165e9dc8ab08b2b28f45608ec109f32cfc269c22d02b90ed6058802d066e0e8c58e802d1d82334c5fb8c45188e08ac5c643a386a2528c49f433784fa02c2182c68b0ef90a0e5238c27186a13ac8d1427f879e2f6a0a7c32905a9043ea4d87b0816300b408780b1029e327400d93b91a522ad20aec363223e1ec20a7cc090163043c01680b1029e3b0400d8b7b15624364457823116520e8a0a7c10f167e05745e4814f0a522fba0a7c01b21b2053c457415d81624fdc5de40b1803643644578713021e00b40588b7b02ba454c2d8415d80362dec7608336829f1c4caaa40b18162006c3d390d9115e21f426940b1829e006c86c88af10fa1b8c59a8b37154619c41da82830161053e00d8595029e2dec0ae8671197a4d5c0848a24829f0c6c00d90d9115e1c4caaa8b35166e287c3388f24821f00b46b5801b21b222bc3ff86e30e2600b45c6859704fe3b040a78305021e4edc3d88b9f0df9043e5e2810f17d509fe0168b8d0b2e006c86c88af0ffe1b8c38986d30ba63b0413f87b109f2285c51f822b28b9174e016801b0dc61c4c7608a5b0f61165e00d90d9115e1ffc01685970ba63b044528b9f14d64edc5e2852d17a1174e86c88af0ffe1b8c38988f50f6232f433a8bc514c608aca6140b181620f3c21f85d28f4f454c38990d9115e165c2d88b7b158116c65548aa3155614b4aad459795e22bec2968aae8b2b20cc55744d3a6822f5c1e78bc887cb0f3c5eb43b5879e174c1188b32866f34a44528b370a5a2cd218dd01d14750c165898af10a522aba13fccd3112d057669488a5143e14c459a414f8236274a089cdc704ae) (ReplayFast.packedGroup 6 0xc441d482da810308bc1b783290df20bb42da8ecb253e09e41ef947102c655745cf85170d7e484c55f868f0c2209240fd8237075a00a4040810f081232da1efd47102c61be417685b51d961b3c394872124261a3c1d4c1fb029d0d86a3882ed0a1e144428983610df216d485c436186a21c941b7872f253e09e41768a790652053c07c8aba86bf19dc2d7903f14f6092219bcb1f16462e3a0ebc8e31721042e1aa86dd0ebe28e2082c1cf13cd03ae08580eb196e2ef40828c1903ae089c8688807117235f438041d7820a306407581d719722ef40058cb7066e00b417290d1279a201c27388b91ce61c044078800866f2d742298bbc820b075c65c810503ca29720ebc0eb196e2c140eb8c5501d632dc86c88af0ffe0cdc5de822721a230640828b9f14b90cde5de80eb196e436445787ff066e30645ae93b715cd0cde0758cb7005a19ec0828a5d0a8a1b740eb8c550c060cdc2d78106866f03ac65b82d5953200b20ebc0eb196e436445c882515ce2d740828a5d0e863e041ac8025183104165de810b01d632dc0b48105021e089c3ec86d303ae0b54190c71f2a961ec216ac1051612322a085c0eb003632da082c0eb196e006c0828c970a5e042a082c0eb196e006c9ed8101020a03ac65b82110a5624e46544105820a0ea2085d123234504160828cad02d20812082c0eb196e006c75140eb977a482c654810b01d632b40828cb915ce08c416a822f19423064829873e85ab2b9c0828cb9241632a40858c5519421cfc46c88250de1042e1ac810b183204141178c5505da1bcc0758cad132e075c196920b28aa0c846548ca102460b54386870f0e4e18741a3821b066e325c8318bbd191619c429487be866f32a465c8ca10a961bac27484a909c600944328a5d10ee4d7216ac1051972152c375812301d632b40eb84e70a06325c29384a909c6218caaa8b5c845f1bcc3b1832b05aa4172085c359020a32e41ae8c55177a1d8c9058ca90bf625ac0858ca081d70cb4379920b195203ac1ac8ca1045e31543b185fb20ba25ac5de8a5d05aa325c08483dd183108be9058ca9020a32e4650854b0dd603ac1ac86f3065a26540eb835d06be0d8460c82ed28aa0c84091822f09ce140c64b86d70952149c2718c9910c6219442c889710ee4eec9e28577131a10d41ef422f8e1a569c45940eb8cb2041465c920b195226540eb8ca10dd61cfc46887ff10b21c2c62a836f20ba22044b58bbd147a30642738cb115ce325c172822f095229bc29393bb01d6225c4538337086a16a2385c1051972482c6548ca10e7e23644128ae70de31d0c5ae4659a41632a4379832d020a32e43788c550cb230641768321024632845bb8945192d1bc69058ca9020a1d8c2fd896b1312325a32cd20b1952041465c86f10ffa207c8748bbd05ca0be4650865911a2202c8d7828516b91bc69058ca9020a32e47f2865919411336378870a820b2ef40828c19100a315490584cc900b1bbc19587a0899b32a40828c1905da0e14377875b0ed20cb464b81e5201a0c8452e8139026a51da085cc9713822972082cbbd0eb61bcc005832d0e1632c480684e71942133464b920b19522b9c1ee810b020a20149db8b5c900b1bb425485270dae26540eb87fd100a201c660885d0e3e4eec2d48b098cea2d72582ccad001632e45de8b0516b90c6e297831a960f0b3c3f64b0580362dea57ed2a51fe9176e2ed802c8fdb08ac66787ed276d29d654a8c7684bb3de4132825d1eb9232e2168961077a496211ec8cb047a2ec41158b5092b32daca348bd090bf006c37187b08403156c10047fb8ff61c223b5c5370cf245fa353c6b50d4e1daa2e4c75d12b115f61a985390cf210842e492d114ea1afc364857d10bd174e8db85d320511de61f485af2b3219ec3fb89290152123c3bc844f009e021a21cc6d50cea21f43f48897268210e414d4aad8dba2ab23bac4910ee92bd60e58af08f4f17f4969424da5fa093415545ab840a16ac3d34af188b610b484c4acb807e0174a1280c91e210f165b782cf18cd03861e280e08b37182c5f4859a95732c3455acd6718d92abe1679162878f0f1ca884aad8cf63fc2555c6f321bd2a9e236846b1f751f4e06094330fa52a8e06f90688d4311d43504aa18a72411a54dcf6908d23dc2460c01b11811c2e316870a952b2c741678b8c8b3711f42cd4a91a19e1022541c1d92a4d29ee31789b307d626044944a79a5fa472c1a34a6f994232a45bb8cb894d72e6c54e894b19d5248637b892094c739648c54a6187861472511c9b31eee2c1a490c921070e560250fc22707d11c2633d85af07d2108489b41ef943e07ba17eca2305f916ce38485b326e5297e1278ea48e1332fc69f870894b704540164a47895a291a52ac67f148a43f2523c6df2ac20862522c5af07e928fe319836a947b1b5c36c8bb8933311dc4cc4a3b9a2e31f251cc54522f928de36b86d917a128d630f86351e8d28ae16c85d10c7a3d1a474c6d511d128966ad85271a35288e5cf8c5285fb1c4c3588d5f1a8e347c55084e905f9287e73795628f6f19cc3db4a17846254023a6c74d17dd284e639852718cd283e1678b3e941716f421f8527180a2ab41188b3a93c7278c8518ab093c708b41198ac0893b441424e49db8ce62ac2169c6f30db60b4c18e49d38e461cc41db49c99ab614a467549b9814e)))) (q (q (ReplayFast.packedGroup 6 0x3d946808f71025204d476741d381b239d401c80bf00ba074c7b4846b05fa3dc406f8f5b054a036473a806701ba3c3c05f878103fa21ec0d48eec83a7074c7b782fd1ee216047b380df1eb60a9406c8e7501520ff48dc83f32032431c2f183b91ed61cdc2338433082244cc42242fd81ba3c3c0d780d91cea11b406f8f5b25da0a5685489f283a7037c7ad82a501b239d401c806701ba3c3c05f8cfb0f02074c7b8846d035e21ea0e9c0bf01be036473a80dd1e1e3d9c01c8cfb03a61e1c3e787830f1e42a47ad80a9014e37440fe8eed02da06a4433890f03ba172c9768f6b1eb20e4c755846b0a2a40a491c8f6500a23da419f865d0caa08e41e08e55204217620fec7830f1e1e047b380df1eb60a9406c8e750072019c06e8f0f017e0a54630887b1eca06ac76780f500fe10cc0fe407f80fe01f4143816925c23d6214ac46703fb14647b541d38f121fe43c1878f21523d6c15292631e5a010c8b9828d086605b41688f6b1dda074c976851908da3dc20d9cd9d0e69051e14a8147150a0d9c0d981fd11ea3074229833683fb2a140a38367221630940d981fd07be10d417e41fd984a06cc8b684530a0506ce6128e4f0a2207f430e8577028e19e40d9916d0e3a284c1af8f8106ba08b4410881f10fa202c7f286a70b9915de0a38421036645b452291b70cfe09a450982cf1f020d7441093b310161aac19a4511828e17ec54241fd950a051c1b3910b184a15dc229851122da0b3c12481fd1c9e398c3a64511a2da3074281c35d29723002229c4350e990f7e0d988cc866f31042938c30852b0a5400d948714490a5619b874d07be1b740a38a85144a1d6c69d910b08a630942d78147036645b438e822b276e200c3c2820d04d20a541678a1288a730942818435836645b45838a1287bf45b438e84530e9a144421a83df046624cc94c451186be1b6c54281470eb634ec288916c88a71d340a3916d150a114c11985ef1ade1b6c3ad85a905ca434440187850c4626ac2df46239206492403b8189186600822d4ca85028e0d9c2d445ef828e2a142f785fb86ce442a2f7d16d05ca26ac0a3899b0a05114e0a381b322da2a1450e868f06ce266c22985ef160e17ea19bc337184915de0d98a12866f0cdc3a642fd83660bf219bc147085606cc8b68a8502d208ac19b83671826434440388b900221c1219bc22b0e3a0b3c13787011cbe1aacad088030fbe1e14a02829505364dec01c87d284df0b3c115871d115e22e43f487ff066e0a6a012c35305da0584012834d06b209a455741b38366051a0feca0b087e149c4ac41b383fa09bc00d86d5150a45b41b3871b0e3a188c2bb88f50dc606cc9dc90d517462562311c1fd04de006c36a8a8506ce196486c88af0ffe188c3a641fd83fa5664075470b8842174a378c6dd14711b562708a848d1f35242938d048c4b1d7c33c84210c4a1dd480190050cbe19949308ef083fb07f46124659983640744794623a2da1c7469493b708a507f60fe826f06be40743a641fd950a0d9c8858a850216393c137916d03fa355431190d9115e1ffc9db874c83fb2a140858e4f14aa09bc29381fd20ea33d2137c26f0e990f7e5428cc506ce0f7a137c26f144a2a1436e83550ec628e40a3426f84de0d7a2fdcba315f517be6a585271a0d0caea2c881884df2a14292835504de4a44512426f944a051c8b68233150a0d9c33c910b05ca140c135826f06b246b2137c26f058e0cac18845bf9aa6149c68745a99852149c61d45779592149c563426f85ca45b4119826f199d144e66793250fd51446119871d2532221440390d12215140e68a85271aad114e61c8c26886b342c2938d4e87bf30bc2938c3e86cf20cc0834361839a47c21afcd090a4e353219bd5a105fe0ba4412874321d606b43c885270f950bf65d68527175d0ab6a488c0685071d942fd41f584f207a20b1c6d92625044e23985be811f1b5451b408199564dca02bc003020d00de0fa80bc8007015c1a8929f04f20bb40408a7906c2044c2de86dd0b5e19dc39a875f05061b141af8b9f12d2023c058823500a200dc1d4947102c60d4439a875f0c064a7c13b82ed1d960dbc1c893c30a32109405e80bf065207ec1d680df055a3acc75a8ea11d6e000c21b8cdc855b0ab417e8fab1e463a3c0dd833685fb0ab455382fd06ce3c3c78c8f170bde3c721b3c1af066f05c4af342fd9cea3a14a4e8e82855b3f147458fb11e4205c48c4428386a20a0a089c057003602041178635046e044c1948f5282270d441b08057046e02c411780810c6a044c8aa875f055a1b143618968855b02041a8929f04f20a0e1768a792ab9044e02b80b100360d4494f827905da020453c836f1c36377c1568283102e1f5408994068507006c1b78e1b0d7a1afc198839105060d9a067c33717f1015e94f827705da3b2c1b78329134a0f7c21a8057075a07ec21280bc80af2e7c94f827705da3b2c1ef836f06a209e40408a79065203e41639471127e015c21a8519045e0c7407a836122fe033c22982272ac25234535871305fa302a229cb2b1286177c31a43df86520dbc1ef443586de0d4494f827905da020453c832901f242b4765893f06c20ea6423851c866f0cdc5919575168102062da86f9253e09dc1768ecb28e2058c04084250a3602f436787210751020694f827706de0ca404083df8e46) (ReplayFast.packedGroup 6 0x3db404c8f7108be02740718e7481d3027473a80411eda02647b8845f017e15c4071cf67086e51f48d5409d80823db404c8f7108be004c05f80d701aa3d6c7878571013a0c547b283ad07260a8c0f087c903a6038c2ce897a813b01047b680991ee203547878571017e3b3c31387cd21522b2c7b34099802601047b684111e1e10d47b38acb007e1e043c187b50f1e0f7c77680992356579c0748e748133027473a84111e1e0f7c776816b1d56004c0788f67013201045658781104e114c7b68f391ed60f044ef8d732acd0f7e7b3804108222b2c3c0882703ba3db204ecf67008210445658781104e3c3c7b683df0139114e2298eed02d23d9c00984111e1e10d40208f6d159600fc8c487812bce39d43da80e981ae3d6c1c98f65062a054c0748ece88a705a47b3801308223c3c21a86cb0d8e1b340208f6d017e029c6e88acb231242a473a80d71eb63ab428c8f591ed6116c7684435835a06ac217cf65062a3b3a209c8db1dd910467b380a10152029c4f78f5b014a278473a80130d8e1b340208f6d017e374421b84111dda46244f5816f051a3aac79680f100a2263c8c983b90b7a4f02208c0a5014e02a44f08e7500823db421b80a113de3d6c4f5807f80261b2c36386cd014e3744143807e83bb146404ecf391ed501fe7568f5880273d9c04e8f6f00fe39d406a8f0f00823db42ba80d71eb6004c04c8acb0f16215c2458af11eea3dac1e09019237a17f4206407f9ece01fc05080a90026029c0ee8f0f13de3d6c0208f6d13e627ac3c0878b051a0a1c41388571e5a3d648c892391eea18fc32d8c031ed507767b3809d1ede00e467d878b10ae1e0c3c780411eda15d400991ab15e2077204ec4111cea02747b4841300823db422e80bf257e27ca209c41100fe39d2208c09d002602647b341d386b20e4c63083ad12ed02667b480bf007e104402e87810f1642a442b80411eda035478780d71eb6117405f8dd112c23dac28c8eed00d206a463080991da23d947ba81d31eb1104602081fd881203aa04ec01300823db40548dd11ece02747b981fd1cea035c3218f5b242a1e24154888b1ed626cc2f18337803618aa0fecdd10152004c7b380411eda02fc21b81fd1eb60cdc8848f750822577c3a4858c88233d9c0208f6d086e004c05f8dd10c0e183428a8f6b08b6121c2b490c70e9e0c7a19bc29510a107f60098f6700823db421b8dd1015202741638643066e0aa42308f6b1eea26cc28a8606813b100430091b8802701047b680a9014a029c6e88f7108be004c2b8856d1e1e3dbc4f080db1cea3d6c04e8f6903fa0cdc20087a707f2310c2fb433780823db405f92bf066d07f600980a5014e02a40208f6d1ee215c478789e103fa39d204ec0a5014e02a40208f6d1ee215c478789e11cea07f404e8f6b014a029c05480411eda15c478789e11cea019c06d8f5b08be104414682871e5a3d6446e92391eea18fc1528c632322153c8cb88548823029405380a900823db42b88f0f13c239d422f80bf0f2a228a04ec0411eda15c478780db1eb6029405380a913c239d422f83bf085e0274736878d04e3209c208409d80823db421780bf014e0a341438f2d1eb248e431f8413104e418203fc04103fa3db2009c0411eda3dc422f801300fe3dac21a8e7501ae3d6c152829f04e23dd47ac8851215223747b39263013910d67b880411eda117c05f87d113e501fe0208f6d08be01fc427883f00823db479c8f66866f31a447e407f80823db405f8487085e39d406b92731eb5004e0208f6d1ee2117c03f8e7501ae03547ad82711e1e01047b680bf0003214442690a90026000402e4271808249cc7b6407f80823db47b8845f017e019c03f8ecf037221ec138407f80ce01047b68f7108be02fc05480a7014210d478795eb066e3d840718eed1eca03d401c8f5b00823db405f89f30f061e3c0fe807e886b019c0208f6d1ee2117c009833780823db405f8271909a121c0fec4371ecd07761ef8f6a83a7196c64685150bea4e12020c0bf01b239d401c805d0f061e3c06c8e750072037478780df1eb602fc02081af035a06a40d58f711eca3bb476780f50a3201fc7b584331ecd01063c387cf0f061e3c3c087b501ba3c3c06c8e7501be3d6c05f80a700823aac0b8914703ba243c79683931eb240a410a8f6506624a9c8bd8eec808301047b787830f1e1e0441881d31eea036473a80dd1e1e037c7ad81fd04e23da47b388731ee20f7c8b9890f066d0f7e0b6835f8a323bb219fc9eb00860a1c19bcf2d11ba3d62138c04120320f043c1878f0f021f840e98f7501ba3c3c06c8e7501be3d6c05283ff092e293446f863f1eb20a7c487828702d205b41388eed06622b140b341fd8f061e3c06c8e7501be3d6c7b581fd1ed203ac1ff86431ece10cc908905500860a1c2de8f2d1ada3d620fec0411ede1e0441881d31eea036473a806701ba3c3c06f8f5b08c621d44fa8c6109ae178c7b291b11ee1010606e8f0f03a63dd417e80bf090a037c7ad80d91cea139c0208eab03fa0b2e1fe80ea80831e1c3e787830f1e1e046e78dd302e2451c8e78f370082077c0ee890f1e5a14a41658f5911ba440c07e8f6a85fb06bc0d68f711a023d920fecf690f0e1f3c0e98f7501ba3c3c06c8e7501be3d6c05f81fd08c62a6c7b58d010a323d94776839323c907f63c0806718c2)) (q (ReplayFast.packedGroup 6 0x215c3c387cf0f061e3c060800f0ad2121c22f846108b63dc47ba8f6b0a3201d419f8eed1eb6030c0208f0e83330664075424788ba05fc7b341998a0e003a0bfc045001e15a418a9425224242620b3c3450f9901167b380451cea063478781851dda06a400781690ad200fc06ac0c9218a077a022cf670182003c0228f6f01aa3b3c0b4856923123db42c88f0f0c4e0a543e640d582ce01160228ecf01aa03de776800f0ad227cc3c387cf018604c478740d582d205fc787819908663dac07b80998a323dc203ec2772ac90116273809909b23dc4007804502d215a406a807d0f261f3c31381dd83e63c3a06ac123086e3db42c3814a813301140b480990f2601f42198f6b01aa3bb40d8824681ab05a428c817f1ee203dc787409982d2003c2b490230f9e4dfc3138eed02fe3c3a007c1dd1ece003c04c816901aa10ac2228e75033301140cbc9f30182476206ac1dd01aa003a052cad312f1026600781dd00260264222808881330774007846f014a02643f240a59cea27cc3c1878f00263cb4250842b13d6010c64a8f5b224a20d2007c0a5001e059e09a8f6e801f3d9c01f8167001e39d40cb8cfb068206347874197801e39d400980a51ece3dac1de87810f0e209c3e78197039a06fc7b88f0f0f4a16140b4842b0111065e3c0800f1cea0264052823902ce3dcc0c8801303ba139c075840b08e202f414e800f1cea112c0cc8f6b1ece37440b4818d032e061478787351dda032407b81a924463dc47ec8f74847303b44ef400f82ce3dcc0c880a509ce03ac2058f671ed60ef40ee886713e60304219878113d64f0441385bd0b8e3cb4028813104723c3c7ac816d050e003c7768f5b1eea071415c88ba82cf3d9c7b583bd03ba03ac1ff8f6908c6059c73a89f3086606f6138878082cf3dac07581dd07fe3da42318f670026029401f806d00de059c0b4818d030a3c3c77680c919f603dc0d487811ee221ec23981cd053a02f20b3c04d0132449c052cf6b03ba03ac0098ecf014a100c1ff8f6f1ed2136c166809f1cea02242158ec6814b3b3c7b58f671ee602947b78167009a014473a8f2d1286171c82a40a59ece077407583fd1ed2118c0de809f10ea3b2473a88370c86250c81180a5148106f60ee80eb07fa3da42318f7300da3d9c26f8f71037a05a4164815188e600fc7b48191002603240d58e97220e48343c085e70f6a21ec680829d1eca02f41ad81c902a23bb20dec1dd08e603ac1fe8f6908c63d9c01f8f73077a01b400983410f0220c441389f50bc6179c6808f65027e3c3c6308f5b241218fc0de84a082cf3dcc0c88ecf03ba03ac04c84e702ce13647b8847307be052c3418d9322ea0df453143df89ce3dac7b3816910ce39d40c6814a82cf3b3c7b58f67013200fc16683410f021eac9bf8166868301844f986431286290473a42cd9ece00fc0b488671cea06340c28f0f1dda1acc67d40a5830a02920eec1dd1ecd018e83b8001835e03444288853000242a43e789f300c63b6482b8e75059a3cb45208f5a83bb0d047b78f6d03ba3dc42b6845f07be3c3ca1280f70f1605a442b831521310f7e7b681dd1ee2117c1a08f6f0ada04c476784d9037215444368345a15250920eec3451e1e04c47678f6d284a1e043d5882703ba0f7a1a2c3411ede3db407580991ba215d41a28ecf039a101c206942508fa1e043c38567104e1f3c57a900d03ba3dac4de8eed078226cc28a80c30bee39d40268a5887bf427477643459eda0d047b7857501a250943c3878b0f9e215c3138169062a12321a0cf6d027e04d47878ecf1ece50943c08827068a3dc40ee83411dd90d16a12878b10ae1e1c3e780d10ae2117c313909902d20c521a0d11b28490c56009842b086e022473a42c9827e3c3a0f0d1071ecd074e806847323e245d499b4167a8b63bb207dccb30d323dd2074c4d923663dc204cc0992acd028e22f856d134d02662808099085603a204cc0991eda3d9c25b803f284a1e0c41580a307a63da41de90191ed503a67b380991eda12dc0748f6920323dac01f80e3a84a10b41de80e281d33d9c04c8f6d096e004c1dd811b011239d401f9425086e038e9da878281333d9c0718f6b077a026425b80130236022473a804508660f4c417878b13e5038e04c80d5802611bc25040a5a6fe3bb204cc0992acd027ea3689f2813310ac09f80991e1d027626d8ca0813312dc7b380c9013200fc02e87831056028c1e98f69077246a204cc03f07fa01747b487831056028a03fc2bf1eb101ee09c8ece8083118422f8f75194a3dc2009c09900261b340208f6d00f601fc776851f0a6e027473a816d02de3c3c75580db1eb6027c02892631e5a3d9c14684371551027e009807b00fe3bb404e8e7502de3aac078809909ba466204ec099002601fc26e8eed00f605a406a8f0f02d63aac07889de80ff01ec0b480411eda02647b8845f0026029407d834102ce3d941a281bb1eb201fc73a80d701aa3d6c7878ca30ae20e4c3e7905680ff004c03d816906823d9407d80a502ce0d147ac80991ee206ec0208f6d08be02fc14a94c480f701047b680991ee2117c05f809d1cea03a478780db1eb6038c2b68f6f03a604e4767807b1d7601fc776407b8072019c3dc87bb21521e4c04f88fd059201ea03fc0db1eb601fc46141d381323dc400981b9037610ba071c0bf0082) (q (ReplayFast.packedGroup 6 0x47b5804108ca01743c08787106221a48df8f6907fa3dbc2b792b680ff004c151829f054a3d947ac8f7500e6460203ed0230f0e024c0f0407b80760352022c0c920fa03da020c04103a20112031c0e71dd901067b8801300c611cc02084a31ece00047b585690b0203ea020c0011ed601047b4846300da003c75580131ece018c23984031ee6032490691070322179c3c082fd10f60a7405e81c9039a3bb4767816b02a1018e0208f6700023dac7b6842d01a23da40e5879a808300047b580131ece01047b680d129e1010623e8581222100060008e7500823c3c0078eab02e2030c7b3804900fa01fc21581968003010478780891ee206bc03184451eda022403d816900c611147b680411e1e02247b8857108be03442158001090d02260208f0f001e3aac28c841280f7010478780d11ee202242b881de80c701ec7b68f6700c60104787800f1d5650943c087b50a3207ac776406380823c3c03d8f6d01a23dc40d785710112077c0b480628113059c7b3407b80823c3c03f807c808301f400980911cea01042378445011101067b3807d00ea004c7b680cd013201ec7b4847702723b3c02080bd034e4bea020c07500fa3db403d8f6908ee26cc80c84011ee604e476785e31ece50943c4888b215203340208643066d010605b801300820adc41a8f652bda3d6203dc07d00f6117403e80991ece50943c087ab2152033400994211ee2146418c8eed053a01a40d890c08133003c75580e500f502460078eab01223bb40b78f670092065c215809c8123019c03e800f1d5604e476780e50a323dc40dc809111ca0a7404c8f691536137c060812a8133580c03e409180fa04e476785191ee206e40078eab01ca019c7b3804900263db406180c702d2024422f8f6908ee406476f8401053a41f41a0409188ba0236a1084df0f6620ec8df407d801e01f473a808d1e8a3d9c0098eab01323bb4073842b088a3db4048808702d23dbc8ce87a90f0e5092048c00f1d563dbc2608049009e3cb4a1287831056422c1ec8bcd022102360078eab01323bb4073807d1cea3dbc0098f67011a05a48ce87a30f6a054c04883a08147161c25040998132103c0748f6d019a028a07ec169288d03a603e8e75088a511c03e8e750a323dc420781811e1e0324051407d9ede003c75580c101d23bb40b7807c81d3103c074809881e7402c7b840e98182028e7b78f6b001e3aac01d80e901463db2078c00f1d5606fc0e284131e1d03a67b7801308de03a4250846f001e3aac01d80131ba210ac2228441088639d402e81970f021e0c0b4817102de204c3d5878f1e1e3bb44698edf28ae3b3c14e8391074a0e6c9028f5b1eca0cc419f81bb06d21ce47ba40e981d203b624a80ea81d315a47b7800f1d5600ec7b38815098201743c08787106221a443984f71ed2541c1e090f31ee609245b440c39eda46247b3409d801e3aac776816f0182004c7b391890b963db47b7846f01131644250407f801e3aac064807f0f0e1f3c044816902e2511c73a408988de004c25085690b02077c0d78f7080ff03240f0407d8b963d9a022c14d001f01140cc8f6700fe3b3c076800f1eda0c54ab382710241003e04e8f691ece0664022800f00fa022429d84cf095e43cc01f8340811301fc76780ed047101f604e8f6908e201f41f9809d1ed20664022800f07864a3c72c407d8f0620ac04e8f691ece0664022800f002612541ff80891ee61c4401f8e7500fa0ee41e083ed1ed610cc81383d480fb02747b483ff1ee606440cc800f0e22125403f8ecf01da3d9c0228dd100fa1b3436386cb131e3cb44a185dd021e171c58f407d813a3da40098045001e12540448e7501820ffc7b981910f0e1f3c3c0847100fe3b3c2b481311e1e030c776920511f60a740748f7100fa03f428d8f6a81d346f437c909080fb01fc767800f11f614cc0229205033202747b483ff026212542cc851d0e4e01f4526407f813a3da47b381991ede011400785690026374403f803101e203cc0778eed007e05fc7b6824706821e043c387ab0f9e4dfc79880e91ee212542c380891e1e030c73a424788e20ffc810417f80fe02747b48f671ba205fc23091ef1ee901fe091807f0332052a03fcf67008a003c009807f1ee2161c7b6831504e2562c73a407f80fe3bb40cc8f6f001e15a426c8f310f66408c435878709e212dc11cc04513e604864ef8e7480ff3d9c0cc8f6f04723dc426c81b9048e01fc7b6845f02fd01fe02291fb0332559c198809d1ed2004c2388edf02420a740078569009a014473a8f2d00ce27cc060878116c21f8423692b100fe3dd2123c1990246052a11cc123033214647b5814b1ece003c2b4858701f72bd47b640f7807e33ea04ec09d0332559a04ec045013a39d407b82391d9d03de13b800f03323dbc1ed84db19421254203409d84ee06647b7800f048e3db424a809d04ee003c1238f6d092a01dc29e8f6701ee3dac22a80c108c619ec33c920d0016178c07d42779ece011400980891cea09dc7b5843313e61e044138c5e84ef004c02280891cea091c7b683db03323dbc007856901ee3b3c26d82771536161c787835f0f5a030a07bc1991ede3d9c4f98781106221cc7b8851901ed09de02281991ede3d9c007856909b646fc41b902310d24dfc27a8eed021e03bc7e9409d813a3b3a138c9f30f16) (ReplayFast.packedGroup 6 0x1ec13f870080f719cc45788b910fa1fa421c882526820a6c875803f02ea065a037c02500924ee2029c53d0a7e043a025c5971581012600d802597360b648428237019e28d4515804903224a746db90cd268a2fb4595804b0a4a014c2d185071af6398c6278025153a25cc297928b1a35012e595871f1fea4b7c62388250fe2201c1348359189e43ac14d82ff05da05c41a383531539012616c8237210a033c6db8a2b146a43340258d6900922e6c292908505b23cec2b48a01180e320459585a30f3235ec3ee88211cc6099c8758743189e09041ac81ad05da4fa40998ea902e601ea025c237210a033c5158053009635a2029c1472b4a07ba025c2d9046e42140678db7219a01263b88c06808b567c6ab401180221514ab98455083a01142b28519017a06840cd87270dee3a741c5875305860124099811914b2194a024c5c3063d01162a280112ae6011428f81a10d8a1c9c3aa8751058a0e3405e40459aca151422a841d08ae0044ab9816102b6146c05e86f7008201147ab849d0e421c9c025898f07161d641618f63071200d452c95b529a618d48c540118a8a55cc0e880490d7e1b14256803b00a600442a295730d7e1d6c0ca8c9f08aa14549e34053a49206540c08744807701040fb401180760d9c00840498dee01bc2a29573163202f402080490eb6014a037d24903022612029c36700762c540e88011a91a051c02980111896421438f882507322b845da8c1716ae1fb463f4011828e006c008866c80a74bccad488a114764ca400d80110e0a22bc45688b90ffe20941cc90eb156a283c5a586e70952330408e90d0809300ec58c85452ae602f4020816900921cb41a9818f0326060c02293db2492115422b854705021074805838b0ea6566c16189b30e6e014c031c32d0891014e16c81d100de0c7c18e82e314b204e4029840b044e18740318f8b1efe055477b406f85b2074409b8143064e462c1718a590c3a014c11380631ff23bec7c18eb10f7a3e72008ce9b014a00442b98aef160e308a031c147210a3fe438288af116e1ffc43c82f90af22fba024c0bd0de24eb436d86c107161d4cacd86930c6a187c70981370ca501161c587548083156c8b3403b83e21d7c01d8545200a158c1aa8fdb0a8a55cc1aa875f29522a8c3af82db06fe2f5201dc10b0ebe1ca433c8201007634ec36286c90d9a08fc11b8049224a44f498080450d8a391415a80b3154a010419540498ebe0d540f88fda808301043684045a73a26a476d4041a51a146c227403b8a8a47241aa893e80271cc43918feb13a5003e23f8475080900067b3806f1ede01240078eab007601140208f0f00023dac6e883bd0982038c7b6847107fe3dcc1eb8f2d00261e0c4f98061068239d4321819307560b840ce844a8027003c755806f1ede13040008f6b077a0114024803b01c63db41ff8f7307ae3cb40208f0f002620ac84583d3085610cc73a8c5702d20604031919c80df012402280011ed60ff40378f6c8093010478780911eda03cc0488f6d008a01241f9801f001e3aac0208f0f1ba201f4a4989f3019639d47ad8d890756551203ec0011ed6119403e8f67077a06f203ec0911eda0114009807e80df02247b340499ece01140008f6b08e202247b64045801e3aac01d806f009205a402280011ed63da41df80411e1e01b46e8809f10ea025473a883b211606043c58eed00c2524c07380cb0eda04347ad822907563cb40278d8880df3db406680011ed601147b4887510761e2c0f04049808a0104787804900023dac7b483bf001e3aac009813900763dbc04f8e7510ea025441b882b1ece21a437084c1085613cc62b8260808b01047878049037e3da4000800f002601bc03e8f6f09ae3dc4022820301223db423991f124f640344de837f025a224c49f90ad0e6501167b4807d1ede135c7b880411e1e15a42c380451ed901f60208f0f02720122037c0411e1e012409c8f691ede135c7b880411e1e01f40f980411e1e01240df808d009205a40208f0f037e42b40498e7500de02647b6809181223d9a046cf6f02d20104787825b201a074c0618aa1030239d203ec0411e1e07c40208f0f009206fc7b48f6f09ae3dc403e8169011a42b40498e7500de101c04cd1f107161a0a049c0411e1e01240df80011ed63da41df84630026030c4f9847323e21e044fd874f104e4d3c20b408d9ed23dbc26b8f71001e3aac01d81690026023473a80c3032e11cc8a5408d80823c3c7b48f6f09ae3dc400081810afe148a03ec04103b901260078eab007601f476780e500023dac7b483bf08c601047878f67011a01247b884db03863dbc2c180911eda47c462f8841216e42a441689f500c20f5431085bd1ee6100c005409180023dac044d4ed284901f60078eab1d9e03940008f6b1ed2118c0208f0f002610ac03e8f6d1ece02347b884730145012602491bf106e20ec811878b1046537a03ec0011ed610b47b3404580023dac57a8f6680833d9c0008f6b008201144ad8f6c808b00047b5806d1ece010423281af00fa011203fc47122a101f60448093053a003c7558f67009200047b5804108ca01f4075805d0f0202447b4920d09ae04a47b78ecf080601fc0788f731eb6064401485e68123003c755801307fa11c41ff8f6f1ee6234c0c88ecf01e202f2044c0931942003c7558f670092))))) (q (q (q (ReplayFast.packedGroup 6 0x2b442ad8e990a0e40640a085ad0dba030c2fc86f50d9a260c0c3891106261cd430c85d7005a498c57440b3818609f401240a394be235a020c0db01be5602005c0c3177e0304ac080c705ae156c283800b016e27b434e84910145002e37b80c12b02031c020855b0eba002c5df85332a16259c328855b0eba542c13e83570166435a005ce9f177e156c74c800b0182560416b8507018e09f43ae874b058a0104795863b1c860092063c55b0a6611bc23a89708017035400580c104fa0b5c07184ad0a12407c06340e381aa195c005870301c61b6c37786ce81c714cc5df80d50ab61474328800b018209f432b82d7226213f4800802481ab0304ac080d505ae3a641c340d580160304ac080d5121211d402040d5ab020b5c2ad85330d8a147406a95108083010434e890881ab13f472c400b81820b5cac0827d0ab61d74299800b0d8a1aec377830b0a3a260c23781870b1652a406a850701c61a2c24f40e381825604299855b0d8a1474237875d0e963afc2d840d584fa19dc012400b81825604299855b1d32010448480d50a3a260c1fb818709620f243288f3d0dba002a06ac6cd018201042ad82d704fa0f249058141026a0c8c97780c787d20092061c5330ab63a642848f9481833a7c5df855b0eba542c2b08e990a6607cc6708cee81671b7401240a392fa1a7204fc62f0491027633a8772813342acaac40959dd62c845c8822b17f502460678db8810b14bc8d1407fa6e63d04211402380361c0200bc023002e300438a807f167a006c0468bd7179214b456994168047005c600871500fe2cf400d808d17ae2f2429688a50f62203c6044017802e3024389808d17ae01fc5e4852d234a2c4200bc0230eba156c3bd880f011a2f5c03f8bc90a5a469400b8ba90e2e56fc3d84017967e01fc8d28017004602345eb8bc90a5a00b42e48a432a4201e45f284eb141a365428380ea8047005c33b807f005a089c0468bc912a22b4c04291a5167e008c8db8e6104d208545fe86e501223a943bf8a4300f20a6491587ea81232cfc03f91a5002e00b41138bc900a2013c00d895326d2290c45780790e81008e00b807f005a021459f91a5011a2b4c2d78677044e2f5c5e4852d00460074028804f0036254c5608a4300f2505c4e187f101d642cc9a1825905563612011c42712a2005c03f802d010a2cfc8d2808d15a62fbc5eb8bc90a5a1b745018be5012209e410981491e4e2b04adf8bb305b20b3c5c18df31bfe509c09d80228123005c03f8235005902165f7807f17ca2ea438b8bc9234a444a03fc01700fe0224042807f0842005c3bc85aa81131fec1024085802e01fc52285af041a0afc4a8808512fa248434881f6810b01fc0448421010a005c522867f092615f41024089802e01fc2d785370cf61b7430183031299021600b808d15a6233c075407f811a2f5ca65808d00fe020c2af8c010e2a006c75c941681070bb45f1407f9802023403f855f1d72300438a89f680ff2f945d48c01002e2cfc135808900361c14457889110161fa438a867b0dba02345eb86e707e22fbc1818bb30106103c03f40838c9a192c35a867f066a2efc604407f967e14dc33d845500ee575c14b4017811a2f5c369894f17ee2f9427584a90dce500445788ad10fa216444882430036020c00b8c0126b2021438a85a527da0f441e686b9167e0bd41058ba904d60914175876f0c99005e0488bef0106005c5d98bf717ca02345eb84eb280222bc42c82431792006c4a8857d17520254604807f0ac226e41e7409586ba154a048c08317ee2f940468bd709d65004457885904862f2400d85690a4e024441980988107005c5d98bf717ca02345eb84eb280222bc42c82431792006c45b88791486020c5f7809122322a0a041cbf717ca02345eb84eb280222bc42c855f01d6090c5e484950a0e1ddc81a8c0926b24e4442f401781062f940468bd709d650044578859012a2fbc6e08147116e21e445688610dce12a44a78a4302060ca404e8c090a96321443f94a12b8e138c158846b036e005a04ec08d012a051c5fb801b0dee1e8404cc4cb09d9020e0468bd717ca13ac5fb9401115e216404a8bef1b820e441218bc902d2020c41984ab0c4a302204acbbd17ca02345eb84eb17ee50044578859048615ac5e440938ad603aa048c08d17ae13bc2938c0126b22cc2046d5c117790216600801b1fed020e43e801b18024d942618b3f03d241c45d4407f8e4a1d743af8bef176601fc57c801b0e0a22bc45b87c110f2020c52184ad165205da041d57900ff01fc3ae8ad317ae051c5f787270e461b4c4a8801b03ca1c145d488af0e2e225c04484210e8a2f940ad8b7d01060214349815f0cbd022675c8c0080ff1d745698bd7028e1d7c5d98bef0856253c52181d917ca1b9c34284a521ee22dc45c85490a9a21e44128a83072e034c151879680fb1b9444385f280f7032c3fa406f86ba2302025c01b12a9012655e822d167100960248025046e0b640258a75171a31dc58e8bf7045628d451586f900de1c149e694271e8622d4171835929a61f7c4b7406fab822b8a025c049004a278c025806f01d62cfc39e92f31d8219a45aa807b115e22e43ff93dd104a4f24080807d1ce22e146958b6f135a420c518407d892a40ca03dc7010dce2de2037c0250092012c4f183630ce601bc5d98a0f02ba) (ReplayFast.packedGroup 6 0x30c4da82272319058e005815482bf030c00b41559fc6054eae080ea82a308ac5ba414982020bfc07b412d82be05240a8800b02a6006c37d952f19ea1b9c38088ad1fca04b44148d19092a15ac48b8c650a8e4f4c9fc8fe9185504b60a8815300361c74005815f2a5e052467a86e70e0222bc448815511da125448b8547025a3b9c5b893b91a6905560a881530036057ca97814919ea1b9c38088ad1fca22d444480f101d63444acc815515c5057e0a484e702a214942758ca1092a057c33d95991cd5057e56a815109d6002c00d8d3d097e12f425b82751d7a3b9a0a4c01b02be058c0a4852d09d6332c13a8cc8829305245eb815f02922b8c80e812882c7057c0a48151001634d40b384eb1dce4074581415f82a2054c0a4800b003600b4113815f02c6059c27586e71e024b2a0b3ccf90a5a33420b1c35302c20bb4815415f805a089c0a8815303e6052400d90d9115e1ffc00b82ff21a204049d889ce829305240a9412d919e5664207812d21ea4d520aed3b9002d054e0a984e72ace448a0a9c4e72ace054c2758151001634740a98155013613ac68a815d15c65664688415d80361a042d386e701820dcc45a84d72a6d055638e8ad71a52005a0a9c4e72ace29f42978cf482a30b740a3414da1a630f20a4c5252b2104d61678b848267434461e412d803643d41b98d1282571aac01141119ce600b2063c6710a521e7a031c0a302462ac456081111436031c58b852b00c604043eb832f165a18743db8b1d09fe03aa094c123014608bc566806302022b040638b1712d604b2051cab11582044450d80c7162e14ac031810116560db457f801b04224ee463c8b1d022a089c051412382462284091871902222b0456f80c7162e286c0ec852b00c6040448a81291ca62ac463c89db051e2c740be8a99297a1f0a094c0c7162e2b04031810102222bfc1b68b2b0db6048c3348c7913b614dc58e82490b5e18b4800917f0dde48a2091cadf018e2c5c0888a1b00c60404560852b2ada07640be8123164a1c541478ab082472b040888a1b00c604040638b1715be0764295956d02fa2ac40888077143601e49248af28223044409581e5159904460948b2d0266454c58e8713018e46d4579806302022b0436c904f118a1adc42e8111024504ce5968713018e04ac5668129236a018c0808ac10db231e40838773208a287c17f412b818e04a48da806302022b0438b82e518f2413a094c0c7162e2b0403181010252046c57f812b159904b657f812b87ba2c32094c0c706cd048e08d8afe8243475c0124063a7b6031c0a38ac100c62cac57f812115be2c5c4d68a1b11aa006c38288b9104a420c595801b0e0a22bc5608acd02c62b04595801b0e0a22bc3ff8acd21a2089c01283e91141048656080631656031c58b8aff135a286c46a814706aa006c38288af0ffe202c5cf8acd02c6434411381f101621514558819f0516539a08ec50b20b9018e0758063147e2c72031cac100c62cb438980c701d6051c4ed89e30ee218741b5406380c603aa08cc6bf1885020e081808280f7097c03d41118a5a0ed2086c0031515001e06c8006821716dc5ac41038afa20ca07dcf410b6503de00b8c06800b1a3400240f38d7e1bf2078c6e91fcd03a6ab9916881cf1b744c940e58b720faa06ac52d06c9031e0638a1b0a66482c5958b0d1582405c57f84ad09fa133a063c0eb03e6031c283800b165a54bc9058b2b0dc60304456886101aa22bc3ff8ac102020bfc173801b27fe1adc174814b0202006c57f891302462c3456b84e51e3e1324064803d19a9035606381f301d6141c0a640c781ce2b0407280c72a5e1bec01280d50cf6006c5588aff018e2b7c06088ad01e203a47f286e320ca3ed427c84bb198103c60638adf1562020c56b8fb5159903a62be8acc81cb54bc57f8af318f20394073c32d16550396296801b114a03560058b2c818f035456080c72a5e2bfa06ad20b1656035407540e386523f2a06acac1018e2bfc44d833b08e613f429d80d5143624542b5849b15e6043c298822715262a24019821506e2311c56640c7818e482c59540c7896e2b5c56e84b715ae423458680d5018e1d941aa801b0dfe22bc1488af3155a2c743cc8ab081ab03544ed8b1c81ab14cc33487650dba4db439a88a118f216bc8a48a98818f1c4c13e8b2c81871b4c19040c180364362059c6792066036492440a385fe201c45c85950e01016eab3958927b501068438b2c80773b147d18f7d1d2a3f547948171170100466bd835d1901002e008914300150046008800b0ab61d742fc86130dea3a6401d80410602423a020c00b1d322e1c5a483870082002c5c380111cb61a5c2ad875d0ef617e430986f51d3241241e381c70e5a3caa020c00b0ab62e1c72d86971d321d742fc85330a42071c25880ea8023030c0058e5b0d2e156c3ae85f91692184c37a827d1d3214cc89880b3002229cc290851d038e1b3405e804100b6050409a81190145016e2d686dd2002277c7e9813f0a0e050409a867b021e573c2cd90850bfe3e5c7698f8f1cfa498c02d4011801602cc2d686dd0a66156c898875d0ef62d2437a813f09fa560400887032002110c1e340118ab61d74005877b169204fcac085071c6e02cc36e80c30c261bd406083c70cf6126400840c18016396c13e8b49027e560429980b30eba)) (q (ReplayFast.packedGroup 6 0xc40318015030e00840c783e880c700c4031892502ea2502031c177044e0fa401888490042062c032892a806300c4031892f00cb253c11989e880c700c43f4806700d6005414c867313d100c63f4817701c216bc16a82270061005600a87ff01c2247409582f8809b1b9c4ea403182ae019c035892f2856018a00ac94f101651944b681030ffe00c400a80e10206043c1a9817700ca4f6c0b09101023e045c501909f0069005608187ff002a00c61138b2905fd00560818177002a10840bb9097009a4f6a00ac0650ffe040c0bd854102ee19e436f8015006600c425787570d36107c2dc83cb08a217a4226860d07fa288a00ac0650ffe040c0bd854102ee04840348279002a05ec034806502ee09e469f40698d6a01940c18069010e26ec077807d006901a60bb806500d201b40358ef523aa03bc49d408782ee019420d807d006a045c077808720f60d3c053817c83071ad42a08065002a01f6070801b02ee019401784fb0b7608943a3824113e219fc03e412182ae038408187ff07221bec17d8101024105ee36682e305f604049ec4103830600840c4822702f6040c0c7c2270fd2055c07086fb00ce01ac14982cf014505ee3f4815700ce01ac4928293059e241a010c7e902ae019c4f48021124a4d4c483402193d21fa40ab806700d6040c010935311fd040e491891d00d2202c3e0817700ce51940bd891f0206239a0c4c3e902ed060e45c882501c210ac0c18189031e00b44f4418f80d2202c3ff87e90f82055c0338227030e2474a32817b05fe247c86e88e6831310ac3f480e1136200b41138925030f019c03581da830721240c580e1003625049dc892482ef060c45787e90311055e07081870036055c382897f02ee000c025415781c2006c0c3897f02ae4e6438086e513e105de0708187018205dc4ba4187830e25fa0c5c06d00ce19c493b4187830e22bc3f480030313253c4fc892f01c21bec033806b0cde0a6411580a2830f25b4457880b28ca005c070418381c2055e00d804b0e0903860ab897f125e03844a7817f845604a2070c94f01c205e6167812881c303844ff806900ce01ac14987ef0f8a48bc0bd81790ed226da070c0e111ed05e63b089dc81c327fc0ab920b01c2041c36d86f3065a0bb41a9806500d201b40338539290a05841c183811dfe39a41a6842513c209e432e85551db505de034806b126a255c9d4891a81c30384034806b02ee28144bf896d06721bac4e5417781c22774502854b13950386377875b01c2570c0bb817929e651e49e3817f071a05f20bfc65b047d05f603280bd00d201ac4dd8ef313c2035c1848307115505e60bb80e100d201ac0bc832d1de505e63ad86ef0db608fc32d87e70a2a399a0bbc0e10eb61bbc36d8177047e196ca3c87e70a2e399a0bbc17d0eb61b6c0c4818b030a05da070c75b0db605fc070818903161cd40bc9595028d03860c1875b0dde1b6c034806d00d63bd411f8e67057a03843d78179095a051a070c06d00d201ac77a8183207608547748223044210f4777875b0dde08fc0bf86db0e9e3ffc79f8f0b032a24b47718ef904aa3bfc0708f090ade2432070c9f10eb61bbc36d806900da03843838f070bd63c320c1c17f0eb61bbc36d806900da01ac3f381831dea3c1421e823f04f63ffc4258eef042a06544968ee91dc63be412a83931201060ea79817f0eb61b6c0c4818b0a2e1cd40bc8bf5028d05fe3ad86ef0db601b4033806b1cf6324c11f817f29e61f9c28b8fff109640ba0bfc75b0dde019c036806b1cf608fc64986db2076399c11085171d264cf474380e106123a4416c8e6509be3a0455a890a82fb019c035832d1ced05de39a93db028e05e20bac22b120d055e0ab89ff02df142482e415793fe41740ab850b1315055e0ba905d0ec61b6c0b78157008e142c475415782ae05d20b7c35120ba1d8c295817924ca05bc0bb850b130d05de82e806900ce04240bd87c310b637042858ca082df4174285893c82af05e44a7852b0a52267c0ab816e82eb25b44a7946505ca2034822892f2b42244a0b9c5ff264d05be33d8679087505ae0d481af1e05059e2de81638df600920afc0bb1209057600d815c82ab0ddc263414d829a2fba0a8ca6918ba076466d413385f22fba096c9e3171903c60998bee816b084c82c4049816a01245ef40b584620542007c00f0fe5014e21489be80970b7402984eb1a2a02d40aa805309d603c4096866b009502d60aa805309d603c405a812d1a0e059c025405382be02d40aa812d0036058c69e816702d623e44e38bdf0f62030c0298d2c82d705ac4a48bbb0f6254040d28053844e014c2d1416b97ce285c10884c115ed058e05a812d003634f40b181671149058e0b18ee682cf19ac57141639a6a33e43358be7098208420afc15500161782078c00b18e902d60b38155025a006c891908d02c602d424a856b119e19ecacc9013221e103c03b8701002e22bc45a88ad0f821ffc42c889111123f940788cf514fa34f46a28d37021205ec2d386810c9e20f42f8954f02fa50d415381d5265503c600d84eb1a3a34540788d10816b058c05a8167025a006c08785cf044e057a0b3c16b02ce005a0b5d12302c6055436e801b0cd20c0c2e78495122e4ca42a384eb2b564fe40418f1282cf448c0b1812d0036059c096801b114a44a20b3c7150f62) (q (ReplayFast.packedGroup 6 0x4344113802d198623a46844177804622bc0a395c482eb1b4c0058147004622bc083817502ee4bcc44b4177864a057443841758016041c2f6800b020e1b4c37d8147004622bc07b88972652027c0ba8029172a008c4568a6d0b4e04ac5bc4175804622bc3ff86fb0016041c07b809f02af4edc09440c3804622bc3ff801b005a089c0614133808e058a090cb6f16f2405c51840c38112030a088c8af0045011602284ef265102ce3aa84810ea501ae00d8059951a005c0428d08808f13841d180470b422a1c98b85650016006c4ec806b00b21b7c256859311310166005801b00d6051c02c80b30d25016602592f300b2505a035c07100e64c6c49886ad028e4bcc4544047874601ac02384e702ae002c19484e1004622bc3ff8029003600b411381470da6548408880892ade030c09088091b1d02268d290d122bd01ae0ab800b0df6011c286875f2b32022419486f706f6276447882c3063a04e483f90310759011e0058157028e1d7c0bb861d02f2012c023862f06f61c1445788b70ffe21e419486f720fe4c5c4ec88f12062151c16183ad01f20c7c0e882d505c615e41138132808f05e40bb875f0dba05d4023806b06ea4db437b87550a1e2322086c10d149219bc510410d85ca0434ad0866f14310436025810d1452289c66b8a2c80d71bec035863a80b31c5c38a859f1c8e01620bdc66f152d05e61f4800b02ae1d7c36e8175008e05dc1138fe30c3a05e400b8705115e1ffc36e90d10c92292a0bcc1770c3a002c0ab822701123f8c0a38017010a458406141778016055c37d8ff90036038a0bac00b02ae051c334867b0cee00b400d804b0bae30da026c535095a41cc90f804d228a1df20abca5b2ac212b436e86f7043104ae37684d082431ffc38b90d119f9047e00d80c2822f413c35b87c682231aac17c81a4821b28bc0428b6c82072994061409f969619bc6244029805203aa035c06b002e008c45787ff020600b4113809e820719ec2d694c900d6005c01188af0ffe027e86884a680d7005c2d686f9004622bc3ff806a8053005c2d686f9004622bc3ff802900d70b5411382f905c642ea014c06b0b5a0b5411380290c5e566400b8023115e1ffc04f82ed0652040c124902b02c20be435889e5004622bc36986a9112d040e3989342813f008c45787ff044e0ca48688b45181e303460882f90cea1ac4148406b813e040c00b804b072216b416a862f2b3201ac01188af0ffe089c17f801b14ca0b6406181470a0e3f747d18fd7098610c41e28aea8207008c45787ff0b5a0b54113801705fe04043ce93428047008c00d87050206012c37286e71a6e34c404f8ca08207008c373815d16f103ce04e8cec81df14b48688acd05f21aac01190d1182a43441378b4a8187030c35286b1217903867f1867501ee0384091866f0036561c38288af0ffe0be435580ef02120f1467f94ab18cd03be0128089152d03868b089d11b01005600a833281b7005463040c1802a318a043c01510f501f600a908080db12043a7821c80d7541c966847b20e610a2014c5ad0b7a178c31780290322006c8c685d904921c8c39884cd00d653dc036860f00fa000484282d91efe4dec3ed888d0c8618a203ec5ad0c5e17643988029032201b4307918d04921c8c266801b2b32093c839908505b208d47c6804f1cfa01f47c88695085101f62198cea80db46342d6862f049201aca7b85d90e461334014801b03225664036824f04a2021c1f795070c22429403e80c1062e0de405e90c903f60512060c7310e460c441d8912501b644fa043c2510c5e092454892cc80fb421416c8f8d1efe3e447cd8e7d08661914673406d8c5e16b4014824900d6176439184cd231a089c00d86f9274a185c1f7912d0d3e1a1c1888643210a2c9c5618ab30a262b3a035c5ad0c5e176439882490df23fec5ad806b062e4e9430b83ef225901ae2d6862f0bb2463437c810d005209243988ffb05b22d6c1ac82ed20564ab439184cd00365664191824f00d60144079406ba10a35e45328eaf046a0cf4280850701ee051c083838f14a100a68c6809f0c5e00a403e806d010e11d42d695390bb201ac73c8731205a3e6498c860f2109021e3178409005318bc0148677281100a6317806d00fa5664a838fc300523f1c2de8fb3077a10b406693c08053184431795990b7a0ff480a95cf1f6648b474690550866190c4d19125005101f6036862f2b3216b437c8617259a027ca83807d07fa4054ae78e79245a40e49a38f89172d01f63178fc70b5a185cacc95070c5e3f0cacc85ad0bb23ecc81c8723085a3e242668ce680db01b42d682d50c5e5664a9c809f1f66102473c922d20724d1c74690732a2240447e1406d8c5e56641f783ed00da3f1c2de82491f6610a401f80cd11963f0a036c3fd1f960924025406b8df254e4691861480d312048ba40678c6a047431b406580ca0a241468de280cb36cc1438db480c72a6431a4053880e03aa026d073243e014a018c6f3178d00862399182802b038437d80f70042038400a88af02ae008c37289f102ee00c44108063072a0d64182804d00361c1427386ab00ce01ac13982270456044448684ef120d018e0ab81790061013601880e1002a22bc01186e7003627149dc89468063038400a88af00461b9c493402181c2005445780c1009a008a00ac7e902ee) (ReplayFast.packedGroup 6 0x477c03380a5007a36d46e38dbd012236ec1dd80ed0f0220c41f1846b1b9217fc0588db081db019c8538db4807b029400785e300ce1b7439687210db600f40768df91c5a386412f80cb0546017c3c0909b289e375c2ff8e2f061e048c6f38e2b00e60aec07ec68300b103b601e800f014a03ac06a85e300ce102c0768e171bee0a8c12f80cb00be1e04418909b01fa3884a278dd50bfe389423583e701b6258c2c38dac81fb06ec09740ed807a178c03383bb01da03f412b8df11b9a17fc702846b07c620ec3c58cfb1b5204f46cd89a105ee161c26b8e0081fb00f42f1806700c21e04418909b07c602cc2358dcd0bfe3812076c25f025103562f180671c7237f4714803d04be032c70f805f07761e04418909b07c611ac71e85ff1bb602ce1039392814b477c05286dd0db60ffc31e40a59b8e38e4075943d014a371c01e80671c06032c12f805f0f121fe43c388690f9e1e0c3c78e1b0e561cb439087290ad2125405980d50366130427b810f02d247fc8b985cb1b5e365c0c08da481ab040406a8587026238fc26c8da281ab00f40338e0304be386c396872101a902ce6e3803d00ce380c12f8e1b0e561cb4390872905ee06cc05984c501ab0ecc06a8dae8167371c0338e030dba1b7c6cb828d008645bc5b3400f824203b48ef812101ea371c01e8e1b001e16446d782cb01f9003e08191df0e421aec3aa812101ea38fc70d81bb1b8e00f40338e0304be0a8c065872b025e38b4238886f0166003c34c812b1bd904be234824a825718fc03d41218e421aec081875523be048468186a101ea02ca091c1bb08da092a090c6bd0e421aec081875502421ca409187f7117a10ac8ef806701ea380c6e38d9704be20e402141238e421aec081875523be1b7436d86990c6a02ce39086bb0eaa1b746e38e1b1c8202cc71f4121891e03aa081c72b0d7e472423991df00ce024407a8e231c06371c065825f0206037480586830b0e1284215805f0f021e0c413878f1056010c6cb88bd1c620ef41e9812107fa317c716412180ce1cac39687210e5238e426081b3031a3fb409e83ae8207019c36e872d0e421b6c02cc3b3004900860338e031c360e4c15186c10e5a45e402c8ded1b2e0aec21e80d900420d2207ec1ad00ce380c151825f019638b402f824b0f1211ac23187f91c8238c48bc93c31bd903d636e86db0c69035606586dd0db61b7c15181ad072647fc0f18c6700b205a42b484ef01ea2a3c0a884b90b82035207ace171b2203f48ff40e18e561c8416281cf22ba01b206fc6dd01c102c612c82a1285a43b2033c06701d5024601f803d1b75019e98082d90652019c090872d0e420ec40a78317028a037c08083791b5604ac39587290122008c05888af0ad6294c3ff8e0b029a15c407a844d1c2211e4552409181220b6206fc05114ed034636d80a280cf034416c81030dba019a068d53d0bc6034405f91df000205946dc40d181be0484a9e812b02461cb416c87210762040c2f1812f23c211641f78dab1c0e382c70480d1241904be396872107621af435d814b0802186c0368dab1c1638246d0881b1c21037e090872d05b21c84a9e83b102061b7435e86bb0db6037c2018a572302052a095c2d902421cb439082b722c9048e39587210a0e07b48ae41218242438c15b82b50d761b0489a4121874e1b7409082371b7104860ff839f074e1aec36080a515da3832052c6dd0db61b7c0528e9b12c608c45278d32823f1cac39687210e5236bc6cb8e13118605040b881b2821b186430f41038dba1b6c012810301230ca4048410380360ca470940f58e521822074c6db19d5039e07480b081231b7436d82370121038636d861e818b358c3408d6a81671ce404a407f8c7601fa04cc5a702550166062828d05a1013e11893770f3d00ee005814701c2006c01188af0ffe216401d804f00b2026460081090636084204cc00b0076008c45781471c9101660058133007603840a380590e2a05f41f28c0080b3002c099803b0b7a03840118179115d013e0058133007616f40708023115e051c0bc871502fa5434600403b81c2006c02c803b009e047c00b404f804622e4412800b008e319c01d8cff03b20e641e28122807704cc00b8a71001604cc0708023115e1ffc00d8187028e1b4c0258ea7020200ec0bb810d112d00ee02386f7001604cc07082d900961b7400d8187070a0bb4a0881032a161d4c05988f10ca6029c7f682c3057e0264449851701ea04ec80786cf0242039c2ea804f0075040e07082ed070a1bdc005801b028e1c8c3928727244e275c7fd903929a60c9c07a812f026e0484113923921f6040c15f84550a322822090c04701c20b640258cb50251047e025808481c30484099800b028e0fa41138017023e0384102916081c3008c45787ff07d2089c00b804702660bfc084800b028e1bec08f80e11461062631d85d8830f00a40904183912e05f638c8715023e30020bcc1470df61b4c44b866b09a603da0bbc7170d621c545d38e4705f50166005801b02660162090c00b02662a040ae8121002d0166527805882eb0bcc84f413383ca05d40bb8709026505de0bc8023115e1ffc0058177044e03c427781470112089c4e6801682ef05e4005802d02fa3b0438b817682fb00b461e8c1f0036220c6224179801633fc8b58023115e1ffc37d80f7185a)))) (q (q (ReplayFast.packedGroup 6 0x3142026c065008e56b400f802d00362844ab0804d21f24a7a032c06b003601640328a6522ed01c65ca93b7189101ae03280170036007c016822721aa436445887130da601640598c1f139e02745a54065803e3e84075405980b2016e05a801e80b3007c016822700b1007e05280c1151a01ac0608047003604a40528237003e01940388b9100b62fea038c52b0e3a13742a3810f0a8212b4291841d081e006c038808d00b708ac02d4071a63612b40528b8b16fe555c03f8b8880cb011c00d8065004622c40528c9b0da6075c3b94065a5e6229200fc0c1046e043c0358065003e1d5c6438a87083a049c09f814f02c5019603584ad0192012c00d86fb019a01c456c84fd00ca18e40718024819b011c0528c9b1a9a012c00d92f31a490326ae0806b8182012c052806a818304a40b180c90036436445787ff014a17140608bf7276e2e32064c047014a35aa060c0a51889016600d86fb00b1011e02386fb004a02f637b803b017a291c01640bd816a00ea059c53902c202ca03dc6fb2b8201ea031c0630bb502d6ae086fb005218ec07d40b386a6068c8cd40b196524f72052c15d02ce008c45787ff10fa006c4f193ed172a000c5a590d1002d02463698897114a2eaa03fc06515b101f659f810916dd01ee014807e800f001c1814075800e40ba039c0070c1501b600390b080cf001c2234065800e26ba030c0070e69017e5ce8b79170a152c39d405980b603da021d329112d00f658083a8804352e4094401584560b3c36c8afd200d003e08a810e800f1b7411b80070db6028c007825f04b236c2007c0671b6a095c6e6400780ce1b7436d80070c6a187c97e8e03001e477c6e3825f1561003e36e823700ce380c6e382851bd9001e36e800f046e00542f1800703fa17fc01e80211c4d00f60488067000e29fc2f1803d1c5e38946e4855722ae017a01ec4610252097c6de920d1b75003e00a800f000e1b7430286111c663904094825f1c26371c05a8307061a388c6cb8e1b1b4610dc0db80c08043019c53f8e351dc2387200ac00f0bc6001c0338e031bf618142ff80cd1bf238146f88307061a37d46cf82b1036e00546fb400f800e019c39586dd0e5200846fd803d016a37dc22b800f1b1500f603380210db636d413180a2801f10dc00d80e8800f001c00791df00ce00f46fe8db51bee098c2e386dd0db61b7c4ce403d801e008613280d0800f003c36e86db0ba20ff40108043007a003c30e86bd0d761b0435f800720724e7c85c400787fa008402c82c308ea003c0c891df0e561cb43948065238601b403080d9000e22f42c780bd0b22056c2aa406d801e006c36d8b9a80cb016423a804307fa003c0c891df00ce1b7435d87210db61b7c01d8755113a0094067839106fe36d46de8da71b66371405f80d9053e09940d7846900fa018603380651b16360c1428d8680b30ff4007861d0dba1af435d86db00b1010e1fe800f0c3a1b7435e86bb0db6010c02cc6150c3d010e1fe8021001e064403386dd0e5a1c8436d8d01058603f201ec0df001d0086007861d0dba1af435d86db0219003e07580210806477c04880671c06371c02f87811062097c06583fd1c5a003c01e8d0117ba39041578ddf05821a0c08980d9023e0a346cb403d87fa100c7168e23077638fc23483e109be368c09d8e1280431af435d86c10d7e008423784732171008607591df0dba1b6c0108e391b860ffc06a8634804303ac00791df00ce008401e80910086016403680730f0201846da90ed1b610186033805f1b9a095c030407380ce20c484d807300ea097c065805f289e1e241048dca80e7019c6da8db11b66096485a405980ce01ec3c08831213601cc6da8dbd1b6201640658259055e0b146e4407380ce01cc03acdf91b9a37dc1dd8257016501ce12f944f016237541dd89f510e60f8c6ec8ddd08d601d40708de08087477c075800f004200f4048804300e60c1c036807b0f0220c46d580c91c12381c906887308d638440708e1480f7019c67d8da900be369a036c0dd13f5010e16080430f0203b467d80670e561b7436d872900be36a40e089e1019e039c012405f84be083a021c2c1106201640218de51bce21cc1dd89f51bd60f8c6f481cf08d601d4258806d1bdd01666de8dbb077627d443983e31b7e371423580750d0603846e440439062019c0218df91bee512426d83171b3d010e36e86db04be032c14f828500be1e243fc82d10722009201ec02101d6003c8ef806707fe380c6e3809104be032c02f87810f061eac84d878f289e377c0218ded00f618fc56d803d1c82191471840438582371c0338e030436010c06e80d91b5e365c953917302da3692021c073022647844708e3f1b463cc46d2403d80ce0ffc7018a4d12be10ac0218d96804303ac8ef80670e561cb439087290bc600841ff943d1c06371c048825f0196017c3c1882b13660fec718801f077200f40d984c107a610ac219927f1b2d00f6718872b0dbe1afc72c816910ce365c0c28522804303ac20585e301e9003e01e800f0bc6019c35e86bb014a01641fe84030c3238b4aa18e231c060b0c1dd825f019644343c0878910621fe41f189f508d238c471f80750d0600846d74059807a520470980670dba1cb439086db02860162058c0671bf2513c6eb40a5807a477c36e86db1aa2371a01ec00f0bc6) (q (ReplayFast.packedGroup 6 0xa40038015005a0044016802100350056389801b00320d4c1768023008e14b400a400b8016051a003c06300be007c3348421125216bc33282bf0a6e177c819845520520064092400582ae006a001c0070ad2000c38b8063008e03dc03886d905ca4d2c3b988bf044e216c01a8029009a3fe4121800501d60fa48c68043013201aa01ac0070ad203dc001807100c61c5c1728b29209d001e005803c800700b402383a3000e002c0014007806a0b6400d80f70252011436c822b1296001ca908db6806b0e8c02d40038006041a013c713001600ea003c07905b2016c6c6894a8007000c33b80188007009402b8025000e008c0018026800f001c01240278cfa0062011c7230cf2008a00ac015025100660b081e50a72009c05080ab015a02bc00c80070a09009e1a9853900c200dc036802702ea43fc03386cd096a0d241a68035057a3f82033c3530a7243fc0ba851f0b12155407f803480b31b24365895d0a45009e1a980270d921b2c3618066804f00dc03683530a72018404190410a46162436681a106920d34815810501ae2adc81c8007004a001c0f2808100b2016c05180271e91020e01b806d000e0d4c29c806103ca021428f81590b1206842aa8089069a020c50180a7083a022a044c353042e410c20e89e713f9021601b806d06a61b34259834d205655c421481f50bbe0012036c3530a7207942ac851f20821b34207842508ee11ec1a48043003e55c41ac806d00d6191c01d403786a614e403081e5020e021401b84252082148c240915a810b0d4c477834d06961b2c58740378a72041c87f835302ea00dc2aa8a07140600d41a68d65218e041201bc76703ce00da041c353069a0d2c0e792a281030d4c0b086cd069a0d2415e8107205640e400585590d3e463408c407f822e1abca3f407d817202a4057899880271a24009816f00dd004e0808c9105060d540fc853f0eca004c1ce90ca80270edc03080d7002501ee33c815e80ef1cdc8a0407382a600a42978044800b00146b44011800a0042038c005139101be00282ac80d700146b74065800a5242031c005225d017e00290cc80b700148424059800a210a028c005140101360028d42809700146404047800a33aa022c0051539010e0028d74807b00146ad403b800a35ea016c005189d00a60028d1a804700140f495971ad1007e00295a8803700145cd4017868653aa007c0c51ac10016011800f07d2011c021870b0086003c02383e9044e001400d801f008e010c4e7801721aa2f02002c02d20360014011c03b002d00160168543008e010c002800f0cee16bc16a85d321f212b4212857b007a19fc2c68919005a003c33b86fb008e16bc16a8043000a00a401188af0ffe089c12688ad1fca04a400f95a52a5e18ec078825d113e3c4a021c00f00860fa4059802c8087003c0018162805b005c016803b804622bc3ff800f0252029437d8025171a000c9db8c44805b003c2d78005017a1dac01681290456008c45787ff05fe02f417c86b11162006c369803b013603cc452809d22c20424533403b805a04a41158023016222ba016c00f0b5e001409486fb005a0fa45c98a310052089c72f807d296500b6016810f044e00140948b9314622e1472f89ad115e02c45b7402d821e089c00785af0cee001409486fb172628c472f88af0ffe0bfc080807d1e660622014d5c10c764dca002c00505de0bb400785b5126e00a4016400580520014016c6fb0b420092002c005005a125481a800e805b00a400295c10076029401188ad1fca003c2da83f50cfe35ac7f993d6800b003c00286f900e616d401486fb004a18f4001810b126d007e01188af0ffe00b411380890036030c048400f80b2007c014800f009a011494f92fd06de007c094832901f20c7402580432ba20eb409c94dc80871bec031810e801f003c0258050801f008c457800f028e011c62686d3008501460948023115e013400b801b010a1ffc52593b7146101360228047001e007c0948029173e313401188ad1fca22bc3ff81470da6005c03888970cde017c53640458df6003c094804d00a203dc51d805b008a4ca44b28065013e041c0bd8a3080cb008c45c882500363e04037904b0c822e5202dc05100b62992028c01b009a003c452805127b6051a028c01f003601344528051005a089c01188af0ffe1bec0a44051801e016c0a3404d801e008c45787ff008e007c09486d32b560104026808d112e02d40a3404dab56008c45786d3005a089c0c1802d044e28545e5807f19d9003e00f804d0cf6014417880770a7a55cc00787e3092a40dc032804702521bec01188af0fd203dc03582c70082025ca18847902a901aead58b9d04560a6a028c04d003e003c03d804700ca56ac33d86fb0da6020c6cc8007189a089c01188af0ffe225c96580ef1811003e026801f0df601ac00795c127b63d040148051243e18ec040406b808e0194ad581290da601ac01188af0ffe225c046c6b10e2a2e64ad0939080d7044438d95ab153e3c9468e404d80ca011c00f802d044e1bec676806b009a010407b807f804622bc3f490b3117220943ff90d105fe04046418a9f21063142035c047003e01946768023115e1ffc016822717322d0c66390d1146602cc5a6404d8df603dc01188af0ffe007c016822700ca011c09490d12b421ac4025804d0166) (ReplayFast.packedGroup 5 0x11647de8fb700c600f42448ce3109e20fc20a868119d900f67db842d1f59009e0948f8f026a009a012c4d700d9005600a801b80a200dc075401580be00547e490c7000a01940208fcd0252010c7c2801b004a00f47df803b0c8a35da00dc05f002a3f248638005008201947e680550252010c7c28e0f003600f47df8047112a231c322806f00963f2c01480570e461c942268ce480af03ac0638031001d011e01d8043a5fa537201ec05f218e11e400591388077198c33387230d8600a200dc05f002a3f240328fcd00aa04a4707803b004e006c03786811f9600f481a804700ae00c4063804280ab017c8638005274247c4089801f839a019a00ac05f003e34dc00a8d7080230044969401f80de3f2c00f812900be00cc03094dc8067017c97e81730586012c10f80090e4600a200fc54700be3f340198fb900aa007c7d3868123960c5c10f804b1daa00a426f8723049a34f200fc06f1f9601c402f801e80e300c4075403380de3f2c2a3805f1366012c01487230e4a01cc1fc83fb00e200c401991cb1f4e007a039cfaf1f7e017c2388021089a10b466c8ccd0a9633b2038cfaf13663efc1fc83fb00620ffc11d80211e9e0aa2037c61d005501960029284805f046c032402b809600b200ec02f0056007449d82790cc1004e00982b280db004c55c40178026005a035c01314e9000e555800280cf0b4c001406580264382031c88f00050186009899080bf4034001405b802653a202bc01318a9014680a8002809b142c001404b8de6000a023c01318b5011600982028087004c63b404180260b7a01ec01318f900ee0098c7a806f18c4001403580260b62018c633000500b6387800280531c340014027802631ca012c0131905008e19680028043000c075850b0062000c00980eb0c6600847a682d9047a3e4c4f18a948043000c0758633046d007e0098237012a010416c8f42800f001c351401b80262eca00cc6e90dd634da00ac54b1aa9004e001811d01d5004634c80e51301002e0028318800f1404572400381d657040014005816e417a001c051001600141a88003127e00ea001c003000a0054008803d028e00a436b80070e26231442e804d00de3702002c00700521b5c0168011028e1c5c07b871f100e0012008c0030126002a001c12901ee00a4023852d0dae001c001803b0e261c7c403800b003608ac9db82ff005a01bc00980568017001c0058029008a03dc00880430e2a006c0bf8fa4802300940058065008a00a40398007143e3e9403f80271ff1002e008803b00060054005802c802b008c00c400b802200ec07b800b000e311c07b817f0035004607b804b0e6e))) (q (ReplayFast.packedGroup 4 0x12c01487270e4a1c8c02f801d04a60c7c32f803b002e0162013c003004d004e05d804b00521c8c001803500261ebc03d840f0001004e02f8013009600a4391802d006611ec85680f900e9009e207841b0001007e53083fa801715d42b68f20801303ac02f8003001235746a284e92b823472004c0030029000601380eb006e005402f803d0016014c94b8d030aba3f040048d2f117a2a9c15280bf01ba3a2c00f803900ba1e043f0808701b606ac0b58fa91dae005c02d83171f0e0cc4136800080133f447e086990ca220442f28008807f3f3c018823700d6278c7a8401f80be3c8478d800508f2003610e801f0acd002e7c88f9708f2431c94b800b00ca08742b380211e2a3e6c7c581cd05620034769403d804e005426b803f1f2200f4010846f207a3c542b78d26807f009c0128014807b15b4693402781d600dc02f8f8f004e008494b8d030aba3eec3508fbd154e0a9401f8fb7117a34bc74280bf01ba3c6401c81af007900fe02f92971f7600dc0218d030d423ef41528aa700823eb4065803f0a9e15346684037806e0142021ccd91a06017c3508fbd054a0106232855d1f5a032c2198e8501b200fc0d781b51e323bf40c08044807f00fc01ec0870f020172013cf8f01a603ac00a805f004e15d42b68f191f76431c8ba80690016) (q (ReplayFast.packedGroup 3 0x1f40058006801311f402580290e46017c00889b3046e00b430e87250006005400480190a3a1b2403e800f0ada001e21f88951ea900164d9804b00521c94002801e8003012c01680310c3a000c01a80210002001c002803f1f2d0016001805f000a0032003c237002a00d42b6843f1e96009479d4001800600d4003840f08320002003c04b005a00c400392f30006017c34c861d00521c9400480190906151c944800f8e26023c0a390f10ee601dc00788c7208a013a003c0af009600b4018823700521c943918003006a002400c801305da009c00b867f00660c7c27d8359000e023c0a3844d1d82329a00bc2ed0176) (ReplayFast.packedGroup 2 0x8c000804d01d5000600180eb00be00d40008015005600c41ff8237025200140038f4b09b6135c76683611ea1001e40e812c8003006c00080ea800b08dc01a804900da3cea000c02100be012c0018029005a00543918725006208dc00080111cd63b04002847d0012133c26a86c9005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35286 : (runProg 6 (evenMask 217) (s35286,get4 s35286 0) p35286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35286 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,(R (R Z4724 u56 56) u120 120),Z804,Z804⟩,⟨Z1852,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1852,Z1852⟩,⟨Z2647,Z6522,Z2647,Z2647⟩⟩,⟨⟨Z286,Z3780,Z286,Z286⟩,⟨(R Z1074 u86 86),Z5036,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2836,Z6986,Z2836,Z2836⟩⟩,⟨⟨Z440,(R Z4139 u84 84),Z440,Z440⟩,⟨(R u91 Z1368 91),(R Z5155 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u76 Z2283 76),Z5772,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7358 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4460 u56 56) u120 120),Z680,Z680⟩,⟨(R u91 Z1590 91),(R Z5293 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2485,Z6031,Z2485,Z2485⟩,⟨Z3351,Z7634,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4923 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1905 109),Z5541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,(R Z6618 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5056,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5677 u36 36) u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2876 u120 120),(R Z7072 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4206 u36 36) u86 86),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1390 91),(R Z5182 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5796 u107 107),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u126 Z3200 126),(R Z7450 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z702,(R (R Z4544 u56 56) u120 120),Z702,Z702⟩,⟨Z1642,(R Z5329 u90 90),Z1642,Z1642⟩,⟨Z2507,(R Z6194 u28 28),Z2507,Z2507⟩,⟨Z3390,(R Z7708 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4947 u90 90),Z917,Z917⟩,⟨Z1952,Z5571,Z1952,Z1952⟩,⟨Z2723,Z6710,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3874,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,Z5713,Z2151,Z2151⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4275 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1485,(R (R Z5206 u86 86) u90 90),Z1485,Z1485⟩,⟨(R u126 Z2391 126),(R Z5813 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3235 u64 64),Z7516,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4594 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5363 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z6379,Z2570,Z2570⟩,⟨Z3452,(R Z7756 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36),Z3716,(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z165 u3 3) 4) u12 12) u36 36)⟩,⟨Z983,Z5005,Z983,Z983⟩,⟨(R u7 Z1987 7),Z5610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2767 u125 125),Z6899,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z386 u68 68),Z3967,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5125 u84 84),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2210,Z5742,Z2210,Z2210⟩,⟨Z3018,Z7295,Z3018,Z3018⟩⟩,⟨⟨(R u109 Z635 109),(R Z4386 u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1563,(R Z5261 u86 86),Z1563,Z1563⟩,⟨Z2437,(R (R Z5854 u56 56) u120 120),Z2437,Z2437⟩,⟨(R u126 Z3302 126),Z7586,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z782,Z4666,Z782,Z782⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5385 u90 90) u107 107),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2612 u98 98),Z6446,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4730,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z5416 u56 56) u90 90) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2652,(R Z6542 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z295,Z3789,Z295,Z295⟩,⟨Z1082,Z5042,Z1082,Z1082⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5657 u36 36),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z2851,(R Z6997 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z459,(R (R Z4154 u84 84) u107 107),Z459,Z459⟩,⟨(R u91 Z1373 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u76 Z2287 76),(R (R Z5776 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3118,Z7384,Z3118,Z3118⟩⟩,⟨⟨Z686,(R (R Z4478 u36 36) u107 107),Z686,Z686⟩,⟨Z1595,(R Z5298 u86 86),Z1595,Z1595⟩,⟨Z2490,Z6055,Z2490,Z2490⟩,⟨Z3357,(R Z7650 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z866,(R (R Z4928 u86 86) u107 107),Z866,Z866⟩,⟨Z1920,Z5546,Z1920,Z1920⟩,⟨(R Z2690 u36 36),Z6638,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5062 u84 84) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R (R Z5690 u36 36) u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7084,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z4227 u86 86),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5189 u84 84),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u62 Z2362 62),(R Z5800 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3204 126),Z7484,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z6306,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3417,(R Z7738 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z942 u3 3) u27 27),Z4975,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1965,(R (R Z5581 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2741,Z6887,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3878,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1183,(R Z5108 u84 84),Z1183,Z1183⟩,⟨Z2160,(R Z5719 u107 107),Z2160,Z2160⟩,⟨(R u121 Z2961 121),Z7199,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4280 u90 90) u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1496 u125 125),(R Z5231 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2406,Z5838,Z2406,Z2406⟩,⟨Z3254,Z7521,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6398,Z2579,Z2579⟩,⟨Z3469,(R Z7763 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3729,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,(R Z6922 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R Z4058 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R Z5136 u36 36) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2243,Z5749,Z2243,Z2243⟩,⟨(R u57 Z3029 57),Z7314,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,Z4408,Z652,Z652⟩,⟨Z1577,(R Z5270 u86 86),Z1577,Z1577⟩,⟨Z2454,(R (R Z5860 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z788,(R (R Z4683 u56 56) u120 120),Z788,Z788⟩,⟨(R Z1791 u3 3),(R (R Z5389 u90 90) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2620,Z6470,Z2620,Z2620⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z4911 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1893 u45 45),(R Z5512 u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2658,(R Z6558 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨Z2058,(R Z5665 u36 36),Z2058,Z2058⟩,⟨Z2865,Z7016,Z2865,Z2865⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u91 Z1377 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u109 Z2328 109),(R (R Z5780 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3123,Z7418,Z3123,Z3123⟩⟩,⟨⟨Z691,(R Z4498 u36 36),Z691,Z691⟩,⟨Z1606,(R Z5302 u86 86),Z1606,Z1606⟩,⟨Z2498,(R Z6070 u98 98),Z2498,Z2498⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R (R (R Z4934 u56 56) u86 86) u120 120),Z879,Z879⟩,⟨Z1929,Z5550,Z1929,Z1929⟩,⟨Z2700,Z6666,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R (R Z5699 u36 36) u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2944 57),Z7124,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4244 u56 56) u86 86) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,(R (R Z5195 u86 86) u90 90),Z1447,Z1447⟩,⟨(R u62 Z2368 62),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3208 126),Z7499,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4567,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R Z5346 u90 90),Z1655,Z1655⟩,⟨(R u121 Z2541 121),Z6350,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3428,(R (R Z7745 u28 28) u98 98),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z961 91),Z4989,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1973 u98 98),(R (R Z5585 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2748,(R Z6891 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R (R Z5115 u36 36) u84 84),Z1203,Z1203⟩,⟨Z2185,(R Z5724 u107 107),Z2185,Z2185⟩,⟨Z2965,Z7224,Z2965,Z2965⟩⟩,⟨⟨Z620,(R (R (R Z4304 u56 56) u90 90) u120 120),Z620,Z620⟩,⟨(R u126 Z1530 126),(R Z5241 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2423 u45 45),Z5842,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R Z3258 u125 125),(R Z7528 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z758,(R Z4616 u107 107),Z758,Z758⟩,⟨Z1732,(R Z5376 u90 90),Z1732,Z1732⟩,⟨Z2585,(R Z6410 u28 28),Z2585,Z2585⟩,⟨Z3498,(R Z7767 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R (R Z5018 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u71 Z2010 71),Z5634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2789 62),Z6948,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4099,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5142 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5755 u107 107),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3046 121),Z7332,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,Z4414,Z663,Z663⟩,⟨Z1581,(R Z5276 u86 86),Z1581,Z1581⟩,⟨Z2463,(R (R Z5867 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3322,(R Z7594 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4699 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1803,(R Z5401 u90 90),Z1803,Z1803⟩,⟨Z2634,(R Z6494 u28 28),Z2634,Z2634⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4917 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1899 109),(R (R (R Z5529 u36 36) u56 56) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2663,Z6574,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1101 u30 30),Z5052,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2071,(R Z5670 u36 36),Z2071,Z2071⟩,⟨(R Z2872 u120 120),Z7056,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4186 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1385 91),(R Z5176 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u109 Z2336 109),Z5785,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u62 Z3181 62),(R Z7446 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z696,(R Z4506 u36 36),Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5309 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2503,Z6095,Z2503,Z2503⟩,⟨Z3384,(R Z7695 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4941 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1942,Z5566,Z1942,Z1942⟩,⟨(R Z2716 u84 84),Z6694,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,(R (R (R Z5706 u36 36) u56 56) u120 120),Z2138,Z2138⟩,⟨(R u57 Z2948 57),(R Z7133 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4260 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1471 u30 30),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5809 u107 107),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3231,Z7509,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4580 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R Z5353 u36 36) u90 90),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6362 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3445,(R Z7750 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z976 4),(R Z4995 u36 36),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z5604,Z1977,Z1977⟩,⟨Z2758,Z6895,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),Z3886,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5120 u84 84),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2196,(R (R Z5735 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7275,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z628,(R Z4374 u36 36),Z628,Z628⟩,⟨Z1553,(R (R Z5247 u36 36) u86 86),Z1553,Z1553⟩,⟨(R u109 Z2429 109),Z5849,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3263 u125 125),(R Z7568 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z774,Z4659,Z774,Z774⟩,⟨(R Z1738 u36 36),(R Z5380 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2607 u98 98),Z6426,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3505,Z7827,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1067,(R Z5023 u107 107),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z5641,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2806 126),Z6973,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4112 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5150 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2279,(R Z5760 u107 107),Z2279,Z2279⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7347,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4434 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2477 u64 64),Z5871,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3328,Z7603,Z3328,Z3328⟩⟩,⟨⟨Z800,(R (R Z4711 u56 56) u120 120),Z800,Z800⟩,⟨(R Z1816 u107 107),(R Z5406 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2643,Z6506,Z2643,Z2643⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R (R Z4726 u56 56) u120 120),Z808,Z808⟩,⟨Z1861,(R Z5413 u90 90),Z1861,Z1861⟩,⟨Z2648,Z6526,Z2648,Z2648⟩⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,⟨Z1075,Z5038,Z1075,Z1075⟩,⟨Z2024,(R (R Z5651 u56 56) u120 120),Z2024,Z2024⟩,⟨(R Z2848 u56 56),(R (R Z6993 u28 28) u98 98),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z447,(R (R Z4142 u36 36) u84 84),Z447,Z447⟩,⟨(R u91 Z1369 91),(R Z5156 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u76 Z2284 76),Z5773,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7359 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z681,Z4462,Z681,Z681⟩,⟨(R u91 Z1591 91),(R Z5294 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2487,Z6046,Z2487,Z2487⟩,⟨Z3352,Z7639,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R (R Z4925 u36 36) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1908 109),(R Z5542 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2675,(R Z6622 u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5057 u84 84) u86 86) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u120 120),(R (R Z5678 u36 36) u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2877,Z7076,Z2877,Z2877⟩⟩,⟨⟨Z493,(R Z4211 u86 86),Z493,Z493⟩,⟨(R u91 Z1391 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5797 u107 107),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u126 Z3201 126),(R Z7452 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z703,Z4548,Z703,Z703⟩,⟨Z1643,(R (R Z5331 u90 90) u107 107),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6226,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3412,Z7728,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z938 u3 3) u27 27),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1953,Z5573,Z1953,Z1953⟩,⟨Z2729,Z6884,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z336 7),Z3875,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R (R Z5714 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u121 Z2955 121),Z7167,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4276 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1487,(R (R Z5207 u86 86) u90 90),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3243,Z7518,Z3243,Z3243⟩⟩,⟨⟨(R u71 Z740 71),(R Z4596 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5366 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,Z6386,Z2572,Z2572⟩,⟨Z3454,(R Z7757 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36),Z3718,(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z166 u3 3) 4) u12 12) u36 36)⟩,⟨(R u4 Z986 4),Z5006,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u7 Z1990 7),Z5611,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2769 u125 125),Z6900,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,(R Z4050 u84 84),Z387,Z387⟩,⟨Z1235,(R (R Z5128 u36 36) u84 84),Z1235,Z1235⟩,⟨Z2212,(R (R Z5744 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z7301,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4388 u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1569,(R (R (R Z5265 u56 56) u86 86) u120 120),Z1569,Z1569⟩,⟨(R u109 Z2441 109),(R (R Z5857 u56 56) u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R u126 Z3303 126),Z7587,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4668,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5386 u90 90) u107 107),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R (R Z4904 u84 84) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5417 u90 90),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2655,(R Z6550 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z296 u86 86),Z3799,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1083,Z5043,Z1083,Z1083⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R (R Z5660 u36 36) u56 56) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z2862,(R Z6998 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z460,(R (R Z4155 u84 84) u107 107),Z460,Z460⟩,⟨(R u91 Z1374 91),(R (R Z5161 u84 84) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u76 Z2288 76),Z5777,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3119,Z7385,Z3119,Z3119⟩⟩,⟨⟨Z687,(R Z4487 u36 36),Z687,Z687⟩,⟨(R u91 Z1597 91),(R Z5299 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2491,Z6058,Z2491,Z2491⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R Z4930 u86 86),Z875,Z875⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨(R (R Z2691 u36 36) u56 56),Z6642,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3854,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R (R Z5063 u84 84) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5693 u36 36),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4231 u86 86),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1427 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u62 Z2364 62),(R Z5801 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3205 126),Z7490,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4563,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,(R Z5339 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2522 57),(R Z6310 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z4976 u56 56) u120 120),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1966,Z5582,Z1966,Z1966⟩,⟨Z2743,Z6888,Z2743,Z2743⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3879,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1184,(R Z5111 u84 84),Z1184,Z1184⟩,⟨Z2161,(R Z5721 u107 107),Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4294 u90 90),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5232 u56 56) u86 86) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2407,Z5839,Z2407,Z2407⟩,⟨Z3255,(R Z7524 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u98 98),(R Z5372 u90 90),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2581,Z6402,Z2581,Z2581⟩,⟨Z3470,(R Z7764 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3732,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5011,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5618 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z6926,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4075 u36 36),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),(R Z5138 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R (R Z5750 u56 56) u120 120),Z2245,Z2245⟩,⟨(R u57 Z3030 57),Z7320,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,(R (R Z4410 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1578 u27 27),(R Z5271 u86 86),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2455,(R (R Z5861 u56 56) u120 120),Z2455,Z2455⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4684 u56 56) u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1792,(R Z5397 u90 90),Z1792,Z1792⟩,⟨Z2623,Z6482,Z2623,Z2623⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z4912 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5514,Z1894,Z1894⟩,⟨Z2659,(R Z6562 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R (R Z5048 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2061,(R Z5666 u36 36),Z2061,Z2061⟩,⟨Z2866,Z7024,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1378 91),(R Z5172 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u109 Z2330 109),Z5782,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7420,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z692,(R (R (R Z4502 u36 36) u56 56) u120 120),Z692,Z692⟩,⟨Z1614,(R (R (R Z5304 u56 56) u86 86) u120 120),Z1614,Z1614⟩,⟨Z2500,Z6079,Z2500,Z2500⟩,⟨Z3376,(R Z7692 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z4936 u86 86),Z882,Z882⟩,⟨Z1931,(R Z5552 u107 107),Z1931,Z1931⟩,⟨Z2706,Z6682,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5071 u84 84) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5702 u36 36) u56 56) u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2945 57),(R Z7128 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4250 u86 86),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,(R (R (R Z5196 u36 36) u86 86) u90 90),Z1461,Z1461⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5805 u107 107),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u126 Z3209 126),Z7501,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4570,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z6354,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3430,(R (R Z7746 u28 28) u98 98),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3692,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z966 u84 84),(R Z4991 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨Z2749,Z6892,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u56 56),(R Z5116 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u98 98),Z5732,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4306 u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1536 126),(R Z5243 u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2425 u45 45),Z5843,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3259 u125 125),(R Z7529 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z761,(R Z4618 u107 107),Z761,Z761⟩,⟨(R Z1734 u36 36),(R Z5377 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2586,(R Z6411 u28 28),Z2586,Z2586⟩,⟨Z3500,(R Z7768 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2790 62),Z6950,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4107,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5756 u107 107),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7333 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z665,Z4418,Z665,Z665⟩,⟨Z1582,(R (R Z5278 u86 86) u107 107),Z1582,Z1582⟩,⟨Z2467,Z5868,Z2467,Z2467⟩,⟨Z3323,(R Z7595 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z797 76),Z4702,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u107 107),(R Z5402 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2635,(R Z6495 u28 28),Z2635,Z2635⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z5536,Z1900,Z1900⟩,⟨Z2665,Z6594,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z3822,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1102 u30 30),Z5053,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2074,(R Z5671 u36 36),Z2074,Z2074⟩,⟨(R Z2873 u120 120),Z7062,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4187 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1386 91),(R Z5177 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 Z2339 109),(R (R Z5786 u56 56) u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u62 Z3182 62),(R Z7447 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z699,(R Z4510 u36 36),Z699,Z699⟩,⟨Z1635,(R (R (R Z5310 u56 56) u86 86) u120 120),Z1635,Z1635⟩,⟨Z2504,Z6126,Z2504,Z2504⟩,⟨Z3385,(R Z7696 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4942 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1948,Z5567,Z1948,Z1948⟩,⟨(R (R Z2717 u84 84) u120 120),Z6695,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,Z5710,Z2140,Z2140⟩,⟨(R u121 Z2949 121),(R Z7134 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4266 u36 36) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),(R (R Z5201 u86 86) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),(R Z5810 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3232 u64 64),(R Z7512 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6370 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3446,(R Z7751 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3710,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z977,(R Z4996 u36 36),Z977,Z977⟩,⟨(R u7 Z1981 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z6896,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z3899,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5121 u84 84),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7277,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4380,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1555,(R (R Z5248 u36 36) u86 86),Z1555,Z1555⟩,⟨(R u109 Z2430 109),(R (R Z5850 u56 56) u120 120),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R u126 Z3291 126),(R Z7578 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z778,(R (R Z4662 u56 56) u120 120),Z778,Z778⟩,⟨Z1765,(R Z5381 u90 90),Z1765,Z1765⟩,⟨Z2608,Z6434,Z2608,Z2608⟩,⟨Z3506,Z7829,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z268,Z3763,Z268,Z268⟩,⟨(R Z1070 u86 86),(R Z5024 u107 107),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u71 Z2019 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4114,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5151 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2280,Z5768,Z2280,Z2280⟩,⟨Z3071,Z7349,Z3071,Z3071⟩⟩,⟨⟨(R Z677 u30 30),Z4443,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1586 91),(R (R Z5283 u86 86) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2480 u64 64),(R (R Z5872 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3333,Z7627,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4712 u56 56) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1817 u107 107),(R Z5407 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2644,Z6514,Z2644,Z2644⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z4727 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1865 u98 98),(R Z5414 u90 90),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2649,Z6530,Z2649,Z2649⟩⟩,⟨⟨Z291,Z3783,Z291,Z291⟩,⟨Z1077,(R (R Z5039 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2030,(R Z5653 u36 36),Z2030,Z2030⟩,⟨(R Z2849 u56 56),(R Z6994 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z450,(R Z4150 u84 84),Z450,Z450⟩,⟨(R u91 Z1370 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2285,Z5774,Z2285,Z2285⟩,⟨(R (R Z3097 u28 28) u64 64),Z7364,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z683,Z4466,Z683,Z683⟩,⟨(R u91 Z1592 91),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2488,Z6051,Z2488,Z2488⟩,⟨Z3353,(R Z7648 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z4926 u86 86),Z859,Z859⟩,⟨(R u109 Z1911 109),Z5544,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2681,(R Z6626 u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5059 u84 84) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u120 120),(R (R Z5679 u36 36) u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2938 57),Z7079,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z4215 u86 86),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1392 91),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z5798 u107 107),Z2348,Z2348⟩,⟨(R u126 Z3202 126),Z7471,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z704,(R Z4554 u107 107),Z704,Z704⟩,⟨Z1646,(R Z5334 u90 90),Z1646,Z1646⟩,⟨(R u57 Z2512 57),Z6286,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3413,(R (R Z7733 u28 28) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u3 3),(R Z4951 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1954,(R (R Z5574 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z5715,Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z7168,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4278 u90 90) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1490,(R Z5222 u86 86),Z1490,Z1490⟩,⟨(R u126 Z2394 126),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z742 71),(R Z4599 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5367 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z6390,Z2573,Z2573⟩,⟨Z3456,(R Z7760 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u4 Z989 4),Z5008,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u7 Z1992 7),Z5613,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2770 u125 125),Z6911,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4054 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5129 u36 36) u84 84) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R (R Z5747 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z7308,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4394,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1574 u27 27),(R Z5267 u86 86),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u109 Z2443 109),Z5858,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨(R u126 Z3306 126),(R Z7588 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4676,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2616,(R Z6462 u98 98),Z2616,Z2616⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4907 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5510,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2656,(R Z6554 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z297 u86 86),Z3800,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1088,(R (R Z5044 u56 56) u120 120),Z1088,Z1088⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5662 u36 36),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z2863,(R Z6999 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),(R Z4163 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1375 91),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2289 u107 107),Z5778,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3120,Z7386,Z3120,Z3120⟩⟩,⟨⟨Z689,(R Z4490 u36 36),Z689,Z689⟩,⟨(R u91 Z1598 91),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2495,Z6059,Z2495,Z2495⟩,⟨Z3372,(R (R Z7689 u28 28) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,(R Z4932 u86 86),Z877,Z877⟩,⟨Z1925,(R (R Z5548 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2694,Z6646,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z325 71),Z3858,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5066 u84 84) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5695 u36 36) u56 56) u120 120),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2942 57),Z7104,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z4242 u56 56) u86 86) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u62 Z2365 62),(R Z5802 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3206 126),(R Z7491 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4564,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z5342 u90 90),Z1653,Z1653⟩,⟨(R u121 Z2535 121),(R Z6318 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3425,(R (R Z7741 u28 28) u98 98),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z954 91),Z4980,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1971 u98 98),Z5583,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2744,Z6889,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3880,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1187,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨Z2175,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2175,Z2175⟩,⟨(R u121 Z2963 121),(R Z7205 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1498 u125 125),(R Z5234 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2408,(R (R Z5840 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3256,(R Z7526 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R (R Z5373 u90 90) u107 107),Z1720,Z1720⟩,⟨Z2582,Z6406,Z2582,Z2582⟩,⟨Z3471,(R Z7765 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),Z6934,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5139 u84 84) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2248,(R (R Z5751 u56 56) u120 120),Z2248,Z2248⟩,⟨(R u57 Z3032 57),(R Z7322 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R (R Z4411 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1579 u27 27),(R Z5273 u86 86),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2459,(R (R Z5863 u56 56) u120 120),Z2459,Z2459⟩,⟨Z3319,(R Z7592 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z791 76),Z4690,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1794,(R Z5399 u90 90),Z1794,Z1794⟩,⟨Z2629,Z6486,Z2629,Z2629⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3608,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z843 65),(R Z4914 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u45 45),(R (R Z5518 u56 56) u120 120),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2660,(R Z6566 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z306 7),Z3809,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),Z5050,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2067,(R Z5668 u36 36),Z2067,Z2067⟩,⟨Z2868,Z7032,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1379 91),(R Z5174 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u109 Z2332 109),(R (R Z5783 u56 56) u120 120),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z693,(R (R (R Z4503 u36 36) u56 56) u120 120),Z693,Z693⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5307 u56 56) u86 86) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2501,Z6087,Z2501,Z2501⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4938 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1936,(R Z5553 u107 107),Z1936,Z1936⟩,⟨(R (R Z2714 u84 84) u120 120),Z6686,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5072 u84 84) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5703 u36 36),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2946 57),(R (R Z7129 u28 28) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4251 u86 86),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1469 u30 30),(R (R Z5197 u86 86) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5806 u107 107),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7503,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4574,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R Z5350 u90 90),Z1657,Z1657⟩,⟨(R u121 Z2544 121),Z6358,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3441,(R (R Z7747 u28 28) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z4992 u36 36),Z971,Z971⟩,⟨(R Z1975 u98 98),(R (R (R Z5595 u36 36) u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2755,(R Z6893 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),(R Z5117 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2188 u98 98),Z5733,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z623 u45 45),(R Z4310 u90 90),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u126 Z1542 126),(R (R (R Z5244 u56 56) u86 86) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,(R (R Z5844 u56 56) u120 120),Z2426,Z2426⟩,⟨(R Z3260 u125 125),(R Z7530 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z772,(R Z4619 u107 107),Z772,Z772⟩,⟨(R Z1735 u36 36),(R Z5378 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2590,(R Z6418 u98 98),Z2590,Z2590⟩,⟨Z3501,Z7792,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5020,Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z5637,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),(R Z6961 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4110 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5147 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3055 121),Z7337,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z667,Z4419,Z667,Z667⟩,⟨Z1583,(R (R Z5279 u86 86) u107 107),Z1583,Z1583⟩,⟨Z2472,(R (R Z5869 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3324,(R Z7596 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z798,Z4706,Z798,Z798⟩,⟨Z1814,(R Z5403 u90 90),Z1814,Z1814⟩,⟨Z2640,Z6498,Z2640,Z2640⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4920 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u109 Z1902 109),Z5538,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2666,(R Z6610 u98 98),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5054 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z2077 u120 120),(R (R Z5674 u36 36) u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z2874 u120 120),Z7067,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4191 u86 86) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1388 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z5787 u56 56) u120 120),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u62 Z3191 62),(R Z7448 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z700,(R Z4520 u107 107),Z700,Z700⟩,⟨Z1637,(R (R (R Z5311 u56 56) u86 86) u120 120),Z1637,Z1637⟩,⟨Z2505,Z6162,Z2505,Z2505⟩,⟨Z3386,Z7701,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3661,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4945 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1949,(R (R Z5569 u56 56) u120 120),Z1949,Z1949⟩,⟨(R (R Z2718 u84 84) u120 120),Z6698,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,Z5711,Z2147,Z2147⟩,⟨(R u121 Z2951 121),(R Z7136 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4267 u36 36) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1475,(R (R Z5204 u86 86) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2388 126),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3233 u64 64),Z7513,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4584,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5360 u36 36) u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3447,(R Z7753 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36),Z3713,(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36),(R (R (R u4 (R Z163 u3 3) 4) u12 12) u36 36)⟩,⟨(R u4 Z980 4),(R (R (R Z4999 u36 36) u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z6897,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R Z3903 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5123 u84 84),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7287,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z631,Z4382,Z631,Z631⟩,⟨Z1557,(R (R (R (R Z5255 u36 36) u56 56) u86 86) u120 120),Z1557,Z1557⟩,⟨(R u109 Z2431 109),(R (R Z5851 u56 56) u120 120),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 Z3293 126),Z7579,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4663 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,(R (R Z5383 u90 90) u107 107),Z1779,Z1779⟩,⟨(R Z2610 u98 98),Z6438,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3509,Z7838,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z269,Z3776,Z269,Z269⟩,⟨(R Z1072 u86 86),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u71 Z2021 71),(R (R Z5647 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z6982 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4118,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R Z5153 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2281 76),Z5769,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3079,(R Z7355 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4458 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1588,(R (R Z5284 u86 86) u107 107),Z1588,Z1588⟩,⟨Z2482,Z6029,Z2482,Z2482⟩,⟨Z3337,Z7628,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4722 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1849,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1849,Z1849⟩,⟨Z2645,Z6518,Z2645,Z2645⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4728 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2651,(R (R Z6538 u28 28) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R Z294 u86 86),Z3784,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R Z2052 u36 36),(R Z5656 u36 36),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2850 u56 56),(R Z6995 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z457,(R Z4151 u84 84),Z457,Z457⟩,⟨(R u91 Z1372 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u76 Z2286 76),Z5775,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3117,Z7377,Z3117,Z3117⟩⟩,⟨⟨Z684,(R Z4475 u36 36),Z684,Z684⟩,⟨Z1594,(R Z5297 u86 86),Z1594,Z1594⟩,⟨Z2489,Z6054,Z2489,Z2489⟩,⟨Z3355,(R Z7649 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z4927 u86 86),Z864,Z864⟩,⟨(R u109 Z1914 109),Z5545,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6634,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5060 u84 84) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5689 u36 36),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7081,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4219 u86 86) u107 107),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u91 Z1393 91),(R Z5188 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 Z2360 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3203 126),Z7483,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z705,(R Z4556 u107 107),Z705,Z705⟩,⟨Z1649,(R Z5336 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3415,(R Z7737 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z941 u3 3) u27 27),Z4973,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1960,(R (R Z5578 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2740,Z6886,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5105 u84 84),Z1182,Z1182⟩,⟨Z2159,Z5716,Z2159,Z2159⟩,⟨(R u121 Z2957 121),Z7176,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4279 u90 90) u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1495 u125 125),(R Z5224 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R Z5816 u107 107),Z2401,Z2401⟩,⟨Z3247,Z7520,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z745 71),(R Z4600 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5369 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3458,(R Z7761 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5009 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),Z6920,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4055 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5135 u36 36) u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z5748,Z2242,Z2242⟩,⟨(R u57 Z3021 57),Z7309,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z646,Z4402,Z646,Z646⟩,⟨(R Z1575 u27 27),(R (R Z5268 u86 86) u107 107),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R Z2452 u107 107),Z5859,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R Z3315 u120 120),(R (R Z7589 u28 28) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z787,(R (R Z4682 u56 56) u120 120),Z787,Z787⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5388 u90 90) u107 107),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2619,Z6466,Z2619,Z2619⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z4910 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5511,Z1871,Z1871⟩,⟨Z2657,(R Z6555 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z298 u86 86),Z3801,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1092,Z5045,Z1092,Z1092⟩,⟨Z2057,(R (R Z5663 u36 36) u107 107),Z2057,Z2057⟩,⟨Z2864,(R Z7000 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z462 u12 12),(R Z4176 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1376 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u109 Z2325 109),Z5779,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3121,(R Z7413 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z690,(R Z4494 u36 36),Z690,Z690⟩,⟨Z1603,(R Z5301 u86 86),Z1603,Z1603⟩,⟨Z2497,(R Z6063 u28 28),Z2497,Z2497⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,(R Z4933 u86 86),Z878,Z878⟩,⟨Z1928,Z5549,Z1928,Z1928⟩,⟨Z2695,Z6650,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5067 u84 84) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5696 u36 36),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),(R Z7118 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u76 Z1439 76),(R (R Z5194 u86 86) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),(R Z5803 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3207 126),Z7497,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4566,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5345 u90 90),Z1654,Z1654⟩,⟨(R u121 Z2538 121),Z6342,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3427,(R (R Z7744 u28 28) u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z958 91),Z4981,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1972 u98 98),(R (R Z5584 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2745,Z6890,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5113 u84 84),Z1193,Z1193⟩,⟨(R Z2183 u98 98),(R Z5723 u107 107),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7217 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z599,(R (R (R Z4303 u56 56) u90 90) u120 120),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5236 u86 86),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2411,Z5841,Z2411,Z2411⟩,⟨Z3257,(R Z7527 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z751 71),(R Z4614 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5375 u90 90),Z1729,Z1729⟩,⟨Z2584,(R Z6409 u28 28),Z2584,Z2584⟩,⟨Z3472,(R Z7766 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),Z6940,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4086 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5141 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2254,(R Z5754 u107 107),Z2254,Z2254⟩,⟨(R u121 Z3045 121),Z7326,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z657,(R (R Z4412 u56 56) u120 120),Z657,Z657⟩,⟨(R u91 Z1580 91),(R (R (R Z5274 u56 56) u86 86) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2461,(R (R Z5866 u56 56) u120 120),Z2461,Z2461⟩,⟨Z3321,(R Z7593 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4698 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1797,Z1797⟩,⟨Z2632,Z6490,Z2632,Z2632⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4915 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u45 45),Z5519,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2661,(R Z6570 u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z308 7),Z3818,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1100 u30 30),(R (R Z5051 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2069,(R (R (R Z5669 u36 36) u56 56) u120 120),Z2069,Z2069⟩,⟨Z2869,Z7050,Z2869,Z2869⟩⟩,⟨⟨Z473,(R Z4182 u84 84),Z473,Z473⟩,⟨(R u91 Z1384 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u109 Z2334 109),Z5784,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7445 u28 28) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z695,(R (R (R Z4504 u36 36) u56 56) u120 120),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5308 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6094,Z2502,Z2502⟩,⟨Z3382,(R Z7694 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4940 u36 36) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1937,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u120 120),Z6689,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z3863,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R (R Z5705 u36 36) u56 56) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z7132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4258 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1470 u30 30),(R (R Z5198 u86 86) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4579 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5351 u90 90),Z1658,Z1658⟩,⟨(R u121 Z2548 121),Z6359,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3443,(R Z7748 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z4993 u36 36) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u98 98),Z5598,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2757,Z6894,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5118 u84 84) u107 107),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2194,Z5734,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4311 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5245 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2427 u45 45),(R (R Z5847 u56 56) u120 120),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R Z3261 u125 125),Z7561,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z773,Z4651,Z773,Z773⟩,⟨(R Z1736 u36 36),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2599,Z6422,Z2599,Z2599⟩,⟨Z3503,(R Z7813 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1064,(R Z5022 u107 107),Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2803 126),(R Z6972 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4111 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5148 u84 84) u107 107),Z1296,Z1296⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5759 u107 107),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7343 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4423 u36 36),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u91 Z1584 91),(R (R Z5281 u86 86) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2475 u64 64),(R (R Z5870 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩,⟨⟨Z799,(R (R Z4710 u56 56) u120 120),Z799,Z799⟩,⟨(R Z1815 u107 107),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2642,(R Z6502 u98 98),Z2642,Z2642⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4921 u86 86) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R (R Z5539 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2668,(R Z6614 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3824,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5055 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u120 120),(R (R Z5676 u36 36) u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2875 u120 120),Z7070,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z484,(R Z4199 u86 86),Z484,Z484⟩,⟨(R u91 Z1389 91),(R Z5181 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5788,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7449 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z701,(R (R Z4543 u56 56) u120 120),Z701,Z701⟩,⟨Z1640,(R Z5312 u86 86),Z1640,Z1640⟩,⟨Z2506,Z6190,Z2506,Z2506⟩,⟨Z3388,Z7703,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3663,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4946 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1950,Z5570,Z1950,Z1950⟩,⟨Z2719,Z6702,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,Z5712,Z2149,Z2149⟩,⟨(R u121 Z2952 121),Z7155,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4274 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1484,(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120),Z1484,Z1484⟩,⟨(R u126 Z2390 126),(R Z5812 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3234 u64 64),Z7515,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4586,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5362 u36 36) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,Z6378,Z2564,Z2564⟩,⟨Z3449,(R Z7755 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z3715,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨(R u4 Z982 4),Z5002,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1986 7),(R Z5608 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2766 u125 125),Z6898,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z3919,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2207,(R (R Z5740 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7289,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4384,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1562,(R Z5258 u86 86),Z1562,Z1562⟩,⟨Z2435,Z5852,Z2435,Z2435⟩,⟨(R u126 Z3294 126),Z7584,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4664 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1782,(R (R Z5384 u90 90) u107 107),Z1782,Z1782⟩,⟨(R Z2611 u98 98),Z6442,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3512⟩⟩,⟨⟨⟨Z270,Z3778,Z270,Z270⟩,⟨(R Z1073 u86 86),(R Z5027 u107 107),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u71 Z2022 71),Z5648,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z6983,Z2825,Z2825⟩⟩,⟨⟨Z436,(R (R Z4127 u84 84) u90 90),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2282,(R (R Z5771 u56 56) u120 120),Z2282,Z2282⟩,⟨(R Z3092 u64 64),(R Z7356 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z679,(R (R Z4459 u56 56) u120 120),Z679,Z679⟩,⟨Z1589,(R Z5292 u86 86),Z1589,Z1589⟩,⟨Z2484,Z6030,Z2484,Z2484⟩,⟨Z3341,(R Z7633 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4723 u56 56) u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1850,(R Z5411 u90 90),Z1850,Z1850⟩,⟨Z2646,Z6519,Z2646,Z2646⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35286 ok35286)
