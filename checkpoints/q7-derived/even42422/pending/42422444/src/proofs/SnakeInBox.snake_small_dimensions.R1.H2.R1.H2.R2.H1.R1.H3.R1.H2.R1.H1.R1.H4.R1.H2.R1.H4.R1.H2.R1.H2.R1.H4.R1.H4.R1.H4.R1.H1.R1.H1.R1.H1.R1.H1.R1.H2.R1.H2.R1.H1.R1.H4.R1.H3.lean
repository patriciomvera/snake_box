import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s31098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 136347495333912) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878448541828) (lf 1117018059967332404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720617126) (lf 7305586267904576503816) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 79791760533807327459983364) (lf 9328836632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 9150449837458353291292) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246211) (lf 8633977051981774651456) (lf 15772246211) (lf 15772246211)) (node (lf 1666396739890462770) (lf 8781343810401557757964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187981) (lf 1116987273641295883) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 125357211287616) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008921229187940496) (lf 1035953265466703956) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249067257) (lf 7969903248337021779988) (lf 17249067257) (lf 17249067257))) (node (node (lf 87421711769747) (lf 9060401236) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 900814489111822380) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913288357932668928030) (lf 1103500666028621846) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 126450682986520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 891813890416492552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 837755301926486044) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 9372062987713613070400) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 139646432870411) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 125358016593996) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511405016791359471638) (lf 1144050653250650198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 7305793441184017317910) (lf 3326211) (lf 3326211))) (node (node (lf 12684861595) (lf 139647305891926) (lf 12684861595) (lf 12684861595)) (node (lf 21475369008) (lf 1116987273641639980) (lf 21475369008) (lf 21475369008)) (node (lf 15101321433) (lf 1103500667102363686) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 972891881070067792) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973352521) (lf 8634085132875273601078) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 6051198665889813790732) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1138740) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 15033172020) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 9371954905720602493000) (lf 6375989323) (lf 6375989323)) (node (lf 136905775325369) (lf 828747003763834900) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980732527781374738436) (lf 102260353220619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 17046683734) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865689) (lf 1103458883646619656) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 7969759136447480545306) (lf 3162383) (lf 3162383))) (node (node (lf 1826975) (lf 837755296490422296) (lf 1826975) (lf 1826975)) (node (lf 4765294659) (lf 1116992771199516724) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1103512763341062206) (lf 15772475619) (lf 15772475619)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 9060122648) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 837755296490618908) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 9371864826031473524794) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452463) (lf 6493929530858903093260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695883) (lf 15436144742) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 139650191573046) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 9150593979034708475980) (lf 5436465225) (lf 5436465225)) (node (lf 1720444884563640382) (lf 7969786154746709934100) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 819742003734659206) (lf 1026930675263766600) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 819749693805723692) (lf 69823350956087) (lf 69823350956087)) (node (lf 14899888330) (lf 1103478675124649996) (lf 14899888330) (lf 14899888330)) (node (lf 3424537) (lf 891813892429758502) (lf 3424537) (lf 3424537))) (node (node (lf 123158188507292) (lf 15435874328) (lf 123158188507292) (lf 123158188507292)) (node (lf 55531042086981) (lf 5772050484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820014244) (lf 6272523563778688778248) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375437)))) (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 102260219002904) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1144050653250650164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991335) (lf 6272586614173472079880) (lf 991335) (lf 991335))) (node (node (lf 79174032212100) (lf 128649974185995) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 8265042150715703230492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448843) (lf 9150503900445091135552) (lf 5436448843) (lf 5436448843)) (node (lf 2007219) (lf 7305676342096147333132) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 102258474123275) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 139650862661696) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 1053968763756265556) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 8191327227616722354196) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361555) (lf 125353386082388) (lf 10537361555) (lf 10537361555)) (node (lf 140200551866527) (lf 9150485875051465343020) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 1103486373316771876) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 7969885249331675054128) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 125351037157400) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 9150503894947532996662) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 7305793433487435923464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 85767544340491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 11543429164) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 8412634141893413404744) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 7674755338759085572108) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 100064618512438) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 704596) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 9371972933313251541088) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7674737329858134196246) (lf 3383707) (lf 3383707))) (node (node (lf 12684861581) (lf 1053965467167572064) (lf 12684861581) (lf 12684861581)) (node (lf 12953575609) (lf 9150593961442522431532) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 1103489672657010736) (lf 15101272273) (lf 15101272273)) (node (lf 3440955) (lf 7969885257028256448574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 10469687324) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 9371972910223507357750) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960551) (lf 828743704692031500) (lf 7449960551) (lf 7449960551))) (node (node (lf 385031) (lf 12483387450) (lf 385031) (lf 385031)) (node (lf 97318457409680) (lf 16643981364) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812229816) (lf 7674584206371291693076) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10470203538) (lf 1144016568389681163) (lf 10470203538) (lf 10470203538)) (node (lf 855786745484361882) (lf 136354475212896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103971162662587912732344344) (lf 1103478674856214536) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293455) (lf 7674737332057157451802) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 1144000075715018776) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 900825483422728244) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1103512763743715396) (lf 15772442787) (lf 15772442787)) (lf 3342661))) (node (node (node (lf 73735) (lf 105562176487448) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 1026906483658752028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 1144016568389894202) (lf 1663051) (lf 1663051)) (node (lf 1144045712696787118) (lf 7674521151578461880332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 169328347856916) (lf 12482936890) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912858317001) (lf 9150621000632472748108) (lf 114912858317001) (lf 114912858317001)) (node (lf 141304358887647) (lf 909828289731313684) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705567) (lf 7527091331768779194412) (lf 69823216705567) (lf 69823216705567)) (node (lf 122059885199514) (lf 1103496267310956556) (lf 122059885199514) (lf 122059885199514)) (node (lf 3277083) (lf 999900283486847014) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 94561490010136) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 128649974677556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 7453115184498247565320) (lf 6912794663) (lf 6912794663)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 109956800512024) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 8412553067204515938358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121000009) (lf 828753600028393480) (lf 8121000009) (lf 8121000009))) (node (node (lf 109960827576452) (lf 10470088732) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 1035913683047972892) (lf 3288719403) (lf 3288719403)) (node (lf 5436448837) (lf 1116998268757901376) (lf 5436448837) (lf 5436448837)) (node (lf 1859795) (lf 828759097855049740) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 5637570571) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 125357748158536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 1144042956669141076) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 136348502523988) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588751548590) (lf 9150503889449974857772) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114587295) (lf 1103496268921569316) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 936853188446388286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1117015860944044056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286983) (lf 1035927976699134006) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690218) (lf 7674737322161552801800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552868493) (lf 1008892084880637963) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 139649520484396) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 1026930672914825288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 5682272796012252938260) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1026920777309929483) (lf 1220629) (lf 1220629)) (node (lf 1414164371814563866) (lf 15704342612) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882121) (lf 9150639026026098540640) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 7969930271034297679894) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1053967664244621323) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 9372062976718496792620) (lf 17248559295) (lf 17248559295)) (node (lf 1859683) (lf 1103500667773452336) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 8191291225207982391364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 9060384779) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 136349911810076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 8412580091001303466042) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 9372062992111659581512) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 7305658332095684329492) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 105558888153099) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 136354743648356) (lf 12953559213) (lf 12953559213)) (node (lf 136904298930377) (lf 1103490769484300296) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 7305676355290286866468) (lf 3227925) (lf 3227925))) (node (node (lf 15100797085) (lf 12482723864) (lf 15100797085) (lf 15100797085)) (node (lf 14161600707) (lf 1116998268757737524) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1103503967784779846) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260743))) (node (node (node (lf 1122439) (lf 109955994812427) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 7379517370382741323804) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328513094792527882) (lf 8486529196882861523002) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 909361) (lf 6272586616372495335436) (lf 909361) (lf 909361))) (node (node (lf 1187857) (lf 17046790270) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 125351037157460) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310388927) (lf 1071957876316946452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48929945329673) (lf 112155958018059) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 9150404810258172526636) (lf 106115691405495) (lf 106115691405495)) (node (lf 696397) (lf 1103472078591655956) (lf 696397) (lf 696397)) (node (lf 3309861) (lf 7305703380186586021930) (lf 3309861) (lf 3309861))) (node (node (lf 11208532131) (lf 1116987273641295896) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 136347495612468) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 6493920521460625080328) (lf 135805726941383) (lf 135805726941383)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 112155823800344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 7305676339897124077576) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 85765396856843) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 9150638988642703196188) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323595) (lf 8412724209487914467392) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 972878683977744396) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 125351036878859) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 139651399532616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 1117015860944044118) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 828759098526138390) (lf 3260675) (lf 3260675))) (node (node (lf 1946329101) (lf 125351037157387) (lf 1946329101) (lf 1946329101)) (node (lf 9371806279240076607646) (lf 1026915279752036396) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018385) (lf 1103478676869480486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 936857586492899398) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 94568469331996) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416069) (lf 1008906378532274230) (lf 5436416069) (lf 5436416069)) (node (lf 15906726117) (lf 7969930263337716285448) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552966797) (lf 1144000075715018763) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 13422362676) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1117002666804428872) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 7453160227091591118868) (lf 16577781943) (lf 16577781943))) (node (node (lf 46730922074117) (lf 918836583665713163) (lf 46730922074117) (lf 46730922074117)) (node (lf 105016045559963) (lf 15301640278) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769429) (lf 9372063007504822370404) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7231889373497756303386) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 1144050653250650123) (lf 6375858207) (lf 6375858207)) (node (lf 17248559289) (lf 100061329932340) (lf 17248559289) (lf 17248559289)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 8191327255104513048646) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8265042167208377647162) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411994799) (lf 8781316788803793485836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 1144026463994544204) (lf 14966972615) (lf 14966972615)) (node (lf 140753864851644) (lf 7969759133148945661972) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 84023517438318590189256710) (lf 1116998268757737483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 14967005387) (lf 1103512759717183496) (lf 14967005387) (lf 14967005387)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079))) (node (node (lf 15101075613) (lf 688152) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 1026930672914726964) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 1103512764549021776) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211))) (node (node (node (lf 1122313) (lf 9060384792) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 837755298235498524) (lf 130304007577765) (lf 130304007577765)) (node (lf 129206375243971) (lf 900825484362317888) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 7305604284502109274124) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 918828887084204043) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265082710607389065360) (lf 1035951066443415636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153061708850118846) (lf 7674737328758622568468) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 1053954470104891403) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 7379562415175108132908) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701911) (lf 1103490770289606676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 7969930282029413957674) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 5637570584) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649893058) (lf 1053965465221333044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108016365720846534) (lf 7674512142180183867400) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 139646432870424) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 1144039658134208564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 7674521149379438624776) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205138888510980100) (lf 125351036649483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 7527172387765978988572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 9150485886046581620800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023669) (lf 7305649320498383061004) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 1144008871808172043) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 126456722931776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 1053967664244621396) (lf 1728595) (lf 1728595)) (node (lf 17249067233) (lf 7969930269934786052116) (lf 17249067233) (lf 17249067233))) (node (node (lf 102815008792731) (lf 5772050443) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 8265042159511796252716) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357382309134366) (lf 1103475378200330276) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244331) (lf 1071957878195994672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 136347495596056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 918834385179476022) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245323) (lf 936849886690279432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1663115) (lf 864776894657298443) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323589) (lf 918844280784126024) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 7969885229540465754124) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 837769590141796363) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 126457528238156) (lf 16644513974) (lf 16644513974)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7453367393773962166294) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 1026943869403299936) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 1144008871808516140) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 1103478677137915946) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 999913478834339920) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 109961632350236) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 9150593966940080570422) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 6124985642184786214924) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 15301640244) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 141303956054201) (lf 6272631656766815633428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980840614172431630340) (lf 1026922976333217803) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221082) (lf 125359358771296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 1103463281693196296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 8781415875692177211418) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 1026906483658555416) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1144014369366392884) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103490773510832196) (lf 15504007363) (lf 15504007363)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 9328558104) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 864776894657495068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972888033719779464) (lf 1008908577555513402) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144045712696983758) (lf 7231799293808627335180) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1302663) (lf 15435874315) (lf 1302663) (lf 1302663)) (node (lf 837769598262853778) (lf 105565599039546) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436448841) (lf 9371954907919625748556) (lf 5436448841) (lf 5436448841)) (node (lf 1720444884563509310) (lf 855785094202769428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86871553228934) (lf 1026930672914726923) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148527) (lf 864785690750517292) (lf 34638576148527) (lf 34638576148527)) (node (lf 14899888282) (lf 134702523580428) (lf 14899888282) (lf 14899888282)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880251736208) (lf 15704342552) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 97926090784102505085681668) (lf 123151745450036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 105558753935384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 7527109351664846848054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843849) (lf 7305604282303086018568) (lf 843849) (lf 843849))) (node (node (lf 900799099506311300) (lf 136348502523928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 8412616103305648078876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 105558888316992) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 105557411659787) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 112163608428616) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385299) (lf 1117019159478976596) (lf 5973385299) (lf 5973385299)) (node (lf 17248821441) (lf 8781623037976501747732) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550643867) (lf 125351037141003) (lf 12550643867) (lf 12550643867)) (node (lf 140200551833775) (lf 9371846803936382615596) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 1103489671851704356) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 8781541988576371720240) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 136347495612440) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 100061330178102) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 7453367386077380771848) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 85771235786780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027697860) (lf 9150503904843137646664) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986798679) (lf 7969903243938975268876) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 100061195714571) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 15033172052) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603545) (lf 8634112177562782056544) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1053965467436007520) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 8486529189186280128556) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 1103490772168654896) (lf 17248821465) (lf 17248821465)) (node (lf 3473723) (lf 7674737355146901635140) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 123155772080156) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125765) (lf 9150639002936354357302) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523735147) (lf 7010429357724455305228) (lf 8523735147) (lf 8523735147))) (node (node (lf 385055) (lf 12886007872) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 17046683700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 9371981927318366765128) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410180837560) (lf 6272640663966070390804) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10000416900) (lf 918839882200645643) (lf 10000416900) (lf 10000416900)) (node (lf 12953559227) (lf 139653010145376) (lf 12953559227) (lf 12953559227)) (node (lf 103972048106303450790821912) (lf 134702523547656) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326223) (lf 8781541976481743814682) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 11543085080) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 105558753935412) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1103492972668338246) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162439))) (node (node (node (lf 188423) (lf 105557411430411) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1035913683047710748) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 1035930175722405946) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1144045712428351662) (lf 7969669056758351577100) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695903) (lf 16644137080) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 12482953274) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085573325) (lf 9150639015030982262860) (lf 123709085573325) (lf 123709085573325)) (node (lf 141304358887615) (lf 936849887495585812) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 13745439023113) (lf 1117002668079775816) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 819749695819005996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794709) (lf 1103500665357533196) (lf 794709) (lf 794709)) (node (lf 3326235) (lf 1071957877524906022) (lf 3326235) (lf 3326235))) (node (node (lf 2617548835) (lf 864785690750451736) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 136347495596084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 109956934729752) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007083520195) (lf 9150422830154240180278) (lf 127007083520195) (lf 127007083520195)) (node (lf 991305) (lf 7305658325498614562824) (lf 991305) (lf 991305))) (node (node (lf 1138699) (lf 10469212171) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1116978477548601372) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1144019866924777536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 7305703363693911605260) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 9328820276) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 126457259802696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 1144050653250650196) (lf 5704818709) (lf 5704818709)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 136347495596043) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751548574) (lf 9371864818334892130348) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144037465621381278) (lf 1103500666968145956) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 972881985465417790) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1035953265466703896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 1053942375477051446) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 7969885227341442498568) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293049477) (lf 1026906483658555403) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 12214255668) (lf 12819226791) (lf 12819226791)) (node (lf 1062963875027648652) (lf 1053952271081701448) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 1116992771199516683) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 16643981396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106505241) (lf 9371999954911015813216) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 8781623039076013375510) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 1117018059967332363) (lf 6375596059) (lf 6375596059)) (node (lf 12953559225) (lf 864791188308672564) (lf 12953559225) (lf 12953559225)) (node (lf 6913040483) (lf 1103503966308384816) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7969903275824812474438) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 9060401163) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 139648446742556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119310502125705) (lf 9150449853951027707962) (lf 119310502125705) (lf 119310502125705)) (node (lf 110621361574202983892762670) (lf 7674512144379207122956) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187979) (lf 1106004) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 112155958083660) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 6494019607249497178132) (lf 2007277) (lf 2007277))) (node (node (lf 47830836387863) (lf 105562445103168) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 139653278580836) (lf 12953559197) (lf 12953559197)) (node (lf 15034163400) (lf 1103492968507588616) (lf 15034163400) (lf 15034163400)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 15101075615) (lf 12885426200) (lf 15101075615) (lf 15101075615)) (node (lf 15235342531) (lf 918844280247222324) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 1103496271471706186) (lf 130307497681093) (lf 130307497681093)) (lf 3293511))) (node (node (node (lf 1237127) (lf 112159246352408) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 7527091322972686172188) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 9371972912422530613306) (lf 13893214411) (lf 13893214411)) (node (lf 7449747505) (lf 6493947545257412608012) (lf 7449747505) (lf 7449747505))) (node (node (lf 1140957193) (lf 94561490010123) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 136351925076026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 128649974693972) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310257855) (lf 7453367392674450538516) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1261056275853262868) (lf 1008918473160097803) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405487) (lf 837764094328520748) (lf 106115691405487) (lf 106115691405487)) (node (lf 696349) (lf 1103478675661520916) (lf 696349) (lf 696349)) (node (lf 3162407) (lf 8191147095726255112234) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 100059182432280) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342661) (lf 139646433148980) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941351) (lf 828743704423596040) (lf 135805726941351) (lf 135805726941351)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 5772050456) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035937878814244998) (lf 900819986669961270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1630363545429098570) (lf 7305703361494888349704) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 85771235524636) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 11543150636) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 8634085138372831739968) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 7305766414088694906892) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 126452897726516) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 13690896460) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 1144037459110920278) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 891813891356016662) (lf 3285391) (lf 3285391))) (node (node (lf 1279038238836817932) (lf 128649974693899) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1116987273641623596) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 134702523793446) (lf 6510288977) (lf 6510288977)) (node (lf 3506485) (lf 972886383511928902) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 10469408796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1026920777310191670) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 8191327221019652587528) (lf 15906726093) (lf 15906726093))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 13690830900) (lf 3288719405) (lf 3288719405)) (node (lf 6376005711) (lf 8412724213885960978504) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7674521155976508391444) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 918836587893719098) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 15435874390) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 9150639029324633423974) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7305676349792728727578) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 10469212184) (lf 1302683) (lf 1302683)) (node (lf 17248559281) (lf 1008906378532012084) (lf 17248559281) (lf 17248559281)) (node (lf 15772459235) (lf 134704134553680) (lf 15772459235) (lf 15772459235)) (lf 3440961))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 774704903452196892) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 9150485882748046737466) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773485263) (lf 6051207673089068548108) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 1008918473160179788) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 828759098391920660) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546404981246148614) (lf 1144019866924613643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244535) (lf 136355146301546) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967005339) (lf 1103463281961631756) (lf 14967005339) (lf 14967005339)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463))) (node (node (lf 15101075601) (lf 704536) (lf 15101075601) (lf 15101075601)) (node (lf 46734412161093) (lf 112155823800372) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260004) (lf 1103512765085892696) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 5637341195) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915728511117) (lf 9150422815860589019164) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 974899) (lf 7453178237092054122508) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 94563637493771) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 12885590080) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 1053965465221333076) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153061708849987774) (lf 7969885233938512265236) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85231410240267290920763402) (lf 1117004865827602443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117047) (lf 864785692092792876) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690001951) (lf 1103496267847827476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 855785096081817648) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 123151745187864) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1117015860944044084) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1108016365720846502) (lf 7969660047360073564168) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 100061195714584) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1117019159478976564) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 7969669054559328321544) (lf 843877) (lf 843877))) (node (node (lf 9740205143286557491204) (lf 126452897726488) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 900805693018800156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 918839882737614912) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 100064618266676) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 128655746220096) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839167571) (lf 1117018059967332436) (lf 5839167571) (lf 5839167571)) (node (lf 17249067201) (lf 8191291198819703324692) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671595675) (lf 9328836692) (lf 10671595675) (lf 10671595675)) (node (lf 140200551866551) (lf 8412616112101741101100) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321423) (lf 1103478676735262756) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 7674728336952530599984) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109417990) (lf 139646433132568) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 8265060179407863906358) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900137643) (lf 972878683709308936) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1155085) (lf 918820090991050763) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 918844280918343752) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 8191246158425383026700) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 136353133035596) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348821) (lf 8634103170363527299168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 1026943867054456843) (lf 10537312397) (lf 10537312397)) (node (lf 12953575613) (lf 8412724198492798189612) (lf 12953575613) (lf 12953575613)) (node (lf 15101321425) (lf 1103500667370799146) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 1071971072872398928) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 112160655638556) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416009) (lf 9371954895824997842998) (lf 5436416009) (lf 5436416009)) (node (lf 1067481769849749676) (lf 6272559594774731063308) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 647185) (lf 12214255627) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 15435874356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 9150611991234194735176) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284696) (lf 6493992585651732906004) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85771907383428) (lf 1053944574500093963) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769369) (lf 1103464381204840456) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 936849887898239002) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1035913683047514136) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 102260219002932) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103496271069052996) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 100064618266648) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 900805692213329948) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972891882211819656) (lf 1026922976333430842) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1144045712696983726) (lf 7305586270103599759372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1433735) (lf 15704612970) (lf 1433735) (lf 1433735)) (node (lf 29140480991253) (lf 109963645616186) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 8486529206778466173004) (lf 5436416017) (lf 5436416017)) (node (lf 1720444884026638398) (lf 882806691967041556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100065692762246) (lf 1026930675532202056) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705591) (lf 94563637559340) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899822746) (lf 1103490769752735756) (lf 14899822746) (lf 14899822746)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163))) (node (node (lf 123158188507280) (lf 16643981336) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 125351037141044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 7231754255613330292744) (lf 7449927751) (lf 7449927751)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3457381) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 105558888153112) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 837769591886659638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991333) (lf 6272631650169745866760) (lf 991333) (lf 991333))) (node (node (lf 900799099506311300) (lf 136348770959384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 9150485866255372320796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996997) (lf 1008911876090396736) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 112155286732811) (lf 1450129) (lf 1450129)) (node (lf 135802505322647) (lf 13422461000) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385285) (lf 1144040757645852756) (lf 5973385285) (lf 5973385285)) (node (lf 1157564758855778496) (lf 6272586621870053474326) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10671579283) (lf 126452897726548) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 918828887621337132) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 1103490771363348516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 8781587024572645507120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1026943867054456856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416071) (lf 1008906378532257846) (lf 5436416071) (lf 5436416071)) (node (lf 129207851638955) (lf 7674728314962298044424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293082253) (lf 85767678558219) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 125355869110316) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 109956934828104) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 100064886947894) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 15301640276) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7674755344256643710998) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 8634103141776224976940) (lf 12953575601) (lf 12953575601)) (node (lf 17248821457) (lf 1103492971191943216) (lf 17248821457) (lf 17248821457)) (node (lf 3522875) (lf 7969885260326791331908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 9059893259) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 125354795368476) (lf 129205167055019) (lf 129205167055019)) (node (lf 110514274869385) (lf 9372062982216054931510) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143))) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 102266795671606) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448519) (lf 9150639012831959007304) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 6494001592850987663380) (lf 2105589) (lf 2105589))) (node (node (lf 10470203524) (lf 918839886428602432) (lf 10470203524) (lf 10470203524)) (node (lf 12685107373) (lf 126459138850916) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297584074776) (lf 1103486371437723656) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 426008) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1008911876090232884) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 319495) (lf 105562444922904) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1116978477548339228) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 8412724206189379584058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372022478413690945710) (lf 8781325796003048243212) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 123157785346106) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 9372062994310682837068) (lf 123709085573321) (lf 123709085573321)) (node (lf 141304358756543) (lf 972878684514615316) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 48929945346069) (lf 1144024265575612488) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 8264961094718503436332) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 794701) (lf 1103512759985618956) (lf 794701) (lf 794701)) (node (lf 3522845) (lf 7674737338654227218470) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 94563637493784) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 139646433132596) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 5534689829625983565832) (lf 131407143526599) (lf 131407143526599)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1026930672914726936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 864791189650931766) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843396968520) (lf 7674593206973476683784) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1144000075715477532) (lf 4228259887) (lf 4228259887)) (node (lf 12248998395249496195084) (lf 1008911876090413120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 9060401204) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 128656283091016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544182333624451366932) (lf 1026943867054456918) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 136348770959444) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 94563772039212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 1103503965503078436) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 936856486981271620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1117018059967332376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 1116992771199762486) (lf 4899528713) (lf 4899528713)) (node (lf 1062978719843958954) (lf 8191246156226359771144) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112710479093893) (lf 1053928081825431563) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 12482723892) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1117002666804412488) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 828744804740546580) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 1144014370239397942) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834533905444192282) (lf 17046683732) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882073) (lf 9372063005305799114848) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 7231862351899992031258) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1144039658134208523) (lf 4228112407) (lf 4228112407)) (node (lf 12953559217) (lf 918834384642424884) (lf 12953559217) (lf 12953559217)) (node (lf 7181475939) (lf 1103512762401538096) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 85770966892568) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 774704901304713244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 7527172404258653405242) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203773485287) (lf 7969660049559096819724) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187975) (lf 688139) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 12214501430) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 1053954470104957004) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 828755799856988180) (lf 2007229) (lf 2007229))) (node (node (lf 47832447000599) (lf 1026926274868150283) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 128658296356966) (lf 12684992669) (lf 12684992669)) (node (lf 16644833497) (lf 1103496267042521096) (lf 16644833497) (lf 16644833497)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 13422362648) (lf 12953297041) (lf 12953297041)) (node (lf 14161633475) (lf 109956934729780) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1103500669518282826) (lf 125909316706469) (lf 125909316706469)) (lf 3342663))) (node (node (node (lf 1368199) (lf 112155286503435) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 819740899725983772) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206509478091) (lf 9372062984415078187066) (lf 129206509478091) (lf 129206509478091)) (node (lf 663601) (lf 7010456379322219577356) (lf 663601) (lf 663601))) (node (node (lf 3288473613) (lf 819749693805658123) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 139650460008506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 136347495612500) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773386943) (lf 7674728321559367811092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573011789929414664) (lf 1008918476045942860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 8412553061706957799468) (lf 106115691405471) (lf 106115691405471)) (node (lf 630813) (lf 134702523645972) (lf 630813) (lf 630813)) (node (lf 3211559) (lf 7969876238833885413418) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 102258474123288) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 1026943867054456884) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 7231790284410349322248) (lf 131407143297191) (lf 131407143297191)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 123151745450008) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 900819986804178998) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1630363545429098538) (lf 7674638242969750470664) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155211) (lf 819740903416971292) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871749) (lf 9150593972437638709312) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523817079) (lf 7453340366678639755276) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 136348502523956) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 13690912844) (lf 12886417590) (lf 12886417590)) (node (lf 52232641372183) (lf 1144039658134208598) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 936849887629803542) (lf 3293443) (lf 3293443))) (node (node (lf 10537361557) (lf 136348502523990) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 1144008871808499756) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 1103489671985922086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 999907981276201030) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1116992771199778870) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 5534689831825006821388) (lf 15906726061) (lf 15906726061))) (node (node (lf 7526974222789667537028) (lf 11543863340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 688180) (lf 4362477613) (lf 4362477613)) (node (lf 7449747535) (lf 8634085142770878251080) (lf 7449747535) (lf 7449747535)) (node (lf 8121147481) (lf 7969669061156398088212) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801187861) (lf 102260219002891) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 15704342614) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 9372063008604333998182) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 7453250302382673575962) (lf 3260685) (lf 3260685))) (node (node (lf 1302679) (lf 774704900767711256) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595545776) (lf 1026920777309929524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 134704671424600) (lf 15369789635) (lf 15369789635)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 94567060045848) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 8412634134196832010298) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773485231) (lf 6124994649384040972300) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302667) (lf 15301927012) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 8412724216084984234060) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 7305703368091958116372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 918844280247222283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 139653681234026) (lf 69823350956091) (lf 69823350956091)) (node (lf 14966939803) (lf 1103472078054785036) (lf 14966939803) (lf 14966939803)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))) (node (node (lf 105563720745104) (lf 15033171992) (lf 105563720745104) (lf 105563720745104)) (node (lf 55530505183301) (lf 1008918473160097844) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 9328820248) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 7379562406379015110684) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 8412616123096857378880) (lf 13893198019) (lf 13893198019)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1026915279751708683) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 12885606464) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322190992) (lf 1117015860944044116) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708313116862) (lf 8191246162823429537812) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10404098780955983101962) (lf 1144026463994478603) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 9150449846254446313516) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418639) (lf 1103500665894404116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 882806693846089776) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 125351036878872) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1144037459110920244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 8191020976244990836744) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 1026920777309929496) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 1117021358502264884) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016421) (lf 8191029983444245594120) (lf 8121016421) (lf 8121016421))) (node (node (lf 9740205143287027277830) (lf 126453166161944) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 900805693153017884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 8191102043237306908684) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 100059182432267) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 1144039658134208596) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 8781587009179482718228) (lf 17249018081) (lf 17249018081))) (node (node (lf 102814874558611) (lf 123154631229524) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866543) (lf 8633977040986658373676) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 134702523777060) (lf 17114603743) (lf 17114603743)) (node (lf 3375405) (lf 7674737344151785357360) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 123151745466392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 8412634131997808754742) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962059) (lf 7305766411889671651336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 85770967351324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 11543412780) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 8265060189303468556360) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 8781541968785162420236) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 918834388870463542) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 139651667968076) (lf 16644571321) (lf 16644571321)) (node (lf 48934106603593) (lf 9150612004428334268512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3482023) (lf 7969876227838769135638) (lf 3482023) (lf 3482023))) (node (node (lf 12684861589) (lf 1026943869671735392) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389105) (lf 8634085127377715462188) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 134702523875376) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 7674737351848366751806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 10469670940) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973286921) (lf 8634103147273783115830) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 12482723851) (lf 385035) (lf 385035)) (node (lf 105564995961004) (lf 15704342580) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449731143) (lf 8634112164368642523208) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 828752501322055700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 1116994970222805003) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 128657893703776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426767385) (lf 1103472077786349576) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 972878684917268506) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1116978477548142616) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1008908577555300404) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 1103500669115629636) (lf 15772442819) (lf 15772442819)) (lf 3227973))) (node (node (node (lf 1105927) (lf 102258473893899) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 918820090991247388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972891882211803272) (lf 1116994970223018042) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1076488969238724782) (lf 7453160222693544607756) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 169328347856932) (lf 112162668904506) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 9150611993433217990732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304358953183) (lf 891813891221798932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 100066162565254) (lf 1035937874518523976) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823216705583) (lf 1116987273641361452) (lf 69823216705583) (lf 69823216705583)) (node (lf 14094516378) (lf 1103492968776024076) (lf 14094516378) (lf 14094516378)) (node (lf 3244315) (lf 972878685722574886) (lf 3244315) (lf 3244315))) (node (node (lf 123158188490896) (lf 17046683672) (lf 123158188490896) (lf 123158188490896)) (node (lf 97926681115941660810297348) (lf 126450682986548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 7305541231908302716936) (lf 7449927719) (lf 7449927719)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1026926274868150296) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 8264979114614571089974) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827465) (lf 6493992579054663139336) (lf 827465) (lf 827465))) (node (node (lf 109960827576454) (lf 139647305891864) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433647) (lf 1026906483659014172) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1026926274868314176) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 8191120057635816423436) (lf 2023603) (lf 2023603))) (node (node (lf 1712273) (lf 9060384820) (lf 1712273) (lf 1712273)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385237) (lf 1117021358502264916) (lf 5973385237) (lf 5973385237)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 12550660251) (lf 128649974677515) (lf 12550660251) (lf 12550660251)) (node (lf 7084410014100092207262) (lf 8265060173910305767468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587343) (lf 1103492970386636836) (lf 17114587343) (lf 17114587343)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1035951066443415576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1026920777310175286) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 7969876220142187741192) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 112710479126669) (lf 85771235803164) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 1062963875027697804) (lf 1008916274136907848) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114800375) (lf 8781650055176219508748) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 100061329932299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 15435874388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348761) (lf 9371981940512506298464) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 7969903249436533407766) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1144037459110920203) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 9150638997438796218412) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 1103496269726875696) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162431) (lf 7969930296323065118788) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 1105931) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 126454307012636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013063) (lf 864793388674187322) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927727) (lf 7305577262904345001996) (lf 7449927727) (lf 7449927727))) (node (node (lf 647215) (lf 12886040640) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 105565330604086) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966989007) (lf 9371999941716876279880) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 828753600833699860) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 105558753935371) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 128658162139236) (lf 12685107357) (lf 12685107357)) (node (lf 103972048137830297449857048) (lf 1103489669972656136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195157) (lf 6494019616045590200356) (lf 3195157) (lf 3195157))) (node (node (lf 12953313437) (lf 12214255640) (lf 12953313437) (lf 12953313437)) (node (lf 13624729795) (lf 1026926274868150324) (lf 13624729795) (lf 13624729795)) (node (lf 6778560549) (lf 1103500669249847366) (lf 6778560549) (lf 6778560549)) (lf 3227975))) (node (node (node (lf 581639) (lf 109960223064088) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 1144000075715215388) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175328513094859710474) (lf 9150593969139103825978) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 909393) (lf 6125012663782550487052) (lf 909393) (lf 909393))) (node (node (lf 7600842271574581133446) (lf 17046683659) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 123151745466452) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310388959) (lf 999900282278887444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48929945346057) (lf 112155823800331) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 8412535047308448284716) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794653) (lf 1103464382010146836) (lf 794653) (lf 794653)) (node (lf 3227941) (lf 7969885243834116915238) (lf 3227941) (lf 3227941))) (node (node (lf 2886000675) (lf 94563771711512) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 123151745466420) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 6272559592575707807752) (lf 131407143526567) (lf 131407143526567)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 1117002666804314136) (lf 125355399856260) (lf 125355399856260)) (node (lf 927851487757353094) (lf 8265006136212335362102) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 85770967089180) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 9150611967044938924060) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1116998268757917760) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019663920054450) (lf 936849886958714892) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 5771788299) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 136352864600136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 1053965465221333078) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7969759134248457289750) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 139646433132555) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588483047582) (lf 1008900880974118956) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338137) (lf 1103512761596231716) (lf 6510338137) (lf 6510338137)) (node (lf 3424565) (lf 972885284000301124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144039658134208536) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1144014369366638646) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 7674755336560062316552) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552835717) (lf 1116978477548142603) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 12885426228) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 1144024264971288648) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 7305586274501646270484) (lf 17114783927) (lf 17114783927))) (node (node (lf 29138736029701) (lf 864793387331960843) (lf 29138736029701) (lf 29138736029701)) (node (lf 105016045559979) (lf 15033172054) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287332425) (lf 9150621013826612281444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1117021358502264843) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 100061195714612) (lf 12953526449) (lf 12953526449)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 8191291226307494019142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 85763786211339) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 7084324429206577840156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 900822185693216826) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 8191020978444014092300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 1106006) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 12214517814) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1117004865827668044) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 7305676346494193844244) (lf 1941693) (lf 1941693))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864795044787617948) (lf 136354877866086) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16644776136) (lf 1103500665089097736) (lf 16644776136) (lf 16644776136)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 15100780689) (lf 13690830872) (lf 15100780689) (lf 15100780689)) (node (lf 15235375299) (lf 1008916274136809524) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1103512764146368586) (lf 130307497435301) (lf 130307497435301)) (lf 3162443))) (node (node (node (lf 1630343) (lf 112159514787864) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8412535038512355262492) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 7527172407557188288576) (lf 13758980291) (lf 13758980291)) (node (lf 202317522141232) (lf 7231817308207136849932) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 109964048269376) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322191048) (lf 1026943867054456916) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153061708850118878) (lf 7969876226739257507860) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1261056275853246472) (lf 1026932871938015243) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117051) (lf 9150422824656682041388) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 1103489670777962516) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7969885246033140170794) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 112155286732824) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1035951066443415604) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 7305577260705321746440) (lf 135805189808295) (lf 135805189808295)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 125351037141016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 8265042165009354391606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545428901930) (lf 855785093397463048) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 837755296490422283) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 102266124582956) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 9150639008433912496192) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 136347495333899) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 123158993305676) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151126) (lf 1144040757645852758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 139646433148939) (lf 10537361549) (lf 10537361549)) (node (lf 21475369022) (lf 1008900880974135340) (lf 21475369022) (lf 21475369022)) (node (lf 141302345490649) (lf 1103496269055787046) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 1071965575314260038) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 102265050841116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899512329) (lf 8412724203990356328502) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 425995) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 704564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 8781325800401094754324) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46732801122309) (lf 102263910203450) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 16643981398) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 9372063010803357253738) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 7674611231267590848538) (lf 3326221) (lf 3326221))) (node (node (lf 1564831) (lf 819740897712504856) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 1035927976698888244) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 134706147819630) (lf 15369789603) (lf 15369789603)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 94560952975371) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 819740897712701468) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 9150503897146556252218) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452495) (lf 6272568601973985820684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 15301640203) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 136351656640566) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 8634085144969901506636) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 7674638249566820237332) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985488019) (lf 109956800512011) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356211743) (lf 139654620758136) (lf 35738356211743) (lf 35738356211743)) (node (lf 14161633435) (lf 1103475376589717516) (lf 14161633435) (lf 14161633435)) (node (lf 3408153) (lf 882806693175001126) (lf 3408153) (lf 3408153))) (node (node (lf 123155906789520) (lf 15301640216) (lf 123155906789520) (lf 123155906789520)) (node (lf 55531042054213) (lf 1117004865827602484) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 6051162634893771505672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 9060401176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 864776895999770652) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 8486403099391829803072) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 8191048000041778364428) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1053936877918584843) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322158224) (lf 1144037459110920276) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1148553160883421374) (lf 7674755343157132083220) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404224882845061103626) (lf 1144026464867303500) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 7527172396562072010796) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913153249393488019486) (lf 1103490770423824406) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 936849889374634032) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 126450682724376) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1035953265466703924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108012517094375590) (lf 828744803935240200) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p31098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34282cc29920b1447e088911aa23b1f343ecc83b0fb1446e05082a501dd1d0603480d10e8220e43958083000e416a88cc59503bd41e6068907902b1445e03a82a701dd445621d84e6a21f06c404b910ea227036c07682c8a2230bc4833510f823244361789098a21700f4055510981b60b32883c72f0f0543a607c84bf21d1440e25b8069078a440a882c069220710bc205510181f213142f490e8a1ef43dc06850ff89ae19a287ec2b70cd143ee08080eea1f30ac433450f78e8a1cbc04150f58b5213fa3a5c74b01a143ce06b90f181d20b22877c61908e143b6177822ca1d71cbc3f450e9886a1c5e0348716a1cf1d04068505ba0b60882872c35b06c22bd2871c0e90cd120a641e88290d0143861ae8acca1bf16a422784fea1bb1cbc3c8408780d2021a840c069008610fc040506780d24204401877b043e004c0039066a10301a4399875b210141de83b822486df1b741b747b1903e1ec286dd07b0ecd05960398164a1b301cc0e58162a1a704d40998bc4823b01cc08e90d28f8f20b43e350d783e60a2286ac07321a706f40b147d58f6a1f52868c3a70599079e0d281e6a093412485347738ee60342867c05b04e643360f982108e871d0c068471b8656034438d817aa1970edc19350c9a1620e82863c06901e6029c04090c58e5e1cea861c11902ad08ee195823a904701d441150c185520e5285dc0e921751e5641e8794a17f0d741ce50bd90861e9e41e87a6a177035c16650b980e2014c1c950b7821a0b3285ac7eb0f6a1cfa20bc077099a0f1c20b50b380be052a855c2d506ba42aa846c09d020609dc84650b190661eea38ec8030e3942be153822ca07b01cc08e816490470a9c41147a5a07a1e92419c8351065212642489e28e931d2406848498a822cc23fac7f5100e2122856c2d505d142ae1978729873a1ca43d250a98d4e15e437150a785aa0b9a852c1c50731428e16b8365065d415608090548e9f1d3c41d872ca1431344077472381fe1c8a3c0c1f104211c4e11e80d10e261e023bfc8390efd427e0f785eb044d1dde4168776a13b072484dc2fd02cd1cbe416872e82cf01cc0b3508f80da423a84cc06b01a241e40ae509790821e9284ac10f0b520792849c0eb07314246029808aa11f00fc03f47958f2a0b9a39cc83b0e71423602d80baa10b026403681ef210a08f43ba908b90761e0283bd0770eed41d603690848ee71d0441c87368e47027402880ba8e3f1f5406887230e951c3e3b9877b0e1e1c7c39587d320e91f3e3a280d08e2f03443a087450e1e1c5c39587cf20eb41d40415089905a1f3a843c77b10061f4a842c1ef0441420e1e2851d0821420603f800502ad41fe051907d899603ba83dc82d0ead41e63ab9077905a1d1283ac0090815415604e81a520a91d4e41c8752a0e701fc82bc0d120ae1caa3b4c81f0ed1418e8318772a0e306bc0ab506f90721dca3b2c83b0ec91f2e41c87caa0db05f4068871b8eca1c4e41d8742801705f43b287690e261c6c3a187dd01a2002c235506b875a0e52834c0ff01111d663ac881f0ef1419e0ab807f20cb1d4c831c8390e55418641d874e8437028410d505f8e3e1dea82ec843102b20f440a505b8ef6034438f874884370abc12942138426008410d505983de087a3c7c2bf01a21e3c82bc8390e81415602c80ba904707c411647278e4e208a829c077078e106a828c023006e08427efc0571fbd0e4e083808887230e4c0748390a07740ec3d2504f83f607f434b504d815e12ca825c69d0dc541264189047907a1e52822c7bb0739410e35986990e120c6c3645041a01200e2394c7290f6d085602d8214a07f1aa4371503d8e521edc1cf479f85ea1edc3cbc8410f3d1c963cb839f0e4a1eea41fc83f207721043c9503982aa0bd2415c82b0d0140de35786f8a06b05540b950338e4a1e8c17a47f190821fc2818c343068a0b7c128502f906a1e5a2e5c033006a172a816c6851fa540ae157824ea0530ab412850278c76140623d84aa89ef13dc06d8500a04b1c043635023803e00d41fd502183ea07cc1a3501f86860d1c05081f3055e0942138c1f304e2093a80ec3770685339e03881090111339667286050c1a33a2672cce70c12339280dd01b1c7210b471946cb8e0e1b2a80dc441086238c280cc34d068d1ebe41c87aea02f1c1480ac3510db1404e06d80eb03bd404603b8416811701c4083808a800300240028001097210ac28d840902b2403e3e8900d903e1d62805c0e101ce00e2804c1f503ee1a5a803c07709a6105a802c071021e116c0455003820e06f40ee500189ba03ba7ffc7090d953ff608381bd03bd3fee0838ff980e202227fbc1071feb01c422c808a8ffb20e43fe41e7823a051a0f0c1e701ae07827f9c5510d953fc634c86af0d913fbe2d28fed899e13fa7f5c3b705993fa627387cb10721f922d6c5ad0db13f9e2d186d89fcb07040ee81df1fc71c2c36c4fe1899a01dc22483c708313f7e038810b08ae022a7eec4cd08a2105a7edc6a30a8a1afa7ecc6430d0e3f5e1aa86d89fab1a1c7e9c3530db13f4615882529f9f07e4127480b907a202a7e6c6871f97190c36c4fc989da13d40774fc78dc23f164178fc3908220fa7e0c6a10a6a1afa7dfc6a30d7d3ef635f867b05cd31ee16b835b065931e663c852d0a6231ea63ccc790a8632527ddc2bd04c5) (ReplayFast.packedGroup 6 0x457a8f3c4cf0b253c062f685f10d2d3ae675c816b02e23cba75cceb902de3c02165c2a90595479635b86f687a70f4c1e886968e37026414d871aa3c7418c11050c385e2430c3ac821ea3c316a427b51df879a0fea8edd1db23bb0eec1da86d8a3b706a42d682cd059e03b405c84fca2df09f48b75087a10e088a8ecc111059946ee08691baa3af01cc0e480eea3ab16940f251d385de059a8e8c03d0876124c04091cfa18a02a28e6c63b0c69472e2dd85d8a36f0e541cb834f236d472615582c4a27b01cc89e51c781d207728e2c4850151470e1d682a9216d47060df81dca37f0a743e751bd8b4a078a8ddc3ad05991dfe195829b0ec61dfc8dc8013047d46e619581b102f509ee13d8280a36f0b641a351b586ea03ba899c2a9039a44ca800c1cd200146ce33586690b8218d28d8c3c10811458e0e4807322c546be0b18035202146b61e683fea33b13748ce51ab861a0c1434b51a989b2107a800c2b72001469e26c841ca34b16ec31a5087a10e103a8d1c5c10bfd46861e3919f89b240428cec6f5230d466e3b1817ca33300cc0a5519785aa0cb28cad0a720760cb28c9c493015146461ff863f095d463e26690108e330b9c82387b907390c5e0ac900d0e310a06080831684ff0a0413f86d887570eac36c518d878e40428c5c7d70e961cac3ea8083001210223dac2210eea1df439087d50f6a0f9c20685290c29462628e815ca30f0adc33551858a2205028c1d0210421436e86d817ca2eb45d41c75181878e107a8bfc329071d45f62f1841ea2f71cbc04151798d320c828bbc6810f2545d615b86f6a2e70f042055171899a107a8b7c4a7017d0a1e26d80ee85070a1c36b82828dd70adc3758394a2db1bd42c9516b8c761b628b4c6f5056e0e5a8adc5e9081d44d60198218a25f1cbc03f5115820a129405f510f878e0ffa885c63d0511441e8838082a20b1efc1cf43cd879a0f2c34b510180b60a0425480bea1df06cc3eb50e9856e1bac1cb4ff18e023fc2873c10f09f1431e11f87830eee087a18bc4ff22b613ea187c30f0d1e0c5a84fc225210b421c205474580ea1d12005c09b0015420e04a912ea0b701b482d507780da41da7f9c09b21d1210614991008e3f12fc38f470f80de1c3a11dc099047520f607d91149077026c8774839853e443a41ac06f213d20b6260908290570254863482780ee44d2412c4b92209208604a910a903f0a64842481980be0842409c6991fe5020e034808280ff01a403f408580d20212040c069010105ee04b817a843f01b410f40ab812a02aa11ec099047905f604b817c82ff025c0bf440d80de1032205c06f0815029e04a80a688db026c236440980de1022208c06f0821103e037840e844701b4111422780da089a110c06d04410896036822482bb01ac0ae415980d605620adc06b02b5055e035815688d7026c235446f813611ba054c095015108fe04c823e88e3026c2384807906a20aa3d1c8350f451d8641a87608f1320f43c44715905a1c523b7c82d0edd1d4641687508faf20e487347c190721f5a3dfc7c10f7d1eb63e087ac8f3b1f043ce476d8f821db23f6c8070fd9204641288188fc720943f1480d904a2032340c8410d01203e42088128f6b1ed440848058f6a20123fdc7b50ff51fae3da87ea8f931ed43e4480390062082400c803101d1dc640187708ff3207c40047c5903e1fe2388c83b0e211c8641d87c48d03209c34040198e42006238cc71900311c5638a80188e231c4400c5167865606c414d836aa0b301b482c5071823201ac83850af80ea42ba814c0a1205140ae050902aa04b1a6481246cb8d321b2a138c0a104e13ffe34c8ffe9fbb01dc7ee4fef821e3fba05fc09d017d176e34d85da845b01d411644838146120a11ac075046908c603a8230845f01d4117423380ea08ca12bc0a104ad093e050824e84a3028412842538142094a7e7c0a11f9d095605082548d8b1a64362441980ee10620b4c07302d1023e038808e817b027405e40bb813a02ea060c09d0181058e03981628bb31a6c2ec45e18d3617822eec69b0bb9177e34d85de811b01c404646c78d321b1a364c6990d91064e04f8192883701dc20d441d80ee1072803c3cf200d3fde02b8ff6a2cb1c0c36c5163856e42828b0c63f0db143b603990eca2bf171c01c515d8f321e36412878ca11f03e4847515b894e16b28acc1bd02cd0e4e03981bd07253f2e38583511f95455e32184aaa18706c403682f1218545560e08fe506a207728a9c5a903c145460d280590299453e0e085a103bd45362d081e0883f01dc20f514b8b4245260e085928f67200c3d95147836a419a3efc7b50fbd451639b876390721d8a3bdc09501ea098402380a68e3b006438e877aa287040c1665141806a100289fc09f038e44ca0b0c075037a0bfc0b0513d837a03ba89dc037080144e60f8821699cf01546734fd181423f42871c07100aa02323a3c0eb21c503463a380d0a0d301440389068a26f01547fd5135822213340775133822244c626780ee811300a40108088a25f1dcc055439382c2007c1c9409180ae0242896c0ef005a058a876c05120d11d5e15582cc8e8b01a406880690e8a20b43ab90ed02ad44ae36e8b58a25304340775127821a445a892c7cb0e551c7e034809b0e3e440a891c7650f99448624284faa1df0f148775077a0ee)) (q (ReplayFast.packedGroup 6 0x1b7a99cc361207e4cde1ce93358f7e212a999d04705d14cc699783fe912f039406a82cc858b09ac1624855912e2152437c88510de101c43f48c390b6235c0aa88c2a65f01dc03a9328a65b2364995c56b11a54ca62dc85fea64f039c06a84fea59f1b549675325804208b2991c62b0c5a17e2387c70f04414c861a68342a63f070c0b1531d87821094204531b854208828bdc4e722f61fa2934c05124d14c6625b848708d60f8c3e387daa62f136c20c466d81b6036437a866ca62b1adc37c5313a09e08b2988c34f0db14c3e080819f01754c361eb8696a617035406983c900c200e2984c299044d4c1e0948168a60b06d40ae526981fe0232896c05f0bbd2a3e26b862707ae120a534c80f0f2527f60b1831893870d2c93448a7914e27f44e1813b151d27f6099813d143d229e4fe8a69026a2f9242ac85510f204f44304897a25a225c09d88a6a25b04d4099890e9e6301cc8964f2f80ea08bc01780ee9cd714d40aa8e6b1e62122c797530386961b62980c6b50ded40563859014a2e3118c8b88466a5a71adc1bd92d2a5ff06fc94452fd8c36417436f52fb88f612c297cc5b90bb14bde2ed85d900c6495a97ac5bb048618c2979c6cf08ea12ba978c6490b6e186a977c3550c8602e414452ed87da0fd401c5141803e4502975c361073d4ba67088f5f08523d82973cf591ec618647b551e38d62464638486c69ef7478c0414f199e323d6c1788f7a9e4b028c04e8031003a46442564e698146027c2b24e639e4a39a42438e629e4b122c2478f24a5cb0a643eb52db814602848d2809d0062007431d92daa5c719ac31b52e18c8e1b8296fd04721594b7609d92d8a5b712c425784ef07fd4b6617492d58f3a20dc35f4eb18d36190436c493f813a028414482830c824b22489c80d0f3122be16982e89157027404f81aa914340bc853489d8146027c2c3856485eb0bd41a9889b813a00b400e809f10c7052c0d542f590b20bd444e85731259216642c889b10c604f443e489b826a04cc489485990b2226c09d88aa85eb028c04f82f50ae6228442c889b05ae0ba42b385650f26140c45785770fe21ab40aa852b0a3d0bd6016801d028a4b54050809f10fa24fc48982d705d21e4c3cb89850d5a055417a8eb306563ac281cc6ad20714b5e3ce87eea5ab03740168168a5a71c1437d52d186a2027400e80a1005e405c967d20705154b3611c83330c3a4b2e40887aaa41b12fc90652c9803a00bc10b5033a0662112963c4ff095d4b1601e8081218a2082961c80710894b0606f80d305914afe15681f9045d4196840906502ad4ade15392b6a57b017405f52bb965a2c6c1ee8b0c83ff07fc1008696a5731b4436682df0d2e08041a352b783e208ba95ad25b06aa02f288ec4bf078a104488e8470a56704341db82c4a563026c26087d6a55f0a7c0dc87cea55b040c13680bea5571a9437052a9821a4a9e0df80ee893b127436c52a5821a4a8e0e080eea543136c20e529f854a0b2294ec2a504d64a6e0f9824ea53306fc15483ad071d3ef61cf87b90f76411c4198fbca52f16d42e84f1780c646b2785d28901de027c1a34ebf8916121c7264eb99d723afc0b581711e66186478b4ebf9e1605bc75986191d7d3c2e76c86191e154a5672a816f1c794a4e18e86c8a523043c0808e52a51f00f424580a89ccb17ac732528d8bea08d2945c1af023205ea8e2d0c5014d46f6079803d237a169427c8195238946160269184a513028415780eea50f18ec318474f887a14443a78080a50b045408c8e3e8e9f1d3c0a052838e221cb2940c7b9073d41e60359078a4ff018c01c527d8e061bda93dc6b90d2d49e614881ed04b608f293bc4c70bca102a201c4d3080549d60e2833f055e0e3a815c33f205549ce1ac8237068149c633c86dea4df0e5419e91b6a4db09f4167c103017d0b1e16780d9058d49ae81787baa4d30dc416c8340a4cf2b24932c60d1585498e38486d88293053400f8148a4c3192c370525f855e0e5a92ec10509f9100e1e7841887f30fe40118402a4b7041405f525980ba127c92bc3c907f549561ae8330a4a7025404c8264a4a302e4927c18b0355493638585aea497203c3c3504b8aee412a924c7a9205e42b2923c2492031187e325861ea48b16ec317524386b20d0a920c47b0ac148fe0c58562a47b16fc01c523b8d3a1afa91cc3f1096548de1578394a46b20c435f52338d364582917d22f05d148c62df85bd007148be33d86bea45b0d3436c50b1a1620e7a915c1d703a203ba132c2bd04c948a61248630a44f09241a0522585aa0cca911c1f304a1488604d80992435487e4198816a43b1bcc1a1521b8b6a188219ac2d706ca0cd290cc4d70ccd4296157833f2149485e03687d32112417c3e7800f044143ee04e90faa42b007c1085213878e112c808521180ba02f28dec10f2379483e39c87cca41b0f1421a920b881648268928082a26307040879130a01f01ac28e882d201e0572903c69b042d481602180f9087e020a901c5c10c5d480607a848f0092420a8ffc051017947f60928164a3f7070c0928192a3f3190c25851f78b8219a28fac1b505e2055a08fc11f037606740c951f381ee012424980aaa34b18e48d251f1832604b42b050c7853207bc19582f1218d47be0de83ad03c947b61d681bf03c947ae22d808ea3d30104041515f8b92) (ReplayFast.packedGroup 6 0x147499e485590aa4c9a251c421110a21a40388d5701c603547d384a3264e16942d68df503ba06842b24885828a01c442d8885112e05ac0b68e24912f2214033807300e237fc2198f1e910b051442d807100ce108403988851bfe10bc6bb9340910b01c442d814502d610846bb8e2310b605140b5935690bb125c27d424f836e14740ac406790ba093c03b80670842039c06a844521ea3e6242ec24f028a01cc03b80671e3605ac21093851f364c9c2d293891f39019e1278077112e38d442e8e350842389c71b8145049e019c03b842101ce035400d88852656370c27c92b50b59019e794842100ee4cac7a48fa7088e05ac07c80e701c6035403b807500ce3dbc70d8fb30526423c1d4872b0e5a1ce48de8f2b1f713e9e015801b1edb125c1fd4f49888e3a8a795c1b725613ca603b8073088e3caa71ac421028a093c6bb8e349e1306dc0ab4e35912e039407180d500ee01d471a816b022a3c241d4935b03ba16840ca84451eda3e1c7db829301f2423c0db872b20ce1d8c177838f02fa062c7a44f099c6a01dc03a84451eda3e1c7d3829301f24df271ac07700e611147944e27849e01dc21093831aee379a1d0c2bd074121560ec88549c3703e403b807500e63cac7b78fa905264df2709c38f1c170ca40bf4de7887e3c226e1c42100ee4cac2519382912f0edc44b4885a65612949c1485383521b62220c43f1b85093e03b8071028a3884220807700e2221471980731c020454210824f10a64c9c7184853a6b601c403b80731c020ea471381b500ea384c1db8e1b05260bc442980fd09c2426441c80951c16067c6f3424f80ee01c44428e330b5201cc70085a11c6a06dc127520183b20c9a429c07500ee01c470980731c02038c06a914f03ba077c71a83b7075216a40db8e1b1c4e38c414980fd05e212ec4299098910b01dc03880731c0205b443f444180e201dc9a18e31110a11047194e19808a065c0a0488580e201dc9a1932d028a01cc7008e21110a054c127c07100ee38c42d08e35097616ac03a8e131aa2108407280e301aa019c015801b005248049b983fb0db212141d981dd032a06a41a783551bce093c04a804501ee02a470c92e50e6d2216038807726863884210802b00364d1c360920107fe4cbc3058884a68f184c4455343a65a01c403b80731c0216942d48e350a3238ca900c07700e23e267938e29087238c2793c42d26d13c8613080aa9e1311147d54efb8a3a21fa77bc57f100a1d720a2c0270036052c0a28f091dee3bec790938700e616a475d4f219df63bdc210843500e2039c06a936a9df710b477bc0771dee4d0c77c807700e211146fb4ef7884205146bbc0e701aa43d2140c6a10d7d05160a2828110d301dc038901a850310d403b932a828b1084039934726de0a04214843326fe35dc75e8f27028a21a26bbcf09270e0a069a3807700ea0a042238f6e85034d1c9b7842100ee01cc1408d7f1e563adc21e81451e4221a625185ac850335dc9a38077050221762238f8885033c240db934726de108407380e501aa01dc0338029052621740b78efb1b9e05142d684a31f5a0a049ba84fb23f23a8c7d9863b09820944900825d1eed2176149934701f23c240db936d26de419c88882ef1dee108403b8efb1b9e3ea40a2938b0db20ea443480e701aa13ec321885ca7170394071870b0e060e5a9b6d34700ee3c24039936d1f364e1c78f536d80ee3c2403984331dee3c6a9a3cf0900ee01c49a38e3300e64e1c70253479e1201dc03980711bf6380477bc51911ad37ee28b88d69beb1c2c1d986d89aef108407380e501aa01dc038934326da35dc6fb8d431bf610946fa91d909464e2c27f4d77a6864db421080e501aa4d1c21484331aee3bdc99391d909464e2e80a82c8a68f3c2403b80731d6e4d1c77d53898a3221fa9b6c07726da4e2477d84431df14e26219842f1e054db603b807126da37da9c3c51d11ad4d1e28c9346a70b4e14219842f1f414e167cd84431f314e0e21f84471f594e060f7905aa6ff38dc6e35075853241d2251c0e701aa128a42ec2bd10b94df60da9110828b009c00d81a702894dee35c831ea6f31abc3624e378056006c34d83fe8947128c27d4deb9c6e123c6f5537783160b641a1537581ce035424c84fa9e134d0c78452d5a5aa42b29b9c02b00360ffc31f83fa9f6316a47d8532b888a111c7da4f09a6562364784807700e237dc9b98ef908863bec2d08efca6e701c403b8f091bee3bf40398eb726de167477d816f10fe149c43c536f88424c9a784d32b11b24dbc219842f1e1216942d08f029e133c242d48f04a6df01c46fe932d00e24dba9b8c51b10fd4dbe2d085a526db37ec2158df8a6d713fc6fc5369884e38b29b3c5b90bb54d963ec87748c03411c17645fd8c021a2c2fe4d778056006c34d83ff1aed44be897873aa6c71a7436f536188f618ba9afc643017212ca9aec3c508d51e563ca8830a6b7038c06a81e4a6b31c94856535780ee01c42168e20a417005c003920aa6ab01dc0398071085a3802812c6af20494d4e390872ca6a315ac46c534fa41e02a29a6c6b30636464238cc2d30e314d2e48982e6a693039c0718592a68f05bc43f5345844e1d640ae5343804e006c0a5534182d63c7299fc1e506a6077a99ec981027624528fbc0e701ca01dc03a86b10bfe47dc300533b8c9a))) (q (q (ReplayFast.packedGroup 6 0x942a01c2d325b150061148602a7ff0d641a2531b8d260d02489c913252d4aae16c83810681165e1b093c10b2e0e7c99a903e8ca3194498d905d25554ff634c82d90d661a5a9fdc3610e314cae98d905d26554fe61048aa0a7ef1a3c1168602a657194435286dea46b0b4c4149234a62b040405d4a03826a280a95ad2b52656135c98a508386ee420a9fac5050d01270e16c89c306e21acc18d8e0506214fce0c783890ac61a3437d539d86861afc1ac939d105d48f62f085db07ee48f2489c91305d94fc61a793d308e6062c95885630d221a5480f83430bbe0abc1fb825110c600a497f53ef8abe1a5a3cac7951f7d202e35f88311016411c94b851305d94f8e1a7818b27c5218e0578862a7db1abc37b53eb8c8e4ec29f4c20927cf0b4c17352b1869e4ac2986c3d526194f9629485391a294c9e10482eca63716dc328861aa0434c6c9939021069e062c43153e38ac64f8634386d8a7bf135c07753dd86960b641b88342a7b71a342b1531b806600d498d53d980b602f29eac2d327a94f5e26585ae9a5b1944696472586c21c92310ca690c414f5610282e6a7a714240c88562a03b1a3c80e53d18996120a9e7c3850d6e1bea9e6c3cf09a6120a841d0830df51e561698794a797025404b8e811cf24e8c04b809511c64afc2f58e6ea7931ac430146018c021afa9e3c0eb072d4f161a89262a7070d6c9c153c38e024d5a9e0c36127054efe1528256a77b07141ca522582f248929ddc0352773008c0a544f189e203ba9dbc13b05d14ed634c87070db1432686486bea76714b467853b18d520d8437053af8e064c029d6c7050ded4eae81d9196a5e308040f985da9f631a7c7d892f0997b14e429e8cbca75320fc37053a787e24be29d2c10f09fd1c9639288aea6db0ddc9b653a38b724e8a99dc6a526754e8e35885f8a7431934684539fa05e0bb24e4c13d02762722300c60110614e767e190a8a737018c10b53998046085a9cbc02901ca095a9b6c70526d9498e34c9262a72b03a40f25393a44a40ec85353918c9234329c7c0e500714e3627785510b5d4e2e1f885dea713018c25953878d3a1a9c5f853859022211c3705383a1623efa9bfc3f7041e177a9bec64d25554de60dd80eea6eb0fdc25953738f4e31ea9b8c2a505994b5e96b82eca6df07e41568256a6db1bf437d86b51edd4dae22785fca6d3036406b82570066064a9abc6af0df54d562968a1a83c706ec0f1534786ca428c85ed0bd0dc145ee07d917a8e3706c438d4fb7809a3eda967c6d3259d4d0e083808ea6330f0c98c52af80da4aba807c1b7201d430e14f90c28e3f03ec38f498d8c7a26328f7c10d23dd386608b8e189e43011c7905341836605fa8c9c0f723254aa615492a8a4a30d3c92851d181ee474211dc29b047520ee25f883a906b0a7441a482d80de20b2415c03d1055385625b8e14a5eb18f497a531f824a4c7a946c2b525194cf61b0903ea2d307348b4516f820a45ba410c0f3104140761a5901c90271c1c4094fb98e0a3ee2922c639248909c61578270a6631c049bc50378e0240da7e7c2ad1f9d479631284a104ea40868f29327017d08568108214a657120c01b83d5247e0952993c02100464c6e12880ed09054c5636786f70dfa1a3419f8562a61317ac38752e58316159295ac6d72563062c90fc5630d2a0d1a8ffc097013248928f2c0d901b6094401b8482a37b137415880eea11f136490950838d1e0d02833c20904cd23fe83388fd0c7223fa833c6410c7a26c2814c61f1369406e0f8822c92c715444b183e112bd1f867e187e09f730dec98a4fb78a22050a7d9c033003e085a7d8d21f0d7d088e90582229f531a4c2ff4fa78b7618e42ed4f9d81f21c3a7cdc695062910361e0840c9edf135c158862b0ccd1c3e905870e9c7707bc9844c718e061bea446c60d0c1231c2440c88d10fa14a44404d378d561a843538d3c999f183c71d4ccb8c1e182c3098d36998f331c6658649199d331e326864b198d3d2635c85b90bf13cae3048b129e4f3c9c80d4f29868e09ac80f4f27886a4caa77dcb111c77184c5a84e3787c20f7c5854cc58c0a183c3068cc8998733143048cc29c0700f47014e3583d60a7c10f4e2781fe47fa70dc0f7097a420a70ac3c3090e11aa703c399072e0d2c1a34e0583f240a2701c0f3238a01fa6fdc04f0872173c1f24dc3872a47941c74d77947229341048a3a8ccb07c411a46638cc603b4332498d84920a1248dc2a7045d225e76d8df319ce3b1a442c52b0a5e14d467e486983be40540ee4855811e022c06d84a3804640420a2c5eb2635019e251814500ce10d403980711c0a10ac701936f0b4a37ec70344a380e601c40a28067084210d46bb84a28edf1cec3b7820a89474d54701414580ce128c42a8869085210bc99685a11f620514434816b1df6019a434c855094621a4033486f833e02f2434c42100e235dc793485590aa1084251888500ce0514434816b0056006c1ff886f265e1b042ab486f80ea01c443785e91aee3852437c98d0276246a434c4a3110a019c210802b003621a4360933110dd21a6210855709452156216806684e30cdc13844a3894605140b5885a89470514251806702da4dc2251c8690946019c21080e701aa13fc03885a51df638ea251c07100ce051421080e301aa128c71784231c7221540f285a51c76) (ReplayFast.packedGroup 6 0x51d45f0859b069e062ca22869506860d1ca028029046e0dd41ac86990e124c0c32281d5251211cc97285770ad62fa4a3bc64b0dc951d65f0856b17d944d602f9134a8e716cc41446e5a8de41743725271a4e2187261dc6a70d5230ea41fd33d107e4f9a5dcc6a70d522ee2818c34f286203a40df9030a8e3192c9c2d38528df16d430e546d8c9618729cfc209273e099aa35cbe128d333fca225021831640842b2544583160d3c91f8567283e5112a33c56b154d50b62b58be4a77333fc896c18b069e159c91f8473283e164a5f0c34f26722f8280ec2df067644b25f0cbe1203a1c0434c93111fb64ee42918b7b869e50e42cd818b19fe4bc42b3923f05a212842c881ab03ca04c406c903106b215ac5bd839f206b49ac1744b7b991e2dec6458209206a0bb4a12d0470ebd2f860c58be0a83350441a79147280a0d1c1a18021005200cc1578389283150462c784730ac92f867ed879f869e4bc41688695287248fc2c881e501b240c41ac856b13f22f845e58bb702aa0e7c356879ea5e30d3c9789404a06b305481a8a0a89e313a4278428780ee0a1a80ec34f267240729dcc6af28594c4e32286d8a03b0d3c0c58cff203a48fc2b394050b1e16441708483277250c2896d0370562094280ec021006644b2612c2b526252e5e2ec80630421166e2cd8b9717c6166c612901d0e0250746164b97a03a15ac612859b0e0250745cb501d869e062ca08941f28ce4074a125467a82230941a787090316507c2c980e101da1354818856707521a343634fc79f8e1afaa32c12902c9518e35a86f8a8c30af457d54439f864b8266dd0610f99166e1a7859b19b61c24a0e818b28225184a029443233300848cc546183160d3c34a82e10ace13542418023225b052ca2a4cff83160d3c8964cdb99fe309466d8701283a517e2b6856b16355176a2a93f180ba06aa80ec18b069e30949f882d9203a4ff2a2dd2ed0bb150ce702942b85f60d02a12d25f0d2a4d8ea228566a4bf0d1c92f8342a5e3008401992f0a673062c4c34d2f87ea177267fcd2f19fe3092896c695203b1424a02802125e133fe3808cfe9fb70e14a074ce38b6e4cac403846919c534be6128cdb0e1233fea0e8b1f965615c458f4ce38a06159a66fc68d0acd336e0c59411069e507c66cccd303c933563248d2e984b3094896859b185b15ac6164cd381b6164a616c56d17b53096896859b17c62e5e2b88bdc8b3744b42cd8a1999b62e5a4bac64b0d521b7a2cdc59b282215dc8968975069e062c4c393dd0ad615b466a8cd91846509442288331fb628624c3c377286525d64c3818b0b364f74896834f0ae2337c4ba8c25203a0b4c351941119c615dc325936310862114823883305d2143c35f49878316166c9ee912d069e4fc44c38cfb185a4074169941119fe15dc32593631086411c17482e70262081430994550bba0fd4657459b8b36334c8968cdb8ad6336a921c3972061336e2b68cd699a7166c8968b9799fa15c46704b8f89aa120a2cdc18b225a0d3c2cd9415171e15ac5c6cb8d0a5a15b46694b8d8ada2e346428c23057a1a8c8644b8fa25a0d3c2cd818b282a2e5c2b88c39171e321c66d82bd0a5243225cbc34f0316166ca0a8c39172e323467782bd2192221450e459ba25a50442bb92430ad615b466a8b8d19b2321434e864b057a4d8c422884710661c9c35f859b0ced490e1a7818b285615c466f8b8f19c6321c32582bd26c64ce44259243184950ae1a78cff172e33ec646864b057a4d8c99c884b185a490e3df82d924860e72a08c18b2822159280ed01d2855516615a822ca8af16e42ee54558356040405f5453804200dc1fd527b8d3616e493d4caf994615b465753758c7e02d49ba54518d521b8265bccff0a8632daa27cc430a6e3082a20c2d30d460bca9f8c6930b7e5012978c14b28814ae6616853d183d44b6a0e863f069e062c9f892f10dda0d0c1a286950d260b840508567257202d41fb912d03554bc61a7818b27e2507c31f859301c2039c239944f0ace0fbc1fb86950a1200e49788346a83f0374a0f544f899e11cc25553f18c7e4fc497252c7813a028c06980e1258d009604f80252879513630989d4a89750d41a0424b8052080c12580eea28f027c0179404a09b043c8264f819e3e3d9c7128f811dda3e4c14f82f102d603e48a3544989aa135c9b654478b6e192430e544589aa164aa21c34f280a06ac01081d5017d51061a79431037e0d0aa1fc61315712f5e3098bd6a87b0d0c1a280a1286950ee04f80a1068950e606980dd03c950de0c39404a86b0b7c1708038a8670d141a180a10d1e50aaa18c1ab02020792a17c2bd073950b63809292a8571c141bb9031068a4e3e15886f898731a843518c38a573062c1a7941d08ee1b9c37692b9271e40c2a14c70506ee1beaa13c3c9090550963259362a66f4cdc37054238bfe17eca10c4db2021507e07481cd20614e9e31f93a6a83b1a6c31f9310a81f1acc16c834f281d4e7e9cf878aa837192c30d86790dc1506643180eea82f3eec3c687bd0739505616c83850685504e16c83850681504695890210c7e4fc2a07c3430682060c0c38e0513f94fb682387f2a6db1c049f6508386964db43829082a81b0af41048718a8170824555472582661c92a04c6b90b8a1a5aa03c209155d5006348868d280150161a38343055e)) (q (ReplayFast.packedGroup 6 0x289c810857728ee15c46764a279a1e344c67a86a7069e062c1a1834706b208dca3849fb869e060ca0f49ad83b208024d3c64b057a4cda4d1c6a70d5230f24cac201069e062c1a18347055e074401449878d62218a40bc34f0316205c1a18381070600a2431c7070aa21b12014c34f228e08040c5940503ae00a407784730b0a4b9240bc201069e062c0e8925e8dcb0d3c1c481830685166e1a782010c8a4ed2279c58b24550dd61c3938f06810b7e27984eb01dd092e1008703069e451c0c58587068650149f992e527c60e1c01492b503ae50440774201935a26542cd8375102e349c16f8cf71a521a7410082d117ea4b745164201932a0dd42cd8cf7031615c466e82df1a52205c693834f17c6407ca02834700423814431898703160d3c1a3820106860d6434e89a707061b941254987932a0dd42cd8cf705be2fd42b88cdd102e349c694869d1a4a30fc4d18986935b26542cd8375102e349c9f28cf6907f15ac681437585be20fc16f83750ad626542cd834f135a341c678818b0d3a4e724d6d3e5276526ae0c583428feb1fd428f49958c1a0dd24c3c34f03160d0c4bac1bf24bd20269a592968dcb1afc239882f25ca3f0c8254375902e166c405881705be0dd44ba8d351a622ea45fd86e504120b6440446e58dca205c4ba8bfb05be34d41ba881717520824698818b27ba202662182d30d52202468c46e592ea205c64e82df17c634c42da8bfb175226b469a8375069e062c3408343068e407ca028c4306b20e0c11b8e05004208042b88ce110c6092c239856725ca15dc26c84dd0dca500469649758ad60dd241fc69528890dd640b82df19fa20fc5f58375186a244e0c593dc86eb343c68985b5069e062c1ba8343068a1a5411b923f0aee244a1bac18b132226541ac837506e615b466b81d501de11cc2b38cf50a0651d442290a89227192c4ba905d0c3920fe40b82df1a262fac6488d0f0b6a2e6c0c58681186a0b64978468184124fa416986a9107e1e4c34085770a0648fa16fc34f2672244c16f89ab0b3633dc64c8ba5069e062ca0a93e51872261a4d5c34f2672244c16f859b0ad6323c5cc8cf10d4214b44c3c2bd2191244e16f88170b36202e693856b1a091e7e85a84e685bf0d3c99c82df102e0d3c4d589870f3e27ec4058ba71a2e310410485290f29202e61c85b5101608245cf8b6d0a52141491a480b9016143428789128f3f0d3c4fd881705be26ac5f78505130e14a43508bf90b6a2eec7df88310ae220a43cf8bdc930f205c1a78d31175234645fd8209130e310c4fdc18b282926ae3068cfc8f3f0b445f042df8ad6205c4fd8a27069e062ca0a8b8d1356062c5f086950ace028c91f859105c20b7c1a7941503ca40c4057810f261612cc5bd879e97c3062ca0c4a27869e2e6c5f5820903160af4a0a8c350e324f9c1ac8799068a1e3411b826293f7183464849c38a8214a451349ab8a8a4d524d4c1d501dd261e16985b50a0a27ea40bc81717c2166c67b89ab13522f842cd8817069e26ac4e18c3f1a4a062c4c38d2917ea1aa44d1c64b05a6166c1a7818b130e34a40ea8d251346345489685050d1a1a4434a8343068e0d641ba8e0525121b84239884325ca20a426c84dd0b6e180c69149ab97c2166c40b8c99174a0af46928d1519ee26ac7ed940f1a5231161ac8c178c961a9c99b49ab902e2f842cd8c3f1a2a166c5fa82d30a0a1ab40c589a719fe40c4516923f026214ac0aa857705d24fb428f4817982e205c4d4c7090d32166c3229302902f2f8440b8cfb102e2f8460b89c318820d3c0c589871a661aa40ea8bf905a626a44d58d17225a1414348869506860d1c1ac83751c0a4a2423992e50aee400426c903f2792210ca398d2a982f305c34c94690b360d3c3809312982f2f8440b8c9b27722f8440b8ba7069e0af40c58bf904123f6ca0c8c41203a4ffc38c4bfd81a21fe42bf48098b6a141434088090f264a5c28982ea97c70d3c019943693f71ab48bb93e6902f062c2da8be10d32166c1a789fb0e12270c4c39303288a191428186910d2a07548a38343068e50141ac837506e608dc702802901de11cc972857709ba13649e48be30dca51bc6228d1b17fa51d440b49fb93f651a25f1c64b19a927ee4fd85b51fb62f840c5834f25e250e4168901d20620d14098835905d21e4c82387b9073e323460b8c950d5a4fd24fdc18b17c20d3c4fd94450d2a0d0c1a38359046e2ff45f786a728e127ee7ed818b0b6a2f845f18cff17de4bc45dd89fb247e1ab40aa85050a560b442bb88290fe6147a671c2d3276d2fa61048ab097c32fa4a3589c30e122f8434c859b069e062ca2293030d221a5432291470686407c1a3940503aa0d641ba8e05049611cc972857709ba13649e48cf3187615ac3718be51a0630bc680884505a6338a679c56b1a0d2fa66868be928d6270c3848be10d32166c1a7818b288a4c0c28186910d2a451c1a1901f068e50141ac83751c0a15ac322947903aa33cc619824b0d4e42a41698473108a201c97285b309ba13649e48d08a8f3062c1a783471c0a08dc1a1837506b2501480f91470d321c24981864503aa092c23992e50aee51daa3ac2d30d5a201a686d46b17c2166ca2286910d2a0d3c0c5940500520d1c702834306ea1a6438493030c8a0754944847325ca137426c93c90ad618146864be9a8d6) (q (ReplayFast.packedGroup 6 0x4c4e03b80751ec214747b4530b80ea01cc349868b06294a0e9418082a6070b5c1ad82f2a44f0d349134b7b8b7201dc03a8b7aa5f748a4124931aa45318f49144e358bea326a38ec1eb0e3a38d2978c0b923f14b76321937e931b0d344c64f2181ea3c8295cc63b25f54a4e3809292a1c3190487051db820a476a95ac04b08620f042e7851107cd42162f5908502894a5e21d804301010b0e16182c101dd4a4e35786f7056e4d5a811d0231871490e35a86610df148d608790a0a42b09041a251b783b632f281ac4730ac133ee15592a4997b0dfc1be80ee996740d468d4543997a32cc2a18cfa9c4b3bb4712816b1e3d46d602b808aa327380c164517786ba4cda8a3c09d014612c28a2c09f0146159a896c4c126b94456346868f025d00961a7809f0142037406f91b70049439607f80be8a4f149c6484caf8be61a5a653ccaf0ad615c46534d0d8d7217fa63ccd0d18f143862df820d0bb5417609181aa9a6f03649ca4c7598ea328264bc039030e50f25d3cd37174d149e6418527192d412e1ae93a9214d40c611c9254a04308e41314a6994d2187280ec5711575402e12d839c9fb706fc66b81e49f8f027c050834698b3028c62c4f97839a0d0a7a3c56b16692b9e573857115d12f060c48bc09d33164c2b24e03854a0aac3184d3384720cb2668c5bb0bb63344696c0630bb134ae0249192972f1a4c0fa8b9698c700cc90a4c59879200e262bcc5718b214f46314c578a72315a691c11502b1347e1578256892b16ec24a4d0da572150c6864181830206f40974cd599aa2ec263acc7506b6313268dc35d073d345e28481891a2e2e3c2b34d178ac2158c2418189201534560c285629a1b306c60f8539184134262f58b569a0708e42d14c538d7232dc34b4bf997f2314a680c03f010133fe407861c99fb2b8457a835b1611327e64f90e1159d315e2a18c5699e732441ae8c6699c30c5466ec1290d2d335e06c80d70729335669f823918e92e0e5c18539170133462dd8635219a176a65bc2db196d2f8603a80e517c1330602e9114892b12543184cb785ba00e264fc36106ca2b8a64dc2b5045d325634e8fc698a7314c1b28c18989f3e9436e8f909883313c6208cb6991702e4257433186ba42f41984c79a89e30d229bcc791906324429b8c9c989f334468985371a69310629e8539198130f61ae832c987301840a54c15957a14a455f4c07989e0d9460a4bf986c20d746094bf1830a159a5f7c12102461a5a5f1c31d0d8d268e34e89a2973f036c07581e496f71ac42ff47e185ba0c422d1d0a706ba4eaa24ac63d0b76176c10685d900c618d41e4849509ae028c1aa869b0fc21b6438685a30b761a6c3588659265e1a5c01c8121025606ac2b181c121f5168e24a863d0b7618d42ec85db00c608341e487e109ae028c33580e501d200e40c485930ac5167e1ae937c892b16ec31e863509ae028c1aa869b0db22dec106820f173e12542cf86b90cb24cbc915459f8bb20f2426b87e1014619ac07280d9007206242b1859f0b46107c97b8ff908c92f8603980e3072a0c3a5eec06711a12f062848562974f1a7c68f4b9fa5de0aac0eb82cc96f70d541458285015a1d5a24aca0b040a12545bd87e2972b0d6c38c4b7b96f62b4c87287188fc72aec2b88abc8fc3135c051868d0a1200e4072932f0cd512561aa863d05720a2405285bb0c6a17641ec820508d2191c3f0867515a62dec9f387990f261f8c7e1849527622c9a5bdcaf90ae22bea569cad5145b15c456947e18cea2adc5598abb159612543f093b09437169c2b14a0b86aa16ec31e82490c62282c0c5921f068a0adc37a81cd236d285e15b922a941716ec31e82490c6218d4051869b13de282a506c3732369282e4d683550316487c1a29017269240024fdc183068927be31e9014935b0d5405682c305111a0629486810a8228324cad23f25ca205e28384828057006c015807100ee1004231424b935a205c125482989b2119240bc2d913291a0664585351415166e5e08a170a7e14ac65c424b8c1a092a286c53d0a8e286a285c50b0a5215044f7450b972a14d44f6424b8b36092c5bd8ba70b6a14345d88b7d16ce2dc41b082d30d52498442188290a162e6a286c681069e143440b86950d122eec24c86d88d0308041a7818b0d022e7c92f468183a20802286c523040216bc4fd8ba7069e062c92f82d1145a1a04104850d10112dee125859b04021c1c29188170d1e1b12125c20116f6092a5e0ccf5144614cc65a4a17942e149c5154bbb8316159a5d7c2611c052e9e6258c9f1a7e0d845d34ba981b2035c1cb4ba7975e301c625940d193d13ce27985ae974b1e5456a459b8c1a166a5ccc6b90bf5289e1b0839c8b37166c5138689069e2e6432286d904022e7e34a85a7247d2e6610081d90d2a2e6416c82e10d121a54100834f032a0ca40c5923f0ace1624051847702d2490c0729435064200ec05a85a70b42169474c849d1f423c7c7a38f972326451494546819736343c61a8c911a2616d43404a2d97a22fac6038bf1178230242da864b0a0a1a9c5164b9996da0802455c01d029622aa5c6c209154d289e10081d9144d2dee34a8b6d8b0e48fa516d2c32761289e100870705b21a3c34a923f0b424a4a4d3c6a906c2269a2cdc24b132a166c5138a2d0ae233aa516c34f03160d1c11b834306b2) (ReplayFast.packedGroup 6 0xfe218ac021006e0ffa17ac2bd294d051e06e80d310da077404f80a303be159c343802d02c6227407080df028e40541a8863d0c8219a449f86950d1a0eb41db831329fd051e06e80d310da077404f80a303be159c34a94f905ea2164348868d0aca16948a7802d02c600740a388eb0d7600bc18a83a9076e0c647fc82110a1622f4a7495028a170374016816301423b6475995011bdd0c56069886d01ba07740ef809f0146159401681630ace1a1c346869529f20bd444788590d2216948a7889d003a051c47580e1013a00bc1898315075a212496d8f250c7e12b487e821910ee23ac35d80a10bf2113445e850b11023b62424c8eb01a6028c018801d01422124a7491230c6e10042fa8ff91e4d2126070801d005e43f410880d3003a3fe4424487790ee3bb429a8541130921de30488869093142c43e857110ed142e06e802d02c6028c0508e250a16212475c8de0911f3f941d283b3062521b647586bb01be0374051809d006200b400e809f1cd2159c2bb81630d1a1a54a7e81d90b4a168444e8025072a22ac36b84af10da0c9c189486d911e0374016816301460274493892d12a621b4735894c925b4cd499e4927924e15c4496488f81ba00b40b180a3013a24d4447897f1cd62682a81c8eb014600c400e80a1005e22f496d8637080238d4793c4671e4e18344b2550182de2202a7fc6910d1a23ac35d80df005e08b42fd949ea9fb037401680d303ca0d4c4554e9981c20374051809f1d3153ee12f825d1d8953e61a58fc69faf190c7eb54f78d1e1a4c2fc4cffa04208e467f8786a58f08e4a534de7a36618ca659c2d51965337e21a8de691d723ac9638cdf0d66037406981e50e0e1b142d08e6899bf337c963831c99bf53dc66f86c6a9ef409407080dd0146027c3838e98a58f4d3417a80dd01be4d34050809f1c2e0ddc703868f07524642707c69b0c8240526f1c63f258e0fc48a34de1813a02846efcde11c1e377c12d8de29c1f097412f8e0e9f531a3c7d454f59c82173c7264cdf8146027c66f52e384720af47a7512381c2037c05180a125c5385e050809f11c93836050809f069a0d12472c34b068920b64169123268122f647288bd047223226f0cde11c1a098470b54c38d6a1704a61523d8c7e48f2a79c63f0bb1531e2dc94c6a72f0a2c1469397223553c601a850729df159ca44d4890ac153b61a6826d05520d1c0e280eea9d711cc2c2856085c309241708191203153a605080a32349539e124834d131a0a2c08180bc940b0d749a58d1a93e70adc31849bf93e6281409e89be97ff18343048bfea9cb03ec07c8daea9c7445c2fd415b822a056aa05d40b168553862878b28a24b44949dc549589360414a4a54df83d653761498220a9b71cac03f54d9a24a0212a6bc59509f953563e587c29fd33fa49dc54d3893e100207fc46308ca03fca68c4a524214d3e07b93b909164d3aa67c1b51a454a5e07d929699f333e42a28a20945f14e42a08a2e95272a4c09d8a6c9a1734143028d0a9453150451440ff820a03fc23253b3809a4eca6e8c51b0a323742a66c6b90631532e31e94c98b8218c2a63d47f0c0533861888315039233840b154c5848a4062a61c6550bf1530632085daa97f041c0ef4cfb89ba33eaa5ec65526d952ee23d92e4a973137426a92029f2f071c7cb4f8b8d6a19542fd4e0180d201ac0378e008feb12e425e8f8a8dc71a9c3fa86e2a1cb014487254b786ca0b5c19653efa7de0d1aa5ac4dd21f952ce31f85e0a963028415892349f1f3e3c2f48f5ca95f0a7c112509f8bd20a7c84f5309898e4c223abc3b70ead52b60798082a957198c33384dd0df552a61588256883b133420e54a798f60d6c39454a58e0a32f437d5335a66a4baaa51c10f0b5d468e33491a30cd542162639084a94339347218e4f098e07ac842c3c1084a4212a4fc76f16a2501e3028b56a09f2d44a038ac88edf18343048b4c808f011c130876f1e410c06119822f0602413aa4ec03d014d526e08c8158a93304640be5497838a0cfc8f850dda1ba0afaa4ac4cb09f5524e2f4870ea923112420b548f878a12fc205548d807a0202a45c2d7065d52260e38192a90f072c0b354858132025c73850c79c9638f471f8e43218e3912a41c0990522096c3c751eb821647aaa40c3550c7a4ed2a3fc1f9055a08b2a3ec1bd286151ee029814aa8f3041c0f2547789a60f3c20f5475a42e102ca39c01128e3005c82d546ba86e159c2b185dd28d30f245c753a98c724ea2329c4c90ca5513e23d8566a88b161c2b1533382764cca9ebc58527ae158289dc06322760862a1cc229042150de34885630ace0f5c5c752c3a5861b8a3ffc57f02fa1d943ff541f8c76498aa0cc5f508c550460318c58a4bb126c92e4f9d85263e72a07c24d0482080283ec1bb013e043c83e53ff8376064a835c1bf20d543de03490f6917b028404e828311794fd62438dfaa7db06dc28c8d22a7cb131498e53b9897e0f14204474f807e1d3a9dbc1af02b10e961d883a50db146260db9188a7670f04212851107c543e631590f8a75316ec318534ba6961ee27c9cf6705e23e4a9cec0f901054e563e383e4a71f170491450338d4e40cc854521d8d1e1a340c5923f069e48729bfc18b069e0d0a9abc62b09054d2e3d3934aa1071a348418560a6970b5419753498c2e199a99cc7a70659))))) (q (q (q (ReplayFast.packedGroup 6 0x38f471f8519250a4eda0e1d52303f2390c03681ad20e6025c71f81c3038a3fea4c2c2a11309072e0ff8256802703ac06b81c11cae13047288013084210fc67b40138396396406281c11cae131472780130e56130472880872a3e548a0e5c0c5019e07e472181ad0992548472b81cb039a3fee6498e4a802741bc3b180cf03f2390c7fd85e320ea08841128e4503d2004c8458e3d05e24ace0df8e4aa11706b407481c3039638fc72b84c11ca218ac70582569ff754942608feba8ee394271ac0f90eaf02246ee434980fe021407d843f086a394c7268fe11c9d08ee0de81bb1c7a41c471f41f983f203a47fd8e4883f738bc72541f983f23fac72c41f99c7a03a40fc822d1c6a0bbc72780891bba39240dd81c1037e38fc9428e571c9608ec8c441f983e207e472281fb01ae06ec0df8e3f0692392c724832b0eae39147208e470506096c54f423b8eaa1d7484587d52a4e07a40f881f91c82391411d825904b64acc7235527845e38d42f18e4f098a10d4a8d44a389460232a92c1c11cad548e0de92949ff70bfc7fd5521898e12f42618e4f1ca63944a8fc44f200d54760de8e3c9fd73fac724551b8a3a103a7f5c0d701d219c47f58e46aa33004472284110bc64afaa8bc2ef0459545603b814701de0aa437f54d98bca10d4a6c840eaa2303ec87b54f5821a391a71cc14729ea392ca888e391c8953d614a82a329e95446148829d29eb391c72c811109a2445a111c4350bd2088aa50c42f1d713fee116803302c93ace086913c8bef12dc1e1846c88bb0ad426d86668113022472787b51d66395422e8e531fbe392489b8ffb29ea008400f81611c7a146c2fb822f19360a9c6bfc6ff1cb117dea2b8b38811302243da8e5b072502263da8071020e022472b81c1028e136407782b51afe3962044c5f70f6a022471a45f79cb21ed4a888e4b0dba15dc71e8eb31caa14642fb94a1099a544e3378e52a9431ed40a381071aff445c37fc6711c8d17de3da951101d2022411785f70dfe2d023dac1070f6a39643388e4719ce023c7fc8e4100ae3acc72a866f2942114472947b59c86041ca898e470f6a393c04784511afd1ed67598e5508ba394c7ef8e4d078210c42f48293020e3fe489b803b1c8253d40f587b49d6747ac7598e52aa270aac0838eff0599544672482b305f64c947fd550f884210fc20c83c71c994fd61e193f4aa1b0a9c72382b52a1719c472c4cf799ee13eaa84c2a71c8e0ad476c5345865605fa113c1b500d60bc400687cf21321ddc0098226801b00340079344aa0f38f41848e4a99bb049c66e5063a0c6020aa82d19d1cb1540e72894771c9d540628e81fca137426c72454ff8c56159a084c10b1ca6042475f54fd8c2e095aa7cc5e30cd5534e038810901dd4fe621784331ca6167472a538181320a6c3e75335818a033425c84b7097612f47278e511cae3964051947719f60c147235307a0c6089288fc2930532391c88f8e44a58b03140669291021a12e425b84bb097a391c7278e511cae39641829476a4ff0f3493f51399c92448e17f8e3ca22304940b150c79c7a3f9698f8e3e9f5f108c72680570842022a7bdc5e908153c9e3398e469e4b010475c41fd82d238f2044c1f11c8202240fe81f91c8a081406d81091c8e0a0c12d8f25089a1774a7a8aac9e4b00dc8084f11a022036c0464eff876e392276cc6731cb13ace7598ebf8cea391a75cc0fb01053ace7248e6b0556041c7f54e6b8cde396222ec107080a137c2918e6b08ba023a735c0571ff53986217842b0846377472a8ff71c99396e17f8e489c7351fc717c2fb1c9137be2268090858b036c15782c49bc302649c04dd1802e05126bcc0fd054210bc9844cf7892e39324c2c5e70bda26122f8ce530bc60a4c2f68741097212f425d8e4f1cb20c1472b45ed8006003c7bd43058bc6070426c80770bea390c14981471af244c40778e53020e377422285ed1ca20c1480345ed813612dc3a043059ca6041c6ee84450bea390c2f181c11ab60c1472585ed1c7a17c41788e4d295e418c90245ed8826051c2f685e300ee33dc17794af20de1cac041803b02c604a46294305820e070426c8d5b0dea452c23385590be23c0418281669af319840e084d90b2616946bf45f1878e17d42f685f11ab637445c7855d0c2e18ac3118d79218d374603b814719f6391c24b8d7f8cea394a6bcc1c1056e1bd41d28397072a0b642ac869699ef05a498381271e01324e71e9295222131d60d68166885310a4717842f1f5d10a621184291c7130de2a0854519ed2fe659a835d15d12e065fc8c7494ab3efc6244a259b22362c2498d5c93db27b412f825b1cc127b672d825d1e2127a64558a24937b26f44f48a5b027629524f4c133026a2d924dec9ed137a04f44f44a919d7e3bd2537ca6f1dfe123c7294a6f8926121c7284a6b8d3644e252cc5551b79280e26d92a89393018c20049c581e64b124d0c05d0d360f24a69498585421d024bfc699064e35d24a9c9cd13b204f44dd494d965a2d442948b38927f35fc6e78d791ba2538249ac4db083d249e24d93cc91d7005420448bd938a2a4409d8a6a915727245018a6e911f15ac2b78a46910f3a6407743b38b3a043c1d981c103c92206095819290fb30dc634835b192521de55b93f9160121b616a933290b32e042b98a5890930424047450ba5ee) (ReplayFast.packedGroup 6 0x8c61778230828b1d9c3bb81ef05e2087a068c0d1028a396415a8e43047e0ac4722905905de3eba11fc0d1028a39640928e3f056e392c1588e45065608fc089840b88161dd20a2c0d10ce2391c15282a71c8a390c3788775028a178c83a41458de21dd406886711c8e0a9c72182a51c8a07bc3c281451c9d1e1606880ed006a107a378c1251c7e03443388e470552392c1528e45065608fc089840b8eca05fa186c0870842404211fc0d101da03640928e3f018e009c01680c3036606c472b8e4b2002022495482b31cb237747238e43047e393c9848d7908424fe427f8e52847f004ca8a40d1805a009c00980d101de4a4411f8e591d663c9a17ece510bc651da11fc30d01a219ac6ad8013024a049c094823f1c961bc417e8e510bc63c042058e4e85fb189c31582fd0d2d1bc618680d10cd1102e01680270026034407780f11cb6390c06384bf01124a44730870f1bb90ff61949340861b08fc725812502521bd42b142fd8de20c3470340d1824a04a40688e4f09b2134c2b440d18f0a394c72d8e4307fa0bf472284b500da049471f8097018e044c2058e5909ba135c72b8e5103660f14068874b0ed21f7c0be857508d5102e0f784b5024a38fc063801f028a17ac3be8de10faa06cc2058e57078a1354728478587fa0bf472284b501b608fc7258e5b1c86049471f80c7005a13348b184cf1c9e396472b85eb036637821fec1250252072472984cf099615a217ec23f1c960ff472482fd18e90ff625a8e5b1c8601b40928e3f012e031c00f80d10e921f3c3a5876920be42243ef87851cb20ff426984cb1c9e394c2f58dd1081712d406d840b104a1fe21fec1251c7e025c06384b51cb6390c03680d10ed21d2c3ef87851cb21f3c84480db047e392c089801f006639441fe825706524d0472b84d9099e393c72985eb078a440c20587f99bba108404643fd9ca212d404b80c700da1d2c3ef87cf0e5e185c92284b5006a007c238846f078a0f0c2428e4f1c9a0ff4210844d0896377483980868f0b12d4089803309b6137426b8e4f1cae39449a083c5210d08fe3c28769047e049471f83590252049c01988030ff23912401c1b102264d123fcd4ff1ef51f7609281290ac51e1611f8581024a38fc0d88e5b1c8601b404b8129024e031c6ad80d10f0a12e425b8e4f1ca23c04a3b4785847e049471f81b1012e031c72d8e4300da1604068802d004e004c25a86efa52203ba329c6ef0d2d1606013802d002603c40e480ef09a2394a11fc1251c7e06c41ac8e5b1c86049c0638113004e00b401980131cb208fc07881c901de394c26684cf0996393c72b8e510bd61b742c0881d0fba194c41d86171ef639122c0c1c91ca6133c72b80c50ed21fe40be8581032a1654809423f9cb208fc0928e3f012e031c0d88e5b1c8601b43c287491006417c8458e570bce1b741ac8e5b1c86049c09280c70066004c32986171ef639148e98e3aa1171e1401a91a91c9e521c72d8e430bd6049471f8097018e06c417790768f0b131c2619502847f004c11f86b902cd08fe2f18e59024a38fc0d883591cb6390c0948127018e00cc6ad86970b823dec72281ef06561e1411f86191ca2378401a8027005a004c25a84bd098e120c7298e4f09e2463a3c2c1130f0a1da40bf4f7b84ae4c841284e5b9cb63dea843c471065253f27d7c01302cd031e1478033018e08b47d78e59018e356c16e90870a120cda843c0c7051e41ae019822e9f5f031c1478033045a0a8c7258e2f018d3dee019822c995f403c71e43378bde32ba063c027005a390c14f82931c96391c06392a881931424a7f40c79c860a4c723829f1c960a3c845906b0542396426b8e5109b6393c1e284dd1cae009c8438e53053239141498e47053e392c06780c9018e044c01a801f005a0ca4a1a833f066e38fc9a087670ed642243ef84710c2e3ca472081eb0e2a01046ee8faf1ef5422e1508e5909ae394426d8e4f078a137472b82991c8a0a4c723829f1c960324063828f022600cc32d825104ae09ac194833f1c8238fc0f593410ece1c540208756a10f0a8472c801309a2447a839c01321364a527fdc1b70366431a7f5c1631c793f9616d9401281133de25e84c70986394c7278e510146209a41cc2ab01de0b3426e92d28f6b12f415187ce8947392c201c1b51c7a06c47f2423b8026058a0fcc2ab2141070e3be906f0faa1cac2058009010905860b08e488027004c6ee81c3084208ec72780eb01ae128a009c1c30026394c11d8e4f01d6110c21d8cf71ca9070e0098e53038612eca9241c38026394c0e481c303f2390c0d687b5037606fc6ee8e3f1c96025c14f8740839303ec3ab41c38eae178c11d8e4f035a03ac0e481c30832100c1e38e511c9a026c41c41c983f23fec72141c38bc63fac72a95230392000c0e14feb8476393c0d6844b1c9a010c87b809b1fd508ee11d951c9073010c87b4349884646c211dc0131ca612e40fc8e430f6a06ec0e081bf1bba38fc72b8e4b01f6147441c40138eae07e472181bd037606fc71e8e3f1c960bc4009823b21861d6c806800720be1cc41a485e3295d004e0fc8e43002606f471e81c11cae06fc72590731c9e03ac06b90df2a4541ce17885e9086a147484f8017210d3fee14f92b299ef484c72641c983f2390c0e08e57088e021c395872f0ea64abc72581c9038a)) (q (ReplayFast.packedGroup 6 0xeb4086838f030e07720a2c0c91c7e00cc04c809b1c8a0514728412f8bd604ba0bdce3501a238f40db81091c9e147406385e9025d0516315819104ad04be90b9473082103260848e4f01a238f403580c7012e06bc0978e430816391c0648e350bc6051472b851d098a1d2c3ea947108210516016840b1c8e051401380131c6a08fc07781091c9e05ec25c929082f70dac72c817b1c961bd42058e47028a004c71a80d11c7a06bc04b806b018e044c3a1876508e20bbc705839888e3025c0978e4301a238f40d7840b1c8e38d406485e3018e41da0bdc40b1c8e04bc72180d11c7a0bc40bd440b86d63964013802d00260aac2c09129047f0dac72c80d11c7a06bc04b81091c9e01ac06384b509ae1374268874b1ca2395c72987d5047d03261b58e5901a238f40d780970212393c03580c71c8e38d4205874b0faa032426b84dd09a2394472b8e53047f0f1428e8e61081103260848e4f01a238f4009817906d639647238145047e0bbc0978e4305e2392c72480c91cae147471a81af018e025c035840b0e9620143a18765022611c436d858288e3004c1fe8398819300b401380ef006a007c37a866d22d20e641d1943501920d1a205c0d11c7a04bc721823f05e2392c177814506d639640bc81091c9e00d400f8027005a004c25a84c5097e03bc72b8e510dea19b43158399286a381a11fc1450212393c013802d002608fc723817b1c9638d41b58e5901a238f40d780970212393c063811321321474186d19d1cad05ee0a28e3506d639640688e3d035e025c0848e4f00d6031c019840b0e860c340bd87d91c8a0ca412b86170c5639441e28470881704247278027005a004c11f414586d639640978e4301a238f40d780c702260adc1588e4b1c8a0cac0a2817e86d704bc72180d11c7a06bc0848e4f018e17ac263836b0816391c71a85ef05e22094725440b86d60424727812f1c86034471e81af02260a941548e451c960cac178840b10690dae0848e4f025e390c2f580d11c7a044c013802d00260dac37780f1039238d411880ef1ca6391c17884cf0996392c7248e571ca20e9c8bf882c8ddf1bfc0688e3d025e390c2f78e4905e2392c0848e4f098e06bc063809700d61d0c3b2836b0226004c1d38e128bdf042472784c701a238f40d780c7012e04bc72185eb20ed0dae0848e4f098e04bc72185eb01a238f40d78097018e0bbc83b82318212393c0688e3d0226009c016801301e207240778e53099e132c72b900f1ca104be019812f046238d448d8e46846304bc1b580330bde0ab41598e451c9608c418645ef825e41aa1b5c1091c9e009c0168013098e12e472c8e53056a48d2162ce2f045905ee0848e4f01a238f404b81af0226031c84c851b1caa147472b806b0e921ecc3a1876506d60b140bd430d8212393c0688e3d012e06bc08980c72132146c72a851d1cae01ac3a487b30e861d948dc9167058b06541cd914c847f12d425c86ee825f03440848179025e0ad42f78035003e009c01680331ab61424629822c825f4454a7b85f90d2204ba0a8c4cd1ca504260848ddd0eea178c11f82ef01a238f40638035103a390c1788e4b1c920b1406181b7035e054472b8e3f09b20ea493a8e4503de0884837872b06190b1640e8e43006a00b40688e3d047e0bc472580c70eea178c40181091bba209417780131c92261472383a7104e394c0e48de11c8a49d471f809720b61d040f584211c820b1480849858212377440187750bc6031c01a8e352a16136c80884210bda1d02412c2a9055e391c7228e351bc120763ba823f05de00cc2fa90af1afd042611f82ef01a238f401981091c960bc4721881d045a1144a848e52821320743ba8027005a004c20a810901de0adc1548d7e903b00d400f8f1090071d5c25a823f05de034471e8027005a00cc0098803252a548472c928d1c860bc472582b7258a03ba401c803018a12d401a830c9007009c40193351ca5200e01a84b5022603340688e3d0e561d4c0ac9011047e004c2278e550a32395c3c28e47100613d42c9933113ba14942968a2290071cac83784b50eea200c72185f52a15200e3ba85e3047e034471e802700260bc483a8e4b251239123c2c0d11c7a009c01680130f091dd601a8775083d1e1689981111c96445c1788e428eeb08fc17780d11c7a00d401980ed096a136426684db046a395c7298e591c8606dc0e4841b084202244c28ddc847f08fc2668e530eb7136c735423f806a404406884210eea403439880891bba1d6c721823f1c8e1e1494a844b240a39323c2ce35010d1bc62278449252a4204726423f8066004c11f82a70de11d6e0448ddd0eea4034398875b20be108406387f90f0a391c062823e8f0b1084063878501051fe69ce8785800e087a3bac0d11c7a00d40098d5b0eea392c3c280cd035e38fc095812d083e1fe478092912a2a39623fcc23f1c8e00d46ad841f1e023b623c2c7751c96034471e8113004e00b40ab80891bba4a542278e5325523afa3bac0d11c7a044c01381b502ae02246ee9295089e394c99a823f1d7d1d9e2f69076847f034471e806b018e044c01a876705560a9c15482a51cb2390c7258e45036a026411f87cf0392394c808844f0bce38ec82f84510eb6377494a91f48eb31d6471d4767804e00b400991288de333dc72c85f5045d08fe3bb917d1c75) (ReplayFast.packedGroup 6 0x37740068161019109c60448ddd086a010425a800d002648340418e510e5613543e58e57081e546c89c9500847f088c72c81470112377400982a10462446c0778e45018a41d4837872b047e393c2638234847f02246ee950f011237740438083008603447269295078e112c20c42318542051c0448ddd002603b425a8231046a393c11dc8272a2508d621a870e846302246ee80d10191088e0a380891bba004c00882ab1ca603bc0e484b509b6135c26e8e4f1ca2395c881809b0fa6422482f8231241a010472092b71c864abc83a82231c96391432d929d04e20cfc19d8f288463004c0a380111ca602246ee84d71ca2136c72791030faa1cd43e9905f2112026c26e8e57096a11140e482ab0cbe088c72185f31d7202246ee800d1ab6001402180411c9a390441181f124fe0bbc1838cae844702246ee8013255e088c72582ef075a0e5a117d16d1c95089e02b8ff8844b015486641fb89ae0aaca6941f98972108c8b941c39c9e390c14981c9096a19cc72c84dd1cae39847fd85e928e906460db81b92a0d05ee3ad810d00263cba0aec013224d055e1498e35001a004c3978777010e1fe494a82ef02d1054e26f8e350be1051671e81b5192504462dd85de8213392c1cd836e8193032471e81471c6a391c0e48e53002601e406288271c9e10d4078810923aa079472b851d10fe3f2450941099c6a3bfc72340c99c6a391c0e48e5300264a5477f9094818b377471a8e470392394c06280f1001a004c07682ab054e0a9472c8e431c8a179c83a877d0faa03247278435018e070c1e283c11ca239340b18497252a16a422a84f88193377406480d1801a08ea064ce351c8e072472980131c7a39241db80c9212a4a52064ce351c8e0a9c72182a91c960bc41558e590bce0a94722907520de1cac3bc900d0392394c0618157000a0214210843f082e3932063c43524ed004608881f8801b042472780c91c7e003426284bf0462395a006c027005a004c0068e5702ba05ec72c84dd01de4a440848e4f02a6390c730802d004e05ec72c800d1cae33ec72380891bba3e742f180d11c7a031c03581fb02ba00440a2918b036a4674725417b82ba003472b817b1c8e07ec0688e3d02a6390c00880c70212393c2f5819082f7042472781531c86003472b815d004e00b404491311bba35e4729415d83f6054c721800d1cae032471f80d11c7a031c089855d1ca2026c0ae817b1cb20adc72581b5221905ee0ae80c91c7e003472b855d1ca207ec0a98e430212393c0688e3d018e17ac113911d1c9618641578e4482bb03b40fd800d1cae034471e81130186072471a8e531c8e1e1415582a502ba396472287550fb205ea0fdc1531c86003472b81091c9e07ec0e48e350022394c72380ed0f0a0aac1528e591c8a17ac71d936502f507ee0848e4f01a238f428d8e5502a6390c0068e57019238fc013802d03f606d472580890b420c2c6ee8e59044a44c47298d791c8e4a941d68b9e844b168406c80ed22960df40c481e283f708fc0a98e4303f60bbc11a8e4b0212393c0068e57044a054c72180c91c7e034471e806b018e00cc6f0905b1c8a07ac19f902b24ea390494e825907361e3c72342258bc617aca8241fb846a392c0068e5703f6089472c814509ba1bd4a7c822e846b042472780d11c7a054c72182f103f6089472c81450bd208be063815320ee390a112c1531c86042472780c70bd608fc83b41fb801a395c0648e3f046a054c72180d11c7a01ac06387cf0eee07ec72c82b120b239120fdc1091c9e031c2f5822482a7003472b80d11c7a01ac0638153055a0acc15382b51c8a392c7238e59013206d471a874b0fbe05ee0648e3f0212393c2ae883b1ca1054e0a9817b0212393c0688e3d022600cc0448ddd085e41ac2f1840f0fa2403411682ef260a07ea0a9c17b001a395c0648e3f0212393c0688e3d018e00cc1628153011237742ae8e51045e1c7a162c75701a238f40068e570022031c0898033047e1d140da8e4b00660b12185c4dd0dea452a11fc00d1cae032471f8235813608c62ae8e5082f7003472b8027005a44c47294011804e00b400980f1039203bc2678e52801b00cc0068e4302f60acca8b8010830f49d48528705260100460068e4302f60acc0688e3d036e0424727851d019238fc096812b018e044c0198d5b23121d743ea81872132026404d80111c8a3944208833f0bc64dbc11a862d06161a5a0c3c033046105ee0068e43006605ec0c38e351c8e0a9c118c231045f178c11741879c96061c0848e4f0226034471e817b23121d743ea907b001a390c0db851d019238fc095806b018e00cc84c93810022391420882ad0bc6051411a8e5906261adc36e899e830f0424727811301a238f40bd91890eba1f5483d800d1c8606dc28e806b018e061c84c93812a31061e0648e3f025a356c71a8e47054e0c042f1823082f7003472182ef00665434116400d81a238f400682f1064a392a006c17b1c8e042472781871cb217ac11f80d11c7a06dc28e80c7022608c40069098864b05ec72381091c9e061c72c85eb047e15dc00982ef1c920e9c1cb936d064908fe0848e4f01a238f408982a50552391472582f10eb246220c8c2271c9639241d390b6830f05ec72380d11c7a06dc0848e4f0a3a032471f80c70226004c1558581028a426417782f11c96))) (q (q (ReplayFast.packedGroup 6 0x28aa185ce2506163ad40b88dfe861705bc0b68df286130c244e18a1c861314e49aa43058d1a1a5418942fd885210ec71942c58c8613ea003c075000d0a1e14c8de084e34574173423f8c82177a11dc239296d08d631d86b50d1a513c92081852972164a118c63d049218d2117c47b2399088e05d80d9020a409c128421f820a02ea105c643191507f6349868b0621072632485b719fd070e25d81b90fad05ee15b92a6801312ec07b848b02fa1dac3b487df0e7a11ac00480a882a73314661414580ba3162097c6630cd6135c31a40d1800a0316081826d253d022628e8f04802711d4006c63b2405001600294f5000a19d4948400783e249fa002c007001a394c0028e4f00ee03140688e3d036a06bc0db8e4b1c7e395c04f90011db1001e0068e53000e001472780c50392390c14980891bba38d40098e4d008610ec87b85ed01360bf2009c1451c8a028400380051c9e01dc06281c91c860a4c0448ddd1c6a01a400983c7025e1f3c04d8e5109a603bc1588e5902a6178c2f681578842401a0a9c1c91c86179c471412f800a393c0979011001a394c0028e4f018a136c76c4145801a394c00380051c9e03140e48e43052602246ee8e3500d202646f087cf0bc61cbc0438e4d078e04bc98b8ed8825f02246ee80c50392390c0068e530e5e021c72680051c9e10842258156810f010c21d8eb8801b001c0028e4f00ee03140e48e43052602246ee8e3500d2004c26681fd028e03bc1588e45013200343e78de10e5e178c9028fe11c9900360fe80051c9e01dc2668013028e03bc15b84a2800f00147278077018a072472182930112377471a8013096a03440038145252a392c9448e45001a394c043812f1cb23f84726804300fe1cac83785e720e900360068e57018a072472182931c6a02246ee80d1000e051472580051c9e01dc25e84b71cb239440519000825f004c0028e4f00ee021c72c84c31ca212d406281c91c860a4c71a80891bba034400381451c964a2472285e320ea401c837872b0de1021e0068e57018a072472182931c6a02246ee80d1000e051472580051c9e01dc0a39000801b03140e48e43052638d40448ddd01a2001c0a28e4b000a393c03b8013097613242608e531cb2394415b907e800f12d40028e4f000e395c25d90df1ca5001ea908e59019a001472780c51c6a423c72680071ca6113c18292a0800f02246ee80cd000a393c06281c91c8612dc21d8e5102a651da002c00d0026001c0668004800f0724721817b1ca617a40448ddd018a0a4c0038e350e1e1084006801302c638f40db8fef1cad001e0068013000b058c0bd8e53018a072472182930112377471a80131c7a392400385e3010e39642688435046a3fcc2628e511cae1694097822f05e252bc3bc906f201a1cac9828005273904be0bd8e530a36157472a83b30356453a043c0891bba03140e48e431c7a05ec72982931c6a4c24263812f084210cc28e8e551cae16747f640079c7a03140e48e43052602246ee8e3500d2021c72c85eb098e04bc471905b20ee1f5c003815529b5021e0bd8e53018a072472182930112377471a84d10bd210d44718ff31082394472b85a51ede391483a906f0e56021c90292951c9a115424b84f882f7101406281c91c860a4c0448ddd1c6a004c6bc81c3085e12e472c870f0bc605ec72280a1056203bc0398e3d0416213c03487d70f9e43dc8c5872b0eee001c0438155043d082e0da82231c9505ee0e48e43011237740628293097238d4217870f0bc635e472c8405038600340bd8e4b056e082c1118e3d23ae027c71f81b321b2395a111c1b70619082e0e48e4303de026425c80891bba10bc06282931c6a01a400680130fae1f3c8c5872b0eee021c10f81551fd505ee0e48e4303de026425c80891bba03141498e3500d2003400984030f9e1ddc0bd821e8393072415a81fd9cb219c406241c980ea004c0e48e5320fe394410581fd1c9d082e0e48e5300ea004c266820a83fb07247298075002607f472b84cf0417051c07741fd8392394c03a80c501123774009814701de134472c85e5052e3fec7f941c9818a0ae475f40c5818a391a0c8c4fb1f9613fa0bdc2ef05e207f20b0d47f10460a2a0aec1eb00823ae410587710e6505463248b5c818b02246ee800d0026051c06285e30322390c0ae92b702c2390402081511c9e179421a8e590106135c26e872b1ca2395c3e593b91c921474891950082a30a9c0bd8150832303140a380130bce17a472c8e4f02130aac14340c98082418a062ce49018a032407290d0819302246ee80751c8601dc72780730192004c725829f028a08d425c8e491ca60edc84a40c5844639640a380891bba004c11f81091c8617f41508231223603bc72280c50552026483a8e4b0eee41bc3958191010e034471e9295036a0bc4a908766832302246ee843f088e393472a908f2a424abc72b4109847e088c72c8147011237740068013222e12d411d8e4f29ee072472984cb099e38e47288e570212208c720827102d20322084c0891bba0f1406387d10f62026c21a82a705de064438b80c90612042485b41c98112377421a8147001a356c0e482711c82208c0f886b924fe39340fc80430faa1cd475c423b854e051c009823a847f051c009823f1c86057415392b71c8205841388e4f104e05ec72941618112) (ReplayFast.packedGroup 6 0x38f638192429c771a5c71cc5090a0e00e22f9ce630be6399c2498f2c86df190c1b74b378a5214e459b4e378ce23dfa71acaaf057a2c1a719c3c907e24ea42414e2f838216ba715c5bb1c4b2a4c2984e138e0631c43c285ae9bf746a422f4a038462135c914421780b6085a44bc63d0b92091c318457b810628ac01f8004875f0d34124910a8543135c9ab42258692483c8f940d1814246f2001ceef1dd603440018dfb0006114c77685990976108427387e90f8e1ddc3f2844d1dca089433a8eda853f025c8774225828e01dc25d806d075e089476081b30fae0a7c1508ee314063bc2112c3af020e01dc25d81bb0af63b54112911b1d8e134c9fa8ee88af701b414c90590fae0bbc0db91fd1d690ebe04c8095012e3b540028ec104da0144987400380ee12ec6f980fb0cea3b6c086800308963b940a380870e5e19bc77882ab09b603bc95481bb1dc63b0404b92ae800719d476d810d1be603ec25d806d084235d4776859909ce384c3f487e51d8e1cbc2bd917b010e28ac0018ee5000a1f5c8808277211a0a7c15088531dc63bc41d791c88af706b40db81b31d6a444476040d19dd612ec2108ee7112e37cc07d80d11db60a4ca4940d181f612ec210810d1c56139c2ca857b1c4a422406892af23da3b8a068c099012a034476a457b8b2a0434036851d0af63ad486a81bd23de044c09281df1dc63b040ca829f012e41b2715c06d0fd21f9c3f290890fb2389428e8eb521aa00b40928ec1012e06cc3eb828f05423acc77884d7225a3ba2712c42122b5225e7738eeb0976108471287cd21121c843f488971dda16642738dfb81ee41a4002489780f2116477283c11bf619d444b4e258976389477285e903f1389621084591dda145c8ad4e13808245ea440c519104d0cf60e2833d1101382e06b80eb09fd381e7df8fc52761378686c831897d32fa45654ddd8aea15c45424bf380ae10025f6cbf30a522fb26e8c47f1af134f6a7d80049a7334f43028d389aff0e44a1a925e9af316142b2477581320a443e747718eea1dc26adc099012a3a2269fc249275134ee1aa8a509a5f4ccc9404d198d6e345e2c38c7099ff11ec0064cf98c5a180a67bc17919951e961ad87a5195933be32a920299974d2c1cf4cc58aee24b254ac1bf0bd927a659a8b5f0a7a2c621cac2b7072922ae45589e9152a04cc5f64cc3a5be1ee2657c20526cd2a4e32c920293eb4384a2d49c1a1a627044fa4a01873e1ee43dd9047106648ba4e3c9c7152604d40998bea938f288c4e3813d140132b61ad948a992f15cc5274a098d260b74a2d49c1941229e409d89c0941304f40998a0885370a7c14d8f58951f2a3c2b04c9386ca40fa3c2c10f0f09200e3a2880288ef11dca784c8b8382475245ec033117931d631f9238849717341254c59897e4d72427c44f109d2e9e24385f6969b1114792434989720d2222ec5f508b907ee05181fa94ff06f484a46f58dea52d2518c5c11f1528be079948c945700f4a564a218996497250ec4d721f1284e0b693ec9423145c9f24025806200922cdc6bb0b3527fe383938c8b171c0c2c544a3834a128a4f6c6392395277604a948493870414a684985869e325a48dc6b10bf522f600f8d1690df03e49064025803a00922cdc69d174d1436286859a90bb16449f9484f899a1d6a420cef71a45105e8038417095d20ee0809210906b0404437482d80be4102413c1af2935209612e949c9047132c42e481d856218ac91144298d1a3e6a17ec2fd085210cc21584251c590bf617e881d087a10dc718481d9f56110c71442fd85fa3eb2402c63f09de0fc425547b186b61ec2401c7f904010bce3d182f28ff3190c98846f18e0a1bc23efc1f329511f4e233918108c91ece11482028f630b5c81c478f8c8648b23c2c4d102f50bf617e8fb48efb161c9b6477987f20ffc02e84ae8eeb192c3268d3a8ee334f43248d3e8ed718fc23b83ef09611da61468283069a52a2298c6350c5e0ac4335450d8ece14c428647678ece14d42a08cac8ecf28442948a128e270264389475b8b52439a336c66d13da397a3acc10d03c91d5e0aa81728e9f0b54175474b869e062ca02474998721772378c6f10df51d1631d9310822318e408847418b6219e497086308e7b08bc348944e8e3f412491d47178a5a0a02387c35d215109ce099813b14fd088e2dd822f0c7e044495c81f300b609cc111458b8d6a162c32f86f68dff0fc4a5946f18e0a0ef467d86f88ddf38b42458e2a8be7398c79143db8be60f6c59046db80c24eec1ff466d814a27b478782611e2918b61e990108c3b03648e343dba57617cc1ed8b108be738dc95d45f1917a17c409a813d13fd17c6510813317cd09ae325946e844b09ac11245ef8d6a1bea2f6d1750df516762e7808526a60f9a2c1c1170e9d160614f95108a8b017c02d81aa89f348249dc44c98472511a261c61d25960cb2251c10100b202f20b9c13302e65094457447188e218143058b1088e32c4c3078b4c82a7332c0a944478c764d8220cc5c9045d022e02a808a882348c42ee440b8c7a09241a6828a880716e4697436b910a0dac2a0854519dd0ece0518075056a4f7a1d3ca2f19f10e6605184d525450df636786d707790dae442836b1a310dbe27784b286d7221429d8cf4864b3c74775816b1c450c360dd94be86130c245188a230a4a)) (q (ReplayFast.packedGroup 6 0x1b941ba82df0aae13ce001870309e525963c7874504950a860c8834f0b0e48740c58b6d25ca0a8490f496192c215cc54549618e0606441a785711952161c42e921d03162db4a5d921f0dee1a547ec82b10051205e2c39445102e1592494c57118ed23762b988dc8b0304cc9ac4191961a06442c08991113a2582436c5730ad62a222c0c58113211df62b98a7c8b0306442d98ae510da15cc3028a430d5e161c63883590efa191c38086991fae24a42c089d492532de45e48c7f05aa52f464085b50472130a2c0c6af0b0e31c41ac8581157121b6357858718e20d64380869918fa28542b98a8b1fae2e1415e839d0f7221b45ec48e1a3e215922d9cb0d0ae22c2a2c0c2d51a5d064657288e11302261465a85810322161c4b24191996a06444b244eb8c86405a0c8c00325a6308416b870512d6076c494896d199226242d984eb197a52940c886fd0d1a2e243239445248205e49668ccc8b0332d42c089658ad632fa356c00301724d7c978907d0355160665a85810ae62a322c0ccb512ca320c610835b0b022e245418ccd0d5a141465c4a838b0e11ec31392410aca08bc346927518e11ab62da82390d59160638185871fae3f643418580942f0e7411b82b925dd267658689918ad62c3a4c4c5870e06155c2d749858c1a23824c0c8e11302183465a498191c21834655496d80061ad42c594a491c332c447089698ad632ea470ccb10ae6238454549658d6e155c43948e18006161c4b288e102a5258600186af0b0e4f0c0ed837f294a51246bc81d923e124a600186830d0e161ca7581db197a31c248ecc5718b5095e12b94a9055e1be248ac353283d243e32193c4900f18ec67746ad85ae0cb43d486ad100d241632180b9051523b633d832c91cf000c470c6b5275e162c50b8c7091bb15c454148d9869a395246bc249263608c2469c8d3067e513a469c63b08f608bc31985c12339234692094bb0d22230a465c4dd0b25230e23d822f292e1592313c5870d221a2c2b086271099224697293e30c4a4ac2445c34f249d21fe5328209151521e6001915e90e7000c2c3889d1c262132150c50705422132432c6710739218628e8bfc90b70af455148518caa4e3a426c58724f9204e84194288fe3195498046ef88f618ec92085651faa14240c9466b8c7a1b622c0cd150bd9091612280b90b020f2c1ea91f88b03000c1a7898500720cfc82e435f80064ac491f82451c7108960dd819d03b9039e17d947e81cb147411240e3821a4dc206ac229173101de66e816280eb1bbc6f240739cca3972001d32d11220764001407182764b52033c63d0c6100ae1a793768007019c468932d06be000c2a888e6800700ac03980030d6a4cbc033860d0b022582015c07300061ad499780e301aa0794998807100ee019c4b4846509de00aa001c00323ee039403b80750bfa039c9bd91a280e72384039860511b901ce1af88e717ba01dc038846307e2119406a80e709fa178c07280732662218c33586b310b6234c47688d7118614ac3268f328b0301dc0388465131200ac27793508a3f0d6c8058c7a86bf000c35d832682730d5405c8643051904de1aa86412769009e061808080371c0ca314003826e21e4001813710c1000e09b8bdd1026232c0019351027e04c4210807500e6006c291888b10fe1a841408505106e1efc09c857706be160401393131e25009e426807700e6147c2628f1b004e0e7a2c0c0f92191147e040872f255e0e7a1afc07700e601c46ff851d1c4104e62918281106e1efc41787f10d42147c1cf80270b424c4a00dc88b003621fa013c07500e60d64178830f10c9006e3508529050220dc3df807500e601c4864839f05720d647c04003826e2f74013801b000604e443f814b0a523bb209cc813026e222a001c075004e006c2b5857111b2052c4398ecf09de1684001413797ba204c46580e300ee01cc0388027003604dc0a5830b26b642542d08139123a267409d8eb51dce1474777413980e601c400d802702960c2c2d0807502720d7c09d8ecf0ae2000a1afc07300ea241209cc07300e2006c013814b064a0c2c2ca8523084201dc3518fbf106220bc82387f119c6245428281550a3e3c6c6ff8eb5098a04e42b8917a826f2f7421088cb01c601dc03a807300e2009c00d896d121e052c428830b212a0c944c08fc1106220dc82387bf073e0d641878929115e05541af81371e3637fc78984b90b0124164828915061e3f041ac90b092db204c4c849679f263c7a492c55706152246448857311a5204e03388d1102601cc03a842926164ff45f08ff10aa24d6a409c81301ca038c81283971196019c730902500ee01d4492896d12c20d845bd8f8f12cd398681291f700ce18144b3481390264cb272dc4470d22490272cc3d90a29395e03093f09cab18f41249247068a1a2434982d9039a1b6487492288d5b1ab465c4c258d261a3c34a85ff184a53da729d007248939462df81f10bb5393ea058ac09c9b027c9bc4e4b9c963a5c07e8e909c9703d407b8f7e9c9339243068efa9c93333c58b4e4787fe0fec31f9366995715c46554ca58ae23292722c4930092108c1e081f929aa0f92721c095013639ea5d3c4c7081d186630c8ba6815712dc24584e7216a02aa720c099012a026c745436b964e15c459a430986d60c220a8c64d02a138fe288804d07cd) (q (ReplayFast.packedGroup 6 0xc121bcc02b06160ea432086b90b7244dc2eb808b07461a6c0a38ce1045637a41bc871908c2105454349db93b215cc4dd499580560b641d4808b274e08143f18ae70e3e0daa492c925165214d44ec49258a5215044ed430b8d720ea4015808b25f2018c34d814707da2a242dc83a30d760c2c193870b124a438462b4925a5f2018c2dc86b90d36084472880d51afe4ca4224844b1e022cdc66885590b5d0c2e1d4802b01164be40318147124a2654108913700564be40a383ed15124e9c2dc86b907461a6c5cc8bef02520c4c654830b19af27642b889d6995306fc2d586d9202a48b41aa8cd703b924960a392f907da018c54485b90d721a6c7288ce0879715cc524408b80560e8c35d808b064e0f2c31f81d91cb90f2e1d186bb01160c9c38583a9005616e42ec80630796514c10883511d610f2e1d4802b0b72176403186b90d36051c183c3ef151232a462b408b805616e404594f31c75022ea2683a9011600ac2dc86b907461a6c35d892507960f241e393bb079a4ca4183830b0b421582654c5b90d7233c2492c14700c62a2435c8b991c7a32a40038129124932a635c9422875300ac2dc86b907461a6c35d814728ae32a41938e4d08060fb45cc8a890752074c03b94cd1cc308a46294e3d824630e2654c02b28ae4d9c2dc8fa70d721a6c0a38e3d08060fb45448ca918ad38f671e802a9cbb184c46e4e558ae22c72522ca45163615d45234a458ae615c45224ca98d7208a406a8ca9056e0c42726c02b26ce38f631f8e3b8c2616ca71cc61315ed0e8e1d18d2e997b00dc65e49f58c8227d2710c6091589384e30489e09bff18245814deb8c122cba65ec035004641443208cbc9bd30df408682c89bcb15543e94d2f8c1233ee5a2856b165d19a606c80ed09f90eae3098f2a87470eac0158d2f07ea0e8c7fc844d226e036406d8f491f4e19a21d1c02b0d3616e467d83ab028e34bc1fa83ed15121aec2aa8465082a379435c85fb166e18e46708b99064e0e8c4fa812907520c621d1c02b0b721ae434d86bb028e0fd41f68a8919c20c9c7d3863918c60e8c86a94cc966f1ae43a390fd00ee5332296cb370a5937960a3802b075634bc1fa83ed151216e435c869b0452315a697c02b19f60eac2dc86bb0bba155489b8466875700ac2dc8d2f0c8217641d583ef1bb90eae0158d2f0b72530410790e10d721a6c0a38a8918ad0e8e1d183aa9a5f34bc015863f1bbb184c6534dc3845619a26bfc5b90d72394406a84db265134be01593670b72176403186b9042241446784cfb805633ec6978cfb274934be9d3810f09f933ee26684d11e912c9e593857514a533e62b98a5299e33944a114cbd828e26545c485d8963f517c58f4395838a0e52521ca430ae62c322c6c1470bc20fbc50a438d8d6e0e342c686fa945332f45148cf099df2d4c3038b58874f0e9c3038cdd986e277a669c0d719a533362e28203845203547e8820282bf1ae418883130456057c798452d965214b4595438387020e0c0774cc9878e508210bc285042e0a22015c60d005532fe96984dd1f7132f629a8529143d00ae0158ca29957429c93590be80571aeca4f8cbb028e00ac5a9858b151a24a2015cb390d4200ac59686bb13be499c038891315dd00ae59c8b01165a14a465e8cab15de0d640154cbd86ba32aa65dccb1168532e698f8318996f08a46864cb589ba26a2658c56b165932ae91d88370f7e219464a4ca98d7217ec68684150cd1328e59685731499307e1a692fa9837307c2b58c1a9907076465348dd91ba377465140718a8201c2640c155206509ae11c826a902715cc4094a858ae629c2409c81315091d5e32b865901dd09560ff82548a5f14bc3ab4c7fa9561be263ec6fd037e370a610c0db01d607720c1c183058501d603a8deb090e124c6f44a8d871638f2357c6af18424db2403c47b100d24161aa8904854347f4a3e41918d221a5467c4029961a0644014886c8323064406882a0950f076c0774813951a14a454340d18b0e204a001c00301a1316e0018e4c98af000c71d4c53800638e2610c0031c2520b6001882c97fb000c6bf49f5800627d2504c00314111e1600187848de3000c3784411800610421ccc00307312f86001907e828b000c0a24bdd800649fa5ecc0032821004600180109073000c41c417b800605ea5e4c00329d926a600189a89733000c6294b89800648c2443c003110d2e1600194b096f7000ca2542c380060b0a5bcc003236d2db60019234961f000c83e4a8b800633ea506c00314190b7e00182de9513000c65b44f1800613c2541c003286929f6001943c942b000c91e499580064bb24c8c00325fd2626001911a930b000c944498180063c2a4b4c0032551258600190fa9253000c915487f800644c242cc00320011df6001913e81df000c077471980063f2201cc00300710a86586871918fa0a840c8877d0e021a644b289288e3300a4436802905421c0434c819111ba1e3c2b9885914ca161c43f82bd27864f3c1ac871914e100a615080290d3206443808803194d00a615081910e0200a44b085871121258634c870112ca161c9729449132900a60c887010d3215c4654858716da52ec42e878f25261a5401442a1854225a42b5860d197d0a864b082a10ae61834546496b8b0e4902150c00312c21c0c0c8834f0542259434486831f8e) (ReplayFast.packedGroup 6 0x6cc00446bd8c7a539a334c63919a1125631e84948cbf4f2c4ee45fda8762dea19ec695067a51122f0d4a90bf9174e683856b1a510f9e617856b187d0e2615e90be870f15cc53b432f87120e1c4c042e58e06161c54a8c70850300ac30482e515ba00ac1728281065e4e9c569432f85ca18340158ada85cb0b9430686bb165a499c11589de85cb0a0419782e507cd16365fb856b17cd0f9e697832f8502174c9d385b907ce1a8c015892503b21afc41b87bf065e0814a60858d0ae2275c1158aba865f1e5480e832e8ba737ac710822b1c2516fe2c388e6859f09dc167459ba8c22a9a1f3c3e71bd6182464b43e785020f9c9d38a448b1b2a9c1d08afa87cf1834651401980321f241f345478c1a28a20c7c18f0a8e159434a8f968a8f063c2b345438d1230922a0c5b7259914f6632857118b914b664c856b191d0eae1d58c230aea29d21d5c5730ae229ca181c303111e2caa140c281075508463458210867b161c19e8c708a3f337c7c44403a672210a1cfc69d0dc10a0614085b9073e50fc30994c1040a00ac56887670f290e7e1cf859a87531a6c31f9164873f184c201852917aa100c29486bd05020e7c30983a90056143c28f8c1d05a60ba43c990471f861ee471c852d0a4614de35a88728a5b14b45c38b8b06c24982296c6bb057a289c4f4451f8d7631e42a185371706080415e92c71239100ea1f8281073e184c1d4857108061a8c3ca94030d7e08140988831106e515c9b387a70f7e1b5c31f945d16fe31dc0c5851f18a90ea635d802b10260ea42b98a64875315cc46e8a710c7e32bc3ca439f85020e7c35a8705075214b41a9853d0a461a6c36c863f10e6329a296c53d0a810ea62a3861305021a6c2c6852d06f218fc1d4458d8a8e184c140802b03b216341028795183516369b3863f194d151e309839f0a83051c43683f58b0e076c4b643ed829200121cfc39f0a7a0a041f684030a8250fc9ea83f48a8314f43c9909703b21aec2a18c411706080411d891c880700ac56843f58a5214f49b3863f19490fb61cf853d0d76204a1cfc39f050216e434d861307da0fd420185d706f214b62b58bd6880753cc1d443f5840a00ac3ca8ad087db00ac102943f0f2a2a121d4c57117a50e7e14093670c7e184c64188dc865f2e9455e43038ae615ac52542818d763922115c6a305a604ec2a092d88453151c29e8a1e84231a442c38a8f1099080e1aa8eb083fb24d48d486f681170fbca79402b811607f4101802b040a08a41ac8e2106f637fc35b828110e500ae115808b04520dec0fe86b700561a6c35d81470b72084432090e1075216e432085d921c2051c34d86010606315a108c6b7028e41441088a8903e20c9c67042039a5e00ac197943f274e080a197c02b0b720cbc87086410456022c35b869b028e0ea4296808b04520dec1ac81fd040a3ef471c432f9a5e07f4115821103e2051c0158c631712414404586b728460b969d38b1e8457022c114837b06b207f4102802300c6015411583ab1c4237fc8b882818a463ef2115c08b04520e2c0a381fd070a00ac03189ed0b7253cc58f858b003e24a49ff88168453022c35b8d171a5e022c35b8d17005616e40fe808b0d6e1a6c35d81470a5a15541158281065e17641728327045243841cf927b17ba04a4189439f8056051c5048ddc845308445cb822906210b962dc8147065e176435b869b25a60b9487083510de20e7c1d4ca0918ad0e7e34d91df05f21802172cc6304222e5c172432f8d6e1b3c32086fb18c641441088a8905cb08a46f042818b721adc34d8147274e53cc30083ef04522e64108803902520c142758326845700ac2dc85e301161adc0a3802300b6083c031805513da1764a7986cf0dae1bec37c92430cbe488ca09822b10fe119a115c02b13da173427b901104563dd47468f791c8a3dda101cc2d158107f604586b700563e9c10183ab1c421bfc0fe835906f60e2c1c28dff163e249442686671f7a0e7c50084d71af21ee43dd82e502f21e9c419832f05021afc34f8c6a83fb080c1d5802b1f4e022c35b869b028e100c1fa83ed151207f436785d318fe1634074807683fb080c04586b700561aec2ed85bf0bc20c9c69781fd0e060ea22f0c02b04060eac35d808b08060fd47d386ff0d6e1c1465f92d318fe03647fc85870cd23792201c6ff1f4e17742f086910d261b3c2c6931f28d5080e0158fa701161a6c0a385b928ae5304726840307da2e64544871f070a080c629471f80561a6c2dc81471c9a100c045945707da2e6454493670dae1b3ca608fa70d6e1bec35b814718ae156ca0a8ccc8c0316e499483c72845166e3098b0c8b1b1adc63f86f9056a0c621d4cc9b0df10e8e31f858c86f31c2c7e9422b8c262a8c58a823915c9022e015808b075638846f58e130a8204ec2cd8601040a08aa185d0b30e9108ae37f8609165e15c4591408b8056051c1d4808b061618e43209051124a08ac02d8a89042208a43f1422b8746022c01583a9061618e43208c63274e1aec115832703b20de438f87e38b721ae434d93290bf6105459b471f80560ea4102808b274e0c2c31c864118c60de436b82fb1c0a0d0459387e30e3e2b9a1bcc6b90d2a0b6417c9329279a53ba115c08b00560ea418586b90b72190463190b30dae4e9c34d899524f633841158379148a222c0d593bd263e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1314475824e87a706fc0e093c283fb0f4c0fe4e1384860a2a67ecc9f19f937fe2d093ff0ac537ae07691089bd34c349e84de5a1761d624bac97526412e0e00f8b8299df33bc5804de1973e4e926eecacf02aa2bf2364c6b30d9135fe0de8cbe8da31b440d581bb28f11f8635b837b0fc24b4a6bcc6751f4932e63468cb89a7b3d842628f688e270af4556429983b20c220f7c1ef05321c4a603cc0726d934e681d874e9a6b438401c820f102534c634c87011fad34a623d866899d71acc38386c699d3469ca3b841b18bf0f442b0454197be317c6748b9119d60b542a04d278ae63412201c4030dc104be2dd812e9a3b192c5984d1784be3dc2544c3ef07ee2a2268ac9c908c134461a6941499e3343c2b58d3096932d242b58b3299df2bec1ef8af699c31734727856b13f2082455e4cdf8c8e33fa651c0051a7a098476945cb9946272a03bc0770b96058a1b8c289051a07cc1b84cd386a60c3c1be936f033e0a22668c58508e62382666cd350ad6344a65fd31f15210fce1f980b5257132e6348869519c102be06c863b118602bc23d882888f311e49784bfb97f615ac5f54c9d992215ac64e4c058c0a301265ac3f90a3d087e02d821e882f401c20b84b0995f33b41f08d1299534904223822f289e334c0e38002994f18ec920847b1789329669a856d19d9328e10489cc99371d5c2fd4c999e8e2d2a64bc757250d323e3258ac6991b028404e828886df042c25940b7816e0fcc1b743ff9a3e4dbc1884031803a00c41ff914699174514a7580ee990f1b44a184c85816a4e22612c24712092f5631d84af0c5e47340578002978b2f543174bbba18a28aa465cbbb069e2e8c34888ca977718ec1a78bbb27c22e8a5ddc18b18491bde2c7903488eb18ec23a84d109551b961cc86f686eb1c141a983770dca0dd4a148cb50df1095e97782570271060e0c183ae8e8f1d1c00890ff04152e8e23d8bba919711ec22394bb031e232a5cbc47b030a15924d6c037273126364d68a0c84af07cc12b45fd8f4e25aa16ec63b069a092420580b701620b7404e8a830bfa2e8c1978c3f08ea18ca081c34d0492263420582dd013a02dc54185fd172e040a5c3c0b707fd23469d88bc5267917ce12485f28fff11ec11887ff0d2223424e0c249271e19642f948d3846e30f2356c3550d59171e31c89c084ab171412a42dd8b8e2e1a0afc2dd02bd0916050824491a3234c46849c181da38aa3a4c1951381167621f859c8207040c3a44655a7b64eb200dc6550035307e2b98b3491cb3e5c2c9418384921ffc4728c1f09ae060a641c60d16a52e763068aac97272e4c2b88b9c98ff0b6465c8342815703dc05547b383b2291216dca4503b22c7a12ac2db0f65064635c8e0504a63f4412a80ed03210dc61b88d1e8fc31f8486c830e8de30dec35b86f086670b5c199465388f6111c11782470072314c2b392410256194a35ec6bd00ba102a63cd2bf285531de2828a4898d73e9c1404841836e210262ecf010a3e11840144c5789e2119262ac655275131068348ce7051130fe32e865b01dd0b3e02d82ce83ff07fc12b4c2d973615cc52e4c2588f6513c2b286910dd2111a60ec6910c5d0dfe1bf8192983727b4140482985be12ba165c2cb0df91f4e41487d2980f4a4c3334bf78a3e00a237bc4d70ded14ee682853b1a4d2fd67e8821b0df12f9e2c88d1497c70104a504bd79a7a3b0a5eac4dd0a612f4e68c838d0b0e2a141c5921911c125ae6568bc718f51cf611b873c9187161c313896b1186223a5e4c56b18d92f1e11b81790e792f162bb86471cb517869b785e0974b17049438fcf0bf517ce1a08ba3072d01d6537807502d617ca5d1c341038a0d1a336c66d02d6377a549c5c115264a6c31a4b998a0e12042b34b9781da4f1a54acd0f152a319a5c5cb8b0c964e82179c6a90dc20bcc4224b8ba722344243ec87d180e0d741b08c0c971333bc69c46c98e0e1b225c3c47923992a469b1856283970a0c146863d03950bc678e8f9105e23d9227dc4cf09f529be5378a911de52e0e01a83fe96ff1e141de4ad393ca2b4c56f46318c6238425bdcf6702de3c4a59bcb370bce17a47cf4b379ec217947b546319ec210bc7b2412f825e18c2595cf4d1d0a097c7ac40e584ba0392593c0d901d2077a591d0f103bd2bfe01f803d00092b668d392a126d92b4e0aa8b3e95a32b540aa8b289557190c4344a9584722e6a547c0ed212521ce35b8872950f0e3435b83850b0e213447084d70906205c01a8192870b0e1468c4a858d6e213253bc139120a0a940e54a73831200e2538c36526f929961ec836e942b2854642856d191928562b58571190d14a65ce85291745282668385291a39280606c8f7a93f3519c55549f7a85a2fd24f4cbc50ad62f1a4cac587275d260656a896d8ae628f2492cad90ad62b5248ecac10ad62af2473caff0ad62bea46ec13901c6241246bca3b0ae62af245ec28b277e0a32447c68d18e1222e4fc857113ed09ce13989d290db18744b0418182ca059c09381808b7f22742df435f9cd20d7a412c0f31049204e0458a14867b1a3c19e40d58b8a03523ffc34d11ad1f8e0878c8a8b7b00d445e438d8e060e32045c5bd01151c7604b8e4280db01b438e47c980d24a0a2cec0410b391d9e3838be2898f131ca6c4749813a2f2238fc1b30ffd160e0b885828013) (ReplayFast.packedGroup 6 0x95c181823500ee244c58f89f90c860d4c36c83b902a61a44349868b14ee40241ff83bb25dd054e181807713f22c7c32180b9046a3a6448982570e8e29cc41682ad01da03ac23984f102a6105c35c85f8855b0c0c03b89f9163e190c11a83530db20ee412b82ad05c6190c48981cf074a47746bf8cd315210b8e32183530db202e42af81ab074a0ee408e8304855b3a644fc8b1f00ee0c0c156868d0d2a1424171813908320b0a171cb1f13f20c0c978807717ba07cc20c82c325dd0ab62b08bf10b25095e181823500ee244c58f89f90172190c539835303ee4ae41568e9903960b8c36c8375045e095c2e442e38d0e1a146544257848e4e6a11acb1f13f2190c181807706a6095c23d88cb04160ab474c81cb09a208d4343868517e238944d4423588f6082c1a988cb055a3a640e584d101724ae40fb86430db20dd41178531048e08d42e482e317b917261dd813886eb1a4c34585c90c522f7448241cb81724ae40fb847b0c86111c44b86330d221a4c342868b0486513c0918bdd03950ab632184eb25a207540e78685187e111a12bcb1f13f2190c03b8303055a13ac38292d10d0e1a2434186f717ce0dd41618256855b01dc1818b1f13f229cc41682ad0ba6183466642ad905a202c3068c430d5233c446e852d06ca246c156817921461eb44b3c84b24c1246e416830891bb20b4181818b06120ab64168c431d320c0c58f89f9017201dc1a981d5035604c481e82ad11a20b049778139046e0904102852d17f634e4a5b48d1873221fc105480b80ee0c0c58f89f914e620b4140880a911b2f2463242ad80ee0c0c0e781d5163e27e4321882d0ac615943438fd508e615548ee83a5077203bc4b382ad25dd1bc61a9889b0de120b64fc8b1f121e01da3d2c1ab046e489218cc18b0492328a03bc077063227e22feccdd10150c6618c8b488b2f0d6c50b452d98ce15ac637441986064bc40c28eb30b22159218cc30306322854090860d0a590c6658f828100560c0c09083190c1a0c0c46583e70ba6165c4688c6d0bfa210a18cc2810606232c090802b100e22345ff860d142e0d6c1f3407780ee27e2122d3310dfe154a0fbc1890a12513a0fac8cb040101de34c830306aa2c7c0908d311d3201dc0c592511d821acc16c88dd068e26b47d98545048a20b203bc303163e34c474c864302420d5446e89ad1f6601dc01c8545190a061408781e480ef0c0c58f81211a623a6446e87a50d3207cc0fb81f103ea4bbc20c90bb21821d1c48d89250d6601dc18c47a586062c7c69888dd05de0c0c74c8ec11d7e04841aa89ad1f662bb456080390a8a05e43d288e695830c0c74c82ef1d823afc1028aed03e64bbc15c88e7172a2b02760c12106aa062c46e8975135a15145414ebf8ad62ba4473856b05de21f41818a1715793ace18180b906aa06140d59149178230e26f1c3d303c933de2da93850cf6130a3a3c7df05561d1a3efc1390fbe4bba5e3c6a906ca1b8442187a7296e2f1c8514c25840a31aa5e6c2bd27f50c1e31f86b30d324be49d385b907ee0c1a5e5cbcb0ad62f32500c6b10aad1df635886c48ed7291c356cabd0266276223cc57319e90fbe221917a8247082c3be856082431ab409083ef033a048ca2743ef87de16ec96e94e91cba309401c43ef87de11e2356ca010d5a1daa500c12129d21a6c1aa916b14e602e432091650b5a1254979824312511dae1aa80b903560484a7481891d7d048605c876b02420d54320869b0b5a02e432084af02424dd45ea847303ae07441aa86410d361b642d38bc106be39749cb412194e602e41aa869b1bc633dc8b086ad1d664dd48708d3518a606245e08be703561bb43ac81e5024228049774eb394e6378c3f18bc11d651ab65398641006a008c1f7904d03ca03a40a586ac99ef022c6f18cf71d7f29cc759ce5d11b933de5398b9f22922f02539c0b906aa33dc759820f041a29cc0d58ebf006a052a75fc355017233dc759820f041a073c53981ab03b21a6c275803902462a42539c76b14e53ace09c86410d36477267bc0a301a603840ec820b25e20fc427f4ca391b24ac250bcca3026242b43c99047212e1ee450b9196994702e41aa8cf7035513c6278820a825f1904124812e9917229c30689c68d5f15443574c059186161c32187030d0e1b543418563109a1bec0e282b7191602c49b4810d05111f4e2a889ff09de1f4a600cc05180119b63368bd799462f5a746c099237d1af69d590ac822316ec5058249022208bc35e4e8b8b721ac4a11901b01da0ad480893a294d308e453490ac9cf71ee43c48fbb1cd708147d34c7985b231e463f4e658c821a6c80b461b8d7216e404594f307ee508ca1c8e46891319dc244861a9ca7394c9d1442f885e3422389c71316012a362c5838d151a03ba731c1a706ad3976107820d0071393608a8f089c870c7435983269a132bfc04045439eca3e646848fa486030ad4180833705f2150a71dc20104a52f5604e80a3095d2e8e11c9021249651ba469d2470d2608c23a0c67d11a61d02387c84b0e1d063e1a7863b08f62e8ca5d818f0d0e1a447f38bd49887310c2b58c348b8f46942e3929a88eb0fc42dd93a70c7e14c423a92449c7318fc9c54e2b8e1648ca5cbcf731e2a14747b846ef972e1bba06bc0d901ae0e3a710c4b7090e20f270ac7c11c2923ae3a987cb0a3a)) (q (ReplayFast.packedGroup 6 0x3cdc00b802d1e2638440b58ecf023206fc7ae825701ba0e8c03580f7029206540e7871b01c63d6200bc0171ebe09141134009805a3c4c12b80171ebe3a1426f824500a600247b38b7b02da38447679091084211340898f5d05520eb41cb81dd008e1d62089cf610a36051c1d1806b01ee02540da81131ed22a2c7b58b370f6a42245d341139ec203dc2cc829b03f63d8c2458fe88013005c7af8257005a3c4c0358e8501ee09146cd8ff71c2205ac767806123863d7408981dd0eb208940ca81a70b4216ac79b86d91ed2046425d80090e363d8c7ac83c90c4a0a941378a7d04a5044e00b8f5f005a3c4c7fb8e1102d63b3c030811303b20532089c257077600b47898d9b048a005c7af8ff71c2205ac76791c31eba06d40358e8501ee077c0ca819d1fa63cdc08c81131ed212ec004871b1ec63d6431282a504de38ea089c0f7012a09148478f6109721c6c7ac82a500060e647b58f6305461dcc9474053a3860c3a023c14709e500b612b81c31c22044c26f86311d0a06f40b1802d074609140238f6300a60a6e3378f6a838706f40b1801f06f9011e2458046822704747678e85263e3cdc0cb81bd02c6044c00b8f5f0536112c22681c31ecd0a6e8d090071ed200247b141c382e23842029c2ab09ae44f2024cf6716f605c408e8ece808f00f475c872d0e7203dc054917b032a446200bc245002e108421d808f1c21005e742849307b2137c00b804700a6037c8e18049216d014e1d18e1100d2124c8e1805304b247cc39f87eb107a16546f283b5077609648f987371eba0e8c6cd81c3053609bc36c41c39eba03dc04a87d7036a06c40914053a3863d741d18e1100d203dc04a824500a6065469587370f82070a029d1c31eba0e8c7088069092603dc04a824500a61f9c3f287d903870b2414782a505561f5c0e18f591ed606c47b486191e6e15747b14053907a165459140499eba027c05080a31c2e3cdc7ac84ad065624ea023c0171c223d6c742804709261cec3ed88211e4219cc12c825d1e9a3dac7ac81f3103a0ac41288f630c2e17da023c2b91c21005e742849300920df400e801f00aa014c7a68ecf0b9e0dc41868f5b1e42011c39d801727290c36249804907460ee41868f610f8e114c1f585111ecd0c3624980f70e761fa469584e7032a065c2ca830d1e6d0ee62498049080a0f0472283e5166e1f0c54587cb1ed20d2428e90d51e250e8e25e84bb1ed62a2c7b4437d848a3fe200ccce7255a3d347ac804f0b9e07b400c4375a0d23a121b8c245011d0d6e86291f2824f049c86a430589261e7c69542c38f8211aa15cc72f14550ab608e8f1284e338445f18f4c848b09140868f5a84af19d47ad4245821e19d47b241f58ce63d6a0a9c9c51e42096412e8f4d103a3d62091cf37263e3c4a08dce5128b101de03b830304b207d410082710246239c03b81f502360af4a53823902a507d603b8259163e0c0c0fa82450236072413842458246239a0e4c2bd06b61ca44b5411b924a07241818b1f00ee09640fa811b04e108be1618fa682370c0c58f807704b207d409181951932239c1ae82bd073a1ee43de87b70f121e9c40a87271f86167c67d86b9045e054c11c864b2062506c156826524e219dc08d8008845f0d745d285c10c8e08bc99b823711d907260158b49057209141818b1f00ee09640fa812319f609c44738605057a07240a98d291975091658f8205048a095a15cc02b028e2c7c40382b9060e2d2215cccbb060a01dc1048303163e09640fa802b02460dc464e82b919e20af411a43718d6e048c03b82590e022fd4163821311ce09c49718152860b00ac0a386b7163e048c03b825906062fec34c870110060b1c4f48305057a0dc45638bf504720dd42c6830704ae084c7a7437580562fec1b88ac700ee0c1415e869906062c7c380880313d218140e489f7040a09121b8cb1f00ee0964694880713ee18142c6432da08e1ee41d041a3a2d64ae405281a30e7a419a182cbcb0247048c58f425780ee09646708cb11c9d048e091802b04ad0b0e23d85c684af0c14181807704b207d412b86cf06e211ec0fb8a9307460c141b88cff0c8e048c306832d07ce0b0c2e9425782461834196830506060d4c91983e70ba60b0c3238cff0c96095a196c30300ee09640fa832d06e30a04091432d8e0a18ec23d81d50dde40b47ea862f0c6a2fc400143059a5e048a171c23905590b0e181807704b207d4446836502460e7c5e3884304ae1e9c11d41238246247215cc07704b20c0c50c81f50a59048e0918b4906061a6c1a9870922c22c7a091c12319750ab6325832d09861eb433c896684af20fc692412386060d4c09192631691048e5a48b1f00ee082412c830303ea18ec13882d502a608e409183592329048e03b823905aa0c0c12c81f50412095c15c837d0246073c40493930f320f640bc878d1022099c90d946f014a11a432384ad0aca40dc8f3427195da15ac574425785aa01dc1048271204108d681088a10f15054e598856b168d048e03b82090636429c9f48c0d0ad6303a03bc23513f22c7c03b83031226095c0918fb90de20edc3ef412384ae0c0c11a807712262c7c4fc80b90c8629cc1a98e9902a61a1c36686890d06048c1db92ef02720dc49b78fb3039e27f2091c0b90c860d4c0e782ad05820b0c239812315210ab61b883bc82a7) (ReplayFast.packedGroup 6 0x3d82186c27d1ece0ae47b280f700923b3c0228009048a3d8c24580a90e761d440a0830d1c220c3c2108090861f0ae400480491d9e01147b28f671ec6122c1868e1101ee02a439f87eb096e09142738525269e37bc7b0430d8886011a13ecf6501ee0124767804500120c34708827d1ec644bc947427d861a384415c8f6501ee0124052800904e23d84217872b0ea609f47b4824f1e261f7486a427d8092002407b80a504e23d8421780a304f90c367fb82b99eca0124767804500123d7c695873b0ea20ab42898140855b01247678123822a045c091427f81460024517827d8aba02d605a8f3684e3112c80342539c223d340048baf1eb507ee24b875a83cf02540248ecf0012091408a81b720f20a3c62d40b580923b3c0cb81170e561cb43b18739016a05f20f2c0491d9e3cdc0cb8e1101e600241228f5f23a2160c7b28f670996077e2d484fc816b01247678197048a06cc0d88f691eba13544c889690169015e1e4805708ae3db20e1c0491d9e045c26285170e3d05665088cdb230904260ec81c5067e094ca5486eb06aa008401b8eb10801032e25483f8817f091405f8def017e0f1c7b280cb202203ac07140cb9eca384407d80491d9e00fc00484210896020439587530196038e0a382450cea19bc7ad81091ed5032e7b380491d9e07047b48a13037a3c4a05fc0cb1eca19d405f8f5a8197038c7af85951eca09142d08f690976032c708811988a6023a065c009048a4a5c08c87351ec61fac0519477107a121406593cc829b00ac4f24127a4d23a1208cd29721d63882071c0491d9e3d7c7b3851100122762065c66f0eae3daa05fc1d3217501260a48049034a3a1205acf59104a3d6a024d0b9032a01dc0ce8f37055a00240d780490b4a16a47b48f6711021d543b29498809338440248f6480a706bc00487530ec61f5c838928b051e0d8c1778329071e3d72024c1af00121114517872b0ec65262023ca2f01e6473a016ce110012021200ac7cb0ea6102400a8158802f002494b87350fd6388400b40198c0a182451a4017a00e3d8a008c4cf09f9002e219851b224a28ba004c0111c2201240058e85002238440048f65048a16a400b81df229e06f47b48f130032108422784551ec234f47af851d078210243ea87351455006612280091eca16a400b8e0b03bd005e0048f650b52002c74280111c2200f40798245032a005c27f84f7099a132c26884851ec23d8c7b580a9078a1cec84480c6802f00247b284551ebe113c7b083c1084206542d4800b1d0a00447088a2b00163a140088e11007a03cc0048f65048a1cac39687cb0e7249dc0548f6b090a134427e401180123d948f580091eca00442d28f691ece3f7c7af837108a23d8450887cd0e4242e489b8ecf256a3d32008c01121723b3a008c1311ece05b47898ffd048a06f499f800b263e06aa005c0091eca005c0d2819f03523b3c0168011090a02d424d84a7094a3d8c7af83c3001638449349005084211447b38f6102da12fc9d98f130f8651f43e59263110a1022005c0091eca004424d8f63094e12140168017033e3cdc0d28ecf022e06546cd816b02e23c4c7b38a7f0232049c1d291dd1ed23d747ad84c1052a03e40054011805a00247b284f7002e069476780191c2205ac78981711ece00b40048f6514fe049c7b4884f037a02740238011075a0eec7b586fd166e4dac8958f5c808f00247b28017034a3b3c00c8e1102e23d9c4278f6108aa3d7c1e0842102d63c4c0168a7f024e34f40cf8f37023206f401f8097022e02747ad80f90f9243dc905828f16da2cda00cc02d002e067c79b8097034a3b3c08b80091eca091493480511fbe108422d84511ebe3d9c7b0851100de0f0400c8f5b09fa13443388f6a805b005c0d28ecf00123d942d48f6702e200b200bc0091eca09148348e11002e077c2d48f6716f605c40238ece802f41a400b8e10805b41a47084017837a00b4789400980a600241228d9b017e070c70881e5048a014c0a680bf03ba038c06180cb0e160e6c6cd80090386005c7b0825910d209fc13e8f5b21ba09c205fc00920d202fa071c14d00a600241228d9b03a6070c70880e303cb415498a8ecf003e05ac0b18f1281c7366c122800900a605340e981c31c2203ec385839b002e3d8425c806f04fe21a47a6827504fa038a0e1ce2715561c8a0a6c00920d2091402981df017f06f478980091c2200b60b5802c80a7002412281a51d9e014c708816b1e2606f405f81e5024e06f45e08162824f06f486c948702521f8465f4119848a06f40f281b303623da47ae90d9290e0dec0948cbe82270e6c70880fb012e366c08983a523ba3d747ad82952a21044e02e8245220212a47a692bd24da09d4071cf5b29063d6205fc009034a3b3c0298e1102e23d9c07d819f1e6e06a400b8f61097201bc1228d9b0b4216ac7b486d90366038c7af805d220212a493680bf04e23d6c13a872f0eea3d62071c009033e3cdc0d28ecf00a638440b88f670b423da40d9859502d63c4c0de803f002e137c3188117012e3d841e080fb097243dc8bd87c9051e121c90589611ec6016626b864f1ed5014e8348008802f00248348016808f01640f340178012005c016d1511d9d005e708816b1e26435401a8017126a0a6a00bce1102d63c4c0de8167024e366c65c8f010535002674280090376))) (q (q (ReplayFast.packedGroup 6 0x28c12287cf051e0164077405b89720ab400480451ebe011c70892970e561d4c39780fb00d209141278f690aba0e6479b828f012e06bc3e7404786ea00b6022801700923b3c0168f37032e02948f580470842401c97440478092005c0228ecf005a3cdc0cb80a523d638447af804d0012011c24281e4805b01147af80491d9e002498f8f13022a15747b4802d00b63d8469e824f0a3a1d743ea84272361016ea8f8016805b005c98f8f130aba3da40db80491d9e04540358095008a3d7c0268009048a3d9407b805b09763d84269900718b61084229828f20ae00b202dc4230972015e127851d0eba1f548d84045802e01247678009008a3a141388f6100ae3d9405280f7032e3cdc7fb8e110c623424395931f1e2623ac0f14057802e132c22a81fa808b0f2424f805d0802011400b925908aa3d9426b829a808b005c92c8245093e4af487081450012012476780451c2200fc21084551eca03ec040872b00ba02f41e48483178206240dc404580ba09147fa8017808a3a1400b805100ae016c7af849f089a495a02dc0bf032a005c05a8f3700b63da40248ecf022e01147428f670012461403f874c817f015c0228e85002e014402d8f691ece01247678009048a02f424d849f1eca3d7c21b85990a2203042a48519017e3ff478940c180923b3c3fb807f8ea6284c0614057808a3a1400b805100b63da47b380491d9e09147b0851700ae02f4242849b093e3d947af834929aa4eca02bc05b1ed23d9c7b085171a7a005c0248ecf016a3cdc08b8009032a05647af80571eca166438f401780b63da405a8f37008a3a147b38469048a005c0928f650996126c03f8f61148a0654a6b81c280b7011474282451b360304250805b01724552061d0ed1e25016e02480451d0a030424f8f5f048a3b3c05a8f37022e121424d8f6500b602ec2508d9b10a6169c03b405b80923b3c7b38511009a10dc004805100b638447a692970e5a1c8483083eb171a3eda060c0491d9e02d479b8117008a3a147b38009048a055c7af817d018243940ca8e11230a160c3a680c3233505f60248ecf02ae3d7c02680b51e6e045c04b80451d0a3d9c004824504b205f4011805100b62e3c7088f4d0c2e01a421e8399051e090c7ac81ed047a1e0c3978715252e02041e08f6500fe3d820bec1571ebe15640248ecf016a3cdc08b80451d0a3d9c00482451b3602f40ca91850e9a1d8c0dc85bd286e05f40d781b11e263d748d581648373185c1aa81950ab23cdc1228d9b0cd60e640e085a704863d643bf8f5d0dda2a420abc4d5008a3a1405182451b364af402e83c928d248441aa866b08020e640e085a725ea30fc2c941418b4a13f205ac1e3008a3a140cf8141008a3a1423480b51eca04947b380491d9e389c24f8f5f0a22291a0a0c0b51eca3d9c0ca8469024a01247678599097600240a08f130a322102092ce1101f6005a05ac0451d0a126c5228045033e3a12022cf67014600240228e1102ae3d842198a2f016a0114234812503c5055e2348045024a3da4708815704fd011602283cf1fba01142698f6700923b3c7b280a5032a065c79b81411e2606e40f1c55d1ed106e607b84bb0a32079a0a9c2451bdd01160228370819b3fbc7b440459ec23d9c0248ecf001210840a980571ebe14440228f13019a3da428b8a110f9a1f4483087c51c32152c79b802b23f903363f18fff14460a0430689ed143d01167b083c100923b3c28880090a36011498e840d019a348c3aa875d0e421fec71f86070a95011628880450f9a1f4439087c507c615b42a4415380923b3c0cc80a482831574801924d1ff9049670880f3002d01fe7b380491d9e126c4939007089211447af89ed1c22144407c8f5b059e3d342e78b2c802f3d9c7b180491d9e384401f800900fe3d94221859901021cac39887cb0f8a05040928f5f14223d842338016828316647b180491d9e00242698f610a2e143c2a441259ece01fc7b285991c22110c25d800900923b3c01f80810e6a1fac27384850e561d4c5098f130e621f140518069048a06f4077828f053e3cdc092812307f2514c8038bd91ec231ac28b854c824738447b38f65088601247678009007e0204395875314263c4c0de80e308c901fe7b38e11048a132c03f84fd09960124767803f001209146cd84850936125c24c8e851ebe10f404080470e561cb40ca81970f5e1d4c39c8f371426316c0f18f13051e0e6c8ee83a523f63d6c7ae832902a606e41b686dd1ed501fe2ca85771ece01247678e11007e002403f872b0e621d4c3fe87c514263c4c0918f5f087a14442a7802b23fa51942b141238b2a3d9c708857701460124767803f0012091441184491ec234f428b84c70afe3dac0dc91631eb902960248ecf02460ae47b280491d9e0114004827d1ece0c341e4830f02823844023882b090a094c052806308ca0fea129c0491d9e01140048f65057209f47b3830d061e0504708882b04b2011c24293cd014a018c89d85d504a63d6c12e90cd1eb1094e31c82452325029612c80a5048a094c94f8b2a82830ae41228def1eca0c3415c83c9028212145f9866f0cea3dac7ad84d70906339c7d341419eca3d8425c827d1ece0c3418780f700923b3c0228009048a02a439d873f21121d443f5814109ce16642928f69081e0e6433a8b3705563d6a187c42b02ae) (ReplayFast.packedGroup 6 0x120c1a8866a818b154403b40c39c06450a060c60b160502fe16389d515462bdc5868ab916260af409d8ecd0bd23b7205ec0210ed102d66fe851d1bd9029669685da813f1a943558d20810b2ddc5d8835d16f902065598a9d04122b6a03fc5cb13bd01be36c8689068101ae81e9465030101a63ab938e80b7271c1f64059826a04cc5db40578b7608c4106820f05c2120401c4053869609041b98344809b0d5405c87a51209012e5ff8c00809303e493c8041220d011e1ae8c16808b0d8499b402d857a2ada013c59500ed005e00b92670056183456d89df04562cb200bce350426413c16383271ea5005649480118b0e213415b8c70801719343258b548013036415594e28003000400b8f68800300247af8001002a11247b2800b1c2203ec0088122802f00247af8001002a11247b281c101c5002600a842100923b3c0058e11007e002400b872d0109005e0248ecf00223d9c28880090016384400b8f630786005401f84210b3a3d34122872120c20f8c242848f1d0a4f640ca819f005a4612008c0150016384400080171ec60024227844b1eca00447af4015802a3d9401380450199009e00a8f650096009c7af800b1c22091421e90f51ecd011600a8f650002012c808802300923b3c0058e11001209146cd80451a0228bc07c8e851eb6011c8ed827b2629011600b8f63098201140138f5f07860b0c3954045802a3d9400082450089005600b8f63004e3d7c00580151c21012e0138f5f0016384400080171ec6002426680111ec9009e00083c720221364a109053002e366c1568027263e456465c8568804f000426c8f6929223d947b584b51e26012c01381f4809706dc0058e1101f63dac03480171ec6026c0248ecf00123d649738e8d053a1cbc3a18d010fb2138c2374027800213647b48f13036e002c70880fb1ed603ac0768069002e3d8c04d80491d9e0024013872b0e5e1d4c3b187b51c9a3d7417783ad030e0e3c1fe8f36804f000426c8f691e2606dc0058e1101f60124767803f00d2002468080271eba0a8c2719113018a096470d8e84804f03b48dd400b8002054c0138f6700163d9400b8f6300923b3c7af804d086e144498c40278002091408c400ba3d63f7c0008451099a002c78981bd235d002e7b38f5f0002114412290e31e9a049c0248ecf022a01ac00b8f630786013404d80270e221d540054027802e3d8c1e1848f00923b3c288804d00960fa408a8009040e050c013874c8097012476787c3004f1d4c005ca130199000600081bd1b36059c65c8017263e159a000cf61048a3c4c00580010a3a146c7b48f67229e06548348e8523d60292000c001002e3d8c7b080270eaa1f6462c4027802e3d8c7b08f130002014c9dc8421078a12fc00580491d9e0454037809b001209140ad824f104e533c1778f691e6e3d748718f4d0096009c23687db0e2a07b47ac89910b1e4292013c245013e216400b8d9b0c2e009a029c0491d9e045400b8f63078a12fc00482451b361f343e887d9201a11b40ad824f104e533c30b82ef1ed23cdc7ae809f10b2009e973855b24ea429419f83b10de607fa005cf131ec2005c7b180491d9e0024708803f0016014c01393b880a7384421a8f608017014c70880011e263d8428e851b1ed23d9c00584211fde18c2005c0491d9e00fc00b8f631ec200240058f6501f6020439587c118b1002e7b080171ec6002400584a518b23a143ed872f145d014e0248ecf1c2200fc00080171ec63d8400492e918b21f6c3978084802b0024008d2971c2a1caa005c5a1048a0042000c0491d9e3c4c08a80171ec63d8425f8009048a12140008f6500163d7c2478e85002a4ba402b8f69099e0502013c7d10faa403439a80271a4500560248ecf022a005c7b184bf001201447138835200a065479b8f67035e109428d9185002a1d32005cf1300023d942428f61048a014c742800b1c22115c27d8f69036e002c7088ff71ece146c0248ecf002e3d8c0048d230eba1f5421893b88017005c7b1800900b6002c7b340539e2600047b28485002e3d8c7b084bf00923b3c0048d9b1386067c79b81af00a63d6c7ef8e11007e03e402c8f6700b711548f040598866146c04080150e55014e4e1805d22de476a000c48500923b3c08a80171ec63d841e2806f01360024122848b090e3a147af805d10764af441a81951e6e06bc02980fb01fa38447ad8ff704da09dc7b38f591e9a146c00081ed062d014e0d780491d9e045486d81af09be01247678115002e3d8c7b084bf00de026c0048d23049e146c7b48f6703823fdc7088631007e020408980530e55011e25382c524b501162669120805b045c79b4017802e09140168e85008a132c24d81de808b01147af8017014600241228f65008e384403480fb252e1cac3b182ad00b23d842699477200e016c789807f01de0e6462d81ad037e3da479b90651eba12ec14f836302fd01fe12280090146005c7b2804700b23d842699477200e016c78980451ebe384494b872f01d23d9470880fb00d2091403f8f5d036a02d41d1898927023d6205ac2571ec901fe7b282b70535016e86a81bd02ce05340af83830aa2478c6f18fda80b300240228f5f008e384494b872b0f961cbc07d8069002e09140fc805b1e264c7c0de81671e6e025c02c81b303623da47ae84d507320e2c8a540598972)) (q (ReplayFast.packedGroup 6 0x16c033804b002a00444ca86610e06162c046889d015e2174077810d01ed02be0338015011a00a42c38703002217bc1ac89950c8e1fc41ab92330156271c05e80af018315cc5cd40bd8ae62faa057c0bd015e082469340bd8ae6319a057c2d50e9e1e4c84b8d330ae6343a055ca7b150229b454c8a9714ba0af41048ba280b700540468326805300542c38703002217bc29b89950cc21fc42c5889d102e071401480af113a00442c589950cc2161c38185ef0fe2205c0e280ef021a02340338a87050249d402580150a6e16544b08107138e0c8402d85571dd237cc76a8edb1dd6108457f825d015502be008858b0b0e1c0c3f888170bde1ad40338a87011a07142f68339050249d4108833d009600549f789c722f235d2033c5bf002101967308428809700442df8148802b00442c586b5113a00540a480110d6a26542c585870e061fc434c85370aa2227433083d301de04342f7878512c2005419e804b150e0c1c0328643096646b478b80bc80cb012c008889d0d6a162c00a85870e061fc4543830707a64f3c470833d132a1984077810712c217bc3c28699011a086c1ab821304aa127462e806518a5012e046831d204900a638c8556802322742c387030052012c0eb819d288a159434680110dca0052025c149005300a403388730b522a142c386b7071a2274057801503ae135c32d84db0aca06840cf8839009502fe07991c50af5012e2c387030aca05e498f8d19150a191c9e7808d0096080c919821b050202fc19380e2817f02342c38541017e15c454a8c9119ea0af45cb40bf93e22d9c09d8b9a809702fc256802b009633940608b5714de04ec00c40c18056342a05fc5870aca158435b8d1900222a1438193cf011a02fc7e887df021102fe28380170fbe272414140bba5ae1452057c02900ce21cc2d48a850b0e1c0c9e7838d011a0774470810d020e040405780bb0c56188c88586d90d36005a05dc5870e064f3c5e940af8b0e1c0c9e7838d11c20cf454286b710e6023444e86d506ae07f49868bd31ede0a0c31380af0d2e155c28489f51a2900a603386b710e616a454285870e064f3c1c6889d0aa22b6401486270cb630fc0578015020e2384311850b25ee2fda014c89d00ce21cc35b80110b522a142c38703279e0e345e9866703ae135c2b281a1033e20e49da8587150a1adc008866709ae15940bc838d10e61c0c9e78bd31782058c2a88d19011a33ac17d934300520ea4238402995b202ec65a802881770d64101821b0176175c05f80c1019a15c45738ccb15750336553866d13b102ee28f80be80cf019c2c393c30176527a033c0bb019a02342c38703037e019c06c80db01e2075ca51810f020e040406b93d302d203442a88ad9180e00a44618cb481a302342c38595064203f4426868d0d161584a22947724ea3804089922905020342089c08d002d034602d89c7012a3bac76a8edb1d6a3bbc7738ef1097a034207ec08d0cce0ebc00b40d1852206dc4304067837e023444e858700ce05ec15b84d7071e4b940ee4067837e02ec066808d0b0e2134346868b0ac2511493a80d101da077407280fd00ce4bbc14189ad090503f62c3808d26da005a068c587109a1a34a22808d113a1c0c07e80ee819b023444e80cd1bd625a2066c10d0b0e1c0c63886fd0d1a0aac2b084d7019902ee04685870e0602ec08680d11d620d3494c86fd0556080c61080cc81a3472416540bb811a161c38180bb0aca15840dd868d0df617b4008884d24ea062c8d28c210ccd02ee04685870e0602ec37e81bf109a1a34a2280fd01ca4db4190927527520a045ab947701a22c3c1598b3681cb067c43640d18b0e02ec9b687030b5e1bf4046884d0d1a511493a93a90aae0c8414091fd28ee039410180d081fb03b4610818b18f90396046858701764db41908e4b0e0616bc37e884d0d1a511493a93a9050247f4a3b85950aae10840688195031631f407682b31c6638d42a18f7d1d221fd418240d19842271c02d8e331dd63b5476d8eb51dde3b9c0728ee4817722742c3870309ae3dbc05d89290cce230c2dd84810c46107c06694a3021e041c08080d10aa24bda07dc27314c503468ac8e010b0e03c430b808d064203446358665000203f475a8eef036e03ea07ec6090be103ee0028eeb1daa3b6c77784bb04ba07ba068c08d0642456406840f7938e038e71a8eda81a3271c5698eb4819b22742c38c5b02f6223ca2240bb811a1c0c06c80e90176080c0ee40bb80221a34a2291fd0b0e4a4c32e82b5056e023414083211c6a3c6456f408d913a161c38180d1019a038c0ec81d316f20fd40ed88e101de4f0c63886fd08d2197415582b10d1a511408f93ff0066007c01a80bb090602342d7855718ea148c10c8c8b17ae30b43068bad1f622eaa046c0e30b0e076406881d311c21c0c44e8b790dfa076c077865d18e21a34a2293ff006a120c00f811f0d060aac1d993c325a645642d484ef093237d4286808d1f01038e07580d103b2334452240cd8b0e034438183511d6203340ec80e301f6158407b80eb08fe135c0c986fd0066007c41a83ad1a3e3ecc14140f78b0e1c0c0ec889d01f60d4407b866b0d062de437d40fb81a2301427540f78b0e1c0c06880cd01c61584241803527fd038e346850906fe1bea066c3510b0e1c0ca2285650caa1a1c2838fcd09ae) (q (ReplayFast.packedGroup 6 0xc7e78e811cde17aca3b8e78835f22fc24287070d32077436b863f0c7606bc0ed8965002206da0edc1df03b506be36b81af11f5077645f8707032615440eb84ef1c5e27fc4c388e30d32025c04a8099276a4c4442981a11cc6076c2578e71000a13540018985027640dc740864d132d064e0c988be837332b448341b78136025404c88fd12aa26d44d882652496187a0c9c1b703261c1c34c809b012a02640ee81e303ca06e48b58965136223f44aa82650f0e0044407902883cb025c04a84850ae20fe447d898b12be08241ee818b1e6a085473b41e3a76a1c1c04b92330c721df447181e30ae2260c4af898f0022062c67484070c92198c7a541e3812a026447c894b12f20994925944683bb064c38381db11aa15c40ef41b7836e064e1a788d50326242c4798909012e025404c82650f0e425c92a80111241064e04d80950132076c09d819311ee24dc00881dd129209942b887871272203c117861f1289076e04a809910d6217c43391ff0f561e3413241b78e0e1a6445f81db11aa15c40ef885f10ea48cc8b581b683bf04ec0c988f7127248cc0ee41b7836e077604a809902764e7c0c9894283b71c1c34c8095013216840e2857103a648cc4b28955011223f20e9c0950132252c47c8089811209920e2d3b5117e1c1c47d81af0022062c44892e5256219149e68a1d23ca197a0dac07703b206d20e1c699026e3f5c0e1895f0c1e262a0e1c571037325743078976836b01dc47481b9036a070c48781c18ae207020e1c573112907062b988a4837301dc47481b511f622a42ba890f12dd06d60da88d4835f18ec919898f035e262a0dac8bf0ae606d40ec8856836f22240d78882836b15cc04a809902764e7c09d81930ae2076444f88b3114a0d2c71541b3940606c631e8249131906be04a80992442492c83341a393de1a249134197a3fe247a0c9d24923fd061e2b7856d1149060645b8573132505fe63d881f260505f676286751d9101ee03d801482f7028405180df01c2379a0b4d0d70519059e01c8a832989057e6ba86d8805303c431f802882b305248598fd718c5049e03b9043024e05040ac815f0292007c03f896d003e05548ac8ebc82bf007c5238ad115aa05cc55e4159803e050403f8127208614cc295801515aa2af445787931f86004459a8987165e4cec2bb89ff148902060aa8080824f1c240ac812706a6057c9198b3882bf007c5948159024e245459e8abf0276410c56b87090d32259457590ad0f26243c84b8aa904764cc45a0415b964e08ca0acce55165101664df805914ea04ec52f41579f6642ca0a9c15702a61ab20abc141148e054e03b814503b205362b98a3a828b04ec00f4143826a27320a0c1d900ed049e52485731651006600c8a33024b18345ab41238ae628e208cc19d0291045e55282bd15f1044e5b7860d16e10396072819f184104461aa866a821f40bc61293e6815716e4055410986ca514203fc76b026a04ec51d401f8212007c07b80770e0e276c4ec857113ae1a647eb807f139627344ef896513a20b5417387990f2620343c68fc3212e043c4f1863b122a068c4e983d906ba1d042e8410f939a27642b889d7003e277c4ed80f70d3201dc383896513a20b547eb807f05ce1e4c84b89cb1a0608ec4e9934d139d04264f38101802201da07bc9e5003e18344ef401f99ae007c4f280f701fb0fc460d40f7803e2794045c6130029007e07b89d713b201dc07880fd0c7e01dc078808b003e186c2b98137137503f600a860b13c103c637f913701e103de2b889d880af53a402b40e583760392078c9870fa5038e31e8e1281b732f44d640d78b8a32da04fc69f013d03460d79498816f063c46540138cae004a025cc370a75005603b804b1632005405b404b80962ae44ea8a43016e1c1c0688ae50d322c3409d90ad0ae21e64585881122d648cc7eb8b15162209ac551404b9572275452180d115ca0b541a9835515ee2c3499987b90095034605b86991486267438385b3069e25949198b10819b04ec65940b7816e16ca060c851219a315205bc0b70182048452140c1962e0a046948e48817b30949fd40b796221734724404b809642fa05ad3b500ed02be1c8834d0be50116323804481571ac430085dc811f0d94171408d8112082415e8269065a066417640898f1a1ef41d04067a86631fa02bc0570221019615e8b0880b716a46f0404b90b62bda019c08b1a6900a6934808f236a0dba00fce8b26cd00462c3870300221fc4140802900ce012c00a8011132a191c33085870e061fc42f785370b16023444e805b288a0714077810d12c2271c03280891bfe0d5c10d8033003e48cc10c80ab17ae0302044c08d002a227400889950b0e1c0c2f7858b0cc200a4a2281c505be03bc083856100ce0cf4025838506720c849198d75093a3172032c067002a1c0c01489c7011a012c03283850f1e0c846ba40658052161c02d870300221fc44ca8661113a17bca2281c505be162c4b086430966019c00a89c7011a03bc083810d01e2121419e804b0a6e1ad42f185951bfe47ec2f69369180a007c93d82891e020cdc8d68d3b084211e403280891dfa3adc76b8ed1097606dc1434089897202d457f917a80cb3be40448eba80b70054008853700b602bc2ab870300521a1c3c7850900221ad4046889d016e0b9486a8064815f) (ReplayFast.packedGroup 6 0x61c5224073830602241cd82dd0205003e3d38089012e003c03981b9121101ce049820500e61e9c8ff893c8127024c823800f12224f9c495409380e606140c180890736024c04d83190381026e03980930f4e15c405a4093830a024c04d4073830a01cc0c287a7030602241cd8a450ae2038a0c2c7890112025404c818511aa08140028c6b0ae2064a0c2c265208e001447993e7005623d209cc9a50e2e266204dc1830ffe1e9c002860d0135038e18c80b5927247fc4864073830602241cd847b0ffe01cc05a80b902720d5410580e323b101ce3d38089012e0264484925500e5024e090820d041e060c2dd869b01261ffc0c284770ca6314c1118a8924f6329a0c9c8d503261e2404a8099032e419c45f419791f223cc3d3818323fe15cc47b80b71129064e3c48089012a026413288fc830f060c044839b0631060e140800483030be4a194089800a003c04486a30d4224ba044c005119a1834044809701321afc46f88bf18d61a6c0c0820527262354463853906963f8c46d4181800a18e414040b58f4e47fc05a409b923247fc4a1408990621e9c4668005001e1834044809b030239940c141858f4e025c04c8185120e0ccc48441838e0a096447f8351136224648ff894306ee092403741819062022404d80050c1a20bc7e187a70126060449889b1136a1a8c0cb89430492064c0c383590306068c05c89a50ada25da0c3c6e126fa061a0cbc09701320cd20c9c8b30ae6262a0c3c6472996238a0c2c7a723fe064a0c0c0891c1e01da04dc351000a183440a809b0132187c08089b51d621c2c4d7856d12fa04842b788b8816b15cc44f4089800a183404488fd11ea31ac4189047040a4f9c4794089800a18344188789012a0264133820518d6237a007c02b000b02d40448005001e15cc47d4089812a02640444005800a224a039c1011241003e007800500e6040445c40738202003c2b98996801f003c0da8073000a0602007c0730ade01cc0078005030a1ffc0c34185800a01cc44f8185115a1eb438740b5800a06d405a4073800a06d403980b5914615cc4a74073801e18f40398005016a0d343ff93b512e615d445840b5800a02d40c9c89f0ae624f205ac0b5000a224c1ae85810ae621ea05ac097013249543d6884b0b3e238c0078005122e226435385750662337c486400f816a003c0c94185800a06d404b8099113e4954451400f8136026430f881b0f5a001404b800f24aa061444f400f836a003a0c2c09b0132187c40d87ad0eda025c04a92551212061400f4193800a22d42b9898e816b001405a8193116a15d44bc4193800a026c04c861f10361db40c985751125064e0028097012a229443a88bf030b04cc0cd41818ade228a05ac073069a190c05a4073830200160c28787101e425c0da800512b201dc04b809b013200444dc9255128e187c4db818f00e625ea0c2c005030a24040da925312b1061603b8005036a025c04a8099030a00440c58319137226dc0c98e710e3a28743258e80832700140c281b5063226dc0c98811108e01dc00889b9032a34ec4ac8093016602b41af85770b0a162499e80ef126609049554193800a065469d80770136026491089b30d36190430f91651371061600281951a7601dc0da89590126026c04a8947032e1eac408801113720d740c2897b017204844d99221136e11ec0e58e9d072a1c720c2c00500e715c44c94005800a01da028c6b318f1003e49b91ff121500160da8097013602640028355276a003c13a8051033e3cf2028d4810d321c1c7eb93cd06aa4ed413a8137012e02642de80510aba51a42c481631e1a3cec04c80971e72004403989870aa2198c7a08f430a362e2c2b8897080e7025c04c94951e7e49a42118e0910e225740b789631e81014638394810d323f5c0cf8184801f1a6438394811fae04dc04a8099001e277472093cd1ab600440c5855d1d1e4c7c72f851d12a226644a0899f13360d743258cf6801f1c1c039800f013602541aa93b504de3a5438380510b5e07445c286711d59014604a809b001e1c741aa93b504de3a540e381d70b4a000c75486731d59003ea4086990e0e3f5c0078097012a4f340288e7903a2075c0c9936f1cde06bc2d0800328d239f474090851ced06bea4086990e0e3f5c0c2c18527a2141c2b1419383ae0744383824107322f840c24051831601420c2c0730b5d014600881850abe157491b931f29021a643838fd7002228749b7813700a24f5c039c551038501469e68095284e120c1eb93c911c601440c981af00e639b20d7c0950a3214747518e9f1d4e3a6c2a88b8b198e1b741ef89b4832725c42b8898280a33a1c75785eb1d4900160da8707012e025404c81930aa206bc0db81c50b5e075c002822522a239c438e862527762e3a002c55103ae1c1c71785af0dae261c0e9800528aa06ac01180511bf5001604a80e5000a157404d80951d563aa4750850f092225ba0e9c6d70aa2026c04a945d257a15740028eab0a1e21ec0b691111ccd07160db8193035e22fc0e985710126169435786d7012e07144a78997140a24f20dbc193130e15440db84ed01264ed43838699012e025404c85a510a6068449486af1cfe39c438e82af054a287473a8e731d021b7448182bd12b506de9da834f11c61c1c34c8097012a02642d78e2f03ae214c0d08e710e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0439c8f211aca21bc25f83c50bc6179423693491ad90286044802f0842010c00480c7090a125c2528d8f1b5a02846b340c78112010c017844902d6057c210806f028e002434d819f020a03fc4d0805d1b96363c6d6840100824e741df872b0f96031c6eb84d1035d067e0448043005e11240b5815f0842291404e8009032a05846c78dad1ace47a4862877a82c31b540cf8160811300bc224816b02be1b540448d53092e0584522819f961e395a0afc6850d060ad42fc80ae81130224017806f0892057c0a3819f020a03fc0d7c92909f9067e044802f089235440218d4700123524210869b0d32350452281950ef61cec844804b291d022601784491aa20f1425f815f0086351c0048d4902d6108424284a51a823c8439d873721121f0493b948f08da35642f18617056a199a037c69b0d32392402180090daa1b4c343844f02d6067c0d784d1015e01bc1468285020a022450e85608227351c2e78d4e81131a0c34486d50d9a1beca61832f26dd01be227816b033e02bc341868700de3814991856080df113c0b581af056a1344323852300861b4c0d991b300de02242d48a2080df1b5436686d3036a00ac5588c9502260d6403741138d361a6464a860d02260d945ba41b58d322aba0d9c1af033e051c34186cd0f0a1bea044c009011235846ae825b1abd06be227869b0d0a1a0c34c81ae833f113c34d86850d061a640cf81af8bf2527a0cfc44f02d6051c15a887e82d71a6c34286830d3207120b4c0090002361ca6f8da682bf1a1c26584cf0ac1055e00480f9013a36ac251851729c235ca050cbbb1e41027600480f901e63582027c0a11a9e013c6a3404382be010a035cb330ae60702021c043013a01ac231410d83aa073c07740af8d3606ba035c6990b521552025c5e3293d010e0ab809d015e002434d844f1aae36c46e380f900864814396873900d635f4025814904b2065405391511ad501ae02184210d361a64a4f8c8b0bc601ac6c0816b003d01ae0048db1033e01ac6d082ef0219055e0a3809d015e1a6c34486d50d32007c0ab8d4f02d2350c28894e1293e322c0b688850a6a351498f909d22b213bc27a81d91a0a35341a18a8d19e632ba0abc69b02ae007c0b8816f0d321a1c6b78309263e16942b1419f80121a6c36a86d303e20bfca3f8217042505a634d8156813b005404e869b099a26b480841618d360f2424b8400815f02bc6dc815f80c6002434d86d50da6084c4d69207080212940b440af8d364b2410980af1a9504361499307273902be0048da704b21a6c34c92050e5a19c439c8dbf021a02bc0158b5116660f842b98b251042294405c8d62815f1a6434d8e4900ee13bc0578b5116660f8459240af8012369c3388dbf0d321a6ca4f86890daa04041408c830cb2270464f80af1b6d043600486d50d9a2dfa004c009005d028602180411b15027604e84411aa1027621384351a9d00be34d86991c910026004801d014200bc04e92cf2581002634c90cb0012043434c8281033e070c0ec829914b1002600490bb076e073c0cf40098d32043434d81b3209e002407782cd0d32007c34d86850d061a2436a86cd0da60edc1d6949f24ce2ccc20a813b0bfe057c8a8811d062605820d9c699003e043434d86d50d9a1b4c0dc8009059a0edc6c3926716663ecc0da40098d0a1a0c34c80ed054e0b040048327036506e608681b8838f00ac19141c58bfe527a0e1c6850da6380c16641c18d3229420dcc69b0d0a1a0c34c90f322260b24004949e836f1a64592419f8d361b5436686990da605240cf41b5a16604ec0af41b38d0a1a0c34486d50d9a1a6436982a9054a380c155831106821be45c087711b8106be34c949e8347413c6b8419f9916057a0cdc57315f5065e15e9176832713548a441878142028c8e6418596ea0af46284031806213bc5ea41839116299c09a8bda82730d84882412f8d2a497a081c2d91c0a09441c094cc80db433c2584005800a01b2071c00521ed03060028742816b001483b406580ca2ac2052c6b91a1a370c2fc409ba9922d5a04cc0c5024d025e4318076812b0d3c9da409384ba09847a840898112097c1308da28113360c12e8d8480e706f45c2404ba26a42ca00cc019074e501c0254069824e148c8c8868b269a478c384902506a2024c1de835900e6007c04a86050c1632ec00a86410bb201a422a8088812b2b745ac8b3b168a055464085790cfe1b8a049c0930d3209e48ee4093a3c6464434594c100e632ec3028cfa811302246bc8f82811319bc71b4073824e1544707847080d3198c8c382b7025e2a3a026c6a9268d006e12485c100d206cc4fd400f82620132002c0050056060c30b800500e6183430488e30b82006c47f809318d6029406088ef011223140078093003601cc42181832762191c69f88ba8127006c0028089118a003c30488e30c1a01cc421818311fa21449c793eb1369006e0028089118a003c418860911c618343dc8183057a289c1ce8359012626d400d81388127001404488c5012a0264132878b021e22fa039c073118e003c3d08183000a022404986a3260608744778a310c12238a049c9070132025c9c98205000a31ac306893080e701cc04b80990112001434e8331001e1ee433890be80e7003c044892310864ec43dc8671144d003e002802b012608140c2800f00e6) (ReplayFast.packedGroup 6 0x1c60128cc503163744958824d125100ce03b810105021a8c019818f06322e4c1d087bb10661afc3068a09021e2fb2019c60d05de0a04038803302020daa019c07702021a8c0fb92db12d607243d488330d7e14a40198a0880e30404634857118c2183423d8c73024211d42e3807080871a74021419f8aa2049a0ccc64b073a4cdc3dc87bd0cf220543938488818301dc32180c0832314145a0416b953604ec553407f80fe254a0acc2fd08be0052007d0a7215a0814007400980120562088c009022105a6004830082c300246f4415f80123c5a0aec0090321055e004930c829700241bc413980122592092c0090e89046e0048802822700243fc4105801218b207fc0091fc9001e004800681f300245ee40e380124592067c0091fad032600491ac818f00245f740c18012405205fc009079902de00485ac815f002436c40a180121a5a04ec74914f204ec530409b85f23ea2047d3230bc1022669f8ab480e331ac00a86110202026c00a822900e2300c04d8015045201c45de809b002a08a40388bcf002a08a49e040718202023c41890470502022404e869d014201c461793c115f502860478837140e04e450740718202023c418904700e2338c6088571016e309a04ec1010139026e00a809b24c902766248a370456341a04dc60d045204040478831208e0504044c8a7011222bc1c3408fa4762952044cbe5115e30ba043c6b30d8d006631c811b0031020e16b808e80e7182c00a406f8e720302035c6470c9a026a031c4e30029017e1ef801480ab1acc431404f80121e3a024c0490202320a024c92d05024bac1b086a30f6e510c027860d0aee0122027c60d149901262ba8e5b1641010e17480418f26411c7e187b910ca1b8201fccab0ce2412a017c609005e207ca2082f30f4619c4822402fa32e529c3d6867110960e7a00cd47f2991002600c869b0daa1b4c00480550426481c0f98c40801300bc020801900121a6c36a86990da600fc22d845920d20a34259904f144a06da01fc0430092010401f8699138e0c2434c92008093010400c80090d361b5434c86d31b26413c834828c8087006485c86d300121b54021828d00821a6c34c81a2808741a400c4041807e1a640e3403f8012369c01f86751b7500fe00c802f08ae36e422d8dbd226e01cc6c3401980d60064004869b0d3202bc2f18041008635246d18d9929ca41d4837872b199e002434d91e90106361401d803f1f66052c6b940438d32010405785e300d60064004869b0daa1b4c03782131f66096410b802103d20124a7286751b3e0a4ca6e877720de1e4439582bf0736333c041803f029625fa020c041219e00640f9920700c6017c01d869b0426096402780430da612cc34d86751ad237146bd83db0842066405f404f801236bc6a48d611b520d6c0434041815e178c035801900121a6c34286830daa1a64369806f1b5e35246c28d99008207ac2ff804f04b20a347248ccf169a0574209872b0c1a173c8378b33167e36a4110805d0896033c2008db1090a14941f7406f8032010c035801900de19d46cf406f815e1a6403780410bc61a6ca6f906f0e56333c9ce406f803219d46c8404f815e178c035801900121a6c34286830d3217ec2ff8ccf009e19d46aa8d9f1b22539406494de809f1a6434d8e49002e00243698d85209e040416d860d143a12ac027844b1b6101ae34d8699293e00240378d49003236bc22280150cde36d42fa846501121a6419183270aaa00ac0ec806a811300246d3806f8bc6006402486710cea37642fa8dcd086a0054230806f00c629aa037c00929ca1a6c36a86990da63644020920d1ba626846b4828d04c22e7482740498032010e33a8d548033010c03780190092355c089804e809301bc00c8043001201246d88d851b5201ce2e7804f8d361a644a64049805e0064021804f08421a6c34c80f901061cac837804900e6527c2f1830909de02245a88b33164a0f846c594df1b39022634c802b05b60c7c0b44073809200bc21080430032013c07c80830e662004037869b015e178ca0c86711b2e37242e78a290c29012e3028124809300bc21080430032013c07c80830e5641bc03784631b26012c6ea8073011219c46ed845d1ede185c0248da4811350643388dda80e7010c0378d930d361a646d0949f0bc6537a025c04300de364c00c8dc70b9e00bc210804f01f2020c3968721078612341f24019805e01bc224816b02be0064039804b1ba901ce24b81611489012e017806f0032355c0048db10086364c02084490096373a00cc02f089205ac0af81470012022405080c70032038c43f81571b65006600486d50da6010c04e8cc1050a00bc224806f01fe041434d80c722820284044816b02be051c34286830d32067c020804b187206b449f913d00e613b42fc8018835b133c0d7419f88923634025803f187235c204ec0c701420224021802f08920274071819f1b1a357401e804a833f1084020939d0e5a1ce40258d650ef60654522404b8d361a64025886e81c7010c004869b0d3236ac6c2804100964832063c0a10112010c017844902d6057c210806f028e002434d8699090a13bc27484a518ae02740d680c71b563614020920d0c0a17f2063c09d018e36346ae84bf007a038c43784f9052e0a542f185171b2e36248ce8d94818f01049ce872b0e5a)) (q (ReplayFast.packedGroup 6 0x6c31c80248037006c03b4053836a06dc0ee8bcd0381006e00d81d9002d010e367801b0c76010a025c34f03320d644d54041803602f201bc2bd068e0d0c11b8359282d00960c58041006e034c06e80df01c200940a58886806f0d3c057804b006e286c34a8343068e0abc494403782960d3c020801b01d616142b192e50d221a5423f84d309ae0d0c1a3925f203e50141ac823701fe176c01b404b869e02bc020801b0402014c025847f25ca159c26e8c1c80a70d3ca078347068a1a4c4f9404b821a1c3200dc101003501061a780e2807f062c1a186950ac5006e0c5801a806f012400c81db0392027c9c28b8880370d3c01b80410356006c9728bc10ac630e4859947b0d1a1a542058161279a056423085568037006c0ec8025069e012c0e881d70b0a00fc1c1812f0acd012e1a783450686090434a89290b0a158a020c01b03b200941a780b3015a012c2c280530b120102029c01b03b20094059804b0b0a02b41a781cd007e0e0c0858bfc80972f042b1850702cd00fe00d81d9004a044c01b8019069e23642c28b8f0dea07349e6838307ae03bc92f82b30d1e180c0254037816e006e1a7801b0c86046c38683bb191a073a00dc113003200dc02485b50316030409893dd1346055c1ac801b25ca159c2bb85030d2a4b0c80c8237270a022c169803e8037055c1ac818b0262014c0ea93dd006e0124060846901464f3487f8651141a076c23e84d500362f04346869102ce4c943014157826200dc024818b01820d3c70683430d2a159c2b1801b08d215dc99581da8263062c1a7813106861a542b381930ac504c601b818b01820d64098833b03d206fc0ab8cd925c9055e02484690ca2076c35c8157173e120a098c3590092062c1a783470d2a1a3c34982d90ace158c23493cd026245a432882b30c06076a01bc18b069e09244698111068a028c23f81b10e19006e02981d5069e006c9ee85670ac64f3487f8b8f09aa00dc2e193f711c9030606081ca839f073c0c5805303aa2344077847325c9030608d80c10e1904c61a78347068a07349374113826208341a781131d62169c386420d82620d3c0c581131d62083426a85670d2a0ec41a1420d822607648a440e381c601da098c08b14160124090834f0316344475881130b1e164437686e90dce38341a28343046e090434a82d10d2603bc2b380ad08d24f34a3481ab298e08fc09881db040a0bac2db86208227062c1a792e51782158c051869107aa19040b38e5d1cae177a05bc11301720d54321818b0356169c05b85631c7a4d7a011c41f230200d401184108217141c2b34091841a3b948298ee703ee00546f98eeb02160242106c1f303e23bac20e8ee6813b027400f420b83b201fa074c0e90ae2015a049cddf03ee024a103c55714021b1a019c0fd0c8e00cc3268cff03b507fe23d8564802b10b400a41fd89c200520fdc4e5002901f603e801483f3111400a41f7886a00520fac431002907ce21c801483e3109c00a41ef887e00520f6c53f002907ae299801483d30d344ba41e781da389206ac0d5009500ae2dc86b9005507960cb835d0cf60b8a0efd46d24e64982049c1df01263a2412d8e928127024c68b41b3836615cc02b41e38c1e0052084c2d505a604220efcf511d0609747aa41dd836e08240dc400fa08e1e9c007401980322d42035c01900d5021600c808483b700645ab41d38032149a0e5c0191949072600c8770838f00645c041c5803233520e1c01912ad070600c8c28837300645c841b780322f7a0dac019191106ce00c8a50835f00645e841ad803230620d1c0191869066e00c8b5e831f00645cd418780322df20c2c019176105fe00c8ca0827b0064676410f8032344a084c019182503f600c8c0881ef006457940e980322c9206cc0191741030e00c8b66817b0064557408b80322b22044c019160d01c600c8ade80af0064599404980322d6a021c019049650745a84041a42a03ba01fc0191896192c62640338032323c604402b85b20282013c5c1030e03640748243192d0066013802b003100be1a785452305006600c8141005e022c07e8a44805f183435d8ac315b62cb411580f6803300bc0388033050200bc31c801906aa04845058c6b040a01dc071849519fa08dc1b5803f1566168c566403f8c12185c01f8ab5008605fc084403f8d3a01049f34019805e006451d8a3d021e21140808a53017a19c49d84019806600bc14086bb063e040460f869d00322acc02b8acd184a00fa00cc2590c2e18240248ac50032000440f8043182a381a021c647030a0222019c0c3006600bc4c088d70202010c2cd80bd1669010e169818f156228e41b0813d0085063e15e80bd19f1030e019819b148100ce017803300e32adc5678afb18d608143408794806700bc0198ad50c122b7404593a71459012608787bb25d500be140860d0d762b0c5a18adb002e0b4c3068b0100921a8c30b825906aa04443818b5306c21dbc020802f0b820b9c5778205049218f414280c30515011632184af170e12aa019c2810066011430b80710c8e061411b93a90a8e4e0a0c2c671294d05fe3518843108a212c3d387a30f7e50bc0bf407185ae0d8430486a30dc2065c1798843103e4dca022c281020201dc01980710d4618340a38613002a2b9c0fb847b07e613bc4028879041614f40c28045088d) (ReplayFast.packedGroup 6 0x291a01ec02314e900ee00c8afc803701dc01e8027001a006455e803d0072008435987070d8a006c0a4803b00fe01e40f780a31dea3084909401b801a006455e801b0e0e1acc362800111824d0c09b82c715360af470e81f703de3e1c7c28571211e18041e38abb17820be400393751c8d00f60068055004100ee4e68149147604d49a18df88073006455b402180320c74000400f869e00fa002c019072216841a7818b0ac607440974001803e000471180050042401c0074021800a00840008325013e00e42d081190ac900e6002802100020c942a9809e804306f40008e23263e04740b18eeb025205c47d080050aa616842b14005801a006400281bd0002388c98f811d1dd605c47d0855103c2003400c80011c463bac0b88fa10aa200f46438086800b00340008e231e3a05bc0628fa0800300340009343000a154401c40058032003485c906903c21b440434001801a006408390b907264d0c89b8ff9044e3bac78e8f57004200ec7ca816d022a3e842a884531a6e51e47cc822d037e0f040008f9105e2001201ec0790092013401e8e96809b00640f081a503520a841924049809a4564192403d807a456478e403d8032078401e80f300f2053c192819d1e8a00646f28f7f03c206540248ddc809b006400680390aa2004481e909102923c74711819500fa01ec01a8ddd0b4206940d381191f463a5c44d8f45003201247bf8deb216e25a41558c4e80930af405387370ec6034201cc00d1f421b2401c8eeb207a3c740b790b91c4500e60b8816d1c460e4c78e4035966a000c2b58b4a80070dac00c800d0e0e2b2c024804d006a007c59a813b00062d742b98a530072033c57a8ab100ca08d485682050f324d9c40884c916b1000e01a8d29001a00d43838049009a23c409b804f000500d6565803516a5013631f81e316a50126006804901e22d4a024cacb006b00d400f4039827250745a94035966a33e40068b35027601dc383813915ea42b43cd80350fda017c0f681910a2900d60068551001a1c1c09c80cf0032003457a82d516122fa417387930f2e1c1c5a087b115c21acc362402380ee004459a8abd00322bec0118725003d008e0118ad48053401c62f901080472af4011801f148a003400c813315f601dc0088707165a2cd40468cb3154e013c5744023801a01dc02a8149003e01dc59481eb148a0064006813315f600443838029166a32cc574804f058e166c7708df100b607e476f401980ee1ecc006820b024e008c2ca8035063600e429180490c7e006400f8ad102e62b52024c00d033e00d4021c1e3165900d60a9800d00ee067c01a857303c60764526403580ee15cc2b580190c7e1eca00cc14b003e0064011c153001a01240a08149008600e400f805300ae067c0268001028e01a403085e90bce3b9c778893509b600d406d81651d8e008c0408eb480c3293c5a2852f15b9015e0a0814900860242029d34d00190136021814102b5012659481410795010e8f1800c808316a403b4039801a049c46b803903b2154a01cc099001900ce063830a80630184723402783c62b0a00dc0731589006600681270d82148c18d8a47147a292c51d82d30022218c5298a490d52055428293330ebe1fcc0ba81f70a41005e0f781f11c61004e0fc81f3002a38a2007c0af001d002e005815116b1003e0fc8f98801b06cc0a081b301d2040400d8013001a06bc07e80c300664e1c0cb400d8026003400d8101001e0b5400b80270032061c042847b234a491406c82370c8e1a9c85e8c3c8033009c00b8013001a18ec00d8485032a00c485387990f26411c3c68fc3212e1ee400c8389038611ec01c806d234a491457e81d307b208dc32385050d4e02ec1338263232e1b7c09f80f501520aec1b4857d00dd00c600680170b7618ec10285da804f003400b8013020205fc0c2847b234a08dc73d83a0802f004c00b40198026006c080810f15f60e240c74013801a040431d817b0242044400c870d0c0a076c00980271251003600d8101001e0034024804101160d54321812101720b5400c807700621d1c021820501aa22f2021c80914ca078a020c04900360404044819b017a009632581e4803703dc007c0430049003600680250086040400d80490082003c05680250086006c0248041009a269c2b881c0809b009402180c0801f043c57d89a70345003602b808b01ee040400780710212071c006804d015a1aa42b881b900a6020c17a81970032012411b863900d5013608481c7001a01340c282f5281a08dc0e2801908f64692026c0b11a3500360d6817f030e1aa417180490ae206d431d800d08f6076c3268605009a00640bc85bb178a07fa007c101038e03dc0458109016e06b40bf800f018315c40da400f8d52003c4218a7124c2076c0068048816f04040e380f7011602dc2b88a17038102de2cb8571027a0514659400d8c7611ec2e0800d0c6a191c11b840281631aa43dc87b70f4e3f0ca458c9324c205e42bb81ff009101b623d92450b7618d415885df0a0212c494d8025043d00e62dd847b0c6a0fc40368e38800716ec96e847b03ce491431a8247016e000ca4485070071000e284818d0ac220a40588002816f2e642b38509007102ce1fc900729220f1c02240af83ee005471140ad8ae204f2051cdf903ee3be204fcf1d1f4205bc8488e228037))) (q (q (ReplayFast.packedGroup 6 0x1c092824b283a2ab2007c099003a033c00e8001002602dc2b8805b001d007604c800100d229142b9804f196628fa000c069000200745538ae9004b330c1c4401d80ee0064034801d012e009403b803f06aa02b2000c077003201a400e809700020094006803e804b1904011c0531659002658d804b1661000616c8097016e038c0218009001a0d3c31c800106b20e743dc87b7208e20547e182e90cfa19ec0ef8b3080130084004401d820230ac01e86a7003a00340128c330c72008a012c02516d60af401e800d0132185c015863f1846012c016c6950d1e48fc2d0809e805700f461781390c89009601e805b00470124617401d8172303435e90ad046e1e4c8238fc30f721b84930937d0712191c6198c3129962daa00cc2ef009900060338000802b0144000401381ba0002008c0e7000100260118a5a800700640208002800f0094038400380ee000c00c808d016e16849a18013200e001c05991570aca037c004811f011a02dc8038565263e007c03a800f83c62c82004c019011a02dc2d08013200e159406082d9020a062c06240078002006404680b70026401c9a180c1000601b41098015003a00241fc83151706484c1e3910f00f6435407680c50ef20174128800702f200ac0078010805719b400f4011842600c400880bd006605f2008c011004b00d400f80571535007600a8019011a02dc00990070b42000c2b281bb01be12b400e91f103421914056401d816e030416c8105018a191400640158032023405b8013200e16840608e690aca005416c810525ca031200ac5c1011a01549ff85c103a2075c04887571f9e18da009c001011a02dc9a180c10032000c036809b002603241fc801d005a07440eb80250056000400c806d0006023405b9343002600b40128b8321aa030406b80150206057200ac001011a006405b9343000601b4009802d004a01ec00480c10136057c00a80c900ba024c0b5801e806701e409d806e80630224071807316ca42ac5b9402d8002023405b801900da4d0c00980090006030404d815f002a032402e83f9017e035c0618021137a013c022808f01520a0a00ac061002a07e46fb402b8eae00a60928ba4804b033c1fc40078dae032c0d5400380ee000401485b9003201b404680c1016e16840e881d70b5200c41018003069e06040158d0d07a2508a001c00100da080c0088523005a023406082ef016e00442dc85e3006a007c012808b011201c40328081027615c416a823900062f0404382e303fa07ec0ae830b29e62a24409836906ce02d40038eca804b007c02b80330049015e54f80cd154d00961d087bb0ec2015c09d8b31004a2ba202bc05703f205da016cac7040600d454d8ab5157e00e40168046806353a43ab80d8805300042dc8019011a0c0c07280c50022030405b85a1268600a404d80d7006202942fc801302d253a47d3850901f1024604685c119350066046801880e7040459a404d809a000202fc2bd1535008600080dd00fe007c03b80b704b200fc2b980730042293c2dc8a4529e618fc30083f70f024d9a010c1ed04b215cc5268a3b1aee017c63b80ba8033008404f401780020d1c1a282f70099004e0098016801f0b64092874a800300040688076800b30c409d8bbe800301dc04a8001014602641034001800201fc0008149000a3b8c00880b101d1001604a80010292028c0088091115601641b080c70032050c0444001812a028c9a180a10002001404a80a30022003c06981f91c3d003e00280950b42003a002c011000a0252050c5a9012b029c03b4055825a04ac0504031811a4ca2010c09900ed005e00b8030800700840309091013205249dd80030836005c01890230db6069c91940319c5a07dc7d540038042018404c800300134eec81180090061000e03091990292000ca2b805b1031000e0108061029242440f1800307b64d7c03d80db03de3872001c0950022000c02a8b390a0a018400d80212776052429190911c5a14540fb87ef1f561e748cf9007215a4b9457740958002037404c809e8033006407d400d812a0032028c051001903a600c91c081cb00648a940e38032166a070c019022d02ae055800c81bf0064072402d803200b206ec0191c85036e00c871281b3394c00640d5803233ba069c01919f90346675800c818f006413940c580323082061c0190c39030600c8767001902f600c88768173006443e40b790c60032058c019175102be00c925e815b4ed400640a9803242da053c6cb0019028e2a8800c813f1b1400640998e0e003204bc6b300190236358800c81170064467408980322bea043c01915f1021600c8a408107006452b408180322c1203ec019176501ee00c82c680f300645b1407180322a82037c01913d501b6361800c80cb00645714021801a0194010406b80ca0032034c10100690196359809680c3003400c8057000201dc721886280af018402b8edf00ca3bd40f788491bf1019603080571dbe00646f5918c80c33be405181f503e23c0c7fb8ef480af015c77a81ef10aa37e202bccc90ce23c1a02ac019001a015c03b8001007e0c74596805500b60b1c2cd93431c3a07dc0f78f871f0a401c1e394210cd234747c6405b826e003202bc00d00ee000402686b300a7003443181e2809300340f186050091013600c831c8093261c618403f8046) (ReplayFast.packedGroup 4 0x2a007c0211379002e04b8099157a00e402f8571266e2aec323864d0c962b140148ac6800f2af4000901d0132033c03f4001800e000455e8571157601dc55e8099019e0532003c007001601da003c0070002009a003c04d000200e4035807701320004080805f006a2a6c55e8abf004215c455d8007283a2b1c0238ab48017004c05b400180ee0264000800b011215c42b98087019e0212005c077009a025c05b8001011200ec2958505001e002c01085730105003e04480bd01aa02ea005c001011215c403b804d012e02dc01d852b0a0a02640348007010e507431f808100e2019432590ad14d21e6c2d887ed1cb21762003c6690c7234a42dd92f6800301dc0008069001e001c0158097001602dc2b880e1163a2a94353802515ce00341a782d90316005c9bf8037005e00441ac8209266e2c84326864b0c7202ac5aa402b800e003c00080690032040401580250ae22da2015c3ab013215c4605818b069e074401680ae800f001c005c00f000200840914007801e02640348007057a013400582d9024a092ca0e937f169e311459c400b804a04044648aeb0d4e0cb417482ed264e19f41028aef102618fc7d38509178206249b38af10aee159c005846925f9007604c8125049650746238c3b0c964cdc1ac802d26fd001e00780990202)) (q (ReplayFast.packedGroup 2 0xc09d8072800701dc02680390132025c04f80b700d200141ac800106ba000c2d4801b00c6002c0038ab480170264007809d009e060a003c34f0029001600c8077020200040038abf00162d845e1807d00b22edc5dc82bd266e15c4323864d0c962ed40028ac7003a02345d2400b8002003c08080350d4e) (q (ReplayFast.packedGroup 1 0x10c04c8089154e002c16c800d283a18e4004400b81122ba45fc82d505c632ac7358b30800f013404b807701320004001813b007e080c01140058002) (ReplayFast.packedGroup 0 0x3e000408080030276013404b800500ee02dc003800f01c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31098 : (runProg 6 (evenMask 217) (s31098,get4 s31098 0) p31098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h90 h106 h107 h109 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z4797 u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u106 106),(R Z5406 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2664 u116 116),Z6757,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z163,(R (R Z4016 u76 76) u107 107),Z163,Z163⟩,⟨Z1121,Z4989,Z1121,Z1121⟩,⟨(R u109 Z1914 109),Z5594,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4247,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,(R (R Z5121 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2082 u120 120),(R Z5774 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3291 126),Z7159,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z626,(R (R Z4554 u106 106) u107 107),Z626,Z626⟩,⟨Z1590,(R Z5248 u106 106),Z1590,Z1590⟩,⟨(R Z2425 u45 45),Z6218,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z4863 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,Z5652,Z1960,Z1960⟩,⟨(R u57 Z3021 57),Z7010,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4311 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5142 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2213,(R Z5816 u107 107),Z2213,Z2213⟩,⟨Z3327,Z7265,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z681 80),(R Z4620 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5283 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2487 80),Z6434,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3574,(R Z7759 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z4908 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u52 Z1835 52),Z5490,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2816 126),Z6887,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R (R (R Z4128 u20 20) u84 84) u90 90),Z297,Z297⟩,⟨Z1210,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z5692,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3107,(R Z7058 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z462,(R Z4387 u107 107),Z462,Z462⟩,⟨(R Z1495 u125 125),(R (R (R Z5164 u20 20) u84 84) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2258,Z5954,Z2258,Z2258⟩,⟨Z3382,Z7339,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4737 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5325 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6598,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3986 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z4938 u90 90),Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z5541,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2869,Z6906,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4170 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2036 56),Z5736,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7124,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4490,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1560,(R Z5193 u90 90),Z1560,Z1560⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6058,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3434,(R Z7590 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1729,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1729,Z1729⟩,⟨(R Z2612 u116 116),Z6719,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R Z4816 u76 76) u106 106),Z882,Z882⟩,⟨Z1787,(R Z5417 u90 90),Z1787,Z1787⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6767,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4035 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1126,Z4995,Z1126,Z1126⟩,⟨(R u46 Z1926 46),Z5606,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2953 121),Z6975,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4259 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R (R Z5126 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5779 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 Z3303 126),Z7167,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4566 u106 106),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1595,Z5256,Z1595,Z1595⟩,⟨(R u109 Z2431 109),Z6366,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3528,Z7714,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R (R Z4870 u76 76) u107 107),Z958,Z958⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨Z2758,Z6856,Z2758,Z2758⟩⟩,⟨⟨Z269,(R Z4083 u106 106),Z269,Z269⟩,⟨(R u71 Z1163 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨(R u57 Z3031 57),Z7022,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4330 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1447,Z1447⟩,⟨Z2245,Z5842,Z2245,Z2245⟩,⟨Z3341,Z7273,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z692 80),Z4658,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1638 80),Z5296,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2498 80),Z6502,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3593,Z7778,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1058,Z1058⟩,⟨Z1845,Z5498,Z1845,Z1845⟩,⟨(R u56 Z2826 56),(R Z6891 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4136 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3120,Z7090,Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4419,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R Z5176 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2264,Z5986,Z2264,Z2264⟩,⟨Z3388,Z7378,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4750 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5340 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6626,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4946 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R Z5550 u106 106),Z1871,Z1871⟩,⟨(R Z2875 u120 120),Z6912,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4183 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5105 u20 20) u84 84) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2057,Z5745,Z2057,Z2057⟩,⟨Z3245,(R Z7131 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R Z545 u107 107),Z4506,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1569,Z5211,Z1569,Z1569⟩,⟨(R (R u109 Z2347 109) u125 125),Z6082,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3446,(R Z7594 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z811,(R (R Z4768 u76 76) u90 90),Z811,Z811⟩,⟨Z1737,(R (R Z5378 u90 90) u106 106),Z1737,Z1737⟩,⟨(R u52 Z2623 52),Z6725,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4839 u76 76) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z5425,Z1791,Z1791⟩,⟨(R u52 Z2680 52),(R Z6808 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4050 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5016 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1935 46),(R Z5615 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2961 121),(R Z6982 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4275 u90 90) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5132 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2151,(R Z5785 u106 106),Z2151,Z2151⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z644 109),(R Z4582 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1601,Z5266,Z1601,Z1601⟩,⟨(R u109 Z2443 109),Z6382,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3547,(R Z7736 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z4887 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1826 52),(R Z5468 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2767 u125 125),Z6864,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z289,Z4095,Z289,Z289⟩,⟨(R u71 Z1171 71),(R (R Z5072 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),(R Z5666 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),Z7037,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4347,Z440,Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5153 u20 20) u84 84) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2250,Z5848,Z2250,Z2250⟩,⟨Z3355,Z7283,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4679,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),Z5312,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2507,Z6518,Z2507,Z2507⟩,⟨Z3610,Z7809,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3935 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R (R Z4919 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1851,Z5515,Z1851,Z1851⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4142 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5090 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z5707,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z7100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,(R Z4435 u107 107),Z499,Z499⟩,⟨(R u126 Z1541 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2285,Z6002,Z2285,Z2285⟩,⟨Z3415,Z7505,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1700 65),(R Z5350 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6642,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4003 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,Z4954,Z1107,Z1107⟩,⟨(R Z1897 u45 45),Z5572,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6920,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z334,(R (R Z4188 u20 20) u84 84),Z334,Z334⟩,⟨Z1358,(R (R Z5111 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2069,(R (R Z5755 u106 106) u107 107),Z2069,Z2069⟩,⟨Z3255,(R Z7136 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z561,(R Z4519 u107 107),Z561,Z561⟩,⟨Z1580,Z5220,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6114,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3495,Z7636,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z840 65),(R Z4782 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R (R Z5388 u90 90) u107 107),Z1750,Z1750⟩,⟨Z2656,Z6737,Z2656,Z2656⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z4849 u76 76) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z5441,Z1814,Z1814⟩,⟨Z2735,Z6822,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5137 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2196,(R Z5800 u107 107),Z2196,Z2196⟩,⟨Z3323,(R Z7238 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u46 Z670 46),(R Z4599 u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1605,(R Z5271 u106 106),Z1605,Z1605⟩,⟨Z2459,Z6406,Z2459,Z2459⟩,⟨Z3568,(R Z7749 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4904 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u52 Z1830 52),(R Z5474 u107 107),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2803 126),Z6874,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z293,Z4119,Z293,Z293⟩,⟨Z1182,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨(R u7 Z1984 7),(R Z5678 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7047,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z455,Z4379,Z455,Z455⟩,⟨Z1476,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1476,Z1476⟩,⟨Z2254,Z5862,Z2254,Z2254⟩,⟨Z3373,Z7335,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4731,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1651 80),(R (R Z5318 u90 90) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7827,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z4925,Z1076,Z1076⟩,⟨Z1859,Z5525,Z1859,Z1859⟩,⟨Z2864,Z6900,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4162 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),(R Z5716 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7114,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z515,Z4463,Z515,Z515⟩,⟨Z1553,(R (R Z5186 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2332 109),Z6026,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1712,(R Z5357 u90 90),Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z6686,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨Z141,(R (R Z4010 u76 76) u106 106),Z141,Z141⟩,⟨Z1115,(R Z4969 u106 106),Z1115,Z1115⟩,⟨Z1903,(R Z5589 u107 107),Z1903,Z1903⟩,⟨(R u57 Z2939 57),Z6925,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4211,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R (R Z5116 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2078,(R Z5769 u106 106),Z2078,Z2078⟩,⟨(R Z3259 u125 125),Z7153,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4539,Z599,Z599⟩,⟨Z1585,Z5235,Z1585,Z1585⟩,⟨Z2407,Z6142,Z2407,Z2407⟩,⟨Z3503,Z7678,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u106 106),(R Z5399 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2660 u116 116),Z6743,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4798 u76 76) u90 90),Z859,Z859⟩,⟨(R Z1764 u106 106),(R Z5407 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6759,Z2665,Z2665⟩⟩,⟨⟨(R Z164 u20 20),(R Z4027 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,Z4991,Z1123,Z1123⟩,⟨Z1920,Z5596,Z1920,Z1920⟩,⟨(R u121 Z2949 121),Z6952,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4251,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,(R (R Z5122 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2083,(R Z5775 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3293 126),Z7163,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z628,(R (R Z4555 u106 106) u107 107),Z628,Z628⟩,⟨Z1591,Z5251,Z1591,Z1591⟩,⟨(R Z2427 u45 45),Z6354,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3521,(R Z7696 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z4866 u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1819,(R Z5454 u106 106),Z1819,Z1819⟩,⟨Z2748,(R Z6843 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4071,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1962,(R Z5653 u106 106),Z1962,Z1962⟩,⟨(R u57 Z3022 57),Z7018,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4315,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5143 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨Z3328,Z7266,Z3328,Z3328⟩⟩,⟨⟨Z686,Z4650,Z686,Z686⟩,⟨Z1633,(R Z5284 u107 107),Z1633,Z1633⟩,⟨Z2488,Z6450,Z2488,Z2488⟩,⟨Z3575,(R Z7760 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z4909 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1836,Z5492,Z1836,Z1836⟩,⟨(R u126 Z2818 126),Z6888,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4130 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3116,Z7083,Z3116,Z3116⟩⟩,⟨⟨Z464,Z4399,Z464,Z464⟩,⟨(R Z1496 u125 125),(R (R Z5172 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,Z5958,Z2259,Z2259⟩,⟨Z3384,Z7342,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z4745 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5326 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6602,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4939 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),(R Z5544 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2872 u120 120),Z6909,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4171 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u90 90),(R (R Z5102 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2042 56),Z5737,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4491,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1564,(R Z5195 u90 90),Z1564,Z1564⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6062 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1734,(R (R Z5375 u90 90) u106 106),Z1734,Z1734⟩,⟨Z2613,Z6720,Z2613,Z2613⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R Z4828 u76 76) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6772,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4042 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1127,Z4996,Z1127,Z1127⟩,⟨Z1928,(R (R Z5608 u106 106) u107 107),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4263 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1385,(R (R Z5127 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u46 Z2137 46),(R Z5781 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 Z3306 126),Z7169,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4567 u106 106),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1597,Z5257,Z1597,Z1597⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3530,Z7717,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z4874 u76 76) u107 107),Z961,Z961⟩,⟨Z1823,(R (R Z5464 u106 106) u107 107),Z1823,Z1823⟩,⟨Z2761,Z6857,Z2761,Z2761⟩⟩,⟨⟨Z270,(R Z4084 u106 106),Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1971 u110 110),Z5661,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3032 57),Z7023,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4331 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1461,Z1461⟩,⟨Z2246,Z5843,Z2246,Z2246⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R Z703 u110 110),Z4660,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1639,Z5298,Z1639,Z1639⟩,⟨(R u80 Z2499 80),Z6506,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3594,Z7798,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R (R Z4914 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1846,Z5504,Z1846,Z1846⟩,⟨(R u56 Z2827 56),Z6892,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4138 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2007 71),Z5701,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3123 u116 116),Z7095,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4427,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R Z5177 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2266,(R Z5990 u28 28),Z2266,Z2266⟩,⟨Z3390,Z7382,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R Z5342 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6630,Z2556,Z2556⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z4947 u90 90),Z1103,Z1103⟩,⟨(R Z1893 u45 45),(R Z5554 u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2876 u120 120),Z6913,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4184 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2058,Z5748,Z2058,Z2058⟩,⟨Z3246,(R Z7132 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z548,Z4508,Z548,Z548⟩,⟨Z1574,(R Z5212 u106 106),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6086,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3449,(R Z7596 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z814 1),(R Z4771 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R Z5380 u90 90) u106 106),Z1738,Z1738⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4840 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1794,Z5429,Z1794,Z1794⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6811,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z194,(R (R Z4051 u20 20) u84 84),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5019 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R Z5616 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6985,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4276 u90 90) u106 106),Z387,Z387⟩,⟨Z1390,(R (R Z5133 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u46 Z2154 46),(R Z5788 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3320,(R Z7217 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z646,(R Z4583 u106 106),Z646,Z646⟩,⟨Z1602,Z5267,Z1602,Z1602⟩,⟨(R Z2452 u107 107),Z6386,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,(R Z7737 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z4889 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R Z5469 u106 106),Z1827,Z1827⟩,⟨(R Z2769 u125 125),Z6865,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1976 u110 110),(R Z5668 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,Z4363,Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2251,Z5849,Z2251,Z2251⟩,⟨Z3357,Z7289,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4687,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1644 80),(R Z5314 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2509 57),Z6522,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7819,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3939 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,(R (R Z4920 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1853,Z5519,Z1853,Z1853⟩,⟨Z2851,Z6896,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R (R Z5091 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),(R (R Z5708 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7107,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z500,(R Z4436 u107 107),Z500,Z500⟩,⟨(R u126 Z1542 126),(R (R Z5182 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6006,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),(R Z5352 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,Z6654,Z2592,Z2592⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z4955,Z1108,Z1108⟩,⟨(R u109 Z1899 109),Z5576,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u56 Z2888 56),Z6921,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5113 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,(R (R Z5757 u106 106) u107 107),Z2071,Z2071⟩,⟨Z3256,Z7146,Z3256,Z3256⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4527,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1581,(R Z5225 u106 106),Z1581,Z1581⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6126,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3498,Z7640,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4784 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1751,(R (R Z5389 u90 90) u107 107),Z1751,Z1751⟩,⟨Z2657,(R Z6738 u28 28),Z2657,Z2657⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),(R Z5444 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6832,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,Z5634,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7002,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4294 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1427,Z1427⟩,⟨Z2198,(R Z5801 u107 107),Z2198,Z2198⟩,⟨Z3324,(R Z7250 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4607 u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1606,(R Z5275 u106 106),Z1606,Z1606⟩,⟨(R u46 Z2465 46),(R Z6410 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3569,(R Z7750 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1044,(R (R (R Z4905 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1831,(R Z5475 u107 107),Z1831,Z1831⟩,⟨(R u126 Z2806 126),Z6878,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z294,(R (R Z4123 u20 20) u84 84),Z294,Z294⟩,⟨(R u56 Z1186 56),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u7 Z1986 7),Z5687,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7048,Z3071,Z3071⟩⟩,⟨⟨Z456,Z4380,Z456,Z456⟩,⟨Z1484,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1484,Z1484⟩,⟨Z2255,Z5864,Z2255,Z2255⟩,⟨Z3375,Z7336,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1652 80),(R Z5320 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2538 121),(R Z6550 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z4927 u106 106),Z1077,Z1077⟩,⟨Z1862,Z5530,Z1862,Z1862⟩,⟨Z2865,Z6903,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4163 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),(R Z5718 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,(R Z7118 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z517,Z4467,Z517,Z517⟩,⟨Z1554,(R (R Z5188 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u109 Z2334 109),Z6030,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1723,(R (R Z5363 u90 90) u106 106),Z1723,Z1723⟩,⟨(R Z2608 u116 116),Z6698,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨Z156,(R (R Z4011 u76 76) u106 106),Z156,Z156⟩,⟨Z1116,Z4977,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5591,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u57 Z2941 57),Z6926,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4215 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1372,Z1372⟩,⟨(R Z2079 u120 120),(R Z5770 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3260 u125 125),Z7154,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z620,Z4547,Z620,Z620⟩,⟨Z1586,(R Z5237 u106 106),Z1586,Z1586⟩,⟨Z2408,Z6150,Z2408,Z2408⟩,⟨Z3505,(R Z7688 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4792 u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z5401 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2661 u116 116),Z6744,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4803 u76 76) u106 106),Z864,Z864⟩,⟨Z1765,(R Z5410 u90 90),Z1765,Z1765⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6760,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4030 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1124,(R Z4992 u106 106),Z1124,Z1124⟩,⟨Z1924,(R Z5598 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4254 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5123 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u57 Z2086 57),(R Z5777 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3294 126),Z7164,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4556 u106 106) u107 107),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1592,Z5252,Z1592,Z1592⟩,⟨(R u109 Z2429 109),Z6358,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3522,Z7707,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z942 u20 20),(R (R Z4867 u76 76) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨Z2755,(R Z6844 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,(R Z5654 u107 107),Z1963,Z1963⟩,⟨(R u57 Z3029 57),Z7019,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5146 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨Z3333,Z7267,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z689 80),Z4651,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1635 80),Z5292,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2489 80),Z6478,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3589,(R Z7762 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R (R Z4910 u20 20) u84 84),Z1054,Z1054⟩,⟨(R u52 Z1837 52),Z5493,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2821 u120 120),Z6889,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4131 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1995 7),Z5696,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3118 u116 116),Z7084,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4407,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),(R (R Z5173 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2261,Z5962,Z2261,Z2261⟩,⟨Z3385,(R Z7357 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R Z4746 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R (R Z5330 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6610,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨Z87,(R Z3990 u76 76),Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4940 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),(R Z5545 u106 106),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2873 u120 120),Z6910,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4176 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1296,(R (R Z5103 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u56 Z2049 56),Z5738,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7129 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4492,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1566,(R (R Z5198 u90 90) u106 106),Z1566,Z1566⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6074,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1735,(R (R Z5376 u90 90) u106 106),Z1735,Z1735⟩,⟨(R u52 Z2619 52),Z6723,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4829 u76 76) u107 107),Z897,Z897⟩,⟨Z1789,(R Z5421 u106 106),Z1789,Z1789⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6794,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4044 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨(R u46 Z1929 46),(R Z5610 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4271 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1386,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1386,Z1386⟩,⟨(R u46 Z2147 46),(R Z5782 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z3315 u120 120),Z7176,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4570 u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1598,(R Z5258 u106 106),Z1598,Z1598⟩,⟨Z2437,Z6374,Z2437,Z2437⟩,⟨Z3531,Z7726,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z4883 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u52 Z1824 52),(R Z5466 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2764,Z6858,Z2764,Z2764⟩⟩,⟨⟨Z287,(R Z4087 u107 107),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1972 u110 110),(R (R Z5663 u106 106) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4332 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨(R u80 Z1640 80),Z5299,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2500 80),Z6510,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3895 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4915 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1848,Z5508,Z1848,Z1848⟩,⟨(R u56 Z2830 56),Z6893,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4139 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5088 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z5703,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),Z7096,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4428,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1535 126),(R (R Z5178 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2267,Z5994,Z2267,Z2267⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5345 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4000 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z4950 u90 90),Z1105,Z1105⟩,⟨Z1894,Z5566,Z1894,Z1894⟩,⟨Z2877,Z6916,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4186 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5108 u20 20) u84 84),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z5752,Z2061,Z2061⟩,⟨Z3247,(R Z7133 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨Z1577,Z5215,Z1577,Z1577⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6098,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3458,Z7613,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4774 u76 76) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R (R Z5381 u90 90) u106 106),Z1741,Z1741⟩,⟨Z2651,Z6731,Z2651,Z2651⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z4843 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1797,(R Z5433 u106 106),Z1797,Z1797⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6813,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5020 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1947 u54 54),(R Z5618 u107 107),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5134 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2160 u58 58),(R Z5796 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩,⟨⟨Z652,(R Z4584 u106 106),Z652,Z652⟩,⟨Z1603,(R (R Z5268 u106 106) u107 107),Z1603,Z1603⟩,⟨Z2454,Z6390,Z2454,Z2454⟩,⟨Z3564,(R Z7743 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z4892 u76 76),Z969,Z969⟩,⟨(R u52 Z1828 52),(R Z5471 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2770 u125 125),Z6866,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z291,Z4107,Z291,Z291⟩,⟨(R u71 Z1174 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z5670 u106 106),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z7043 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z453,Z4368,Z453,Z453⟩,⟨(R Z1473 u61 61),(R (R (R Z5156 u20 20) u84 84) u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2252,Z5852,Z2252,Z2252⟩,⟨Z3359,Z7312,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4691,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1646 80),(R Z5316 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2512 57),Z6530,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7823,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R Z4921 u90 90),Z1074,Z1074⟩,⟨Z1855,Z5521,Z1855,Z1855⟩,⟨Z2862,Z6897,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R Z5713 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z7108 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨(R u126 Z1546 126),(R (R Z5183 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6010,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6658,Z2596,Z2596⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4007 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z4956 u106 106),Z1112,Z1112⟩,⟨Z1900,Z5586,Z1900,Z1900⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6923,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4195,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z5114 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,(R (R Z5759 u106 106) u107 107),Z2074,Z2074⟩,⟨Z3257,Z7147,Z3257,Z3257⟩⟩,⟨⟨(R Z570 u28 28),Z4528,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1582,Z5229,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6130 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3500,Z7663,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4785 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R Z5397 u90 90),Z1754,Z1754⟩,⟨Z2658,Z6740,Z2658,Z2658⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4861 u76 76) u106 106),Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z5445 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6834,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1956,Z5636,Z1956,Z1956⟩,⟨(R u57 Z3019 57),Z7003,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2207,(R Z5806 u107 107),Z2207,Z2207⟩,⟨Z3325,(R Z7252 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z679 80),(R Z4614 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5276 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6418,Z2485,Z2485⟩,⟨Z3570,(R Z7751 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z4906 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1833,(R Z5479 u107 107),Z1833,Z1833⟩,⟨(R u126 Z2807 126),Z6884,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z295,(R (R Z4124 u20 20) u84 84),Z295,Z295⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1987 7),Z5689,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z3079 52),Z7049,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z459,(R Z4383 u106 106),Z459,Z459⟩,⟨Z1485,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1485,Z1485⟩,⟨Z2256,Z5868,Z2256,Z2256⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4734 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1654,(R Z5321 u90 90),Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6554 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨(R Z1865 u116 116),Z5536,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2866,Z6904,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4166 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z5732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7121,Z3231,Z3231⟩⟩,⟨⟨Z519,Z4471,Z519,Z519⟩,⟨Z1557,(R (R Z5189 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u109 Z2336 109),Z6046,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1724,(R Z5366 u90 90),Z1724,Z1724⟩,⟨(R Z2610 u116 116),Z6713,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3666⟩⟩,⟨⟨⟨Z159,(R (R Z4012 u76 76) u106 106),Z159,Z159⟩,⟨Z1118,Z4979,Z1118,Z1118⟩,⟨(R u109 Z1908 109),Z5592,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2946 57),Z6928,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4231,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R Z2080 u120 120),(R Z5772 u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3261 u125 125),Z7155,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z621 u45 45),Z4551,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1588,Z5245,Z1588,Z1588⟩,⟨Z2418,Z6154,Z2418,Z2418⟩,⟨Z3506,(R Z7689 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4793 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5402 u90 90),Z1761,Z1761⟩,⟨(R Z2662 u116 116),Z6745,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z4807 u76 76),Z873,Z873⟩,⟨Z1773,(R Z5413 u90 90),Z1773,Z1773⟩,⟨(R u52 Z2668 52),Z6761,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4032 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1125,(R Z4993 u107 107),Z1125,Z1125⟩,⟨Z1925,Z5601,Z1925,Z1925⟩,⟨(R u121 Z2952 121),Z6968,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4255 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1381,(R (R Z5125 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5778 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 Z3302 126),Z7166,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z631,(R Z4564 u106 106),Z631,Z631⟩,⟨Z1594,Z5254,Z1594,Z1594⟩,⟨(R u109 Z2430 109),(R Z6362 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3527,Z7713,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z4869 u76 76) u107 107),Z943,Z943⟩,⟨(R u52 Z1821 52),Z5458,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨Z268,(R Z4082 u106 106),Z268,Z268⟩,⟨(R u71 Z1161 71),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨(R u57 Z3030 57),Z7021,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4328,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5147 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2244,Z5841,Z2244,Z2244⟩,⟨Z3335,Z7268,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z690 80),Z4652,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1637,Z5294,Z1637,Z1637⟩,⟨(R u80 Z2490 80),(R Z6494 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R (R (R Z4911 u20 20) u84 84) u106 106),Z1056,Z1056⟩,⟨(R u52 Z1838 52),Z5495,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2825,Z6890,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4135 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5084 u20 20) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),Z5698,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3119 u116 116),(R Z7085 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4415,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5174 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2262,Z5974,Z2262,Z2262⟩,⟨Z3386,(R Z7358 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4749 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5333 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6614,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R Z3995 u76 76),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4941 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),(R Z5549 u106 106),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2874 u120 120),Z6911,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4182 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5104 u20 20) u84 84),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z5741,Z2052,Z2052⟩,⟨Z3243,(R Z7130 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4494,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1568,(R Z5206 u90 90),Z1568,Z1568⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6078,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3445,(R Z7593 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4767 u20 20) u76 76) u84 84),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1736,(R (R Z5377 u90 90) u106 106),Z1736,Z1736⟩,⟨(R u52 Z2620 52),Z6724,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z4832 u76 76),Z909,Z909⟩,⟨Z1790,Z5424,Z1790,Z1790⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6795,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4048 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z5015 u106 106),Z1129,Z1129⟩,⟨Z1931,(R Z5611 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6979,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4274 u90 90) u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1388,(R (R Z5131 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u46 Z2149 46),(R Z5784 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z641 109),(R Z4575 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1600,Z5261,Z1600,Z1600⟩,⟨(R u109 Z2441 109),Z6378,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4884 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z5467 u106 106),Z1825,Z1825⟩,⟨(R Z2766 u125 125),Z6859,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z288,(R Z4088 u107 107),Z288,Z288⟩,⟨(R u71 Z1169 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u110 110),(R Z5665 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3045 121),Z7035,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R Z4335 u107 107),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2249,Z5846,Z2249,Z2249⟩,⟨Z3353,Z7279,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4671,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5308,Z1641,Z1641⟩,⟨(R Z2501 u110 110),Z6514,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3606,Z7808,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3903 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z4916 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1849,(R Z5511 u106 106),Z1849,Z1849⟩,⟨(R u56 Z2832 56),Z6894,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4140 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5089 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),Z5704,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),(R Z7097 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,(R Z4431 u106 106),Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R Z5179 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2268,Z5998,Z2268,Z2268⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1698 65),(R Z5346 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2576 52),Z6638,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R Z4951 u90 90),Z1106,Z1106⟩,⟨(R Z1895 u45 45),Z5570,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6919,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4187 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R Z5109 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2067,(R (R Z5754 u106 106) u107 107),Z2067,Z2067⟩,⟨Z3254,(R Z7134 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z555,(R Z4515 u106 106),Z555,Z555⟩,⟨Z1578,Z5216,Z1578,Z1578⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6102,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3491,Z7614,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4775 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z5383 u90 90) u107 107),Z1744,Z1744⟩,⟨Z2652,Z6736,Z2652,Z2652⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4847 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5436,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,Z6818,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5045,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z5623 u107 107),Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6996 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5136 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2194,(R Z5798 u107 107),Z2194,Z2194⟩,⟨Z3322,Z7234,Z3322,Z3322⟩⟩,⟨⟨Z657,(R Z4587 u106 106),Z657,Z657⟩,⟨Z1604,(R Z5270 u106 106),Z1604,Z1604⟩,⟨(R u46 Z2455 46),Z6398,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3566,(R Z7744 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4893 u76 76),Z1023,Z1023⟩,⟨Z1829,(R Z5472 u106 106),Z1829,Z1829⟩,⟨(R Z2771 u125 125),Z6869,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z292,Z4115,Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R Z5671 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),Z7046,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z454,Z4371,Z454,Z454⟩,⟨Z1475,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1475,Z1475⟩,⟨Z2253,Z5855,Z2253,Z2253⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),(R (R Z5317 u90 90) u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7824,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,Z4924,Z1075,Z1075⟩,⟨Z1857,(R Z5522 u106 106),Z1857,Z1857⟩,⟨Z2863,Z6898,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z5715 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),Z7111,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z514,Z4461,Z514,Z514⟩,⟨(R Z1547 u90 90),(R (R Z5185 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6014,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1704 65),(R Z5356 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6670,Z2605,Z2605⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4008 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u109 Z1902 109),Z5587,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6924,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R (R Z5115 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2077 u120 120),(R Z5768 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3258 u125 125),Z7148,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4531,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1583,Z5233,Z1583,Z1583⟩,⟨Z2401,Z6138,Z2401,Z2401⟩,⟨Z3501,Z7669,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4788 u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R Z5398 u90 90),Z1757,Z1757⟩,⟨Z2659,Z6741,Z2659,Z2659⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R (R Z4862 u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z5447,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4067,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,Z5648,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4307 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5141 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2212,(R Z5810 u107 107),Z2212,Z2212⟩,⟨Z3326,(R Z7253 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z680 80),(R Z4619 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5278 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6430,Z2486,Z2486⟩,⟨Z3572,(R Z7753 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z4907 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u52 Z1834 52),Z5488,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,(R (R (R Z4127 u20 20) u84 84) u90 90),Z296,Z296⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7052,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z460,(R Z4384 u106 106),Z460,Z460⟩,⟨Z1487,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1487,Z1487⟩,⟨Z2257,Z5871,Z2257,Z2257⟩,⟨Z3380,Z7338,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4736 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R Z5322 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R Z6566 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3983 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z4937 u90 90),Z1082,Z1082⟩,⟨Z1866,Z5540,Z1866,Z1866⟩,⟨Z2868,Z6905,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4167 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R (R Z5100 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5734,Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),Z7123,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4475 u106 106),Z531,Z531⟩,⟨Z1559,(R (R Z5192 u20 20) u84 84),Z1559,Z1559⟩,⟨(R u109 Z2339 109),Z6054,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3433,(R Z7589 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1726,(R Z5371 u90 90),Z1726,Z1726⟩,⟨Z2611,Z6717,Z2611,Z2611⟩,Z3670⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4014 u76 76) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1119,(R Z4981 u106 106),Z1119,Z1119⟩,⟨(R u109 Z1911 109),Z5593,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u57 Z2947 57),Z6929,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R (R Z5120 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2081 u120 120),(R Z5773 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3263 u125 125),Z7158,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z625 u45 45),Z4552,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1589,Z5247,Z1589,Z1589⟩,⟨(R Z2423 u45 45),Z6206,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3517,(R Z7692 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4794 u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),(R Z5403 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2663 u116 116),(R Z6754 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31098 ok31098)
