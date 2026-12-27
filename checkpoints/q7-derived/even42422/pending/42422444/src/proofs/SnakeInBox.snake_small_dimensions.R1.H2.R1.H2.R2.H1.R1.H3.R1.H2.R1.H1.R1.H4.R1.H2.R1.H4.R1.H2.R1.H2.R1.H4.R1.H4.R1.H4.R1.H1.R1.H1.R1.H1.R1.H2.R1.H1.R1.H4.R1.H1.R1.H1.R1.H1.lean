import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 999881589775908886) (lf 57349)) (node (lf 8338730055520019054755) (lf 109960491532360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 136349911810076) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643271) (lf 1008926169741606966) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3375457) (lf 1071965572093034566) (lf 1400971)) (node (lf 97318390243469) (lf 1117015861950873696) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 14630469672) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693645) (lf 8043735289215570313288) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 116557292929048) (lf 855785094202769428) (lf 12013723795)) (node (lf 16644571321) (lf 136347495333912) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 8486457131592242069548) (lf 52232909905947) (lf 52232909905947)) (node (lf 8121147447) (lf 123159530176596) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 1008900883591462956) (lf 7674737338654227218470) (lf 720662262378037388)) (node (lf 14161633475) (lf 10469310492) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600452128) (lf 1008922871206674484) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260675) (lf 666609718516678668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3408193) (lf 765702105733611556) (lf 1204359)) (node (lf 1026915284114751620) (lf 1144024265575612488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173196812426) (lf 5100699688) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500755045) (lf 1144040757645852726) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3391851) (lf 7231790286609372577804) (lf 253969)) (node (lf 7449468971) (lf 15436177510) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 16643981352) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 126457259802696) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670533) (lf 139647037456408) (lf 7453223280784909303834) (lf 117108525670533)) (node (lf 69823350956087) (lf 1026930672914726936) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 8486529189186280128556) (lf 1810525) (lf 1810525)) (node (lf 17249018089) (lf 8412724223781565628506) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805829787) (lf 109955995041803) (lf 936857586492899398) (lf 10805829787)) (node (lf 97926681079912863791333380) (lf 1035913683047710748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1117015860944044084) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 101166076616740) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 999890385868931110) (lf 4630814725)) (node (lf 26940786663461) (lf 981901276059746388) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 128649974431784) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 1008911876090331200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433759) (lf 3506553) (lf 828752500785184780) (lf 1433759)) (node (lf 35737416605737) (lf 774704900767711256) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 981879282806997036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007735) (lf 1026940568519524428) (lf 1007735) (lf 1007735))) (node (node (lf 153933775577108) (lf 1035913685531148316) (lf 828753601639006240) (lf 153933775577108)) (node (lf 175926223028272) (lf 14227767320) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 123151745204276) (lf 14832803997) (lf 14832803997)) (node (lf 1941725) (lf 8634103170363527299168) (lf 1941725) (lf 1941725))) (node (node (lf 53328528744465) (lf 425991) (lf 8781695128555888640080) (lf 53328528744465)) (node (lf 98531217785703672605851654) (lf 8265042150715703230492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 105558217064502) (lf 15772442819) (lf 15772442819)) (node (lf 3195163) (lf 666609719791747084) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3391829) (lf 122058139828318) (lf 1237127)) (node (lf 8633859947400709554314) (lf 14630838362) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 123151745384488) (lf 14966972619) (lf 14966972619)) (node (lf 131407546245291) (lf 8486529200181396406336) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456905) (lf 9059893259) (lf 8191264172823892541452) (lf 11879456905)) (node (lf 1466531) (lf 900814488306286616) (lf 1466531) (lf 1466531)) (node (lf 14966907031) (lf 8412616112101741101100) (lf 14966907031) (lf 14966907031)) (node (lf 2023635) (lf 15435874380) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 119856096297000) (lf 828759099465662500) (lf 15944730714125)) (node (lf 1153027620231053472) (lf 15704342552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 140202833862863) (lf 1008916274136809524) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153061708850118878) (lf 139653278580836) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1008911880453079184) (lf 119852807667723) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532530700077023300) (lf 9150539909450900865052) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130307497435301) (lf 119852807847990) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 792714907404861460) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 101165405634586) (lf 286731)) (node (lf 29140078370853) (lf 1008916276754251848) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829174317131) (lf 864785690750451752) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805324288199) (lf 1117012562409111606) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 42334217805837) (lf 3514795) (lf 1071971069651173456) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1035953267681312868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791167120) (lf 15033172008) (lf 114912791167120) (lf 114912791167120)) (node (lf 15906726061) (lf 9150539933640156676168) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 119852807421963) (lf 936849887495585812) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 125351036895256) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961242) (lf 9371900847131911159852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114800375) (lf 8634103163766457532500) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489035404) (lf 1026915282369413164) (lf 936849888971980842) (lf 990879889489035404)) (node (lf 42336097181763) (lf 7822194192156302082076) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025212065) (lf 14227767348) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 101164466003980) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3547567) (lf 891802895300214820) (lf 1335435)) (node (lf 56628540153895) (lf 119852807847947) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 125351036878888) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 16643981366) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 8191020978444014092300) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 15704342539) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 94563100688428) (lf 1728707) (lf 1728707)) (node (lf 140203773485231) (lf 136352864600136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 116558232961156) (lf 85765396856843) (lf 7674611231267590848538) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 116553870311448) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869853) (lf 9371972904725949218860) (lf 6241869853) (lf 6241869853)) (node (lf 1040507) (lf 9371954915616207143002) (lf 1040507) (lf 1040507))) (node (node (lf 10671579287) (lf 116557292929076) (lf 1044946176573243466) (lf 10671579287)) (node (lf 117111478853765) (lf 900805692213346332) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 15301640244) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 936839990213214246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 101166479376426) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 1026937269984591883) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 1008911876090232872) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093896) (lf 1116998268757835840) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187857) (lf 3375485) (lf 7453250294686092181516) (lf 1187857)) (node (lf 11215908654132681342992) (lf 1035913683047514136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 11543167020) (lf 14832804037) (lf 14832804037)) (node (lf 1007715) (lf 1117012562409111628) (lf 1007715) (lf 1007715))) (node (node (lf 10404368998033136959498) (lf 1144000075715018763) (lf 8560081971703559094304) (lf 10404368998033136959498)) (node (lf 106115691389089) (lf 14630469656) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701903) (lf 442420) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902529118) (lf 128657893703776) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87046200935750735069642768) (lf 139647037456436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490512067) (lf 954848888547278876) (lf 13490512067) (lf 13490512067)) (node (lf 59930162520101) (lf 12885426230) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375389) (lf 765688911594078220) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900799099506311300) (lf 3539285) (lf 936853185225162814) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1117012563415990362) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 136347495530536) (lf 16040845519) (lf 16040845519)) (node (lf 131407411962027) (lf 126456722931776) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 85770966892568) (lf 828747003763834900) (lf 14027202705)) (node (lf 1387172460461703188) (lf 1008900880973791256) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040021) (lf 9371846803936382615596) (lf 2040021) (lf 2040021)) (node (lf 1728691) (lf 1117021358502264908) (lf 1728691) (lf 1728691))) (node (node (lf 10478164982626875817996) (lf 126453166161960) (lf 8560226089090658467876) (lf 10478164982626875817996)) (node (lf 5033730115) (lf 17046683672) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 1117002666804314164) (lf 14967070879) (lf 14967070879)) (node (lf 1148553160883421374) (lf 136355146301546) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2885984291) (lf 125351036895243) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 8486511165991677591580) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074083391570215076) (lf 128649974612022) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 891794099207192596) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 792721504474628128) (lf 548899)) (node (lf 55528894275589) (lf 13422362631) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1008900880973791272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 1117015860944044086) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098442) (lf 3457381) (lf 5682263784414951669772) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 15301640203) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1053967664244621352) (lf 1728595) (lf 1728595)) (node (lf 69826438324327) (lf 9150566955237920948296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122323) (lf 125353386082328) (lf 7674755343157132083220) (lf 46732801122323)) (node (lf 12013887643) (lf 981890277923356696) (lf 12013887643) (lf 12013887643)) (node (lf 122610245066955) (lf 119858310889516) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089207) (lf 126458065109076) (lf 2089207) (lf 2089207))) (node (node (lf 4228128799) (lf 11543085063) (lf 936849889374634032) (lf 4228128799)) (node (lf 46734412161093) (lf 85765531271196) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 1026940568519524404) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 134702523645972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3162439) (lf 765703205245239334) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 125351037075467) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 139646432870440) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139051561) (lf 7822320312737077985344) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433745) (lf 3391859) (lf 6272586616372495335436) (lf 1433745)) (node (lf 11745452199) (lf 16643981319) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1026915279751774252) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1008922871206674508) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238247673875) (lf 900805692213133323) (lf 1044936278955327514) (lf 30238247673875)) (node (lf 17114341567) (lf 128649974611992) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 9150638997438796218412) (lf 6241820749) (lf 6241820749)) (node (lf 1007709) (lf 9371972930014716657754) (lf 1007709) (lf 1007709))) (node (node (lf 14966579351) (lf 119852807651339) (lf 1044957171689521246) (lf 14966579351)) (node (lf 954873085387358340) (lf 10469425180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181459491) (lf 1144040757645852724) (lf 7181459491) (lf 7181459491)) (node (lf 3227927) (lf 134705745166440) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 891809492369981488) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 14227767307) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 954873077803057192) (lf 6375989319) (lf 6375989319)) (node (lf 61030076801099) (lf 116561118134336) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288604689) (lf 3473789) (lf 882806691430170636) (lf 3288604689)) (node (lf 105564995961004) (lf 3489988632) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827027) (lf 864785691555921964) (lf 1827027) (lf 1827027)) (node (lf 811059) (lf 1053965465221333068) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 3624206347) (lf 909828290536620064) (lf 120407060603027)) (node (lf 141300197744801) (lf 15033171992) (lf 141300197744801) (lf 141300197744801)) (node (lf 12913153249393756454942) (lf 954868679756480564) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 141304358953183) (lf 139653010145376) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 106113677893777) (lf 109955995058187) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503777987) (lf 10469605404) (lf 15503777987) (lf 15503777987)) (node (lf 107598678058756990325784612) (lf 981894675969933366) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490077) (lf 909804099670196236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109960827576452) (lf 3473755) (lf 909834885995774020) (lf 109960827576452)) (node (lf 11068532859376786292772) (lf 1026943869403299936) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395977) (lf 1026937269984591912) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469458690218) (lf 139650862661696) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812111379) (lf 9328459800) (lf 7305631310497920057364) (lf 1812111379)) (node (lf 34638307581975) (lf 1116987273641295896) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101239497) (lf 1026915279751970860) (lf 15101239497) (lf 15101239497)) (node (lf 958549) (lf 8265123246295321624660) (lf 958549) (lf 958549))) (node (node (lf 88521223397517) (lf 1138728) (lf 855785095410728998) (lf 88521223397517)) (node (lf 6644359235) (lf 85765531172892) (lf 6644359235) (lf 6644359235)) (node (lf 17114587295) (lf 123151745384500) (lf 17114587295) (lf 17114587295)) (node (lf 17249018081) (lf 16443179131) (lf 17249018081) (lf 17249018081))) (node (node (lf 11208532131) (lf 1138742) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 8486529180390187106332) (lf 13490512009) (lf 13490512009)) (node (lf 61029942616103) (lf 981901273039798326) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375405) (lf 1071938084302340116) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 936836692550746144) (lf 1204357)) (node (lf 94569074278532) (lf 1117002666804314119) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 1116987273641295912) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076843046387410583718) (lf 15301640246) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 702640716170477700) (lf 3457383) (lf 6272559594774731063308) (lf 702640716170477700)) (node (lf 4228259887) (lf 1144039658134208523) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 15435874344) (lf 6107586627) (lf 6107586627)) (node (lf 69826438291535) (lf 8486529204579442917448) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 1105944) (lf 936849887629803542) (lf 46732801187861)) (node (lf 11946770586) (lf 12885426200) (lf 11946770586) (lf 11946770586)) (node (lf 999920078253867162) (lf 8634085127377715462188) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1693419988264583272) (lf 9371999948313946046548) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596059) (lf 9060139060) (lf 909834889216999492) (lf 6375596059)) (node (lf 55531042086981) (lf 954848888547082268) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 1117012562409111604) (lf 15101206689) (lf 15101206689)) (node (lf 3260685) (lf 101165808132128) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 882796795557085222) (lf 2483134469)) (node (lf 1035923583015338118) (lf 622603) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 119852807667752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196222757367775272) (lf 109964048269376) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695883) (lf 3408249) (lf 6272613637970259607564) (lf 1695883)) (node (lf 16040452263) (lf 17046683659) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 1144008871808237612) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 14227767372) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10256632915856606773254) (lf 954848892238331932) (lf 6125057710773940551712) (lf 10256632915856606773254)) (node (lf 17114325151) (lf 981901273039798296) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 109955995058228) (lf 14832853205) (lf 14832853205)) (node (lf 2105581) (lf 9371999951612480929882) (lf 2105581) (lf 2105581))) (node (node (lf 35736342732825) (lf 126452897726516) (lf 8560226106682844512324) (lf 35736342732825)) (node (lf 1026937276696404100) (lf 8633941003393546321948) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369789603) (lf 16643981364) (lf 15369789603) (lf 15369789603)) (node (lf 3408153) (lf 1103509465343000646) (lf 3408153) (lf 3408153)))) (node (node (node (lf 188423) (lf 3293521) (lf 107764488667204) (lf 188423)) (node (lf 129204227498147) (lf 1008926169741606923) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 1117002666804314152) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176133265261412394) (lf 9150566950839874437184) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10805715085) (lf 3383707) (lf 1044936278015803404) (lf 10805715085)) (node (lf 1466419) (lf 128649974317080) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 8633941012189639344172) (lf 2023647) (lf 2023647)) (node (lf 2007267) (lf 1053967664244621388) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 116557292929064) (lf 828753601907441700) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 15301640216) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025195727) (lf 12885426228) (lf 123710025195727) (lf 123710025195727)) (node (lf 140204310388959) (lf 128658162139236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 864779649745649808) (lf 116557292929078) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 8412670146501176623132) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 13422362678) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244321) (lf 693635715602530324) (lf 3244321) (lf 3244321)))) (node (node (node (lf 352267) (lf 3244383) (lf 909835985507401798) (lf 352267)) (node (lf 97318390292621) (lf 1053965465221333003) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1117009263874179112) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941613) (lf 1026930672914759752) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 109960223064088) (lf 7674593213570546450452) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 125351036878872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475966664) (lf 1144008871808434220) (lf 136354475966664) (lf 136354475966664)) (node (lf 2007253) (lf 9150566961834990714964) (lf 2007253) (lf 2007253))) (node (node (lf 121506572230797) (lf 94567060308012) (lf 936849888703545382) (lf 121506572230797)) (node (lf 15235326147) (lf 954848888546983964) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 622644) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162371) (lf 134700107628564) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 981890277923356683) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 9371972895929856196636) (lf 13490495625) (lf 13490495625)) (node (lf 108203214782563847118798886) (lf 1053958868151468086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506477) (lf 101165137199126) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 1044917586049695766) (lf 90117)) (node (lf 1351717) (lf 954873081225707592) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 139648446742556) (lf 15638012041) (lf 15638012041)) (node (lf 135805726957799) (lf 1026940568519524406) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1663115) (lf 3408225) (lf 936859782294929482) (lf 1663115)) (node (lf 130304007577765) (lf 1117015860944044043) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 1144034160575987752) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693613) (lf 8265096218100487585864) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 116553869885451) (lf 882806691967041556) (lf 14161207443)) (node (lf 16644571321) (lf 5100716056) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 8634031084182186917932) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800679) (lf 9150593983432754987092) (lf 8523800679) (lf 8523800679))) (node (node (lf 990879889489084564) (lf 1008900880973791243) (lf 8560226090190170095654) (lf 990879889489084564)) (node (lf 15235375299) (lf 1116978477548240924) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 1026937269984591924) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293443) (lf 1103463281961631756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3440961) (lf 792723703497883684) (lf 1335431)) (node (lf 125355869642884) (lf 116557292929100) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 116553870114856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 57731273498697) (lf 15704342582) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 3441003) (lf 7305577262904345001996) (lf 385035)) (node (lf 4228243495) (lf 1117019159478976519) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 17046683688) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 128656283091016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85771907383428) (lf 139646432641035) (lf 828753601236353050) (lf 85771907383428)) (node (lf 69823350956063) (lf 1053952271081603096) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321755) (lf 8634103141776224976940) (lf 6510321755) (lf 6510321755)) (node (lf 17249018041) (lf 8634085152666482901082) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805829783) (lf 109960491499572) (lf 1044943977549987910) (lf 10805829783)) (node (lf 125907571876035) (lf 10469408796) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1144037459110920244) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 909817292937314340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 1044926382142717990) (lf 9463472261)) (node (lf 57727112241189) (lf 981901273039798283) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465227) (lf 442408) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 1026926274868248640) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695903) (lf 3539321) (lf 828753600296828940) (lf 1695903)) (node (lf 35737416605713) (lf 85765396856856) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509764628) (lf 1008900880973873196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974947) (lf 1035947767908483148) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 10469212171) (lf 8560036935707285307424) (lf 1269787)) (node (lf 175926223028256) (lf 1117009263874179096) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 125351036895284) (lf 1826911) (lf 1826911)) (node (lf 140753864851676) (lf 125359358771296) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 53330676293657) (lf 425995) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736542807803314182) (lf 8633977032190565351452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15772442787) (lf 981890277923356726) (lf 15772442787) (lf 15772442787)) (node (lf 3244315) (lf 720652915320291340) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3424597) (lf 127555697967208) (lf 1368199)) (node (lf 1417261) (lf 14630469643) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 125351037075496) (lf 16040714443) (lf 16040714443)) (node (lf 130307900334283) (lf 8634103152771341254720) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14026940553) (lf 9060139019) (lf 8781559983183671934988) (lf 14026940553)) (node (lf 1466515) (lf 94563100622872) (lf 1466515) (lf 1466515)) (node (lf 1108007568218308758) (lf 8633977040986658373676) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023603) (lf 1117019159478976588) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 123151745089547) (lf 7674638258362913259556) (lf 18143888187405)) (node (lf 1153027619828400288) (lf 1117021358502264856) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 140202833862815) (lf 1026930672914726964) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153061708850118846) (lf 9372063007504822370404) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1008911880453062800) (lf 123154362794038) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1477224663142154308) (lf 119857237147676) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9003074085041039229124) (lf 123151745384502) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 101165002981396) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 891797397742075930) (lf 548875)) (node (lf 55528357437477) (lf 1026930675263766600) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 94563100622888) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608413863) (lf 1144034160575987766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 1044957168468295774) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 1035953267949748324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123159329751184) (lf 1117015860944044072) (lf 123159329751184) (lf 123159329751184)) (node (lf 15906676909) (lf 8412697192288196706376) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 123154362794008) (lf 999900282278887444) (lf 1220629)) (node (lf 12819259563) (lf 128649974431768) (lf 12819259563) (lf 12819259563)) (node (lf 104576584825608357357895706) (lf 8265123224305089069100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130791) (lf 125358553464916) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 1053936877918584839) (lf 1044936280029069354) (lf 1302559)) (node (lf 46734412128323) (lf 8264916049926136627228) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321425) (lf 1117009263874179124) (lf 15101321425) (lf 15101321425)) (node (lf 3449251) (lf 909804098797781004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3178821) (lf 936838891574001700) (lf 1597579)) (node (lf 56628540203047) (lf 119856096297036) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 128649974415400) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273269289) (lf 17046683702) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187979) (lf 3342703) (lf 8559955859918876213260) (lf 1187979)) (node (lf 11879702695) (lf 15704612970) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 954857684640104492) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 139651399532616) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954848892909928580) (lf 85771235524636) (lf 7453277323980437848090) (lf 954848892909928580)) (node (lf 11732696719620923834398) (lf 119852807847960) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321749) (lf 126455380754476) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 8634103167064992415834) (lf 1007723) (lf 1007723))) (node (node (lf 12819095707) (lf 116553870114827) (lf 999913478834339920) (lf 12819095707)) (node (lf 125907571875973) (lf 85767007682588) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 1117018059967332404) (lf 6913024067) (lf 6913024067)) (node (lf 3195157) (lf 1103509463195516966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 882798994580340778) (lf 10000375941)) (node (lf 1333122667527872550) (lf 1035944471588290644) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 5302214727) (lf 12885426216) (lf 5302214727) (lf 5302214727)) (node (lf 136355080077512) (lf 1144019866924712000) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 2214731789) (lf 3391869) (lf 7674611223571009454092) (lf 2214731789)) (node (lf 11215908654132681310224) (lf 1053928081825431576) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832803989) (lf 1116987273641377836) (lf 14832803989) (lf 14832803989)) (node (lf 1007699) (lf 1144034160575987788) (lf 1007699) (lf 1007699))) (node (node (lf 10671595675) (lf 9060122664) (lf 855785095008075808) (lf 10671595675)) (node (lf 141300197744825) (lf 1117012562409111576) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701855) (lf 139646432886836) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902529086) (lf 9150639026026098540640) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87046201075363972919820304) (lf 139646432870411) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 1008892084881031196) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 1116998268757737526) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 792710509358350348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900799099506311300) (lf 3359067) (lf 999903580008464446) (lf 900799099506311300)) (node (lf 26941055082509) (lf 1117012562409111563) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 139646433067048) (lf 1712209) (lf 1712209)) (node (lf 131407411765419) (lf 128655746220096) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7674638256168252833928) (lf 85763786211339) (lf 7674539170375017906196) (lf 7674638256168252833928)) (node (lf 11363716796102272647188) (lf 1026915279751708696) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843401) (lf 954857684640301100) (lf 1843401) (lf 1843401)) (node (lf 1108019663920054450) (lf 16643981388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478164980977407000588) (lf 327687) (lf 828755801064947750) (lf 10478164980977407000588)) (node (lf 5570601027) (lf 1144050653250650136) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612367) (lf 1144024264971190324) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249067257) (lf 139653681234026) (lf 17249067257) (lf 17249067257))) (node (node (lf 2886000675) (lf 126452897726518) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 8634085118581622439964) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 622646) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457321) (lf 936830095480979476) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 101165808287776) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 13422878792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 1026915279751708712) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266394310) (lf 1144037459110920246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95118293082253) (lf 3506533) (lf 5903624713299868942348) (lf 95118293082253)) (node (lf 1433647) (lf 15301959780) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 15301640232) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833839) (lf 8634085142770878251080) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 126452897726488) (lf 828750302432985110) (lf 29139004497941)) (node (lf 12752142506) (lf 1008911876090232856) (lf 12752142506) (lf 12752142506)) (node (lf 122610245001371) (lf 9150566939844758159404) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023655) (lf 9371981933915436531796) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 11543085067) (lf 1044936280431722544) (lf 6375612447)) (node (lf 55530505183301) (lf 864776894657495068) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490593) (lf 1035947767908483124) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178765) (lf 101165002874900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 792724803009511462) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 125353654517836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 105557411676200) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 8043681241621995257920) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695889) (lf 3424627) (lf 828747003226963980) (lf 1695889)) (node (lf 12819226795) (lf 16644104312) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 1053936877918650412) (lf 51132995625029) (lf 51132995625029)) (node (lf 1076488969238724782) (lf 1026937269984591948) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 30238650343447) (lf 85767007469579) (lf 7674701303260138422298) (lf 30238650343447)) (node (lf 140200686117039) (lf 622616) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820701) (lf 9371999926323713490988) (lf 6241820701) (lf 6241820701)) (node (lf 893021) (lf 126458467762266) (lf 893021) (lf 893021))) (node (node (lf 14966841503) (lf 123154362794036) (lf 1071984267011932264) (lf 14966841503)) (node (lf 1026930679425286276) (lf 1116978477548355612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504023779) (lf 15704342580) (lf 15504023779) (lf 15504023779)) (node (lf 3277079) (lf 127555697860712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 936845488643768368) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1117009264881107028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 981894675969933352) (lf 7449731143) (lf 7449731143)) (node (lf 61030076604459) (lf 8412697187890150195264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 3506557) (lf 891813890684928012) (lf 5436088337)) (node (lf 97318457409680) (lf 105557411561496) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728711) (lf 7822284272944942678060) (lf 1728711) (lf 1728711)) (node (lf 679987) (lf 15033172044) (lf 679987) (lf 679987))) (node (node (lf 14698127515) (lf 109960223064104) (lf 936849888300892192) (lf 14698127515)) (node (lf 106115288670369) (lf 1117015860944044056) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913288357932668928030) (lf 981890277923356724) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304358887647) (lf 9372063005305799114848) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863938193) (lf 109960491499574) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 1116978477548535836) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 1008916274136809526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 936825697434468364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3490139) (lf 936856483760046148) (lf 1138699)) (node (lf 11068532857727317475340) (lf 1026943867054456843) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388905489) (lf 1035944469373550632) (lf 44535388905489) (lf 44535388905489)) (node (lf 1071986469458493610) (lf 954873077803089992) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570207763) (lf 9060122648) (lf 7674566191972782178324) (lf 5570207763)) (node (lf 65424633159703) (lf 5100699672) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 1053936877918847020) (lf 16711950549) (lf 16711950549)) (node (lf 958517) (lf 8412697198885266473044) (lf 958517) (lf 958517))) (node (node (lf 121506840682651) (lf 94561490010123) (lf 882806693175001126) (lf 121506840682651)) (node (lf 13356277955) (lf 864776894657396764) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 125351037075508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249018049) (lf 134705744666728) (lf 17249018049) (lf 17249018049))) (node (node (lf 11476967587) (lf 136348502523958) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 8634103132980131954716) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731273252903) (lf 1008922871206674486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391789) (lf 738672811387944982) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 999887087334047776) (lf 1335429)) (node (lf 125355869642914) (lf 1117002667811340360) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 1144008871808172072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870068535266164902) (lf 1144039658134208566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3309929) (lf 6493920523659648335884) (lf 774698310208405636)) (node (lf 7449485359) (lf 1053968765970890854) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 1144040757645852712) (lf 6107586579) (lf 6107586579)) (node (lf 69826438291503) (lf 8634103157169387765832) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801122309) (lf 196619) (lf 828750302701420570) (lf 46732801122309)) (node (lf 1564735) (lf 109956263641112) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 123156845821996) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 206716307161204) (lf 136353669906516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 4228112407) (lf 3624304651) (lf 936856486981271620) (lf 4228112407)) (node (lf 46734412128261) (lf 981870486713958428) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821409) (lf 1144034160575987764) (lf 17248821409) (lf 17248821409)) (node (lf 3293453) (lf 101165808181280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 891803994811842598) (lf 4630618117)) (node (lf 126455045701766) (lf 1138764) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 123151745204264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835916005) (lf 9150485886046581620800) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 3424633) (lf 828750301761896460) (lf 1302663)) (node (lf 16040583343) (lf 17046790270) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 900814488306368556) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 1117009263874179148) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 981870486713761803) (lf 6493992592248802672672) (lf 10671546515)) (node (lf 1144019871287591070) (lf 1026937269984591896) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832853149) (lf 5100716084) (lf 14832853149) (lf 14832853149)) (node (lf 2105565) (lf 136354072559706) (lf 2105565) (lf 2105565))) (node (node (lf 53328528777241) (lf 128649974415367) (lf 8560289157077627813956) (lf 53328528777241)) (node (lf 1630279) (lf 105563585773596) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 17046683700) (lf 15772475619) (lf 15772475619)) (node (lf 3490073) (lf 1044949471014486096) (lf 3490073) (lf 3490073)))) (node (node (node (lf 319495) (lf 3342673) (lf 108864000294982) (lf 319495)) (node (lf 15772000427) (lf 1008926172627337306) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 1144024264971190312) (lf 14966989007) (lf 14966989007)) (node (lf 109412288167125515646877738) (lf 8412724209487914467392) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 3408255) (lf 7453340366678639755276) (lf 11879456909)) (node (lf 3691421747) (lf 327704) (lf 3691421747) (lf 3691421747)) (node (lf 1826967) (lf 900814488574951468) (lf 1826967) (lf 1826967)) (node (lf 2007251) (lf 15301640268) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 116553870016523) (lf 828755800930730020) (lf 1286173)) (node (lf 869299194036617376) (lf 1117018059967332376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862875) (lf 109956263641140) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204310388927) (lf 9150639028225121796196) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1008894837821505680) (lf 116553870131211) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259987013) (lf 8486457122796149047324) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132933) (lf 1117002666804314166) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277089) (lf 720657313366802452) (lf 3277089) (lf 3277089)))) (node (node (node (lf 614411) (lf 3277151) (lf 936857583271673926) (lf 614411)) (node (lf 130304007577771) (lf 15033491552) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 1144030862041055272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7315742821) (lf 1053952271081635912) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013707411) (lf 109960491499544) (lf 8191102047635353419796) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 126450682724376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 8043735273822407524396) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 9371927890719907987540) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 94563100622859) (lf 999900283486847014) (lf 88521223348365)) (node (lf 13624729795) (lf 981870486713860124) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 136347495530548) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195139) (lf 81372988268564) (lf 3195139) (lf 3195139))) (node (node (lf 12013854883) (lf 12886007872) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 126454307012636) (lf 128106595131529) (lf 128106595131529)) (node (lf 108203214755541699262988326) (lf 14227767350) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522861) (lf 882787999464062998) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 747682209665957914) (lf 548869)) (node (lf 29140078338083) (lf 954873081494143048) (lf 29140078338083) (lf 29140078338083)) (node (lf 8560226109437932765320) (lf 94561490010152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407277777095) (lf 1053962166686400566) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3440993) (lf 1044946173352017994) (lf 1155085)) (node (lf 130304007577741) (lf 1144037459715145824) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751240) (lf 1026943867054456872) (lf 123159329751240) (lf 123159329751240)) (node (lf 7315497005) (lf 8634031099575349706824) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 116557561364504) (lf 891813891221798932) (lf 12013756563)) (node (lf 2031801) (lf 119852807667736) (lf 2031801) (lf 2031801)) (node (lf 50033349713947) (lf 116559775957036) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800631) (lf 9371954912317672259668) (lf 8523800631) (lf 8523800631))) (node (node (lf 990879889489084556) (lf 1026915279751708679) (lf 8781587019075087368230) (lf 990879889489084556)) (node (lf 8338874188302428700867) (lf 1144000075715117084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323032608) (lf 1035944469373550644) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3318163) (lf 666609718919331852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3506497) (lf 101166076723236) (lf 1597575)) (node (lf 1368103) (lf 116553870311435) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 119852807651368) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498665) (lf 1117021358502264886) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 3457387) (lf 7453151215494289850380) (lf 647199)) (node (lf 7449468967) (lf 1117019160485757030) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 94561624293420) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 9150639012831959007304) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848892909928580) (lf 774704907143184412) (lf 7453232287984164061210) (lf 954848892909928580)) (node (lf 69823216672815) (lf 13422362648) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 125355869110316) (lf 6241869909) (lf 6241869909)) (node (lf 16712016057) (lf 123159932829786) (lf 16712016057) (lf 16712016057))) (node (node (lf 12819112095) (lf 9060319284) (lf 1071965575314260038) (lf 12819112095)) (node (lf 125908377182403) (lf 1116978477548339228) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 1035953265466703924) (lf 6778806339) (lf 6778806339)) (node (lf 3260687) (lf 1103509463061299236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 1071947979906990118) (lf 10000343173)) (node (lf 57727649128487) (lf 1008922871206674443) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465223) (lf 139646432886824) (lf 5436465223) (lf 5436465223)) (node (lf 136355080093924) (lf 1035933474257207360) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 3187075) (lf 7453232280287582666764) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 900805692213133336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916693) (lf 1026915279751790636) (lf 14295916693) (lf 14295916693)) (node (lf 974931) (lf 1053962166686400588) (lf 974931) (lf 974931))) (node (node (lf 10404098780955983101962) (lf 10470121500) (lf 7453250305681208459296) (lf 10404098780955983101962)) (node (lf 175926222913568) (lf 1026940568519524376) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701915) (lf 126450682740788) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 126458870415456) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293649) (lf 1138740) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106405347334) (lf 109961632350236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876069) (lf 1026926274868150326) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 738667313829806092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3473749) (lf 130854232850542) (lf 1630343)) (node (lf 26941055131685) (lf 14630871130) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 128649974612008) (lf 14966972615) (lf 14966972615)) (node (lf 130307900137643) (lf 125357211287616) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879587985) (lf 109960223064075) (lf 8560226075896518934540) (lf 11879587985)) (node (lf 29140480991253) (lf 954857684640038936) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843413) (lf 109962706092076) (lf 1843413) (lf 1843413)) (node (lf 1859795) (lf 1144040757645852748) (lf 1859795) (lf 1859795))) (node (node (lf 85837127537679366701088780) (lf 125353386082344) (lf 936849888569327652) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 1144042956669141016) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 1053952271081603124) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 136354877866086) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1335331) (lf 123151745204235) (lf 1335331) (lf 1335331)) (node (lf 1477237857751474244) (lf 9150566931048665137180) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9003074085041039229092) (lf 125351037075510) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 855765302188163092) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 738678308946083872) (lf 286739)) (node (lf 55528894308389) (lf 1035937874518523976) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 954857684640038952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 1026943867054456886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 1071984263790706792) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 1053967664244621323) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322158224) (lf 1144037459110920232) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 130307833233580) (lf 8634058121173113978952) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46730922074131) (lf 123151744958475) (lf 1044936278552674324) (lf 46730922074131)) (node (lf 12819259547) (lf 442392) (lf 12819259547) (lf 12819259547)) (node (lf 104576584816600607743361050) (lf 8412697176895033917484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2040055) (lf 9150611997831264501844) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 1053936877918584843) (lf 7674755355251759988778) (lf 2214846491)) (node (lf 55530505150531) (lf 8412490002516081475612) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248821471) (lf 1144030862041055284) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 1103509461450686476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3195205) (lf 999889286357303332) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 123151745384459) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 426024) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500738633) (lf 1144050653250650166) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 3482023) (lf 8781316788803793485836) (lf 1187975)) (node (lf 12819243183) (lf 1117021359777448042) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 981879282806980652) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 9372062992111659581512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558702747780) (lf 85765531074571) (lf 882806692369694746) (lf 116558702747780)) (node (lf 12953575599) (lf 125351037075480) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 9371981911925203976236) (lf 6510321741) (lf 6510321741)) (node (lf 1007707) (lf 125358956118106) (lf 1007707) (lf 1007707))) (node (node (lf 14966579355) (lf 116557561364532) (lf 1044949475108126800) (lf 14966579355)) (node (lf 125908377182341) (lf 1008892084880850972) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024035) (lf 1144039658134208564) (lf 6913024035) (lf 6913024035)) (node (lf 3277077) (lf 134702523875376) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 891806193835098154) (lf 11074117765)) (node (lf 1333122667527872548) (lf 1053958868151468043) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 6375989323) (lf 1116998268757737512) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 8043735284817523802176) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 3416479) (lf 8191120057635816423436) (lf 3288473613)) (node (lf 106114751783085) (lf 10469212184) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295802005) (lf 1144008871808253996) (lf 14295802005) (lf 14295802005)) (node (lf 1007667) (lf 1026943867054456908) (lf 1007667) (lf 1007667))) (node (node (lf 120407194837147) (lf 3489988619) (lf 882806692772347936) (lf 120407194837147)) (node (lf 106115691323553) (lf 1026943867054456856) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451407) (lf 900825483422728244) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 9371999954911015813216) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910173) (lf 109955995058183) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 1026906483658948636) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280644) (lf 1144019866924613686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440925) (lf 882782501905924108) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109960357789828) (lf 3391835) (lf 1044939576282251326) (lf 109960357789828)) (node (lf 59926672416805) (lf 1144034161180262490) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 981901273039798312) (lf 53331750412365) (lf 53331750412365)) (node (lf 129207851638955) (lf 9150639008433912496192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 85771235328024) (lf 6125039689778361270292) (lf 1204243)) (node (lf 1387172460461588500) (lf 1053936877918584856) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2040033) (lf 981879282807177260) (lf 2040033) (lf 2040033)) (node (lf 991349) (lf 17046683724) (lf 991349) (lf 991349))) (node (node (lf 10478164982626875768844) (lf 1105960) (lf 828759099599880230) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 774704900767809564) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 116553870311476) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249067233) (lf 9372063010803357253738) (lf 17249067233) (lf 17249067233))) (node (node (lf 3422871587) (lf 1105974) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614601) (lf 123155772080156) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 136347495530550) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 999880490264281108) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 882793497022201888) (lf 1106053)) (node (lf 125905692565667) (lf 13422362635) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509461699) (lf 1053936877918584872) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394278) (lf 1035953265466703926) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293049477) (lf 3539301) (lf 6051198665889813790732) (lf 95118293049477)) (node (lf 3288719403) (lf 1117018060974129252) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1117018059967332392) (lf 5704933443) (lf 5704933443)) (node (lf 69826438324303) (lf 123158724870216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 128649974185995) (lf 828753600967917590) (lf 46731190542357)) (node (lf 12752142490) (lf 1026926274868150296) (lf 12752142490) (lf 12752142490)) (node (lf 120410684874907) (lf 9371927868729675431980) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 128657088397396) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1116987274916986924) (lf 8560226095687728234544) (lf 2080595991)) (node (lf 42336097181701) (lf 900805692213329948) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305041) (lf 1053962166686400564) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 936831194120192022) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3227975) (lf 101166210940966) (lf 1089541)) (node (lf 127005338427555) (lf 128652189450316) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928551661581) (lf 5100716072) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757368004680) (lf 8412616123096857378880) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1302667) (lf 3252619) (lf 7453178237092054122508) (lf 1302667)) (node (lf 16040452267) (lf 16643981323) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 11543150636) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144045712696787118) (lf 1035944469373550668) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84022336846697872777953286) (lf 954848891969896476) (lf 8560172040397571784730) (lf 84022336846697872777953286)) (node (lf 140200686117023) (lf 136347495530520) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 136350985551916) (lf 6241755165) (lf 6241755165)) (node (lf 1711434936395595868) (lf 128657491050586) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1318945) (lf 123154631229492) (lf 7674755369545411149892) (lf 1318945)) (node (lf 8412670170696942895236) (lf 7379562406379015110684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 1117021358502264884) (lf 15772459235) (lf 15772459235)) (node (lf 3293463) (lf 936853184352747582) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1044931879700856880) (lf 13221798021)) (node (lf 11745468587) (lf 1144030862645379156) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 1026930672914726952) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 8634058116775067467840) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436219409) (lf 3539325) (lf 909828289194442764) (lf 5436219409)) (node (lf 105564995960976) (lf 116553870016536) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728663) (lf 8043645201829859950636) (lf 1728663) (lf 1728663)) (node (lf 111830139851395718072385586) (lf 1117015860944044108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698143899) (lf 109955994943499) (lf 999900283084193824) (lf 14698143899)) (node (lf 141300197695665) (lf 1144037459110920216) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357382577569822) (lf 1026926274868150324) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 141304358887615) (lf 126459138850916) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454621) (lf 5100716039) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 8043735265026314502172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304034852) (lf 1026930672914726966) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178785) (lf 1044912088491556876) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3539291) (lf 1044942874817134660) (lf 106507)) (node (lf 11068532859376786243596) (lf 1035951068658057312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395921) (lf 1053958868151468072) (lf 53331750395921) (lf 53331750395921)) (node (lf 1062978719843958954) (lf 981894675969966152) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812127763) (lf 9328558104) (lf 828752501322055700) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 119852807651352) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711852233) (lf 11543347244) (lf 16711852233) (lf 16711852233)) (node (lf 2040053) (lf 8634058127770183745620) (lf 2040053) (lf 2040053))) (node (node (lf 86322065875085) (lf 94561624227851) (lf 891813892429758502) (lf 86322065875085)) (node (lf 13624713411) (lf 900805692213231644) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 126450682921012) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 76974941757452) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013838499) (lf 900825487650652224) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 125354795368476) (lf 114912455598217) (lf 114912455598217)) (node (lf 56631493189671) (lf 1026937269984591926) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440941) (lf 747680010642702358) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1044923083607834656) (lf 1597573)) (node (lf 1026915284114751620) (lf 1117002666804314123) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 3624304680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076870067985174806694) (lf 1053968763756265526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 774704907278172292) (lf 3342697) (lf 828743704692031500) (lf 774704907278172292)) (node (lf 3154468903) (lf 15436144742) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 15704342568) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 13503516619794991923246) (lf 125357748158536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980732527781374738436) (lf 1138712) (lf 7674566195271317061658) (lf 83418980732527781374738436)) (node (lf 35738356211759) (lf 954873077803057176) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 9150593961442522431532) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 206716307144808) (lf 139652204838996) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 6375596055) (lf 105557411659787) (lf 999906881764573252) (lf 6375596055)) (node (lf 55531042021381) (lf 1008892084880834588) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005126304) (lf 1026943867054456884) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326221) (lf 1103509462792863776) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 909818393321357350) (lf 2483200005)) (node (lf 126455515504774) (lf 136348502523980) (lf 126455515504774) (lf 126455515504774)) (node (lf 100344827939107644646129676) (lf 125351036895272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608659657) (lf 954868679756578880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433735) (lf 3449251) (lf 7453205258689818394636) (lf 1433735)) (node (lf 1450033) (lf 1144050653854679160) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 94563100704812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958563) (lf 1144030862041055308) (lf 958563) (lf 958563))) (node (node (lf 86871553228934) (lf 1008892084880637963) (lf 8560027928508030550048) (lf 86871553228934)) (node (lf 1581121) (lf 1035944469373550616) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 116553870131252) (lf 15101305045) (lf 15101305045)) (node (lf 2007277) (lf 139652607492186) (lf 2007277) (lf 2007277))) (node (node (lf 35736342732817) (lf 128649974415371) (lf 8560226107782356140102) (lf 35736342732817)) (node (lf 56630151028807) (lf 900805692481929244) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 1144050653250650164) (lf 15504007363) (lf 15504007363)) (node (lf 3522841) (lf 1103509466953613406) (lf 3522841) (lf 3522841)))) (node (node (node (lf 581639) (lf 3277139) (lf 111063023550538) (lf 581639)) (node (lf 15772016811) (lf 1026940568519524363) (lf 15772016811) (lf 15772016811)) (node (lf 16040730831) (lf 116553870311464) (lf 16040730831) (lf 16040730831)) (node (lf 131407546245347) (lf 8634085138372831739968) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940557) (lf 3441023) (lf 7453376395475658784780) (lf 14026940557)) (node (lf 3557187603) (lf 94561490010136) (lf 3557187603) (lf 3557187603)) (node (lf 2023623) (lf 8043681230626878980140) (lf 2023623) (lf 2023623)) (node (lf 2007219) (lf 1117018059967332428) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236565) (lf 116557561364520) (lf 7453250307880231714852) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 1144039658134208536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195679) (lf 954873077803057204) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204310257855) (lf 9371999957110039068772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1008911880453079196) (lf 116557561364534) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874311) (lf 8634031075386093895708) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132901) (lf 1144024264971190326) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 738671711876317204) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155211) (lf 3318163) (lf 999907978054975558) (lf 1155211)) (node (lf 95119232770189) (lf 15033171979) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1008926169741606952) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315742797) (lf 13422395464) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 9060319256) (lf 8560036929110215540756) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 128649974415384) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398278219) (lf 8265096202707324796972) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523817079) (lf 8412724220483030745172) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506840682645) (lf 954857684640038923) (lf 1044936279760633894) (lf 121506840682645)) (node (lf 14161600707) (lf 1008892084880736284) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348688) (lf 139646433067060) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 134700912934944) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 12885426187) (lf 15235080355) (lf 15235080355)) (node (lf 15638077641) (lf 128653330300956) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 1117009263874179126) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178801) (lf 891795198718820374) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155659) (lf 3375413) (lf 792718205939744794) (lf 155659)) (node (lf 55528894275619) (lf 981894675969933323) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 94561624227880) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 14630469686) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217707533) (lf 3490145) (lf 1044949471886901328) (lf 42334217707533)) (node (lf 130303739076749) (lf 1144037459110920203) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 1053965465221333032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906726117) (lf 116561655005256) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161240211) (lf 119855827861528) (lf 909828289731313684) (lf 14161240211)) (node (lf 16644571321) (lf 123151745204248) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 9150539918246993887276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798647) (lf 8486529211176512684116) (lf 7986798647) (lf 7986798647))) (node (node (lf 990878240020267148) (lf 1026915279751708683) (lf 828759099868315690) (lf 990878240020267148)) (node (lf 1613893) (lf 774704901304713244) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 1053958868151468084) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 765688910721662988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3522881) (lf 882795696045457444) (lf 1204363)) (node (lf 30239321546787) (lf 119852807847943) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162635) (lf 123151745187880) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500755017) (lf 1144042956669141046) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 3285391) (lf 7674512144379207122956) (lf 647215)) (node (lf 7449600047) (lf 1117019160754192486) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 864785690750517292) (lf 1794259) (lf 1794259)) (node (lf 140203773485263) (lf 9371999941716876279880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558702747794) (lf 85770967089180) (lf 7453250302382673575962) (lf 116558702747794)) (node (lf 69823216672799) (lf 1117002666804314136) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241869901) (lf 9150611975841031946284) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302812360888) (lf 9150593986731289870426) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14966595743) (lf 5100699659) (lf 936859785516154954) (lf 14966595743)) (node (lf 125908377215173) (lf 1144000075715215388) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 1053967664244621364) (lf 6778806307) (lf 6778806307)) (node (lf 3293455) (lf 134702523793446) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 792727002032767018) (lf 11074084997)) (node (lf 57727649128485) (lf 1026937269984591879) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 954868679756480552) (lf 6376005711) (lf 6376005711)) (node (lf 1117020816129425608) (lf 12885524544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 828755799320117260) (lf 7600842271574581133446)) (node (lf 11215841098488869093392) (lf 1026906483658555416) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 1053936877918666796) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 14630469708) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 1116978478555529244) (lf 828759099197227040) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1053962166686400536) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034719) (lf 128649974431796) (lf 53332690034719) (lf 53332690034719)) (node (lf 69826438225983) (lf 9150621011627589025888) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87045020344130017658339344) (lf 136348502523956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736546106338197510) (lf 9150485866255372320796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930162520133) (lf 1053947873035026486) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326235) (lf 747674513084563468) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79174032212100) (lf 3490133) (lf 891817188951375934) (lf 79174032212100)) (node (lf 26941055131661) (lf 1117012562409111559) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 622632) (lf 16040714439) (lf 16040714439)) (node (lf 131407411962059) (lf 9371972915721065496640) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027071633) (lf 123154362793995) (lf 5903633724897170210836) (lf 14027071633)) (node (lf 1387172460461703204) (lf 981879282806915096) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1745097) (lf 9150485875051465343020) (lf 1745097) (lf 1745097)) (node (lf 1859763) (lf 15704342604) (lf 1859763) (lf 1859763))) (node (node (lf 10478164982626875818004) (lf 126452897726504) (lf 1044936279626416164) (lf 10478164982626875818004)) (node (lf 4765294659) (lf 16643981336) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 13422362676) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708313116862) (lf 139653412798566) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2617548835) (lf 125353386082358) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8412724189696705167388) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 126450682921014) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 882786899952435220) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 747685508200841248) (lf 548883)) (node (lf 55528894341157) (lf 1035937874786959432) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 981879282806915112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 15033172022) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 5534689831825006821388) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 15301640199) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329702032) (lf 1035953265466703912) (lf 123159329702032) (lf 123159329702032)) (node (lf 1957999) (lf 119860189937736) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 125351036649479) (lf 8191246162823429537812) (lf 29139004465171)) (node (lf 12819194011) (lf 136347495350296) (lf 12819194011) (lf 12819194011)) (node (lf 122610379350219) (lf 8634058105779951190060) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114783975) (lf 9371972926716181774420) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 1053936880133685292) (lf 8191264189316566958122) (lf 2214846487)) (node (lf 55531042021443) (lf 94568469331996) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321377) (lf 1008926169741606964) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 720657312494387220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1044925282631090212) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 123154631229516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 136347495333928) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500738601) (lf 900825483691229248) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 3359091) (lf 7453160222693544607756) (lf 1302673)) (node (lf 16040468655) (lf 1144042956669141003) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1008900880973856812) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983758) (lf 981901273039798348) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 864776894657298443) (lf 936849887898239002) (lf 1237015)) (node (lf 12953575583) (lf 126450682920984) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 128654404042796) (lf 6510321693) (lf 6510321693)) (node (lf 1007725) (lf 9150612001129799385178) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 119855827861556) (lf 1071971072872398928) (lf 12819095703)) (node (lf 1026937276696404162) (lf 1026906483658768412) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7181459523) (lf 15435874356) (lf 7181459523) (lf 7181459523)) (node (lf 3211543) (lf 114361558327376) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 101166882029616) (lf 13221601413)) (node (lf 1400875) (lf 14228185172) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 109956263641128) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084363) (lf 8412670166292385923136) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 5435957261) (lf 3441021) (lf 828759097855049740) (lf 5435957261)) (node (lf 106114751766673) (lf 1116978477548142616) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 7379562415175108132908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 1035951066443415628) (lf 811091) (lf 811091))) (node (node (lf 10537361555) (lf 9328558120) (lf 891813892027105312) (lf 10537361555)) (node (lf 141300197744817) (lf 1053965465221333016) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364451359) (lf 105558217064500) (lf 69825364451359) (lf 69825364451359)) (node (lf 14093884496544365527102) (lf 136354475212896) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954589) (lf 109960223064118) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893165251) (lf 1035913683047907356) (lf 13893165251) (lf 13893165251)) (node (lf 107598678076773038304280612) (lf 109956263641142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473693) (lf 891789701160681484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 109960827576454) (lf 3440987) (lf 891820487486259268) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 1144034160575987723) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412361) (lf 1008922871206674472) (lf 53331750412361) (lf 53331750412361)) (node (lf 1071986469458690250) (lf 136352327729216) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1543675923) (lf 9060024344) (lf 828750302298767380) (lf 1543675923)) (node (lf 30239992635415) (lf 11543085080) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 1008900880974053420) (lf 2040009) (lf 2040009)) (node (lf 958565) (lf 1144050653250650188) (lf 958565) (lf 958565))) (node (node (lf 88521223397525) (lf 327691) (lf 7674638259462424887334) (lf 88521223397525)) (node (lf 5570617411) (lf 85765396955164) (lf 5570617411) (lf 5570617411)) (node (lf 17114587343) (lf 119852807847988) (lf 17114587343) (lf 17114587343)) (node (lf 17249067201) (lf 139654620758136) (lf 17249067201) (lf 17249067201))) (node (node (lf 6644097059) (lf 442379) (lf 6644097059) (lf 6644097059)) (node (lf 15638012103) (lf 9150593952646429409308) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616135) (lf 139646433067062) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309867) (lf 1044916486538067988) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 891800696276959264) (lf 1138821)) (node (lf 125905692565637) (lf 13422911560) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314800843) (lf 11543085096) (lf 129207314800843) (lf 129207314800843)) (node (lf 8781695141208057757862) (lf 1053967664244621366) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6346382602072256233604) (lf 3424615) (lf 6124985642184786214924) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 1117018061242564708) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1144039658134208552) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324271) (lf 9150593976835685220424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801155093) (lf 128652189450264) (lf 855785094336987158) (lf 46732801155093)) (node (lf 12752076954) (lf 1053947873035026456) (lf 12752076954) (lf 12752076954)) (node (lf 999920078253867210) (lf 8412724198492798189612) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1693419988264583272) (lf 9150639019429028773972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228112411) (lf 1144008872412823596) (lf 936853188446388286) (lf 4228112411)) (node (lf 55531042054213) (lf 85767007666204) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821457) (lf 14630469684) (lf 17248821457) (lf 17248821457)) (node (lf 3244301) (lf 909811795379175450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 855775197792813094) (lf 1409392645)) (node (lf 95668720124038) (lf 1105996) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114947140) (lf 116553870131240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 8633977051981774651456) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433739) (lf 3375481) (lf 7674539165976971395084) (lf 1433739)) (node (lf 12819226791) (lf 16644137080) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1116987273641361452) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712428351662) (lf 1053958868151468108) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256524826167014998022) (lf 954848888546885643) (lf 7674755346455666966554) (lf 10256524826167014998022)) (node (lf 17114325167) (lf 139646433067032) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 139649520484396) (lf 15101305051) (lf 15101305051)) (node (lf 2105589) (lf 9150639022727563657306) (lf 2105589) (lf 2105589))) (node (node (lf 35736342749213) (lf 125351036878859) (lf 8560199085085080240196) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 8412580074508629049372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 1144042956669141044) (lf 15369789635) (lf 15369789635)) (node (lf 3326231) (lf 1103509464806129726) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3260753) (lf 104465953783870) (lf 1105927)) (node (lf 11611234467) (lf 1144030862041055243) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 13422362664) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176133265261609002) (lf 119859653066816) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 3359103) (lf 936849886958714892) (lf 9731940489)) (node (lf 105564995944592) (lf 123151745089560) (lf 105564995944592) (lf 105564995944592)) (node (lf 1827015) (lf 8412580083304722071596) (lf 1827015) (lf 1827015)) (node (lf 2023669) (lf 1144037459110920268) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 5100601355) (lf 1044936279357980704) (lf 14698111123)) (node (lf 141300197695649) (lf 1053967664244621336) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321435) (lf 1053947873035026484) (lf 15101321435) (lf 15101321435)) (node (lf 141304358756543) (lf 9371981942711529554020) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454609) (lf 5100716043) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 8265096193911231774748) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 1053952271081603126) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211553) (lf 675621317093015572) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3162463) (lf 1071964472581406788) (lf 221195)) (node (lf 97318390292645) (lf 1053965467167572064) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 14227767336) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071985919098699946) (lf 1008916274136842312) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 9060139032) (lf 828753600833699860) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 123151745187864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950537) (lf 1116987273641558060) (lf 16711950537) (lf 16711950537)) (node (lf 2007269) (lf 119860995244116) (lf 2007269) (lf 2007269))) (node (node (lf 121506572230805) (lf 900814488306286603) (lf 909828290939273254) (lf 121506572230805)) (node (lf 14161584323) (lf 85767007567900) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 128649974612020) (lf 53332690051105) (lf 53332690051105)) (node (lf 1157564758855778496) (lf 81372988219412) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15235063971) (lf 954868679756480523) (lf 15235063971) (lf 15235063971)) (node (lf 15638012101) (lf 9150611967044938924060) (lf 15638012101) (lf 15638012101)) (node (lf 61029808136231) (lf 1035944469373550646) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457325) (lf 792716006916489238) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 747687707224096804) (lf 1138823)) (node (lf 125355399856260) (lf 1117002668079775816) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212746) (lf 105557411659816) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1908841) (lf 15435874358) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 3359083) (lf 7010429357724455305228) (lf 139275)) (node (lf 4228243499) (lf 15435874315) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1117021358502264872) (lf 1745107) (lf 1745107)) (node (lf 13503584176538181550126) (lf 9150611991234194735176) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525670547) (lf 136348502523928) (lf 6272631660065350516762) (lf 117108525670547)) (node (lf 35738356211743) (lf 981894675969933336) (lf 35738356211743) (lf 35738356211743)) (node (lf 999919527894007962) (lf 9371954890327439704108) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712130745) (lf 9372062998708729348180) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375858207) (lf 109960223064116) (lf 1044942878038360132) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1026906483658752028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 15033172020) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 134702523777060) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 936839991085629478) (lf 4630683653)) (node (lf 1035923583015338118) (lf 139646433067019) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 126450682740776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 981890277923455040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 3473785) (lf 7674566187574735667212) (lf 1695879)) (node (lf 35737416622125) (lf 85764591550488) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308434414017740820) (lf 954857684640120876) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958547) (lf 1008926169741606988) (lf 958547) (lf 958547))) (node (node (lf 18143619768341) (lf 1026906483658555403) (lf 6494001599448057430048) (lf 18143619768341)) (node (lf 35738356162593) (lf 1053958868151468056) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 119852807667764) (lf 15101304989) (lf 15101304989)) (node (lf 2007261) (lf 9372063002007264231514) (lf 2007261) (lf 2007261))) (node (node (lf 53330676293661) (lf 128652189450292) (lf 8781587036667273412678) (lf 53330676293661)) (node (lf 12027628456416746422278) (lf 7822320292945868685340) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007331) (lf 900825483422728246) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 1103512766159634536) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3375445) (lf 114361558433872) (lf 1122439)) (node (lf 15771984035) (lf 1053962166686400523) (lf 15771984035) (lf 15771984035)) (node (lf 13893198023) (lf 119852807847976) (lf 13893198023) (lf 13893198023)) (node (lf 131407546245323) (lf 123158187999296) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715081) (lf 3506559) (lf 7674755338759085572108) (lf 10805715081)) (node (lf 3691405331) (lf 864785690750451736) (lf 3691405331) (lf 3691405331)) (node (lf 1630359) (lf 8265042159511796252716) (lf 1630359) (lf 1630359)) (node (lf 2023651) (lf 1144039658134208588) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 119852807553035) (lf 8191120070829955956772) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 15435874328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17114603743) (lf 981894675969933364) (lf 17114603743) (lf 17114603743)) (node (lf 140203773386943) (lf 136354743648356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8265006124671624773776) (lf 119855827861558) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 116558702215196) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474179749) (lf 116553870311478) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 747678911131074580) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1269899) (lf 3342687) (lf 1044943974328762438) (lf 1269899)) (node (lf 130303739125901) (lf 1117015860944044039) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 1053962166686400552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315742765) (lf 1117002666804346952) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403111059) (lf 5100470283) (lf 828759098391920660) (lf 10403111059)) (node (lf 1573049) (lf 426008) (lf 1573049) (lf 1573049)) (node (lf 51133398212635) (lf 8412670155297269645356) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147495) (lf 8634085149367948017748) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 981879282806915083) (lf 1071957877524906022) (lf 121506840682637)) (node (lf 15235342531) (lf 1026906483658653724) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348640) (lf 981901273039798324) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3252619) (lf 16443179144) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 1144019866924613643) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 9150638988642703196188) (lf 14027399305) (lf 14027399305)) (node (lf 131407277777123) (lf 1144030862041055286) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211569) (lf 936831194992607254) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p38281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca996c80d0fef22b43fb532b81b2026603e80988f4b01843d2406780c2068c033532984820b1a993c04301ae4802992c1a70b1e076a991c5732643129c28e481d90fa2072423c81f108d4b0e02392228f7f23143df47e780264b0c3f3531f851e4c7606d82d4a63700bc1db5319841a47823d2c1a3027902a605487a5114e21ec2a85317856a1ae2282c05f008e01aa27fc50509fe478a98ac4650c394c4e3d280a8a623011c901530f87e601aa986c0e908b2031a985c0e908b6031a984d29d011d019e09e801900cd4c1e15782d48f5b229c3d6530580f21dfa981c15b03b14b8e1b692e2a60311a4271527b853a49ea97fc0e925f54bf64198843918e210a97dc0810552031a20fc083083d108e0418422a5f3018c15580c6a5eb065c03b92f4a5ef02cc06282d2a5eb03d4979c2f10efd4bc62ba8552a5df02cc16a52ed90a211ea975c2bb0d694ba615a86b48f531ea405452e78e8e1552972c0af01820b4a971c65308214b862bc91f2a5334a641e2479f8f3e02a2111c223045d4b7e39283029163233445886d4a5bb0cfc16552db8af211fa40dc8a710351fbe43e87eea5b30314246482f916a20ba96bc1f3051920ee40f883aa5ab0d1c16a529da53a02a2969c04d04fa4b460f982188f431e8405452cf86a60c228f9c0a908fe47cc3cf425180f2094295bc6ed256d4b36156828aa5970b041a252c981ca0b52963c85b103e1e723cdc7ef10fa1e6a962c8bb10451e1e3c3885a97bb4b14089811717b94b1659f811915954b0e43e8782846f0aac11b47198e324b0639a88b9119a232a95fc80d0fd722b43f552bd879a138a38dc6ed0926149438d478d8f1a219a95dc48f0afd4ae62768304a56f1bf438c52b591b621b6466886c917722f445d47a78f4e02a2430c8cd10c11e263c48734a56718848f0527781b249da958c45d0d69235e46c88d724cd4abe22e80c6a55b11a42b952ab80c206bc09e5221808e48823f1c8b50fc504de02c81368eff01643bf47ff8de60b9c93287188fdb1fb43ff82c6a55301140344795918e1e52953d279058d478e36a873523c622ba3a6c7910e994a96376879124cd4a8e3f092a1918e1fb294fc1d506c54a5e02d9296a53b1e7c4628792a537033413582c6a53320ec3c3c0a90f0e1ea23d1c7a3015120d645a8834a52f07ac117529586da0f1a8ffc04723fd1ffe46387fe8f6322d43d8477f81521e8c3bf87b10271200e05487a705921e163c28802a527013410c527780fa05ec93b5291841a32d2947c2b7251b018c11b47c5914e1f123e0c8c70f8120c64628830a51702a43d1877f106a0efa944c7d503914a1e05487a30efe1ec409b528581ee04f23d9c7b3114e1f92941c7d70f57231c3d5492582be2492940c7850fcd49fe46d88a1919a228293ec2ad01b60b4a111c7e701521e143d3421b8436006c111527b83d608b293cc0a90ffa23143cf52778096025a93ac063056e07c411b406d80be01b2939c6fd0e9649c68e98716a4df00740188218a3d701248f5526d8e0649ae3a5879191ae1e44464c8c90e69206607082d280cf037c033478f8f1e2062934c1fb03fa1baa38dc4bd10ce1c6c3c6c78d1181499e37e9250a4cb22e4404c8cd10111e2e45d878b10460d02931c2bd0681495639a858124aa232a930c8870f1a20941a1525fa41200ca10ec04d04394976382874ca4b7070c1a1481391b2204a92cc57d24af218492ac8cd1105494e0df8342a4a31ca43a6480b90160d0c3c58822a49f0ba4905c7352416202a926c6ed0e35492e16d822905ed22ce45986d490c722f4431486b90d623643e452498e121d8a923c0e706c549160a087bb8f1a1eea921c0510439490642f923f91b221aa91ec6d510de22f4459523b862a0c5c1708260a4731f3491bc8bd101548d60ff82b504c148ce1588260a46315f4247c8bb117a2212242c4850166123a917c76b0e4d48b6382832105ed48ae00c802f076148a60fa81f30631489e18a8319010207cc1598260a44b0cc418a522380be0384033522180be100c036521f81f6048a8f7c37b23dd4876041845f06f6108a90dcedb1dd6188477047df8fbe23143fe52198ede1d0a90bc0b30186076a90ac0650e260f52034c05f01be01a2909c8372423229c3d9460987aa180630086090dd5483e05c80bf0065483639a888f241722f4467520983ea07dc375520788d2031a902c5450b01480e06f920180be019a43bc0df00be0fe403441e3918a21da0eec1e3015e07728ffc05f080201aa2c8c59108b612328fec2d50182077a8fdc05f01c201aa8fcc05f07f601aa8fbc0e523eb0d4c16a51f3918a21428f8c2af0d6d47be041845f083516260d381d903b61dd42c48742a3d3020c1ba91e8a3db017c22c83ed07a947ae02f80e307ea01a28f4c4570835471e39a8341119623344104789919e1e2c40588cb0f1222e48e351e78a4e1cb4205867d0a0e479639a886b23c7236446446598e5a19f42058658a3c31bb438c85cf23bf22e4446c8cd1119477639a87f7115a23428edc72d0a4e102c28651d98a4614228ebc0fd020e060a8eac4810906031a8e9c8b723a3236446b51cf8dca1b8430c8613057208da8e6c6ed0c661c728e5c6ed0e021c6a252c4a3094a00ca8e4c6ed238f1c6c36382e6847f07e4158823ea38b14b421b51c38452092238bc6ed0e2d) (ReplayFast.packedGroup 6 0x508643388caa83f1514a0ec5230afd506e33d93cea833218444685cd0d9e12eaa0bc531073210f2a0ac4a1099d504e0a98186a8232104441540f85b60c8417c540d90ba229432d540b84b60c62a04c5b50cdd501e0ea835ea80b0c6c18a54038a764ffaa00c8830af94ffe0a98518a7fb151428553fb90ce230492653f980ee01ec9df849310de4fde43184bca7eb1bf492653f3917249329f8c883110a21849f7c8bb097a4fb6362924ca7d716e42db8032a79314bc9e453e98942145a9f3c15327cb129c28c53bf8a4a4efa9f1d2c506854f860e981cf018d4f7e08c816aa7bb229442e53db86360d0a9ecc25b0ce14f5e39a86c124994f5612d8312a7a7213443853d183e609829e7c07b00f24f0a9e6c7650ec60c4c15a84690d654f2e960924ca79301dc03a93c7837e05a29e2c86f117649329e1c5a30cb54f063ba8742a77f124c28653bd8e221da29ddc05b107220d494087a3001208ba9dcc07b089e1e7a9dbc07d01b2031a3ebc0190431071e0e387d701154ed60278098a427014410f48c580b223149098138a7670a6419f8328a7631bdc10f53af8b7619ba9d6c53f0311437687185f721b94eae0218098a7530abc22e86b2a74f03fc3d253a58aca4e8e2538516a74316ec35a539f8bde1a729cec7110ec54e6e15682d2a73303848fcc04923f104d60cd82f102694e5e25385370aae145a129c29d03d6094a9cac0cf007610c4047535d8d0e4d723f6c2650fd94e4e16980c509114cbe2e1932e8c1f183430786eaa72315043a1538f81c20ffe1ff806ea71b0dfc1be86eaa7170d643a15389818a122a9c3c1290a8206129c2c89710de141a9c1c4930a0d4e06914821ea6ff1f8c116537d81c24dee201806ea6f303a416a5377888e1e7a9bad20b05d522b6456802d02454dce388876d0abe1d929b8d2ab26df0064900536d8b6a178a9b5c5230f054da63b78762a6cf0cbc063530b855a06cc98552078366481a9b2c6b70d6a4d8e2dd8674a6c30d9c1df47d78f2a1f5a9afc22f00220f029adc46926b5481e15d9206a6bb16d433a535b8ebe4d0a9acc43101194d5e19e82fea6ab0fe403653538062087a9a8c2e7101220841a0534f826e48443c0534d88b2121a143c2870e854d2e2f6864886970d2c3a1534986e60ec29a3c221268b00c41d943c38fd220ec1e152898f3e4a22976c79f25d94d0e15d86b6a68348a410c47ad8f5a1e0299fc46706e60f5299ec6f506054cee2cd8742a67317cc99bc36707814cae344828aa61f1d7c15d833aa61b00b4110479b8d120a32129c08b0f36094a984c7b1026d1fb614a81e90fda094a97ac735104e0d0a973c37906ee1baa971c1990f3d4b7615d875506754b6e3b687110abe1d82952c0df008a480294ac8cb110e15f2939c0e7090d497621b884f119547f63f291d9a42204e246cc7250c9105ee025817b2655235603a93088447016c111474d8e521d32304c0650c11234e22392da91a30a6496e48cf80f64b8a466c45525cd231e15192f4918b113494a48bd8e524a9245ac0e523f922ce032930e915f019498648ad80a20862455c72924e522a6394925c8cb71cac32d46578e56195a32ac72b0ca9142e396850a8a0f1cb428345d18dde17422e9c6ef0ba5051603b8144845b016c116408f80ea023a129c07904a5051e03b8146829301dc0a443c380ba0f0a1e0c05d0781022e03a808a881f01ec20743bf80ba0efa1e3c05d078d0f1602e83c48467016c119422f80b608ba118c05b046104e602c8138826b016409a440d80f61032046c0750119024603a809085d71bcc17542e98de60ba2176c6f305d912fe37884be89871bc426144c18de2130225ec6f109790b9e37982e6882301ec20847498e521d22286c72d0a1914263968508914f1cb48ec471d8dda1c7225dc6f109751d2e394874a8e9f1ca43a745d58dde17522e6c6ef0b99173e37785ce912f22f4459488f917a225a41ec8bd1079205e45e8816911322f4447484b919a22ba420c8cd10951fce46687f28f9723343e5477d916a1df23eec8b50fb91e7e462879e8ef323143bc4829918a2102413c829104d204641488108ff720a43fd47d390521f4a3dec8290f79221e444888690e7222443948679112219a427c889109d1f4644487d0914b22b44524899915a2262426c8ad109920fe456883e912322b444846d591b21b5244fc8d9113d207e40f88aa913b207c44e487f903e21fa42dc81f10b521f643e88a8913721f444d449d914e127243dc8a710f51f6e45387da8ef7231c3bd482d918e20b239ac8d50e69232e4698734915f232c39a485d91a21cd23c1c8cf0e691b5645786d4893b217424e40138f06004a3c0c78100251df63be80128ef71dec00947798ef2004a93dc05b24f54cc60c69330846f018c11b5235810248d2919c081246548be37a922ea66b014490f459181ce164220dc0830835027603e809c813701f404d45e58dee179220ec0830839108604184208477018c11d423980c608e211ec06304790986040826087ab01941ea413d80c204f2037c05f00dd025e03e80968bc71bdc2f145eb8dee17aa2f3c6f70bcd17a637b85e8899f1be4267406b80be01aa393c6f50e4d056603f8158a3f7011c8fd51ff81c647fa43bc04910ed08fe031823ea6671db43a1528580c24a12998c07701e205740a2532f8b82)) (q (ReplayFast.packedGroup 6 0x4a408b8fdf133e254c02f8015004608a4506952b1416087c1068fdcaa9b045c261535185b64d42544c63b13da08a454e49e793ce08a4544554b933208a44dc5549a9420b9aaa3ca4b04522762a9dc94b022e25629d0c8ef2a7623da800c6192742186a4f5c4ef200227aaa9fd53f1fc6018402f9545827e3fe2a9fc05f202547f68fe8232aa673ffc09f8feaaa5b008400a8128a0031364a9190012a5941ae343841ca0031c94a99953e93d713a427789eb2a4646aa4f5c9190e1a019403084e30dca018c392861913d6008400a812900c2017c8009547203527aeaa280bb015a019402f81e1069241f4845906b0be627aaaa3c13f1fd941ae030805f20020bc4835554580c6017c820554384824152aa0c53b02a6060a504ca0911f2070c4fa553f92a60194031805f004a005483d9087207e0f6c2f9907309d2259ca9583b4aa7b045c7f7553380ca018c02f8015004654cc10f952b20f6421c81f85f3153954ee1148912aa7302f405682d4a9e70cc41b04935926a53caa9bc53b0e8554d602f8fdaaa67017ca99902b00c6017c121903eaa67017c8435531a04a0904827552f844600441e3552d80be417aa95c06500c654a62d98618aa4f019402f905aaa4b0054011821eaa4702fc056848caa43480400d928ca76706449d9551f852e088aa8ec6e50dd20802a8dc1e72a0b0a94117535580865412422c04926a920be4178844aa33483c1ea551788ce0f52a8ac0c301660782a89c6a30b76184aa88c3750835543e934928caa1b140c0a4550b80b206743d3550989520e0c3755507853a08caa82c0d700d55266a4c869ca9fb0eb402885e8a9eb4b6c38086ff0dda157ca8384e529fa2ec49f3950129e953f637687010dfe13946fd853329eb37ac96d95050d1e1b04361867d29fa232444f94f4aa0f1a3c29085372a0a37aca7e8e06aa0b387c3508e22aa07118c333838308395406a8085270a4a3ae2a80cef729ff14c476354fd8d821b0c205867d29f721744528654a9f3229443854f7913e201aa7ad2db0d1e387c70386a1272e388c203865495f32be4a7a8ac7022e2f62a7ac11302322cea57ccaf9173e04546c154f391d2240408c88f2926b53cc4938117126953ce08a8113135153c645c888d0b9953be4358168a9db1c3c3b054eb8dfe1c5aa6fc68129bd12fe022806c87730e5c1dc84bf0d9e1b4c2e994a105d10ee64328869112220441dc54e98da20baaa73c5a30b99539636286c72925538e29f859ca9c3129c28b942709c5537e1c9862d0b9953760d29446896f1b3c25b85d2a9b71d04a6cc1850306012c04d54b98b6652e2a12c5e50bc60154a1254d790ba213421f54d58a46151428354d387460eac019531b80324c6a13ac68304160b0413a54d186420d0aa67c04f01394d8e041808126c55336114917ca99716cca64c3cd0c31531e38594c58ee61c9aa61c80905d5530608582eaa97f1e0ca5ed23705cd52ee42586cb097952e631e85e2a96f1c1c2d491e2a18f09ac86354b584161752a59c08300fe14ec28d54b1816e52be014928ca95b51242bf54ab90ce12eaa54c07d004e005c03f8129030d24ae342892aa94f43bc874815f213928d629b8a34a94b10c421290d49313020c0408988931f529417449898d0219f44c4935d131d24e60858938a94b2044461924ca94701f4040828d05121a2ca4254a191222032a4fc2db02260ba2a4ec2db05d126b603e807f1359526e0858186a93321f43d353ef8b46173a51ac08300fe156c28d49ad8a7e07540c249398a561bb4465878310ce4fba495c083010219fc3418a34920b102c32a48f5810601fc29c948c91db23b449588f502322412495c115022626b2476c8ed1256045c49c5497892612f2a4ac40b0cb5524e25e949185d2523e4088868a70f01f4013801700fe4e1c0c0548d89421472a45c017005208622ffc5ff0dd5522642e88910b99521e05b80ab05a9521600b8029043d520e9ee8656946b28d49ae8a3285f31c0417c5473902251ca17cc2f9249a1e3c46154819182472aa3fc5450a1151f6041807f264142de0b1815d216d51ee05b80ab05a54fde9fb8782a8f3508425d54778dda1c5c45c9475911a212c36485cea8e7230c38b5471809e026a628cc7118ba0e4c628526d8e5219fc348926c83ff1bac0ff83188823112c1b683c725fa1042a37c0e90915113e227836d0bee0f1aa36c04b01b609e404d546b8e061d2aa34c0e528cf0694063546581ca069c063546385520b4aa30c62d1d41517e31386211d39235e46b88b6a8bb477c38b545b8b46174aa2cd447018e01fc18c54578e021c5aa2ac429084a4282a27d44f060d514e3769451a582472aa27c1a509da078217ec4670ec10bd617a86c705f91fb632987eca89b0144094544b8926479aa24c8871195511e04082b3018d4a1e02c9286a88b07ac12841e983d209a412854438eda1d82a20c4530bde0f02a1fc0c5016608e400d806aa84f117ca13543d8cae0c6c1278312a877139427583b085af036c04d42d185ae02c41685439a46e208a2a6c54d0d2a1d22a1bcdb9286b30b43178da8a86710942be54318b42173aa17c57f285b221c46f542b8ee61d0a096c6fd0e35049e0968019024d50a6159833a81bb0374245542786f60f521dcc2eb0da2174a1d7c3af003a0ee2a12c3750761508e16d881105cd) (q (ReplayFast.packedGroup 6 0x111c471877e9ff700dc0b0811c9fd3009400a853d07613f9e1eb872509e629dc4724a0d8dca133a0bdc3d7017e02b40bd848d14193de624f84ce941b2834032805f1ef23f5e82d905907b2417a7bcca0d2abe2392473c06500be405480c83d9202d2396032805f098b07bc837907b07be41fa0f7d56d20ea0f64843417b941a07bc05e806500c2017c02b85752b0a239caca84c520de405c7fe8fe90b32067483d817b088e3f3c03a80cf086247dc82882970f0d1316ac58f7907ae018402f84c51fce3fec80a819d0b324cecab6907302f613b483a8fcd019e3f5c01c90270bba192a262c05f11ca16647ed83db098a40727e9c5432b0d23961b383d908a215d405f80bd00be015c4729589203206740bd8fd323ee414cacb883b10fe0f1c2a985ed0bee1d14844559780ea0a5c06687a8ab2b239c506806500be416c82c901307b2166482f5593861e4022ac8c05f00ca416c22880bf017a20ec43f83c70aa617b42fb87450d6e4192ac7c37120f5239e0f78543036a2834ac588e707ae561aac6c06500c61c4c30c558b804200542ca853d0a7e0494472558980c2017c7fd83d91ffd55b61ee956c91cf28347bc87430b2e239c472c05f11ca3faa7bcc05f0042005437c81291ef1561e39c874106e21672ac2c06300be239c7ef55838e26138aab7c26b011d54b62d985e28b0f22fc38e44c58a86161c03280610e26138c262952c8b0f1c942c34a0daade017c1eb8025002a0ec426680bf015a28347f59581a876121aab7d56f2abf1c941825539aabe54e4abfc3550e851e1e3c3847caafb05c404c557b8f1a1c72abcc06500c21b9436f84e2aaef0f5c1b8557590220bb2ab9c5992a4555c6272848caadf017cab784cd1fc555be02f952d1fc555a637486e309c5551e38b9265a4ca0ba2a9ec1eb044507a614e81e8a52f0a7494b534b91ae4ada1dec29703ce09ac46a808f077a1e5c3f1822e9fe30904a8f4feda8e652727f2c025002a1be437b83b49faf111402f80571fae412c03c829d0f3e1e4c7f2864b017e02b402f8025002a1a2c2ee809b083a409c7e6907104d210a40474fd7817a008c7eb82611fcb1a1c3254fd78d16192a7bdd08308563f4a7bbc525292d0dc605f80ad091107be0f788e706e129de01280150761239e272952c8b0f0f5c3244371aad229ea1b7c6c705d10bbe45c8809293907be0f7806500be3fa20f7c1ef09da04c20f7c05f1fda55a402f8f7907ae134426c81ef09ca161c2c5858d1fd62394506953d0e8507be02f8fe307ae2a04aab8feb141a11141ee82ef06de4d2c47381ef14e90dbe05d80ad00be034c06a8fdb1fc20d4c0f042ef80c2017c7eb80bb015a066c0c78fe52a8e3f6a0f7c05f1fc607bc7bd80631fbe01847eb8f771ef2015c177836f1fe20b642ff41ef80be018c7ef80bd015a0a8c14b8fe525aa3f820f6c1ef03da1b521b7c7a3106a0f1c007837106de1dfc1798a7685df17dc15287a3106a0f1c007837106de1dfc17982ef14ef1c5c36a88b694e30e1c2cf85d70b7629c453b867b0b99484641b883524221e8c0038136aad315d4ab7956892cf2a943198966aadf04c4182556d87b641caab5c5a30cf6173aab4c0bf015a0f5c02f8a37091a417aab3c8ef239a247aab2c5b30bc9558e0e28222aa87550c82150898d6e4222ab0c64b0c9216cc2f4555f817a02b4325868b05a555762d085cc8c37202417646178c361b7c30b555b817602b40f05559831e423a869c08d21a5555e1eb9522aa4b177ca9255558766133aaa7c7132a55552e37e8748aa8f0d240f0553f86da1032a9ac8c1110e2a22a98c8b92a4f202417354b5841e1a0c2ea4a3788e228da501c0bb015a07843bd49eb91c24a1a098c9eb0262280c39294b509d2549c1eb80bd015a018c02f8025002a0f6481a9059076a25b42ef82d52a6152d627780bb026202b40f08a030e4a017c5049012940704c44f5891909de13a4501522f80ca017c82d83dd20c52836032805f1419280e05d80ad03c2019402f8021002a04a450189e7141604fc506cfef07ba3fa2501c021002a04a405d80ad03c228245018a0d133d2a26295857e941b045ca9a4a0b80ca018402f900307ba3ff24f3c06500be40741ee901692cb1c2491749598d0652d2098c1311231252e02f905891cb019402f8fe907b23f9a3bdc05f2a7d089e291874c826313a44a5954b09de009400a89eb15120ed4392813112a6017c4ac954f12c904c654489e70bda27b40128015076a0194030805f00ae089c7fc905920b604c4222836707b20f144728a03141620cc1ce877a93cf009400a83b500ca017caa389e72aaa08a482c905b07b22832aaac05f139e553e1cb9058aa8f551c4ac4a89951225b2aa5c94b0e4a018c02f9034aa7b009400a85db0769252e277894a953b1a2c90c494b8ee627ac02f8021002a553caa9955507ba2a744a584e9025254f44ac4a9d80c2555402f83dd20060f6483a806320861c7c012801500462a74a95821f076a40bc26682411fde415409f835320392a7602f955507ba018c8218021002a552c54e822909d204a4a9e89d8aaab1c7c032806300be0054011903b20fe555431582432052087ca958a9caaab017c0328021002a252c274812912b2045c7f455538e1a1c9aaa7d54f139d55463458742aa9f018c02f8021002a1c342748a03133e) (ReplayFast.packedGroup 6 0x555c7ff8a3714f5022e0b1808a812f55dc02b806100be3ffc50580972b1204c4a928ff28263018402b805f1ffe0f5c09a80972b123f947f48a0b0e4a05eca9c8ff700c63fd412088ef09ca54ea02bc05702f604d404b83d700be246409f813103de16642c5901b1fa6017c2cc8f7d0b2907be0bd8097026a015c48c813f0262239c47284e5126a075496f413182160f5c05f80bb015a04c427c849f099e15040ed848711cd04c61eb805f0e4a13a409881ef0a8611acabc958d0b05015e09a955f00ad04de29284930975015e02b83d7026a025c0bd80bf015a017c09b82f308de1d7427483710b2e55c480c459787ae018c02f9573207e17cc4b3437187ae1d74077805f0bda165c470837111c64064841844b06da1394031805f207e556c1a483c720d220dc0cd82f123b1165e05f80ad00be165c4bc87b691c30f5c7f2875d09921d0a3dbc48d20311d760128015076a553c2c145978b2e166c80c458380c6017c23785830be640fcab9900e8b07292c08b89b888df017c843957320390bce17984e9026a0bcc38f813700ae0e1c0328061120213b448581310a56150c271849109762184441858485e70f5c0128015076204dc02b84c909ca242cab388c1110e160c2c285430a5e148c47493e7120d04de09b817b027e0bccab388c1110e22fc41f891f00ae0e1c47e852d0afa150cabc958d1226189c1f242f387ae009400a84e9076104de0bd813f121613b40bd813f12160f5c0c7838701de025c0128015123e13941da8901026e1edc43f875d08de493422885511172149424982f28ebb1bec37f952b122511be1eb817b027e247c2728901004a00541da8fe900ae0e1c04b806500c6493445c88bf116e218441f91d108de24843a4868f0c2e244c2f783e488df019403087110abe54ac27194e10922241c29284ba877b1d248e9924c80af05ec012801500ae04fc51b943b12150b160f38ff080af025c1ee83d71fca05ec09a805f00ae0ef43ae89e71f861c9423795392022035402f8063201e0a5c0568025002a0ecc04d85c50bbe098c806803d03ce090410987dd10023ff4162475d9fca02b402f8025002a25e41d883b309921d0c2ed868b01363f521dec025002a50ea02bc09702f604d401b88e10eba139426483d71fca009400a894b2ab625e41a9874312320ecc06783dd00c6017c02b85db0bc2410c8429055205e10a41de494b89920f5c012801513ce1c941d985db12951d761eb88e30eba04d447084c91fca13a43a1894b12f30d5caad494b802a0f5c01283b3010a3f9402f89e70bbe54e48068291202209ac4c0847112f1238e05f8025002a41ac1d943bd83ce0a5c120956f077a1e5c099937e91c30f5c53b481da89216123ecc51302b11eae3da881d2765071e06581c689e701d403d90c485e7218425d413580be01847fc82f300be05ec08581350ef6025c1eb894b07b255cc82f42f380be04d40bd8f7f02161dec1eb957320be48bc1798a031fd2166c3a18a770bb613cc32542f380be04d40bd83d702161decab9905f245e009400a83b1076613242ed82f28ebb0f5c2728a7685e7018c02f813502f640d47bf810b0ef61d0c1a8905705e227b209ac05f07ae05ec0308ff901de238c82f8097088a0f6482c82f3033a1d7482781350f5e1eac3ec922f1efe02ec0568025002a0ec41d984b10992176c2ef938b204a00f4981811c8ebb017c0308ff900c640d414b80d513d50bce3ec805f012e238c82f83d920b248bc1ee90610b1e28dc4f181311502017c83080611ff2018c81a806505e20bcc82b934b0e2e2a1445c875f0eba223483285f714ea29c430e41358fb2017c04b88e320be0f6482c922f07ba05ec0308ff901de018c81a8065026a415c80590610b1e28dc0988a8126962a143af875d20ca17dc53a861d14e222444f188bf05e61c5a3ecc05f11c6417c04b844502f601847fc80ef202623840c780d3146e4c2402f80611ff2063c031903500ae1f643d181c905460a740ae90572b264122471c05f00c23fe40319035012e414482c836720ce1edc4719013031e555c2ba858b2b224182833c3d72ae6017c0bd80611ff203bc809818f026d41461eb80bf015a009400a9580a04f0d443a15017831e405607781368b2b165c2ca8742a017067409b4ffd867a0c0a045c26b01153f9e2a08f7891c70f5cab9446f804a005426483b0812f019402f817b07ae416c2379017012e563c2ba805f00ca01847fe818f01de04fc09b87b10fb202b400a80d30392056c0b180991f9d025e02f806500c23ff40bd905b08de405c0c780ef027e04dc3d887d907ae548c83d80d3146e07240ad81631f9e017c03280611ffa063c077813f026e1ed43c280ad002a025c1318fe711c641327f3c05f00ca01847fe818f01de04fc09b87af2542018c81d829d2889238e0568015012e098c031806500be40ec471827920524144120829701a20b1a463c163118d238e056801504fa025a463c0cb011911be032805f00c23ff407783d71fce11bca91907a88df556c02f806500c23ff41a490670336018c81d835320a20a5c17888e301aa11bc3bf88c700ea402c0b88fce88df11bc53d4fe780ca017c2cc80611ffa3f9c07788e303aa0c22471c06300ca017c81d80611ffa02ec056932503b2076c83e8353069216640ce905120ce41ec14b80d505e2)))) (q (q (ReplayFast.packedGroup 6 0x1baa647c6330c4e323a5a6c1bf03722d32af6d589249957ae08f8032a99b53345db55e981860ceaaf3c1bf1595579638886eaabc71bb43778daaabc31daca274a2180ae288250dc057143527d602b89f4abbf0c84aab55ddaac217aaaedc6ed0de6271aaecc0c30279575e01795d5803a04a2ae9c1872ba3042c17455cf86360bdaae6c2db05d5572e08b82e8ab931bd43b88742ab8f12a401955c5822e1c6a9e1c67b2785570e38283210e9557063618716ab7f1db4a7655bd8ede1d82addc7130c39420e43388928d7f420c35e86bf0cb656e6a7c850ca1072324a06923f210556de8f293beab6b1c3c30e53c58dfa4f14ac355b3835203fc0ac55b1a49a4ffe45c880910c24ffaad7c6d3097956b610183870bd156aea98871cab53202ca4e545b8662516aacecf6d1e6e1ca4ace55a791721c72ad2c84b0f0622e491b836f0e2d568e31d85b32b2d568608c959f837e05b2a96c63b2a595086a1084c0ab3b4794ac3559b82860c6c44b959985b20c52acbc70b0c2556563488ea0ab271a447885591870200bc386958aab1f16a4a06558b827a138aac4c61b1171561e24994d4ab0b00cc17184ab89561baa920c493277e490425d5581a83222e2084c4ab021155de2a2934aa63318bc98c52c5868a4b1438b5573a47e2202ab8c1150e3555be00e821eaadb0b3c148545b8ede516aa15c6f52855559e06081e091af235c926555f83e617a2177c2ef2395556e43488112939499693291caaaaf4f8c8e5554f842e17a2a9dcc0102323c6aa9cd23705d1549637686f11b15548e91b949ca81b1caca0655218e52212c45c92b6933f015c4cf550d8e1a1baaa83c2a905a9541645c8716a9c71c4c32454cd83762c52885d10921de15e4885546982325186261948f05d9517e37793f89587070c561545b8ece1d943878a4aa89f1c243b25449837e39baa22c67b1e154fe6395867b27f150266d786911b754ffe25e93fd8da60ba29fcc5a328194f9e39493dd8dfa4f2a9e7d2c10e394ece37e87011a954eae95b939fa396352a9bfc7290e5636da9b8c72b27954da66d4867b1b65238623188e0826b188409a408b81a2022a9acc62929994cee06a82ca918b0674462532588a64e7a987c6e7062926e633d89b886e31a241b84ffb81e23fea984c0392add4c0e1559520a4e30664a8652498c42518291ac0cf26b148ce1569468a45f148c9fe48d381a6234a468c0d111a1233e22588ce919b067c46652058a46481283ec53b20f93fc629c8ff091cb110c47246af835a1aba8afc1ad0fb1231e01b88c6a2bb19eca2d511f864222a2844c1b3261d415e29d93e6a09314949fc4fa381c24dc2459c0e111653e2e343940893131a144c44f878cd248d2522c76b24911fe6291852d14511fc629a8a2c843b415c844809a82d3270c379867900f601d403c90490d121a1c4c98a91041e09cc3fd8a4502d23e2c39a4169948a41243438a91138628e403a807b0cf201e43448993041e09cc3fc884f087a0e4c50a839914a21fc491f864d00ee0874893915d02d201342a1809d0a16054c531421d948a41243438a91138601d403d867900f21a244c9820f04e61fec379825f043a3e8c39a4a45a0921a1c54889c300ea19e403c86891326083c13987fb0de619945228f870e69291682486650d0e2a444e18a3900ea01ec33c80790d12264c10782730ff2213c21e8393142a0e6452887f1247e193403b81690a86142c5318513223e48a410e416980f601d433c8a3900f2264c13987f9109e10ec3e887fb0de613c4522816920d6298c396873482d301dc03a8079128602740b4804d0af2457a8f9c41f083a12841ba84cea3b3107c20e838127fd422600d801d04c2031420e50858e821ce43b087670dc20c3c28c50838d9e143283ec1530a3541ae3a0906982a6419e28c86e90631415e05880b304c200c420e5049955241244e15055856a031a824c6f320921cac33c899310ba01d403c87f704e608244b75051a4720ba2824c72b0cf21a2c54893dd279d406e394872d14dd3ffe37183129ffb083c1394ff99ff2261c343898c9ff31a2c3448a8c948b28e43a0867900f601d403c8a790d121a1c4c18a73041e09cc3fa87f10ff248dc91f884f087a0e1c1cc8a451ff2133c08582ec9ff301dc03d84910942143452c4ff791761c5a7f9c1d529c53fc60a988ee9fd307c49464fe58de64f727eac3310ec53f4e312820b0d0650c27e1c2ab04793df60168019043d3a663889368971b07c411d4a8588364d72540c6e70c3129de2da86870bc929d617386d3097529c61a4944e9497118c15a866b0d6528de0f595069417159c9f249eb8eda1d924f3c0510255278e8d491b30ca6462a4dcc39928b526064bc8f590d023b9a4bcc67d0cf63b6a4b3c0e105a9252e1cc8397189d244e74f945f1d3108b60f382a30459242e06b93aa91df128428c45bf8b7e00ca473c6fd24e21d22472c369084a1032471c6052a2d2386335841c8f6f07e4919475d81be4dea358c04107be172c1d046af88c2144c2b945978b2e1abc5c3820d17191abe104820b173d165e5b68b7f041e2dba2cac7130c25160e0d7833a88df1abc06286b086e3096c14542f3853203548f941ef86ce11149ca8797106a0efa0bdc6810b9904d637f85a129e21c5a098c2db23c5025e2fb950480af017c02b8061012e) (q (ReplayFast.packedGroup 6 0x5beeb8a96fb1d8e14b4b91c5412e455cb60e88360adf7151429187290de6150439a88c9117a204491f831b0a465becb8c86e92e5a229ab7cc5410a8a1bf492688b9116e202443691d124a20c6cb8c88a702860c5437486e72df15c6624886d32e315c56b8a8f50ae5b050c18a5715ae2a3c928d7c46f235d57ae2a086e50b7216dcaf584ceae4f082417357159e925c54b93572b8286476ab94d60b0bcd5c9e2748f4eae2b5c54b92c67f1a355c8e24f96faae2b1bccb8a93e6ae4303040d9923aae3f08642f3571b8a465c6ab8ece2b23963dbab8dc72b119248fc42e88a50a8a48bca6a81430d9e1b1432d874d2d8b093cb625719aba2133ab8bcf252e2b149c769549b8e521cb479c47f78de61e0c42e92370fee0bac139808529355c4e08581b50305327e7128c9f2e230824b17570f8e0257fab3ac72d2ce95c36425882106895c2e0df96edadda05b270ec6ff0e023872b84c2030b665c1e30f85e6ae0b14ac2918ef4ae073b9c3428d2eae0313a47b4563b8ed658eab30cf590c5a3a8aa2dd45b0ede5982b7fc6fd0e02389ab7ec37508415bee267810b2a715be6267810b2df219e4a9cd5390d821b344c756f98bd2178c101861f2de95bde95b9527a3c222e43689526aa931b1caa456f5ab121c72b79c20f28455bc629685231d895bbe69986831eb95bb637987cd0fa648dc39a86cd05d15bae29695feadd31a0cb6d56bd841e5af2b73c52d0a463b02b72c20f041a3042ad4c113037256a2b71d6e30a4e148c76a56e39e4e14b476456e1841e5aeab6fc30506bd5b762a29678adb7083cb4d56d38e0a5b4ab6cc20f041a3062b6bc1c32d815b563768d911b5a35546ce8d430a8a1bf4b69c3210e995a26b6886e30c3a5a243db82b7062d5b4618c831505660982b67cd910a463672a9cc6ed2a713ca637694511c353b2e79485230a5a3b2ab66c2db131d5b2e70685231c055b2637693ca9e533b5c2938f28ad8f11c42be540d862e093ca0647198dda1c62b62c31b062d0dbe3768783246e133c085836f2bfd4b160df92c4ad871b9c18956c1a5764932b5fc2db2d7b1e0cb5dd23711120bacb5685d2a0a30b6c089905102d55ae698c8c06ad6f3334380931918355ad602983b2ad6718b48f04c8d9a3e08246464be98a5a2fa2a9cd5ff0f061b1ca9c56b184123212b57c6c72b55335e33d8cd6ad5b0e1c08584cead570b6cad54befad562f4c2968beead5714d42978ed48aef0c848e595df116e15dc8e888a8ad4f5a9c296852f17995aa629a8b7cad4f3b3429a8be6911f228c44785f8ad4b5a946b8853517395a96296852f172d5a8e6b98535173d5a8602a969f80a2133ab4ec54510de23749179405a4ce050ca02569b8de6508a93fc6912c5249fca355699a46e58baaafd55f04c15a5e6f885231be55a5667d852319f95a4e379884aad231bcc6fa95f7197d1e2e3c58716a6a30c849a8545d8cf65174a73568fac5249fcb3c54ab8d06212a449d4ab11255a3629285311d815a2e43e8838ad134a3430e4e7b87320e5c73d5687822e12f2aafc5b92abd1e26b4386f11e7236dc6998f6d0e5a1a0c1078788acdf2044b3756878a4a14ac7915685873251e2b41c39709755a0637891e4acff19fc465567d828659ee1278318acf31a443818748acef0e44b3ac49328f14fce16d88b127e559ce1cc9418ace3082c8f044b7896e478ab37c6c705cd59b616c8312acd71494298852b1d7d59a6292852b1e51599e08b95b0accb00b413055f7841e57da66bc67f19ad598e2998bd6a607056419d8316a3b30824638508581c24c0a835c74120d647642319084acc30cc47ff565fa922130a2cbc2db0b2e0b9ab2ec89b1071596e36982eaac0348dc4319600acb3082463a565782aa0ce428c86e10ec94ace2d086ff2565595616d87070da9594e33d867f1961498e18d9262aca30834606564f8e52593637e95feac9718bc63d564983862072b23c827259559162cf82030bc9145628a86eaa8f31bc4a3c56439c2258c468e5641841e57ceaf991caaa63083c16d9531249958fe92688b9111a20248ae84b905d958860a99620a6eb3db49ba8e248f7b21a43de8140ac7b0bb417486d30d8e13042e5871695ef06fc0dc8af6ac771c243b056398e0e1bbc3108718ac6f55242e956358d1e1952b02c6ff2c0958ce3958ceb1a0219f4b155631841e58be16d82e6a0d314ec834562dac060bb2abad5750e6958ae42e88a52c51587633d961cac5316a43488654ac4f19fc33e8ca8ac4b022421e56238d1e184ab10c5190db61d0aa11d4230e694dd639482db26e9587eb0f86830d0233cab0fcd230d0a3b62b0ec67f0cfa33c28eed1dd04e52f5e08c95b097935874b0f8bc90a5a2f5ab0fc52f0a6a3ac2b0ec5310a5614cc5e5561b809a0262b0cc1bf25e9585e19092f4ac23224c44a881110ce5844175561584520e448b955b1a9ca56c2b09c6f1279556a619095a8ac231b4c260560f8cfa19ec76e54f7a9ee196ab06c11929ca57b2b05c20305cd48963719224ac13115c20e5607810a0a42b02c6210e2d580e407881110ce1cd436584c0ac034ff426055ff8de64f2aac7c67d2b1d30ae6d3862f185557f61bd845f08393ffe7ff8764abf70c64afcc31303560562afbc72b0b4619ecafad20d0b9d57ce16d9530a9f71cac2d1867b29f557c62d995ef8e26) (ReplayFast.packedGroup 6 0x218445882e7026e167cad6571f9bd219fc65e53fba9361bccb8793fb27ce382a9fdc6f31196221cb87967527f60e446ee93c51bad4fee6f78dcf2a4215141ef857c9d2f02f477f815b2e4a3a5a7a9c3911e4f4fec09b4e97acd6526c37988cb109e219c43997b11c223b5474b8f53150629fcb908f271e965e9416d83910e0a479c8f1840b087a5c7c0cc85b10b5e00dc08897b3828a1f143c057b1a9365ebeb3586f31196219cb878de31ba638041c881369dff526c3798eb11dfe5e3cbd78efb27ba3be2bd7d78f2f5d48c6918924caf5f1bccbd78f171d765c5478f57afa9361bccbd7970f1bf25c546ff57af8de64f9c75e4eff9d62526c3798f031be63bfca2851e5a3ca5e9a6aecd6d1aba35fc6c395731b015eb62059586af575dfc91396d10bd2006c3a097a29d97589c7658cb2af530e44b3a57a78926229abd2ced52e423c9c8ed8f4aaf47060c0c380d901355e86a3f93bf1dde102c7b6555f8926476a130d55f04c25e7e00d803107615e76430884b0e5a1b2c395979309755e6e396872b1e453ac675897998a5a148c7574eb19d62149c7785797aefe489c2f24e839ce614b474153c588164f12a4dc72b29355e569eb881105ce1b3436393caa8ff124ca3f5725ae4a3b443428d189dff3ac433e8efeae971bccba557939d8a0e4474657918ace415abc7cf150cfe3412bc6c137097614ac700578b8e5a1cac77a57898e021bfc6fb5787991218cc74a578585c20c4abc1c5251e495e0616d870105ed5dfe37385b92da15df629585251e4d5dde0949770aec30b041a057418a565182b90cf2709263c0ab8fcf271e0614942605241816a5c8247cc05711f1388603f801f2ed126d6292924093675d7c18945db8dfa0dbe38086ff1c4102f6274971f2efa0eb41d2836f0a825d0424f871127fa26cc38886f70ede0cc4b9987430ec615bc2ed80bd2ec201fcbb449b393665d8cbb09777138d26ce4da89b32ec15df62a084a11fe2054c28e973b88c25ceabbdcdb70a8a3652b8fc4e92e3d55ce20584712ae55de620f974588c2118cb1d571fae3e5d141b78d9f1b725dde4fa973d2df25b243808d48aeeb050cbb3573d8e5a1cac6ca55738a4615f4ab9850aae3f0dbc2a0977509423fc40a984cf0a86048427484d909ce4ff4b6886e71b3e5cf430f971eae7b35e46dc8dbb1ace14b4b9e577589d25d061b784e71b72367c4fa8d791b2e36ec6b38d490a8a5d02b9ed73d256d538ea7186eaaee75b440c181870036074404d5771aeaa0c54bb7c1a503055db661686331acd5dae3148daea8e31bb49e74ecb8d0a35da4fac52d0a4635ba1b7d47106de0eb41d383a51d96150424f871127fa27d4bb0807f2ec60cc4bb449f58e221bdc05f89f50ede0cc474c87430bb602f2bb4c315062e0204baf57678a864892bb2c07f01020c5a05ec0bd2a561acaa38c33d06de0eb41d285411d965d8c24f871127fa5d8405680bb28e207842668188aec702ac05a81e1270d5d86baf8033029e5b42bafc2e105c600cabaec07f00fa061a1b7cecb2e8a0dbab8bd23b062e02c410e95eb83c206121b7c541093e133c090810b09ce3b2c38893fd09d25be4b8b86f72eb21b3416c82db2bca5b44ba4807f06de286caf55743862e0c5404086e32e85493e379924eabb3487420f95d909c548969129732aeb31bcc1749759102248dc36088c30f065b8c8e59748aeb70cc41af57598de60ba44c792372dc65d4c3c157578a463ceabaac183030e03640f057538e5a1cac79b57518e5a1cac72a574f8e5a1cac70253d791864f5aba6c6cd0d8e57faba5c71d117656ac3668782ae9314b42918de0ae2f3b2cba29716ae8f0aa413057178a82127c267810b2df21bcc7a4872b1c1e0b6c17488112e2e1cd2ba2c5671fe15d0e3b7833124760c5c941c2b50ec507261898f870dd5047608e928303915cce3b783310ec95c76464923f23b53b2e37985411d9612847f881530a3a1184b9d84e9099e136408593fd2da20b64b9997032e865c747b6872b05d23bbc408852d0e695c76b8197450e565c749328deeae3b14b4b8e5745adfe263aba1cf5324ca384ab99cecb094215040a9851d1fe21184b9d84cf09b24ff4b6882d9021613a4b9997432e6a1ca43798eeb0a5a493aba1d6d105b25c8aba0d1cb2e7b11c491857338a823b2c7f884a102a61474230973b09d25ccab9dc37508395cce26784d902164ff4b6882d91e9e5c8e37e898eae2b102cb8d53fd8dee0b842dc86ea9d974ff476597039ed619fc69b4ecba7fa5c5476584e91edd3b2eb8197231d963cf4379872b10ba21341d383871dda102c21b84711d555c8e7659722ae3b1bcc3c188bb0e2a5c72b81c6f329363ce4291878311765bfc92653fda7fa5be6b81867d0cfe33d29fed7152e764ff4b7c9732adf711c474756f98de65bea9fed73b2df25c54b7893fd09d23cda9fec3a7070e1ca437985410a8a1cd44648811247e5cf4b9f94d724aa02140da81850312050c08593fd0a115cfe2388ea2ae7b13a4774573bae2a5c0476386f30a5a4f9ab9cc5a90d2250f4a355737886e50442be57018a46593ab7cd6f92e0213a4b9ad7350cfa19fc67b57359a621a147745701ae025be4b99c4e91e755c06b7c97150de65c04b7dd71b081613a477556f9ae2a5becb7c9731ae0619f476356f98e665be2b97c67f1991))) (q (ReplayFast.packedGroup 6 0x3c9c78040878ca236e404381530a76282c49c4ecb8a5a14ac6b649399d9602f404381530ca2549429d90570a864dfcb7c8d8912724dfc6c4852b29593b2e6cf8651817a021c0a98ecb24da415c2a186511e9e3db437996f902a65dfc29d8f1b0a56212c46d8f691ede38a445496790e0a0c6c7b28749062e0c5434787b70dd21b8c30e95fd0a3924e60da8939030549b619897429e4f14c47694ecb8de6021c0a9853b0ca23b2c5058f26a393212c44181530a7620742be81b50a860614833821d0a353c9e04390571cde02f478d852b0a865cd47934ffb867648ea7b6c7290e563db2793cf6f2da638a277fc52b0afa220c43094ba8e9f212c46d874e9d9719447a749cd88c21072130c319062a0acc1304651810e054c29d8a0b010e415c2a181532efe14ec3288ecb2df214ac379974d2b624f5c08588112f46061c0c1804f036a54d44e64ef98e56212a765c6512e4a3b4c298964f1ea13b262a1907c8ca302f4bc786511d62593c78e4eb18a5a3ae2756d3e71b35021e0438db9010e02f4a9280bd092e5cf47658e1da8a2352268ec5b31b1d327ea288d46961f2d9c551c1171eed13fe1738209191104c638994c8810f021c09884ff1e7529fe2ca89d185724a323bcc2db249d13fe3bc8493017a125c37997532e6a232c4339675097a042c08b8111023613fc64f8a7f15e21bccba99735119621cc24983871a3a1e0c91b815b161e52dc70e91db0716479c0a180770a86151cbd581450dc61f0c4e8863d2a5652e439c87410ec21d940c181870d561ab419c93b693a32a8c4e84e1d9dc616cc31e97289a3b0b6416d97ab2e5637b253fc38709261bccb9a80bd092e5d4c3c19237119621cc0ad8ed5150629fc68e97a50716479c0a181992f56051416c82e71e4e1f0a64fc0bd092e1bccba997350f0648dc64f8d3089ff1de405e84970de65d4cb9a88cb10ce124c25e8117119247444398e1d1e9e5e8427f840b2b0e2daa70ed6752ea6232c4438f4b1eda3ba4ace854528651de605e8f1a826304c405e84972e621bcc3bc8ead0e56387437988cb10ce5c3c25e8b05822e2c12756d7310de6381468782db27ae2044173820918fd387636293ca9bb707ccba34779817a3bda098c0870262124c39686f3017a125c1eb8ddb11961e0cb87967510ce21cc91b88bb070e12f4085811102361de470e81432efe5eac16c89cd8e3a27341734e1d8926476c926871d23925c2470e4e918b66179a3bcc3870b8a32f43bc81432efe47244e6871c8ef327544eb93bf06d20e844158779040a47226edc72d1dfd363e1e6859494d7150c3b24a678de65c3c9f38e128b6349b434885a9287904c639680bd092e5e3c5338a6b0262363a2d7ce91143104c62058dda807b1bcc3968783246e58bc01e82db119621cc09885b10b5d376e39687111bb53a4674c86cf2c69376e37987831176232444f95ff0e3a1b0cbc4861f0caa16cc1e696229b1f5e3c6c74a6b94ce194405e978f0e5a1bcc24b8ddb081629ac6848dff05b61e0c91b82e7041231ea6edc72d1b1f1bcc6818df905b61e0c91b965905cd29ae379971a94cf02f475c45af8e5a479c44b91db033216bc07897b28ca302f47804497acd63ac2043c0871d9602f424b89f50ca235ec6b48d8b1b3212546da4651810e02f424b8ecb2e7a54943288a6714d634fa683c54319771c44b994a6b93ea5142533c9f51d965cf4a928a6714d6514469c4a6b89260e4420481370816219ca408d4694cf3b2ca288d3a943b0aa41b04a198a0e5dd42864651810e02f424b89f51d965cf4a9292c1239634f224bcd711ac235046d08d811d5a363a24ac493081610261c88471097610dc1cdc84d10c9021e0ad80870ca2341cb3587450de60e6cb9a97531096232c39a8883109e219c4088a191d22382479b8a6714d6344c764839108e251e4261881d0afa10dc24a84970236064c204855513a221e250cd7350de61cd440888cb10e6219c0ad8eeb09261bcc25e96750222046c1c8838b1bb6287450c8ce71d4a479c8ed8547028a1f0c4e8c77d040a58ba4e6c2032e0d0e6eb3586f31df20e6cb98979d1172472c379974f1ba2232c1c888672f1a1b14aff439b9df21cb477f84930e5a1bccbce967511961cd4b8788b907360e441c5886710e620444e889cd1bae32ec25e91db23ce04442a381450f864724793c2050ef93be677c97311d8a378478bc72b2e1d3be63968ef91dff19e4b8f87012b593be6396970f1bd53ab61c88e978e023c9a683cf4f2f365c94bd74651817a1944bc78e971d12341c75d84711d591eb637987351022493c173820504d21afc07887ad1ff53ab677c8eb10de65e2c4658ebb1e2e102c427843b010a37f416d8735102220740da962f2eb209a408586bf0286060274bd78f1d625e2cb878dfa8ca35e3c758978b0de63c0ca288df2810f02f477f966b010e3a5a0e3c54b038d021ea4d86f327f65cd446587351192213c43388871022227c3288e911c123cdc5338a6b1a263b2479f839108e20b6ca3c84c329ae15f421b86cf092a125c08d8087089a152c173820504d21df432b86970f45194637988c923a2232c43997a109fe5ea475697ad1d4913fe3798ee91dde37b4b8d87050a8a0b6c27f86510e914feea4d93fb0cf25c0cb9886fd2b5a5c7eb8f86850cfa331aad6c4930de60b6c92688b91012) (q (ReplayFast.packedGroup 6 0x141aa61c399026e420c2ea520d8e561bc44dcd20d1371098600d802d04c152ee0c18185009604a2a48c2b92a1d16c616d8c8c817b045cb2f40878bc6015410c403d807a02f482b808702a65dfc29d86f70e1a129c2b286eb0a3a0b8c2d8506b8a76054c835851aa87b1cacb3f5433a49a474c3a544878186121aa00c579087500f605e803d010e367c6d984971b12365cb7c8d79092a13bc6b352418de259228f3c70f0ec5039e07381e10186122a7dac4a92bc93e5602b8a129dff1bb49f34ef58386591c39a4ed788c2107a629c3872ac11e4622b841e840b48fc284403d817a00f410284ff82a614ec82b84ff2da25dcc328c01b005a04a227fc53b02a6479a102c651007a13fc05e84970f220814384926d2e6613bc0a185432df21bcc6298ea70e5a2324425923f11065e9c2be84711d093a9e3798e8d1dea2d1c23881171dfd314e379872b11921cd4425923f113e204444185072d8e314a40ac39108e2496409b42058f2202f43288497040a13fc40a84ef29363a9c0a196f91dad3a9ea4d86f31d4e5e3c78c8e851dea212c2a2847128013a9ea4d86f31f2a3a9c342970319c651fc1c88fa990de218c09b4ea7919248fca3f97a91d4d3e56a4d86f32e625e4c3c19601022e2d1a40ac65109de2052629cdd119ba5c446294815a93602f424b879109fe19f4a194791817a194401e8497040a13fc3c8870924da5ccc0a185432df22054396872b1d89205637988c90e6a48fc40888152f4e3ae23c8c4ef2df2526c37988c90e6a1e0c76b923f1022218c0a188151d72124c25e947f022e2cda102c087007a13fc37980bd0c8218ec102815324da415c2a1879102a649b47ca852d2df21cac42588db02a649b48e484711d5659e47504f958a5a5cfcb7c8f6b0e5247223c8c6f32df23b9c3958eed1d723b84b3c852b0f21081605e8773092e190424296f90c761bcc102870924da0cc4b99814b029e29142a1856f027a1acc15a82af05720c4c1b082d9036a49047ca96fb08e2489c6468b249f2b49547ca974f1f6a0bc47d452418de6490439594aca4833b1475b8c8d16610816b7c86f32936212c46d8205248250ce37994331d1e5c54755543388e21bcc39a88111096220c2be9433072259d4a3c8d1119021b4cb9354339e3a151477b52419e2a3a8cbd48f34840b3b9c7768ec72dba3b8201ec03d2f220812793c1530a763c9a913c4711d0d3b5e379873510225dfc91382d9249e0b9c08582030bca179c3a08e45af46382e0278186991b045ca488f76902b33b46f0962f0412317a283c40b23b6142c36785430caa1a3cb1d4205807a021c05e84ff040a102617f8964840b125c320863b2df21bcc102872b0e6a20442048e071a220b6ca1944098812394472384951c711026379872b0e6a204440a840b191a141c682840919c932367888ea10813124c204450788161bcc39588c9113e232c4398735102216a4ac786550d1e58ec52285430636141c8e386d304ca0b9a40accf51bd65c446334205840a1cb479a4205adf21bcc39a88111a5e3274b888e22807b02f401e82050a76054c82b977f248250a437482e30a3a118420e801d06ea3b5cbd14205a93600f427f86f3010e02f46468e450bda16ccb7c84970e6a204410288151c163454b178209190520562f685b3040a526cb7c84ef1e3a3aacb3b8eec840b526cb7c943d0de6212c46d8821102a381c6888a631cae0b6c102969aa87b1bccb7c88cb10e6212c46d94bb2e36050c205943d1d713916646949b09fe02f424b8e451e3a3cf4b7c84931ece1bcca6182db1c55530ea5b8e2aa44f5dfcb689227003600c41d885e69c8b1bcca4d96f9017a125c42588db1c8a530aa64d4d30bc5530e79986911cae570c7034e45ae36151420596791c8a447c6f34205ab86447c91694d10412081434b86950a96558aa5dd71b28fe15142058e3d223e377aa1ec6f30f06218c39a881109261514a1e8741290312f4b8994aca87b5e5c2f293fb85b2582a01ec0bd007a14ec0a99057248250a48f3c6e905c6147423085b1883a0074130c1292f4500f604396f927f61cac31d864109fe1bcc05e815b092e1cd4408826105b250f403b803d1a6e5c9c651403d8e561bccb7c884b11b616c4379872b0e6a204492791e719ea332468889910e0a124c01e51e785ce1bcca198209092615148f38c66a87b1cac37996f9119621cca1e94811e3950f6379872b119621cc39a88111096236c31d85b1287a51fca19d727190116c6ac98e512b8637ea130c5b10286098418a9429015e0694a6d45b18e565be446588730b6250cca40ceed2abe3cf2a19d4331a1116c639588cb10e652042d8943ca90350ccb198ceb081633eaa14c31928520c52a1ec52b28fe34422d8c72b0a56232444f88cb10e616c4a3f8f32a8673c7439588c9113e16c478853fb89fe1bcc05e96f9191a415c2a1943d27f6212c296852b1d6d4fee46d9432991b5be427f86f3017a526c24b884b1ed6236c64693faa87b1ca47b554339ed64fee711911f1cd532362a28f3489ff13fc6464f278dd212bcb68801b2eed3b5ea2685e689ff5c9437980bd1e921cac27f8521092e054c5054c8d8de602f4b928f271e0a3b5c7a68e130a621cac39a881105b632341734f278e521bccb928f2709ff1cd44088d1b1c1e0b6c27f53b7a986236a793c0bd1273) (ReplayFast.packedGroup 6 0x38d629585231df538ce0a181829b8f50bc9284cd384c200f4671949b1606334cb738dc71e5a3d842a28edb1c66369c379884b11b6447c70b4e33ae2a1bcc6d44dc79cc6399c7218e532e2a1bcc6aa4cd3807a2c0c1308ce329361bbc6698e331bd2371cb8a85230dde526c42588db0a8a447c7114dc78a8a148c6bc8dc7166537a6130803d1606338c6f44e33807a098466986ef160639c472397151cd5334e6718261007a2c0ca4d8cd29c631514291831306320c6c0a1874d1c5f1b144534dc78de6070ca564cd39a22365c1078b490dde13a46698dc71ded37a6377949b1e7a34dc7b5852310ba22446dd820f22ba13a478e839709de3aaa6ebc1170f06493c43195ae9b9f14ac6e3c1172ae9370e1c385d29b7f083c3fb4d5d8a565a5a6abc52b2d2933ce0c197550182069491d4a479cce2d746948f31148e325a671c6f502a614ec3869057094e159428e81ff19b71074171801d2f463366274812883ff07fcb684cd38a565e62597c52b0a463bca595c52b0a4635fa58fc397026d2c46295852315fb13a477b4af38e5a1cac6874ae39dea315a570c72d0e563caa523c5231de926e606f8188902b1cb43958f348f5b496ca1c82e88d1b08a42fc45078ed62914234944e87734efca7c865484c31c2401e8b0309de098493683312e66050c0a98a450a861a3c34684970772141c37989b90f5a3a14bc58ae08f5b26e45818ea7102a1eb473d8e9a93732c0c76c8ec519b63ada283cd651b2a35dc40a8d868773125c581872b077226e42838a471d6655cc7794a478de62b845958ec08a0f1bcc3958e791d16141c46449b99b0635cc6b188151b210ee6377872b077226e46ae8a4708e20e4c5718cfb2de637c2571c40b0a0e212421b4a478dde377cb798cea93731bbc7408e73081653ea346c76b0dea1a321dcc6ef0e560ee41cb87ad1372291c570c4712529291e3778de12de633b2500c20f297d26e63778d6f08e215f4bce88828f5b3ea4bd343b98dde1cac1dc87ad07320e2458f8cdd022e083cb1647ada3ca39d21dccd5b1abe0e261cc840b1369098601e8b0304c20e246d38ed91a46385c29683b90e5a5e4479543b98de61e0c91b962f072b0824648438984c20ee4277803d07125e44b7343898e5626e45818a010de62b8457184712c920e248e48b4487131bcc39584712c92232c42788c90816141c21b843b00ee0e541c484e90e5633fc5238df505b61eb2571c6f31606375a570c4e91c9d28062748d8293732c0c6b18e7919c23754379852d1c69098601e876b0dea2b8429087430a4614b458189b914022bcc57e815320d615ac2b6826111ea128428e95fd23e61074085803107065c5cb68831b0ebe0b64b4482e9101a2024448882124b62b8c597820f0c4650c257ec4e9092d2bcebc88e3e9403148c29697911add26e657085230a5a14841dc84ef1d0638bc73a8a01137212847f88153101214742b6882116365c5c0e193da95c313bc01e8b0315c22bcc57e8b1119b2334c36486cd1b9e0e4c671803d0ed61bd46e14ce39a1e083cb1b4cd38dde334a66cc76b0dea00f46e18d9496232bf4bc88e5495fb1bbc3968b1115fa334e3c1923719a611c4b248b0b95da58c45854cd399e658c46f44afd9aee11c4b248afc96231bbc6ab8cd92de6371a579c6ef16221cb4bc88e8c95c31bbc1dc84ef007a2c0c3958f2715c2334c57984710726338c3c196491112457410791c915cd338e238872b0dde59248e48af499a71cac3778ce311961e0c42792371112536c2388393086e4574203820f19a633546a6c54102a65232667d411086d2b8601e84ef07723c9c2d1872b0dde2c0c6678783246e353471881530dde00f458187831b7e15042508ff10a3a150c2b5841d006252b4b6881c305b25b845704e319ba258c466e4dbf84c23a026a6d7911abd333e3778e331c6235346678dbf0a76128410796be9e4f1cac3778b031e4e490457984710726102c92e4af38e561bbc3c1923715e6212c410876b038652b42a193db289d4906793872b0dde2c0c3c192371372102c37794fb0d1e58ec2a1872b295a070c2748b1c9e4f2c0c79392410e561bbc58188cb0f06213c91b94db08e20e4cab0c40b086d536e66896311b8149063b586f51aa21a362a0868c9e4f168c39586ef1c6235347178ccf1b7e150410782db0f06536c37496ba877313bc1dc4e358f0648dcb17820918a9375e6f28cf11e4e1e0a6e7d7911d89370e29d868d8d1a1d0a671d7911aa5336e73d96749623375c67196f31ac926e666d8dcf2c62356a1dcc52b096200f45818261077226e45888e8b1e562d1476084710e56564a4dcc52b16061cb44dc8dc31c6a1254238924116ad38d66b18b210b6237526e1cd7316572cb42d88de4937314ac7218e35092a398a1dcc52b1606558458889b91b2a3a345a38d0f022e083c1dc49b98a561bc43958b2b1b8611c4ac98af515ce083c4dc55938a5649026e1cd5f1ba2558c58f4b2b9ade2cacab18de09623354c58897511b86558e08b8778aac314ac581872d09265a14249872d0a561bc4465878310ce48dc5798f7728f2045c1cb8d5aaa6b037c03754db8dde102c39688c927f259f42834f2798c648dcb88426182a614ec793826128061474b68856b0ada0b8c20e95d52ea92c0eb0e961e95e72cb45798ae32c622c0a283d23f113e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4b7b862f18fd37a62c385ce9b87168c69f84b715ce36647048cc1239622e444684e719da537c66e4dbf9c12345269fc03d160612dc6cc8cad1a7e36526a9c68327cd34fe612820b0c5e37a266ad6b30c5a5aba573cd99143a1e2425b8ae71aa61a0c37e86ef27ce5c1429585a3263231b2573c6ef195a2cac3418eac940336646e187451a7e28043fd8dbf19aa33045738dd18642070caab4dbf8dfa1a0c10796f70c5a59042738dd08ff71fec6a9cd0f19f619ec295964e8ff7344c29587fa9a7f370c3a28d991402354c69f85771b7d28060a98a0120ad370e6cc87891b862dacb988e2515e6330438095ff0a5a33b2712cb6b1c1359047034dc38f122dac6cb4dbf9a2632b26cdc6ef041e366c3c14d9984e2127c6cc85230e5a15041308db915c21bbc3c196d91b37222491b82ed05ce042c3688dc3099d366613084b71e750726198871103923a625b5cff102a6159c500c5692851225e33d8e4e8ff7148c6ae85771c991efe3178ca28f3b18bcb38478984e22874130879d293638d43df87890cf61fec8e48dba8ff734547a58d9a8fef1bb433d884b11724e7cb878f4b19991efe71a86ed1a123c646c6964b2bed1e7613886ed143a00f478e852b0f3a34ccb778e8b1b6d1e761388a1d1e3a14ac0a98319049e14ec376872b0cf61e0c9fc8863080e147483e84910a865202138ce8104c23d3c13082711a69195e16d8705112d12de0a996d102a600c429d9057094e0e3e2b2841d0a3909c673d8a1d04e20b64295826115c21bbc7b68a011b7909c673d852b04c22b843778a1d1eda1fdc5b582711e6e151442588c911b648fca3f8143062a389418d88a884e3168c1308ae116d614ac3778f6d02b636f41078735119221746cc8811247e2244138824f1c62382416d8705096e0baa138c20f0dde14ac42e889122ba0e741c783971192227c91f873510221fec2d193f90cae3ff41388695019a02343c9879d0f7e20a442d840d08f61514a3f925526620bb26dec2611b712dae29586ef1eda36f479f878310c62a8c5b547f78a562b843778f6d02a614ec18a83190636093c7168dbf1b6a389410787f69b7f054c18c824f062a0c6c29d852b15c21bbc6dc884b1b7e4fe446d86c7080e3b249284e2d9b7a39547164d998a561bbcb8a920d041e36624dfc53b02a6287437482e3280651f42b48ffb016226fa578c4a90b7a57ba570c6830cf634c23fbc53b02a61c1416d87f70e9a093c2a19066943b2bc401e8ae123be3bf46ce97911e42383401e8f410e561bb468b867f0a4a2872570d1df15e200f48ec852b15c232c4ad8811715d52b868ef803d15e24764295979115c2369cad8811716ad2b8657086ed0a5619fca288d432f2a082461e51d9a3b25e4459751d99b0637d43768f090e5633fc33f8783246e4764b1751df95e23a0601e8da184c23d7a578ce811b425e44578979b0dde477c68c8caf1a1619ec29288cb10961e0c43388b9246e58f408b8ae8a3bf2bc47408da12f225e0c6cf8f4b8dde1a0c7454f05a58e11e2740caf11e01398ea1e88c910e6227c2848e810cad368657882611e9619ec78197912efa5e6c3778da12416590a578d791007a398c5788f0515e614ac65a95b1022e2b9c58191c98a561bbcbca884b2cea172cad3506b892639c2793c0d508f53c163418e6315e214acbc886ef1a263a2c377872d0d0614ac70e4ef58dce1652689c6830dde3a2cb9e94511a7d2bc6731852b2f221bbc13097531dea32dc6988d130cf61e0c4318aa315e13bd613097912ea6398c29586ef0d063bd43c18863161f2c3c6dc4ef584c25e4479d4ec590521e4a2c3c8910b0d3a9e2b787609cc75e4401e8e7b1a0a5e64bc58e629d17083cbca4e639cc63a2c69e8df92d223a363178c369d171bbc3c192372c6236226f4cde90e393a062a1868f0ed139ee1308f1a9ceb1cb4b874e718e024fca733c523297d398e341867b1a05393e38b8de9a3be4fba6afd48f0981338eb9680c699b70e641cb8e7c968b0e641cb8e769623420c8ae4a1d85b61e0c91b972719090986130803d1e86098450e8f48961713a47804a1d84c228742748d1b1e4a367c780820f0a4a1bbc395867b10ba22448ae839709de3a52582d6691e09287637a81530a761c34bc89057094e07fc2b2856919b64c8a4dfc1e12975098601e8261137e369c70b8b5705b6338c2748f2b191a3c224dfc261007a587467184e9165e36a439586f30f06218c4df8f0b15462d624dfce03168a558c779426184c200f4671949b1bd226fc50e961f160a13a4b824b058dde1e0c91b88631cc62c2c2748b0496172a8c5854b059bf258c46814a1d9622168c33d86ef09d223243c1923f10c628742a28b0509262a8ca3f81431cce2c32582c6ef0cf61e0c91b8dfb2c62341250ed237143a2c141078cc115ce334e16d95ca960b48dca5e82ed05b62c1250eccfb1c9e37c24dfcde904c2338ca4d86ef007a334c3b98e711abe3654bbd89bf1a8e587c382874d063628742748d86943b232491f947f028652b418b923b036a2872738c4e91655357e2d1867b1bd20984671949b0dde13a4464885d247e22446af85451b12124ca3f81431a92399e42588db0e0a22a48f1831b2b31357e6568d7f1abe082c6124d5f8b4619ec2e9839709de357a731ce052c62343a72ac20f05b61fda727c20f2d31) (ReplayFast.packedGroup 6 0x14742b28b0502164dd42968ee88b2b153424d82611a621e24570839d0a821ba42ca97530b4b3cdc2918d9a8b2b126c1308d31041e2b841ce85410f120b84374803d02a6500c28e926d0ad62c1477481210a5a0c0c1108fa11b35153624d86ef04c236d465986830a9a36dc9bf85951b2a148c9ee45958f12126c2a68db719661a0c1308db5073a1504374803d02a614742038e1d1172139c4208d651aee0e4c23891c48a9b126c659868304c236d46a386ef2f225cf46ca852328a10e76138849b143a5bfc377815b0a9a1e843ce949b0fee343c699898d1316340c66384930a8a39c492685a50b4e22e445b886110da474409b84bd28fe499c1ce81110b291fdea4d86832db6389c6a98e048f3b1e2424d8271143a5bfc2a6879d0f4314ac6fc95311a051e7637494030a86054c29d96ff05c6493446088870afe06d4a5d454d8f1209c424d8a1d2dfe0b64377803d02b626f44dd8db71966361c9bf86830a5615346ca977b092630ac9d588b9116e218443688b12832474425e947f0b4a169c1ce926701e216560cb97b28a9b1e2424d8271143a36dc374803d02a614eca0185431b0e14ac17194bb1c3a06d495d449b8f121b8c16c86e904c216543fb87fb0f3a265c2a08b2b13ea126c2918dbf0dfa2b9a24dccc11992168c37e872b0dde056c738924d117222dc460886d11424744443941b1a22151424d854d2a96499c2bf857d0d2e064406989910f421f040a2850b081633d2660c5a30cf65ada4fac5410b4619ec39589f49657168c33d872b0ede0cc493697330286150c5958d110a465b7c0da857f1106221443688bb27da1422595c54113eb083c67b95f32e91265e50e879d0ff616543c482d913ea355c660899693eb19ec39586ef041e57cc6ae94be8f3b1e242ca87fb165627d416c879d195a32e465285451a251e7659587fb0b2a1e2416c8ccd0f3a3524689c6fd0b461cac377815b1b2e472c45c88b7118221b445891d1110e2bfc4e189c10936499c2a6857f064a06440e093130f8a0514285840b1af133363ce85451b2d2cae3fd87f70f121b8c130876f06625ccc2a189f52dbe19ec39586ef1c9d1e766a587010f3a30c2440ced72bb11fee2ca878905b21ba40a9853b20ae14742b28881160a042c3fd81530a76147420390570a865e442d18b2b1a2633348e584e7117233a467c888d29bd2cae2d1867b041e5aec17595f31146237440693c31122093c9f783170c5a0c6c93384e71bb91fee374905702a614ec28e84070a865e442d18b2b0ff634fe8e58d4896574e7c45c84e7111a35aca6f8d7c910314ec3c490570aca15a42a1947d2f221fdc2ca8b2b02a614ec374851d080e0b8c44049978b4619ec66686fd2d712206a5d81b503a234fc440857f0a56342466f8cbe9103220c44088a123a24f0c127831706360cb49338997018d34fe33d872b0dde083ca56852b2be637fc689c6fd0ff64932595c1530a761e24374851d080e415c2a197910b2a2cac65c8ca519bf1fec8e54b2baf2216545958d4b0dfa1e7460e4b2b8b2a098401e87011a7d1fee45c88b7114247449e196c524cd1fde2ca8789137e1fdc59587fa998319ec78b4b2b8a8219ec39586e905b22cac2918d9b199219ec39586e905b22cac291970e965715047048cc10e022b9e6cc84e719b91fee5738d968fef1e244df85950cf61cac50e87f716561fec291964d239234223fdc7fb1a292cae3fb8a1d0f1226fc2ca867b0e560b64377820f1cce1fec71a8d128fef1e244df8b2b143a165433d872b0dde4f7439587f6937f337c4df4cf78dde5af2673c65529f2142a2cacdbd0b2a09c43c482d90dd2098469a85410b4619ec39586ef041e5aecbab87828b2b09c42a087890dce0b6437482611fe2054c28e97910aca2c140858db9080e150c2a0867b0b2a139c6738e2d19ed165620385430b4619ec39586ef041e5aec17588a30f06203432a852d11221a3c9f7861f09ae1654777968f1dc538b6296839308e25cda66fd7630a823fc40a997910ad233cc7fd81210162078404d8184960b15048f947898f122c147a44cd58a4e3b4264fc72b0a4e5c7260ac49f19bd2c16582849f193e30543c4854119aa330c38082db19bf36642738cde9b3318b4a2e96ad131d33565828c9f0b4619ec60a8789041e590466a8d989ba755242e74d9989ce374a68cc7130dd616fe2de85be993f1e241308f4e960b30543c48b051a32083c3418271143a3d3437e96f70c5e321a582c4b70b4619ec1388c150f122c1437e931918de19ec39586ef2796149464f4b05896e09c450e8c150f12347c5828f4a993f3bc4685820f2c7d30563c48d9e940301549a34789993e28046cc803d1c5a1e245818d530a8a1bf4291924d1b861b3c98c8c149aa7148c3778d528f1338b464f8a010a461cb46cc803d0f12127c2a08e3116063956b878cc69c631a0c6cd4e2d993e28046cc8e311c59393e0da94ac9c9b370c9264e318cf65c02716c789093e150433d8c9f1402148c3968d991b363324291867b1ce938962498dc29c3b30ac95b4dc3917222dc43691d1280a14223cec5a30cf61e7269fc5a30cf630b4a1b9670993f2804291872d1b321bbc69f8cb30d06327a69fca011b322b9e33d86ef0a461cb470e48d78dfa235a500cd3f15ce1be4500849f039200f458184b71b32370c6878f39041e)) (q (ReplayFast.packedGroup 6 0xc5a285c1b30675094e3a586f70b6a1a2412d86710cea118c20d838106ea178c30f85e9005e009401885830106101c0ad864d16221aa43508c2b199a4a34064809305b20a3415e946f01ca32cc39d85210a82142c32087251986080c1318b0f21ae45e48c4919b0076094a661ce0f19123a547a28ed32c2a3c02587ccc1198637ac6338b0f1dc1330e2388dd91d422c3c62b4cc19af211c46b34b0fa3864afc173450b9e76142ca2681808a17142c4378863161e3c6a659c74303121dac32484e728992c463a585b50d12096c338867508c6106c1ba85e3004a020c6598541162254b431e84f896231adc9a180b116220c5a659c74b14421bdc2da868904b619c433a846308360dd42f187430e421dda3a5c5b50d12096c338867508c6106c1ba85e9005e00940418cc71442160c34485b504b619d4338846308360dd42f486f70bc614fcae4874319860b643b68203004a020c14680930b363dbc29f868f1c5236e43828cb3018e052c18b81830636042c9db874a8b0716d4344825b0ce219d423180830836009401783750bd2160c6608cc785020abc9f093ad09ca5132660c25b0b6a1a2433886f70cea118c20d83750bc6160c29f8743005e0094041828d0126166c2728cc099870c64189814b25b9330629f94bb0e2a052c0638cb38d4a13ac32445838d1216d412d86750ce2118c20d83750bd2288438a85e30c3e080c1c0802f004a47bc20386f70b06024c14682bd01ca32cc35086490e3a22e4404886110da330466684e7092e080c661873b198d3336189875b0dd5331e16c850b0302042c17594971b11142e0a1830d0a16150c7ff4cc3a89a0622660c71d117e1fac7038c8123863cca659c7150c3e1a3c37b877713761d0c18983170a820b640a18cb3198256ac6dd4cc1a56e239c2a288b910da4efc7804cb39c0e395c79e83211155160e38a8a210b6a1a2412d86710cea118c04186f718561ddc3a18b1106321b8c2c14c2b8d52031c19c8b6a8b071c5437b87770e862c4418b82bb240e160c2714b11829605e406382af051928862da868904b619c433a846301062c1458886e31856054c29d9067062e50ac9038a21156530ae12d85b50d1219d43388463160a020c20d8025182a0c5c0a580c7059a0a340bc817128560c141ad4a21960a1a3c37b81530a76419c18b92190a86481c9ad952b0c7a187c4738a20982b0cb49b34b6b82960c5a597c689165714fc9e04b1181060c64189814b02a60cb4063802508352c1604982cf05192bce256841c95cf4c6463b4ae18c5e305a102c4930a4a0812533c7130c29291e2d194de943b1bf43808e2a93eb083cb7b49bf82a614724dec4e5007926ee05880af0675265e1c2975e9323168c32a498d8c463d924c5c52725e91fee316862f18ad1fde29285311bc11e86156833a8f3b1bf479e47898d1e4b6a2d3c321068116963178c4a84c30e641304595841e59422bbc55b280515361989372896f155c82b447da58e11f224dcb11026d0e763f98272840b081446443958c623202138c33902960c52130c3971cfd07fe1c9863112b1072619b9283062500f613881c9007a3d0a0e4c03d04e2072470b803d04c209c40e48f5b1a46369c1ca95f2839307fc296852103920e74138803d09365b9c16c86e902a6415cbc8851d0aca2c1408584b70dfa263c6b944b79b5a499470d449b83fe14ac138803d1e1507fe01e8b03073a09c42a6839d039200f40ff8b030dc61bb439582610ede0cc4b9985431c9e5b7a0e4c271007a12dcb73803d04e20e740ff85770df2127c0e4849b0dfa2c0c37693708aef09c401e85a7143a165224dc72b1a5219fc79441ff873a09c401e81ff0b4a26fc24d85232d96394c2bb8f308b4b09c401e85a50f122dacb73478984e200f42d3c4b7165d16960ff839d04e200f42d28b6b0b4e335c33f8d291a1a2bac37e85452dad169e39586ed27ba1bb4523449b8e56126c66b867f198a34a46e88aea8b4b07fc2cac39d04e200f425b854d0cfe33fc6948d0d09261bf42a28e4c8a9b1cac37693dd0dda36b469497950412325a24dd6d50dda5c3c9f38e1a83ff09c401e97912dce07fc50e803d04e20e74bc88b032ec61b8c16c85410dda1cac24d884b0e6a5c3c9278821102237146628e031612042c92d82e7038633cc18d95ff068a050c36186c50b29126e37694511a8507fe24d803d143a1be45819791073a09c424f87112bca07fc2cf81432dce1bb4395884b104222e42a6970f1b8a2c240e1925b27965e541a2831b0d8a33142cac72b04ca398a2a6d1cb1c05126ebc8839d0dda1cac138803d1a86594cb679450873b00f46d08271873a3d2424d854d04e215041ce878905b21694661870118291536130839d1e9d09c61388a1d073a126c2ca85a30e561bbc2d3820f0a9a57cc6f985251c01169e67e8cc320d6342a2cac49b04e228741ce87890dd2054c29d94030a3a150c20385950b4b083caf98e0e8b2b330c66f8d1e8a9b19ec3958a668937367c1cec39d09361e242a685950b4a169c2918e052c82343a2d3c78909360e742a685950b4a0b6401e8b030dde4f5c40882e7041e2bcc72a45a58a820b643748153280614742308b050216263cbc896fe8b2b15341ce854109361e24374826115c234c42ca8f6d0b4a126c1308d31041e2b841ce85410f121ba437781532806) (q (ReplayFast.packedGroup 6 0x55b63508612a68b006c9a2554b841a374aaa4c68b0bc93cde2348f36aa8b1c442b887649ba306b46e846158e1e1a8430a5543894e3662817d543205d072e2bc81ca93eb1bf434189f4aa631be429c8742aa431514aa5411d81de063c08e54bf8e820a32417c369081e20bc1d045158a2a0c628afc68904b60c5c18986e7020a457c33a52eb88d24baa859d521297e42caa95c801058d549e07c80fd0a3154962a084ceaa43058c85954fb8322034c3d454f988de1acc2348764a32753e48b39193048245f2a7cd4f9048e090c8b654f9a2c209148ac4e2f8a8a474491f8e2f0e91539e3b783330ec9536e1c9817aa9af007403550b3a176057485954bf82c2446aa5bcd43296e3282a5ecc95185e083c60c4dab8412082c6d54d43a97a52fc6494ca5994a350c1048cc4994b08341058ca4a97f188464c54bd8c5218bc7aa54b79ebe18947b254af8c623d7aa55d4af018d52362938be2a90318bc5c05477a412484aa3ac4612a2151ae0fc86070471122605780c30911513e00c944ea8a301e403b90b0a4f30a6c93c91e4a89f00bc1d9543d827e42721ffc0e307fd50ce023821f043250c634585e2a85f265c189542d8b6618ec2f2541183f20ac4946540f9fd2011c0589200a80b5d540d18182a7f3011409453f381be078244ec5f12a361fa444e8636a7df4eec1e093ed8016004411153e7855e4bbc8f853e38cfe1a729eec5ef078e5a2c34e457d88aa11242be510f8d0e443a9ecc05900b60bea9ebc5370ab614629e7c2b904794f2e28c851d08c20dd460a9768941714e45054dd3a7961b0c6e953cbaa4e1c5a738c6f31ce14ede221847aa757015411053a98a664e9608a84c2a73f1bbca3b86c30d8257d29bac6e50a3214741c189cc8f7b1ef4261537188c2106a9b3c4190a2d4d6e37685352a414d1e3768535279d4cee02a8da0a647159c83e53098bee17c48d152ed993a4aee33e8c669dd31a04774529584ba095401e528382fe1d0a358c4250d614996225836d077d4976078818d028d49560ce8138a48319ac974510f8b6a19c2477c53911dd29ae18d8a6aa1f717a448850f1874e1a2ca5c50ed8b761f9a873c1530dd20c52552c449038a4bb24f9c52d109517e606a8344845708ac2fc494782a60c52493c4070cdd246608c949c8b07160c02b84e714251bee29596c08b071c44389870d0df6136448c8aa5138e27cc16d8a7b157a294caed80bb015a019403180610042005448f8129022e160c5349057128e076ca4e81bb100e439c87890ed23a217dc178946a8b07045c39485451546124c87d910f0b06217a48cc4d90e221bec3718a7b123226a44e4924d11821eec493852b20ae26bc2a28e24924f23cc53d8935124e29860dd8140923329ec48c89d90a56599c47b49198df6493445c88092482495453088b910c2293c5518918a4ab136482b5241926a527291dc71100ca0184253856709c548d629984c2a42304fc80e505ba06a17dc82d4a0d8d1628342f4520d8fce096cb6147e78d124f62116c1e70fce08b2045c0370115479614d933aa02f04fc80b51df8ede5d6a4c8c67b132126fe29d89be9fe71dd47f951d98cf6539a8e2c0cd261138c629b8e3082a314ec0a84e7b8d1639ea8e1c6f32bc5462e39594b6a313016490851878dde52aa8aec57d285a49428adc6ef28e9431e16782cd018d41ae29387829e431db429b8f20a0cf0114035504f8e1e1ab43b14ffba7521d9a7d4c05307613d3612a83169e8f1d8c15a81c9062e04140ac4f41a7c61c5a79fc113131d3ce61ae8f37855e5192199c3350666031a790c55b0b393c660df852f0afd3bc63198c9c9dc73da433e8eea9da315144544ec9812655b2758c04900d937e603f807d1bf13ab603f80830a39388605a80b706763882745c5b7074a178a661c53b19853a0e41394d09d0307549d64cc3998614749d281ad018d39fe741852b0a6239da6aed75f0a8235740194e7b8b7208542f24e758162559a733c189030a03e4a264e638816563a72ac1a50301394e019814f2ed1393e190878a9c9b0694a144e359f52561a718c55727c938b68b390d904d2462a70ed0132a8a3f8a704c3a50946133a255c7130955381603f80810631380e8c390c722b537e605580b52bd536860418da09ba306cc18a474b8a5616120a8c1510e953716991851a9b7f0aa41578670890f02bc2434d478b6a17946a38dbd80aa178a6dbc03b2469021e37381f5010d36d60d48da781fe04f23ebc02d0fad36861ba80329b371bb4a904d998702106a405c80b05cd265e37486e7132d365637995249b0f0aec35c4d778e0a503a6b2c53b095e05441c7853b1986146420e8151241d05360a685189abb047c0a7977092a7015c4a98cf799ee40926abc2c104dd092610482489aa70f7482d4d478b6a19d496885e49a671bb42ed93ca99ef33dc8274d31857208e2691c6fd28650ef637e83bc9a27070c687c52d1a15331e66397549a1711c42c24cfd88e2535a24ac67d092933de120903499e711c41f24cdf80a604a240bc81711b9335e29f95c8999b03ec07e86ea8beb17d48274cc7834e060a661c53b0a2d32ce2548384985708a49164939927214ac7584b118e4a466a587cc8b04523d1a510c09303091d2e25785188beb091481a45838bea1b52129c5b50d12096c3388a2104a6054c29d90672112) (ReplayFast.packedGroup 6 0x4aa555c425276d2a9e5688ad502322afa550d2c708f5003e9439189001e0efa54dd063206a090c8124a97863206ac1894a9395922f6c08b8ba0951717d48314a5b810e086a51dca5b14752a06121900e94cb080c1b84a5b94b6070c0dd8b7294b731240dc8b7c94772b5c56981bf157d28be2b980f5018d287e7f08fef048a3f7a507d02f143e283c50f90229457038c8334a1fa05e091c1219032941f091480f4a058d0a09ca4e9c04900d5268e070806e932b14cc29a8eb49313124c4b0c67d193d257624f95ee924b14c4aff491d823256b200fc01f138906560899538803f065400f807d00fe042c0c0891c803f007c49288111186472c4f84925810201fc17482d9063123b629f9332832b271447680b5015624940ec853f032a042cbae4195832a257451d8a650a4e1cb45498681249e0b6c4f8495d832a299451d96330a4e2aac00f867d2a71249647681d5124a247648e81131289249600f8715060a02ac00b9201004e23b40ea81231fc523b647680b5015607840ed801f00fa0204702976506620b641a694bf05125d741018abb0216249417589c4924b204446193f491db0654492801f016a02ac0ed81e10dda020c04088ed1c0a5d9401e83310dce0c6c33b8abb0d1e1ca4495c6fd24d524964928a2f0a4628aa492c5270a5a296a478c6ed2e1923b6495898919e9065605a80ab032a01fc71881da832b14eca3e401f803e2ada07ac0b9016a020c03f8dc4803f03d40158027002e00a400f84ef2a31007e4ca80ab032a005c05a801f03c201f403f8181004e33620cac4e90329077e03e80810e720a3a0cac017004e049400f80b5015626540ef89a30e1602dc03e80810052187c47689250e4e1ce416a819511e1249600f82fe91e3005c055806b010201f4144807f1fb23f6c4e989251f81007e01580f51346007c0558083004e005c040802900fe187ca63806b06325da426984d709d20b641a483470a3e04a49c394a311da0864478894f9fba091c7f048f1929e23c44ae8c8d12c1268e1e680f4932b13b455b4969811210fa4a0c52f2c3123ee9b286728f8320d4932432b8be642020cac28d043103d607a861f11f60cac0ca808100fe187c3e0976506620c641a389a30dc6531455347c1a90e0cae0ca80f52eca250419583310f81250603e80810d160a323e0c0170052187c10c89d308122652195c7c12eca03d4b1980b9016e02d403e808100fe187c19d83191b0e268c3718a9b154e0caca62834912d24e1c12289411f96401c0af90108f8302dc014861f251a020403f87c10631274e03e80811f92274c7e282651f95274e13382692045268e05b80f52c6602e435c8029047241e42f9832a91f702ac00f80b5017202dca5596330b66185c30c870f0d691f063718a8083d342542e590a081eb03d40cac0ab002e480207ad00103d203d419585f3154e065405b80b90d6d0cae05b80b90d6e02dc01482390f8103d605b8029047203d419587c1a08a17bc550432b8be62a9c0cac5f3010600ac00b808109de13a450783b507b6412c8389077053a112c1b6865327b903d607a85f315162a9c277832a81eb02dc014823901ea0654553432b941e18c44b441958056005c27784e9141e0ed41ed903881eb02dc0148239016a009c07a813d1fe903d605b802904721d1482690410ebe0204818807f200a40dc14f819501ea020c81e844b00fa3f1c3a2805d016a02ac039902111f60f5c9328833106e20d43e0881b0f46051419580cb02b60cf40ec900e91f700ac00b88fb0c460f6c54b903909d20ed247dca1f13a613a447d89a30b622812810c083207a0db4225807f200a00ac00b814920421f0a826c07f200a0654041903d06da112c01580170a06155443c9021906a0efc1eb83db076640e2800d02120022ada823c835078140a641d94faa003187c38580b9016e52c48005021a0421c3c05580b7017202d400f807f0c3e52ac9878618a043408430f8965156d408619882fe9f933f24810826b208d3f3e38785bb2ad92ab61db840483d340a42f680b700524a3481d8017155a0204826824303d24a8c94b41e98102413403e81e91f9d40a68148a930c4a25c2b20c4a70a3d41e684085f1207540a64b480b7002e00a411c903b04862ab610f9028953758cc040904d010641e48408653155a568c54d55898c5e0834ac492b6ab5716ccad5563f8e5619f429a884aac7b09e415683190356031ab1bc7332a9718bcaa556358a5e14ac5ec4f238b6a00bc12d82e30fce4d7418c846302ae106a66ad6f119aa3c8ab19c08101064d72aa7c68b075a553ab16c25b06e2026614780db01310b7618886ea821f0b7408782e8ac4714bc425561f857619c2b0ed41114cd58563408dd2ac03309c6ce820b195d4d4e02a9353076957deb7296b11a2d57d636882e699c7431c671559d8d065672af5c8311055578e2d09488abb71b7470255d997c2045c5d255d59e16188478855bb8dee1bd4a5b527981aa49e2adccce70816196436795b899cf19f4205852719cd299e53395bb079a192aae5c689257f16ec338468d8e0e1a32124d2bf04913ce619885072bc229143b78f3923bd56be2dd86a10ce156b6299924ea7231be49c855aba8221872ad3c33106b956761078dd296232c448dc5599a8325412ac9d269251d563e326840b084246d2ab9c2570631)))) (q (q (ReplayFast.packedGroup 6 0x22ce233818b055e3fd400b801f116642aa814c29701a2063c0f3822f0fca4a0443d84d72152111ca8585791c6201ec84c90a50cd64874811c4fb0aa123662f685f32156100c46c4fd98576038496a4dc5a12e079c85180970fd21f8c940883b08a60a942fb805b0c6a424c57283c72142002c0248fd921520ffc853889d1b8a1e9a7ecc6352126064c3d180c900d52afe15792ae906f46241df423183160a4c14d8ff5213506a61218245212a47ec84d41a3a50228da0c5c231214e062c22390a90346135c851418b906e3f040d48231214e22740d190a31fb2425c0c580af07e214144d19095058a426a0d4c231214e22747ec909700ee028c84881a90356423c006909e913b034c80f48378bda068c8518fc107e2068c85180c3015e535c1ea41a39f82068c81143f587b24d820d1c231214e11141fa908f0352424403b818b1fb2425c02d81a32126034c0d7909f05461e8c41a848987ae100c1fc90ab267242821fac231214e0fd484980d3088a3f6484b805b031602bc7e0889d213e06ac8488077091220dc3d18835078a0f5c0374837891208c485383f52126227484f81b3215215e422280d31f823f6484b818b01860a9414e8297215a426484d902907ae0fe41e290a1106e20d443d88550aa611e43a29241157d40a64d18fc089133f047ec9097015e122244ec231214e0fd4849844501a63f047ec9097015e0a8c00684898be64dec85543f59fb222747e042318462426c9c78fc0846340a48558fc10c6a424c7ec90970316091414b80d109120f5c1f683f5214642842f9836727de0f0c11850299f821004811c0af00dd08c60538fd9212e17cc2288231215206c40d9908f05e2427a810c0d1203f424c808c6351f813f667ec8fc0a00f182c11c4fd981824a340578fd88ebb137c8514637852a504484c436988860da420746358c6a401c851875d21564c4484a8637201f0ffc853500781be0fc40374fa387da535c8f6489da12e1d7485580df1f4642b4803909b258601bc900909507ae012412181e911393e8e84b8fa32136401e3ae90ab048a18d63ae90ab01be0ffc0379311214e0fc484a863521453e8e15780df0d620b5231ac6351f4518e6b2e8638801b066c02c82f1000e1e8c3bf87e3001a08ca003c007001247f23efc0d505260adc1599097213233646c39095252e1f7c7c250058bda0f5c1e690a300ba4a62235c19d0332064c8479091274e424a075c2bd08d606d41f880eaa003111c9704ff580be0384063429f80f20a7c3d14fe1852e0a7484d92ff21313f6600d92008f833f243e04dc5831e37123e0c0d300ba110c03d937d21363f2c3e087a30326063c6e290a89f970a4c14a82970536426484b946b21593f261ec90a100920f5c0364fc58482079c14b844500ba0354059846908c642a4852807b1f8a424c0c9951f0f4617cc41a90ab24ca0f648fc90a09f8b01ec222805d1f8a499441a87a3033a066484793a72121292e1e085f32155226e1a3909c905b07e40fd831283fb3e0c0fe81fb15a11ac61a9909c8c6b0d9c7e28445077e172c1b38833105a1ac431a90a48c6f091c7e08fc9213518d641c889b1f8a3f0431a8fc908c6426c31b85ef215a17cc84b82b900c620d400f844500ba03545258fc101be031c0c581a50f460a6484f4fc9a13a18d415780df23e918d643b90a106ce3f1485682c90bde510484d88392586226c0f486350e2a4b3c84e4fc781aa11fa7e2c3d91f823e8e43b90a0949717b403d90a500f242641648a4b21593e1613293289f03114c1e24f279fd24252718c0792a79371626d908e9b0f091412090ab212a3f0466c91ff214d336616490ab24423f025c4cb8910a9327e068819304450bce1799099252e1fa440f869d0c9a194c85287b78a264872179c4650366017ca2380df2126063c179469f88a6115485184e189ae42a2111c5f1048a088c03c807721320c3c8484223852e016c11187a7254e07940f5887d04c6426434e830f0c9a0c2cb6843658d3a193420e4323a11e138485442f389c2423a164c29b01aa111402e83dd193e0c8c8f28245048e3f0484b9095262249d4849909f03220b24a20836500160db43d482f3214a207c2bc9325215219344e642c9993e0c8c8f28247212a3f049889093048a425c93a909f0322035414d82c904c6111402e8839106a21f43d1932500f219343db909886470c8c12282471f82425c84a931124ea424c19f909e8647327c2f783dd05360354222805d1f023e141638cd9078220e441a889b10fa215431b8639264a1a7c9f18f2708fe14b48c388c911b6227ca0d87a30646152c9334cd98536035464f82c70bde0f74222805d00160f1441c8835113621f442a87a30c721a7c9f18f2708fe0c8c2a5852d1179327e2f783dd088a20045c4c83507891e965c490930f4a03fc84881991893136c8544b89831a36d48484b7d96fa42ac12192c321292df64d183f321464e6485080e100f20a9402d85f708a60d9c03390931f46427c03783d708020f0481490a695cb17dc1b38453078d17fe30185fe87d30fa44714addaec250e4b934ad78d061a0467c4ad3a166529a568c4dd09a61baa564d1cb1c352b065608ac91712045c5c34ac9822604546554ac195ca2b0408c8adc829b14ec0a64abf957e444421590a6957f10c421290a4957700741ea412b80a6) (q (ReplayFast.packedGroup 6 0x17b4006830f213d0d9627083ff214e22742248097211e01649be909b1f9618d4849818f0f5221fc1f985790f0e0d9481190a486cb0ffc8538eb128a90ac630581fd04750aae20080e300dd0aa623182af1fe90a8e31a90930af2312214ec44507b24cda0fcc4030c6a424c3e090a5088a4df4037806d03b2426c05880b30036007441c829b047221f42f683648347428c16490ab0806068c66c8dc52129068e16490ab0806068c400883503b31114037884500da02c4850801b07b20d9c11c85ed0781068e8f2833d25be4272084c6352126111423490a91f9215e47e34107a146425c0839095021242b41648fc12156100c6e24107852e017444e844119b242b42318469214a42a403d836d053a041a084cfc51f81041e235928a81db426c810846708be42b4852823903e207e484a9099048e1fb2053c5b50bd102861b983e8812f001c0c5813c80e307f411c401181d22afa003cf83005e01c485181092122041408380070882114c228844b088a42b485490a5214e144c21186670dd61d642c586ae800f407c05080ed215a1e9400390a903b2025c84b8071214600448478059014e00640c787a31f8220d424440ed803203b484d92231f8103b603890a3012e425c2fb8007215202840ec8011211e029c6c3875d031e407a050c097212e01c48518011211e029c15180a1055642b42fb800d213e0ab4159909b2132361c3ef9297214e1fa441d844f15ca42948f490a08143031404b9097000e42a403890a30022423c07680a1113a4084853909b0aaa0abc1548139215a42643da85f703450aae04b90970022423c05380ed05760ad484f909903360bc498242a3812e425c00390a902124244008908f014e03b428990a500f60a8c15590ad0576427c0cd92f285570a8c0849091000e42a428990a509f6025c84b80712146004484780a70bee0034208909f0ca60acc84c42a3818a001c8548011211e03b4050889d2042429c84d8555055e0aa409c90ad21321ebc42182a2812f292c04b82b1213201e405382ab21364084008908f056e427c0cd80191f82401403642a38212424403890a309f6144c46790a483b30084013818b01922274063845b214d001e0039097002201c42a181092122041c01695830475001e008908f000e0bc43d5909e800f1e9c84d80712146076485685f705460044847819d014e03b43ad80070efd1eae3d3909b00e2428c0ec90ad0bee0a8c2a1818b213a0d1c81b833a8547004484780ed05520ab484c909f05e20a8c92a41d98f4e426c008908f033a042484880a701da062c157903d0f4a1dfc3d582f12126427c1a680e5029e07623d2c109212200bc3d247ab8f4e426c157903d0022423c0ce80a701da4a1c3bf943d05e23f047ec909e8f4f0044847819d00e2428c02c80a7003240847e0863521261e9c3d4883b0913122403647a780f2426408490910022423c076830f213e0bc43d592548f4b01e403d9099214a118c335815708451d769dd93ed078d042601380210022050c01780192ebe04223adc0712146004484780ed0042009c0c580c9113a031c853845b08ae42a446290a480e33f0403883cd003201b235ac0e309ae429c22390a88aab00448478021004e062c98580e9213e4be4178909680e300bc038855507a901c600c80b300e215561f88fc085471ecc51b4097805a08ea008cfc1002202c49b740118eba0a8c8568097004e00840c58011018e0324525909701fe424403b80a70bee114c8089093031a4eeca9742a38546004435b8f8301fe040408186b50eb64294307855521451d6e33583188d6b0a8c00886b48aab009c010818b0022031c0648a4b212e03fc84880a701da112c624805b00ee066498987c524e10a8e01380210316004406380c91fc2427c525909700b603fc848807702060404053802f1f061d143ad875f0dd642a40cc9033214a1134281931310f6155204bc0270022292c84b8103020200bc7c1904b2156025c85183ef0c11025e013818b0022292c84b8097215a361c8174097804e292c84b8011209642ac7f0909f020604047c185ff012e426435b8101020617fc81c86b2812f03fc080967a802300447e0889d201d00463d2844101663f8484f8a4b212e016c07f909100ee029c00c93130f4e1e8c3e29281106a0a8c856904d08be428c2fb90770022025c6c3909b11360b5283bc44101660f041eb807180e23f02826c0ff212201dc05384411496425c02d93130f8a03b4852927118910a8e076846908c60a8c854504b83160914817d02f213540f601080270316032444e80c708ba429a7f0c0ff0636040418a40a7814e0a4c525c02d25190a8e93890a4853b3f247e040a78526009c0c59097052e426c8179097054a42b423190a508ce428c1b68469215200847f090a7053a426414b909b0546427c05380ed061e424428192710f861f1c41a884711ca42847e093991f92292a7f0c2a5215a062c22e8fe0a0731d6c33486eaa06f58ec18350338cce1072800c193200140c622482a70f451ac685186b10bde100c85546b1a1460d9c22283d7078220d442a88d2853f42848518367088a017404183d7113a062c2309031215a1ac48498fc100be03847fa92f925f60ab484b9099213e17dc0c89047053d1ac60c580e50b1e1ac40f0503183161184157902f9fea3f02811d02323dd) (ReplayFast.packedGroup 6 0x68e0d58e54831f034c9bb418b92264924754410988de1adc2318674820f036c13c946281db0fbc471409781624a32038c4ef061100362bc8552800f3f0404b85ed020e001c0ec909a800f041c04b85ed000e428c03890ad001a42ac00f805f031603b4853845d23d6031c85082b9056a0f6c1b39097213209141e1929681db041c04b85ed000e428c03890ad001a42ac00f805f031611141ee80ed0572031c2318109214a21541b69046820f003485580b101c2426c0839097031e091c793418f812e003485580e12136038c853800721460f7422285ed031e423c15181a2831f003485580e12136038c853800721460f7422280970bda063c0d1cb891f8d063e04b8107212e038c85380e1213603242f68007214600348558635212618dc0c783dd088a01740d188310f3e002c1e041a3831e0f7422287fd0596070c8c483c4820f001c851800d2156038c85383dd088a038484d80c9016602c404b85ed003e18d4849904b052e06a40d14097800e428c00690ab003e18d48498097212e17cc08380b10166032407080e32096426c85381a3052e11141ee81a9854655649f74107800e428c00690ab012e425c2f98071215a007c31a909300be062c07681a9213503b684b800700e242b400690ab003e017c0c5824501da031c22e8107214d03b600690ab048a001c85185f300e242b431a9093056a0aec84c909f01da4a5a0ecc007214601c4856800d2156007c31a909300be062c0d4c011055e0aa485380c7214a227422283dd08d20db485483c10af220d442a847928aa03ae0249200812f01c49e790ac800f01c48568007012e425c0fe8d30812f00348558071215a22cc84d809701c6429c0ec9095048e18d484981a910b21e14468909f000e40842338f83052e3e1416582c721320cf413180eb1f0e26ec1ea830b1f69076602383f100d906a6003800d215601c485688b32136025c07190a72042119c0ec83f107a9001e00690ab00e242b4459909b012e038c8539021003e017c00385ed0c22425c14b82450352200440287e310b608bc0f281e7212a011c01981d986e60dec85090a507be2aaa0d4c1a9213201c485688b3213600348558611212e091414b85ed012e038c85390210c6a424c0ec82c7211e098c0f49029212907a602392d0835301c485688b3213600348558611212e091414b85ed012e408431a9093252e1f8c40081d9211e063c35a8e30812f01c485688b32136119c00690ab003e18d4849805f0316031c14982b9056a0aec84b9099213e09140f580970bda08bc076c7e31002234204bc635212601c485682bb213e064415a909900f222cc84d800d21560ae484b824500b60a4c81080ed214e234440087fd0fc61e7c93d844705e20c8a038c00d2156025c2f790a30be2425c2f681a9016201c20d4c00d2156025c2f685ef214617c484b83f100d650fc55d40ed81c63e8a04bc097201d029614d87a2812f025c851800d21560b2484d89a3012e428c00690ab0592426c1ee889d0c6a424c1fc90a1053a1ac441a90a910aa0a7c55590a4812f003485580970166116422f90a7214a029484d80ed079647ec4e990a128aa3a440f483df1cf103b604b800d2156029484d80ed07e206a4a1f909681db326422f90a508b2429c059800d21560f2c8fd89d303d251547488c62814b025c22f90a500f618d484984652152064c22c90a70af2227422080b30536029464c896b07961e1c4e99454814b0af405980c5001a42ac1228247212e425407683cb0a09025e00690ab003e017c0038097014a426c1228247212e425402381f100660dcc1bf9432814b025c00690ab003e08c431a909300be062c07092fb1fea4be484c82ad212e01e40f58b7d213e016c0d4908f03220fb417890a7046622743f19030812f0034855801f0316025c84b80a52136038497c40a5812e425c0fe863521264a3c84f8191067e0ffc8538449214e25bc4b59278812f0034855801f046218d484980972152064c052909f0446426c81081f911a1088e04b90a9014a427c3a386352126064c22a800d2156007c118805f0316038497d9099252e38c43f2889d10f6429c1f692f10919029622a800d2156007c31a90930316327c84d82ad1fe9025e00690ab003e08c431a9093012e02940c8818d213e0bcc8484097801a42ac00f82310c6a424c04b909b204207e4468909f0d3e088a0fcc05b001a42ac00f805f000e20043fe87e3277208bca8d90a503ca42541bd80470065025e00690ab003e08c402f818b01c24bec7fa9099055a427c0fc82f1012e423a0fcd2970fca206c194833d252e1f8495081eb04a2098c16841d98c6a424c00388d12556427a0d1c297088a0f742f98fc710aa20d43f1935e801b003485681a321460fcc471801d00d9068e00690ad26fa426c7e583ff214e227431a9093012e423c0c78059088a100c0d1943d1d624884850909507b207e43d1883503b20a7446c909683f301e44aa90990482425c303823e834718d48498097211e0ffc853889d26fa426c7e58403088a063c0fc81a3001d07e69be909b1f96025c84783ff214e111431a9093031e2274201800b106e068e1ec8eb1214100369be909b001a428c1ff90a703f2425c6c381a2801b0ffc853844926fa426c7e5889d012e423c1f982b1212e0d9403c807b00ee42648529091284e))) (q (ReplayFast.packedGroup 6 0x1c0ae90bea0ab59847b4504f906e3ec2066c0cd21ae035486740cd819a033c8c84837906e330e3fd8e9d0c66324a41bcea9295e32823fec45f2a85099613290c0801f1ff408c8cc28017003c0058836a09b01d403d90b4a0971bac288c51108c23662823c2c11a69410625284cea07b1db482750398dd640de25784ad00652c065fe867d17a1169673285a51cdd11fe224847e93cf16d458087e08257279c09585e8a06707a423187e6a063013410f502f857a2992816c52d2d5140a634485c304b219c2811c74715711e6e12d879aa0431bcc29981192ae9361e6c38bd10a5e3b4a80fc07725c540768e591d32b854046394969aa01f082c1068cb8977f14d42988bbea01b46cc984917ca00b0c8c566811915fd198e37286630a393ff6baf94289fc302e420b851b0a3a481c37286769e6f1d8c79b87649fb3509cafe85bb15a13f2e16891909f932aac17447ed8fda3dba7e2cc5125fa49927e0c76f29e53e8e12d910e9f0f1a0c3408cf48c47188c2d094da9f0b1c0c2a292509f07523c7bb4f47901229aa793c7012a8d0bf6388837305fa0f5278cc6ed2b4939762a18f189cab1a849d748898c5a1a044444dcf8b3e373a719c6ff0c521c5a718c63d2ac9388678a867d1d7129ae4418821038629ac92d4c9f8c5a55ec64f4dd78b6608ba535ca6b0afd110e06784429b9f0e1c1174dc58b521a326c9cbbb1ab2044c58c4d9188c6106a6c5c67d1af12ce6013812296031a949d74af59cf6532246ad22b02550bce1798b3902322bd2221c42908862352567cacf2bb204540898d8a959f2d0c567811916010b2e1658b669b0f14b429a8bec86cb044c29983650da6493a6aacd9d173e06fc6aa4d7faa461f326b2cb590cf62d82698d101229604fc88b4d0ba89e133a5f5cd7b02262f4a467c8cf1cba2fac0dc8b4e99b32d4458c81bf15992ed67a7944918012b165628bb503862f02667d5030a2d330ea4782ea995b2fd46d48f0b17ae3d7a17ec56f05f920163408804993f14acb41495d8df22572544c02d1511195e3948656991f14cc9ef4c558a5e4f1a628c44b2a7d0da6212836887eb11141fa433f8aea0cfa1e0c713078118562dd861481bb115c06e4c4988c64902612c15d24b928de0158a368ac31db42b04bd58a724fa2270c16f09c12ee6343936c971301d4a284b7d8e52585a59ec3371e8d1afe39686be83df0f640f74afb894e330a572c6f32f292afe39691c895770decac84aab8de2580a549c5332c192a2600c8d6495031a04a6146578de6195a525c6831ff928de00b8e20892b149424a49d38a4a51fa4c6c56d2cad255629d962086fb0dcc1be84ce929719bc33a846720a9244e06c957c91c7014492f48d9809e0dd41d9434f869e1d0a468c2b70479233e46781bb03862ee2467d5e7162d231638e88b9111a22ec37695392d5a162a459c52d07325662444c6ed0f061c6444486c329bd22763ad8883110a223445d95c129bd226eac0871c911f15148ae487b8e16568ca94956505723fa2097c12f09c5092e314822904951b2638c87170d9253c242dc63f298d21660e18a889077124ca4b85091073042c719481b9cce0a42402c5312ce50d96378836490031bdcaa847ff8f8e08fc18947fd823248d23f6cf650d223da20a6c56902991fa6104820b1b511f9637a870d2a861baa3f1c6852c451f8633a866f056a1ada333c4cd0ccd078607281e08403097c10047df80a6133491581288f8f0adc11c47c183560cea3dac6f127ed1ece38087188f5f0cc434fc69f2e65029e34380a68f5708342e747a78ede569a23dc44508f5173e379885d0e6a224440885ce8f4b1a0c107888d1012173eafa85ce8f471bcc6e7479d8a5657fa3bfc52b0de6375a3afc3f9075d1d7666d8e8707263ae23adc52d2d8d1d661fe84848d6b1d7c97546078c0e4f3a2b0c70f0ac21aac3b046b18c421bfc3ff469f8ede0d7c1ae8f370ec5194e839842920e118de31b865318c5199e02995d70769099e04282671c05194e62886370722315231bc94b18a118d65498635022a046457d4635967a044c6c246138a6651a2308c70f0ec9182e22b841a8ba3061402581828b9b014402681868b171e0c36485cc8aab03f4ae3455384b63c8c12995fa8a0b03e40ac44e181f206840ac448d8d0a1a046864489adf63b1a0c5c18b091218b46474489931a3d7a235c52d08e2333c68544658aba05321e1c20d07860bb2228c04700d9113e344825b051d108e446880929d2173a200c6f3238d0fce1f98401201a40b42bc902a88032a0412190410af240fa1f9d087203a15e484543ed9b2230946568fd31b250fa6198850687971b248f043c3a94217421e0c5bd07a2184a19fc33f0f390d96299811527ed0cfea7a8f24865300bc00e812286470c8c08a811717450c8e5ef81131b110bce1798bd5022635fa179c115022e2e6a165cc01022636e2164c73906b90b1e76386811e590ac66988670855358a42d4888e85471dd4a03429f8b7616d4321429d85b63cfa119c685011214d48ee423184de4cb4173422f8d1617a2111d20b2e210816343825f29a64db20fec0d1254d07e6190976083d718b42ea41e98d12096c33a41e78e5a1bc410241e5888e067c3cf41d98576519a052c0d10149001622380cf0852140c0a387c70f8a211c3cc840d000a02320d4c73b0311) (q (ReplayFast.packedGroup 6 0x146a19ac56706692556afe851e926b14cc2988bbc8cbf055c5714335894e578419a963b0e1214ec0a89323285604f432f95fd09c5244674a8b250efe359a459d4790d8a5b22449c0150e1e1584a73417b8a620e6445986c30d8a224c0bd4907900a541233bc5bb0d4219da482d1bb236e140c89a48f78d023a72479c6e7211219c2370c25b2d8607a2332c01502a6353420c97688bbb0eb4a7e84ce813b0274a67804b099d145e87389be82af1ca475581570e563a8a0abc8f30ace145c479876b0bba055c7438d670e621b343658bc50232524a28bc8f30a2e1cac0ab8e852f222f0c6d981191221145e47b86650b6a1a1c0ab88f30ab61db429b8653120a27ac37085170c925092130ce8904c23a7a332c66511ef055c27c46bb802a40dc9b380328ccb23dc479876d0ab6194c180818b0c863eca2eed07d12aa1994834415789d223cc2508539120e133c0ab804f11ee1394bc881dd06063e4c7c48f9b02c62b120abc9350bba23cc483871102ad17763958b2311e6241c29c88f71b66139435d876b0e1217740898bc302a6331c7f846bb8e561b0475286bb249924d600a88f3094214e448388f50df224d42da8e092ebe579249ac8f3094214e448384cf07660dd42b38bd49243247c37546bb8e563a6c47984a10a72241c26783870e621cbc35d88b91176223482a858a82af00542508539099e23d437c8e09075a4ff4baf80330dd6055c9ba45dd91ee1cc439586cd1c6e2c8c74985dd1b65241e2748906923f00549974907821623cc29c84a10df21c442b38a0b02aa241c48880bb0b760b72488c7310e561cbc6d995391d49241e2b38711250a5382482c8f70602359c47985670e22129cbc883390e561b34360890502164a14093898f09c6282c5ea8ea5284e0c3c05d49058ace1c4425397911ee21cac7c9890514162f541868db51fb2138a482cbdd09f21db429b86530df5240635090ec91fb156ca2148f78e5a23a474748f38e5a3a3a474c56719751deeb9986e10a6e516c28b46fb8e224f946da94e08ca71a84a7645f58ace57822eecf4705d1160e3448742873f49842c240bf802a41a4a018257206d02ee2dd86a10ce21ce4a764011802a1a243cd825b03d219cc3738a97002102b6072950680cb194c7e64015a1320052030d48f2b99017e1b3839e80af080caf94015802a25b2012c681139d008e3ba929e802b00547ca40218cfa241200ac30509d6160c011873f0a421cec3a08a7b017602b402f8021002a015c27381290ef6076c0b992830a7600944e38a53022e3f8a012c0bf004a106c00a802109ce04a43bd81b500c226a44cc89a50bba26ba030c0bf004a106c03080150042139c094877b036a01942fa91cb1172230443088870afe150c27184912d0e293a2fac77b036a27644ef811727e2441c87485030afd015e27580230e7e148439d874100ae02fc01284e711e6240448f8bd711d214ec47e841b120e1cb424985f506be0c6c47b91cb1ce222e445b859f10c2204c09b978107324e84488863d2b1917d64838a7b11e62f5c47481b5250623dc2eed1cb117223044308887026e52942c2402389ce008a031d01320c215e482f40238046008400a812500be0c1449a8fe2804727b40318057142606d42758a7b0046247c48089210e02341c37d402380c6284c0da84eb14f6015c01187012396230444385dd0df6150c82b8cbb14da57144e445dd80ae29541988f268047294c55e83050045018e55984eb1426472c460888700c61c140da8a7b0a861bec2bf852d1445018e2758a7b142606d42ee91cb1182221ca0f88b910c201940309057148214ac0318491097a045c4d745dd8e0a247c48086fb0a86151482b890680c7160c271402380ae247c295876f036a1c4491d8a6900460d3483587648047018c02f801500462a2c2fa8cf704064ec43a185dd152a2a0451e506b8a8615fc44188611546271a793c0570ede1c4491d87651482150ca0e4a1380ae13ac53d8021002a04a4182877b123e240447b8a1323be248250dc6890ce1284e8e588b910da060c0a189d32a82241a504c6f90b8f14f499940718a72505202bc5c700ae01c450943bf888a0efa501c4fb083527ee3459390939f1cb4835499f85b63c9a4a9c67d231523e63b691e691671a0445945c7933e171c4a989009077149441d45c78b8e267c47945c7933e23e484c89fb09d6160c53d891f0b8e150c4e7870111ed273e2959231249a22e445b886123a2273c490923b120e1cb409b96c9085e23f22e3c52b0de2019403084e32af223dc24884a70e020b6caf991cb120e080c45c872d1d2e212c45883870b8e19e487d49cfa23e23da4cfc8f9004200544a9812909d6280a4a9c4e711f3427447c8021002a04a44fd899f2132286c02b84e51412254c4e7509da132286c4fd81b500ae273c4cf8953a396230c41395f3068a080c15e8952a137133466f48f980c2017c70e88f892a7018c02f8952a13313bc7ca50978d4256d2510c1d11441425637490372127097c18c4e0b80a6382a848c68904b6502c18b86dd0dce06cc3a192dd0fcd1ebe19897650f5d423e2b588ee9deb1b9c37186e90c32524477a4aab95560ba436686d32841422e36f85e6a0ef41dc11d50818dee4ff4ac250798b6e49bc1d285e8a0ef16e40f885e4a0e357dcb00415d82ba05840af90f282bb) (ReplayFast.packedGroup 6 0x5c3a69cc1572e1d330e49a8dd897832f04a468bd0978314d42948ec694eb156c53a4935801e139449a4ba9a9ea287253ac30d13d525e63808535053a2cca49ac63318863274778978718ce5db438092bb2dd522ce296970e8f1b1be45e044b99aa6417a007ccc30b66003c30f976d097216cc8f295488973187caa482030c6657cc621400f801e3a1c007863318ed12d6380924d0f1a46ea007d76d1986003c8f384b91bb2339425a82092be512e630f8157097234e44bc8b94897324d45d4400f9986187c007976d0c66330c25ac61f1ed622cc290803d29ea493445c8861188657ccb668203021612e425a8e911c8a054c86048b3acce22cc3958b60916729d43808e23199219fc4598ae49ed7187c50e8f6b14ea14c462196cd022e2cca53ad24d1172218440485b32d9219e42f19565070e080c53a400fa36e003c1018e912aca19e48e794cf11aa47a48e94ba982ae2ea4459c20311660e1c74851bba37622ca8e9ccc91762474c6f551b79b6635245d18cb50e5646da007d5f323c2003c8f6c72b1c4547a6380970f2d9a1cac08c8bfca3cf3a8c33f8ce4a3cb080c847d5f31bb12ea60ab86ed0e6a2044af98ba90232596c84751e1872237acaf98d78801f003caf986d31c4633245d8867f0a66423a8eac10b2a81003eaf9800f1761474e0448119000d473e299853117a147266f885271bbd46ee36584baa36f19fc4bcc53328a52496380872b1db625e449241fda396230c413901d08aa577c2d3819303f9263e38082db022e263a8c5d49d1aee04fcaef518985de386a17cc13f05f145760ea803c999f1b942ad8ccf11f944d663b86291e21445e6c58db2a22301340288188a20f5dac6165101acce2b6a87dc5670a725382778c72b1de2055a874c5672745439e34593c0a1ab2d442958b40a1a32d8433f8aee9ed71ca43958f6aa18f35e46d9840b1b2d430609b94ff0975179ea268cdf0bcd03f607e8cdea17f317429a8b78a16b14c45bb50ad8c523d9a854d0a9214d2bd63458af4a15718a45fd8daf2cc63c42853d0a718ed42a682086291e2214ac7a250a7985a2f5c5c050a581624e22851d0a318ae18a475050a38c66189c64c5041a08231da7ecd46f248e122a2f5c5eb0c3e3a2c37b801f0bc61b9436f8fd8a1431cec0c242b1847e0ac284fc67d1b654276b0d828c8bd7007c30f85eb0bca0eb457140878dce021a84cc4511d6217aa043c0870bc92f3e2988bcea12b19f4205962aa11f04643da50818a5a5b2283ec5370e85415629a8eb29937326c82a506b893e138a77ec5311df9415664b86291ead326e310862f19350536253814ca08314ac2988c60a07307440c150378df212843755031822606e48774ffd851640c41464fe18dfa148c2a292309fb3238c2674fd189d620da579c54520ae3cb2356c46915e51aae35686ab018d3f3e29596669f9b14b42958eb29f8b1a3c69141e5853207927cac72924d53e26394872b1eb93dee0898b589e8f0f347e74e739e1632b4b1a853317cd32b638a8cac9bbb20dc6ee4cdd89522c8a5dfc5451fe2337249ac935177e39ca6eecdd9033e377445c88091d3a359c16d82e7041a315a79cc0950765047609f811c9e6f106433742278a8a089a793c77503aa0d82752c1192a8d3a7e2988d9a9bbb1c5c95b87011bb93a6e35186a5018d3a4e1469209206118269c686089ac7513c6b146b185b61ac2744d4ef0a193a16a7c87629cf31c3c3d74bc1893e2c8a5decbbd0a6a14bc73b4bbd978214b45de4e538e1e1a843b448f7a34643648d681ef233d067e47b84e9033d38de0a58a949a9b15bc0634ce3860a477a0cfc19f142b1c44508c3050f5d26a62818fc4934b1dbc1a68ce291e323c4212c9a50852109486849a5a33210c486a406580ca3dec21284311fa123c686b91a70856466a32fc29522d5067e47b84e9033d11b62a081531fe23534847909123e5067e47b819f1d3a38e45928ce5134a139474a846d0a5a39f2236c6ef0cbd067e71c826311ee3a747548b251ace139474a81c30dde284450a8157135239f4aa5852d11e24bd440e94ad053211d4236819f254d375698f828a9b4336d4a0241ab83565dba3d5d6370f551dee2ad877a802b005484a4d63802a41026aec0152071346600a90368f5f00543d74d07802a4202471c01511c5338e00a8f36982b00547f04bdd802a3ff24a5c01512952bd600a8af49787005479c469f802a1a7a102c0150409155600a85548b7f00542df4b23802a346258dc0152675076600a81d895f70054b1e4af3802a338a571c01527d528be00a8a2e958b0054ac24abd802a539a4d9c01513652ace00a942e952b00548634333802a0cca540c015279529ee00a8e52932f00544cb4a6d802a2bea534c0151ab9295600a8da094a7005460a4a4f802a5d7a520c0152ed128f600a94d294470054a6e4a13802a5192505c015288d27b600a945893bf005491949d9802a4f82063c015018d272600a91d48067005401944a5802a1292488c015239d23de743815711ee3a744d48910938f17047da48f789da23da4d7c399163523de75488f7135d266648f87e691ef5e4447b85251d1d23debc888f71d521d747478e971bb123de0ab8e9f1cf2375447b8701133126be5e296631acd1d563aa87e693531a0473e49a58d0633924ccd5ff1ac525b62ad93d715e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac6698e21127257fa128c4e504a12496b17949d0406042c492425184a20104007872b147635946cf8d8b158635e26b2c00f0e021c5c38a83071186209c45c88092c5e5274101810b007a24962a0868b141a36841d38eb11c3a06d4492834494771cac64492bb1586319a128c4e504a1249615e8cf728220a2a128c2511ab2397c395970f0a5a391a079ca8902a652ea020c0f3124a003c380867b0082552c07990d11b1103ce2728a3a808328ec00784e50e021c5c45c88a1111a4764ab5867b116e204c404872b008203ca51dc715001e0c1c6b28a3b03ba1c0438b88b910123c5c09384fd24462b1c57c90eea447049c33d954b0d2648764c890ee9e2f1c5400783071aca077478b9223158e4872911c715060e28ec0ee867b2a961a4c90ed15709ce192a51dc1dd1476455c32591f38806404a78bc7010e2e22e440484fc9acb1c54183800f1aca192c27c854120c626e60379355097e26e26b2cd6509ce3c5c4928d89288a552a868c9071af1359627390411aca31da855c345057a0904145941122814016090811f15c503ce611890718410106aff963101e601026c9c72b28e133565868a1d1bf657147034b6196c2527c5fe4b9d8a82139c272849f173a3354a8a91f3137d340e5768cd31a051fbe00787010e2e22e4404872b0fde127484787b28fdf003c3f784e51b0d1fbe38087171172202439587190cfe19f43f78cb4932340141918b408fdf52745e88113166513f66ac8d93293912ce6c48f1d23162d0224ec67f2f1e43446698cb486d742acae18dba85432c64ae28e5684a319f472340f38cf6472c45b872b0e020b6c25995fe80830104a0d85a30e561c0416d949d040e39c49ec836b01e6004c3c087ef093a13f44c893c3054209426a6c5711a9928ae5159062a4171a1429883912375481e7848cd316ad2bde33e8dea81f706d407d4ac38a5a1eca349caf7158508ae2d48693045547fe25282572a3947f65dd81c317d93bc65b0829d17f9396e5f98b57293e36ca563cac7169a533472d447f8de658fa05fd4b3017d035606a847e913b18b444e43cb8d820f2a006c4470019072e06981ca94eb1b8c53a44c78c7a3bc207ec4c701f947e629d94128cc71d043314a89805e2a22826c077209905f60be84cb024d47d639594828b171bbc2c54ead89f6563a116c05b04592a067568a8085531a4415451e98a561c6257dc07d15f52acebb28ab2967b030459e487b8c7621ea102c08104090f2e39783ca853b1c0414e4267857a099a0c7c193031d00360c9800c800b066400251cf8d1258b26a3c5272b712f9e37996548397064c0e54bb78d0e351a4d9d76513652e760c4818326aa36d470e8b312a82149c5a34ac7976e2b1c0e18be695872b0c5ce4d6f8a5235ba8dbd19f23460f648d64a758dd229d49eb4fb5a5ce0ede02983b696530e5c1c98b288dab1bac97384c71f5112ce37685a328ba12cc36a45bd8b7a3ed2883c3d10c3943566f2852d1c1927b619c833713d937ce00794708adf3a642b7833281f7054caa094bb005a03ecb684d418a765504a0981b5012a15fc2a180be924b3d6478589251b5134765838d412cce37ca4e8cef113a23472856d0ad19452f260a99428801f003c2738bc89e2f359486a852b220d35968db8d6516c23c5c57f51b78dda472c4c788b91b664da477c51359552506c5485107931e367a855d4091b652f2638a8bc9217e40f48e7898f286d2f265e4800f0c3e42ac8db8a7f00790b5e14082d6a15744d485490ab131e441a8e9cc670c523b828e7cadb0c5e2d6285fcf0b0c5e31da855cb5f0c522b6a739cec70cfa3cd26adc8112e212f6e25391d297af042c0384bc9a156003c5eb84eb17912f5e73996f9217e2f5c6a48d5b1b112f5e73996f92e1e2f5a5e7ce190c42387a4cacbdb132a2f3a5ccd1cf173214c45cb51cf8a6614d46b6508fa39e423a5ebcdfb17ae2ec28f0cde50a6a2eba7fdcffb06c142d65c0862917f542a685a8c429ce746dc73950a78a6a2fd281ece190c5e310a2b1c48109060ccc4498563207a2722739c00f0c3e39cc53f84e7215139ce00784e71ce618bc5e490a6a3a70f3438996411b6a138a855c4e7001d42a685590a8a36f13ac00750c1acc62ec285fc72b1c463c548f48db2a16b18a470f4a7f879a39ec2d98a7f1de1428e5638535165942765ae8b0906422c52847ceb90a6a2f7a0d8c1b1035e1d9282ac15520aa146c3748dd0a0ab055428e4ef58dba3bd27e6c3e709c53bceb468eb30a4e3bca5d6cbad20a93bf62968efe9d9b3f3477e8ecca0ab41545ec4bdb932a2f6a765cbab2be65a926c0ccf90a5a347a6b8cecb1b0214c46b8502da05a378c2988df2a05b14b42958dde9f93053425381512b153ca677f8f2897572eac29785351bc531868168c610a5e2dda5d6c5330a622f325d5cbab0a5a2eb2713c7290e56389a7b5d0bf0a6642d2778c71329953a3616d811907323f226eece8d1be9356e380961297d314d45f4400f801e428a511c14f14f6061c18c81830126166c1a89515144524d629b89349aa742741454ccf8a660464b2f49358dbe333a007c00f126a1c5430f8ddd0b665524101908f2ed9330e062928c81b3036414649798e2a3772007c00f09ca00f449a8d5312f2356c29a8b9492f324d46a98cc312f22f126a9ccc3126a359c49a815723ce) (ReplayFast.packedGroup 6 0x494029465d8b86197281dcdb509b623ba801c6c10d91197648f865d01022f2a1e7c3cf0fc13fee0a9853b095a106428e4fcf818a57a2786c4a92a193b667868f5e8cd302c405986b68cbb11bc48f86690cba02dc76c4f2ba81e12e277dc7290e5a3bea675cfcf0d021a0c6754f0d8d023baa04cc09905150e5e79583971e193f3e67f86851d653d76aea8f1a872f0e441cb8edc9e570e4c1cb8eba92ab135c4aa4f1796661a045ac438591020e12753c7110d4e3a9a76cc5c11796483c35b4a6d87323c6a209c14d082629b2752cf871a4a1a1476d4e6b9cd62bba74bc5db249939c637186e9257939ae3418b589cb70fbc2714e09a32a460c1209168915f22bc5cb4d65a6c635926f4c6430971376e38091e89b9f11bc6e742f1a232465c17891789b9f2d848d94d6f87a23bd26b5c4d72bfa2f52440c881005e1082002c0f100091f563ea81ca9acb16ec66ec4ab19ba00ca62dc5bb12b93166644847118cd313e908900296eb313c62c8b7526b6316a199c3331ff5350680182f12085347668e8b508c0f5044303910e8827104c0634b6196c23a8a68ec4711665340e29e93c099ab33542f885f3234933568ba85ef22fd0cae195903b0bde411261cc0a714aa4d72084c1090ce12f5e5e591f1021217049074bcb8ce219cc041891e876b08dc947836080a7014c1da432b8be20caa092c02f003a04920edc0b10182076a5d7cd9b18f52e7613b8dda973703a49c94b97a0be418c1ef9058897312e4831496d8a6e25b25b2c63b298d2d86aca8eaa969f11c477546b3855e1aca5a3d21724e52cfe29d8800962f27642e844fd89fa14d46b74aed89420a841ba851c95b314a42938bca9597067c6b5448f9a1e123c8e6449d893a162a561cbb11bf6598c6a44a3b841230e24e8c533175d1fde3fb91c885730ae43b149c197ae5bd2492d0c11bf5245e3958af728e1233e33d867d1bc9162e45c88bb111a162a462c537266522ce36784c090b336247bb8d968fdf020403e828e8e3718f44e8468d8b521a4434645c785b63a922a3c52d0e3113f65cb8527173512ce26d8764893b0e1c03844758e1e11b653a86ea871f156cadf436b947a08ba150c4a1071e23ba115c7010e561c62112c4a50dd247fc12b82252b9e0c4a020c0411c46010400787010e2e22e440482a115b208ac1b58aec845701041508b1715b211b4565800f0e021c5c45c880904562cfc48c8db284571be402082a1162e2b64236800f0e021c5c45b8813117220246d9822b01f60c8472d8b650d16171c00787010e2e22e44048715060e01041508b1715b211b46d980fb1cb61a2cb1782031186209c46781dd215511b600787010e2e22dc40988b9101211b46d98b3f122e003c38087171182221c45b881311722024b17949d045603ec9038b310406042c19086f70d1614c45b288ed169e35045a3872d09263a5c6e78e7088db245c00785411b6658bca4e822b01f6080c085831b16ae283470483ad14f6095c4d942a18542010400787010e2e22e44048b611b650a86150800f0e021c5c45c8809008236cc669846d1a065c4463a446d937a0a860208db3001e1c0438b88b9101201046698f150e2a003c3808717054222e440488c3104e11b4183847509ca249223ac041193911b600787010e2e22e440482a1293a042c66988b7102622ec02086ed08ea260424e822b01f60c8476c8f5d139e11b4795449d801e1c0438b88b910121c54183804119a611d44c08541293a042c45d86ed192231944e78c7f09422e7446244759e1203ec63a436bae2236ca150c0411cd503ee106962e8083010458680fb0082003c6e48c431a92332438e88bf0fd60b04104824c81f7003c15080fb0082352438e88c10f762ec40dc8113028103ee07d868b0dee0104007836b08ea23b46a484b719a911d623a87331a3a35247e78dfa88eb1c7445c872b0dda40b4425436b80820dac57b80411bd603ec345800f0e3a22ec02086ed139e381ca98858d1fe10dae57b800f0e3a22e439586ed109637ac2968e0e81f7003c0208c431a9203ec70c42a18082372207dc5a30cf608346f44041808203ec00787010e2e22e43768acd2c7e2cca020c04101f61fba128ca7d2792250a020c0fb0082003c380871711821eec45c880909fa09442728991293a2e8c0dc814084a31c5418387010e2e22e440484fd03ba04348ab82510c9213e42d9954f00da404a128c1dd23e6455a086c1b923f903ee07d8041001e1c0438b88b910122b6c0868aef2e222bfa086cb1915b61bdc3808717116e204c45c88090d16043429f933316d20c8457f822b8e0258bc3c582412f0104365a8872b15fe2ccc33e88b281f708ac086853f04a2003c380871711722024150836b001e1c0438b88c3104e22e4404872b093a1ecc6168d89196a149496580fb1b2d0dae6698c772e223412150c22b021a094402086f70a7e1a2c999800f0e021c5c45b881323a222e4430880905420dac6c48a7f1ace11d425b8d9688eb04dc1c88d788543334c259422b9ab2043412887011ca212dc150410d84a228ec561800f008200f40ad87010e2e230444388bf113222e44368d891b3e270c4e081c310b21d2c2a1844720ae365c38d8547021a35e468984752abe359c0a28a7f0f8a36bc1159312958728ec6ac4a7f8c7a29fa51dc251001e1c0438b88b91012)) (q (ReplayFast.packedGroup 6 0x2ba43808fd31b3636ec38b88bf11320b746d787891b890b7616e8893070e18022e3c09908fe423c5748fd30b8d2ba65748bfc8c0711fc04c8fd316ee180c2e3c7010b8d2dde380847f1fa62ff45f6872b23d12ba67e9822a924b04646af891888ff029c53b83f708fd245e8dd8d9b1b1911fe23f8099124a11fc6a444c98ac21a843878e5511fa544223fc0a7009e11fc7e987010e2e22e4404809909925c4446acd0512322e3a264cc7712322e0223fc70116ee02647e98717117221846b38d79196a482c6c443e5860a490204cc099074e029c2728fd307ca2eac48b8e2287cb1c041f28ef10e5623546c3947087cb5a946d9872b06ab362ca3842dd8c7a3a420cac0e10521026604c8deb0132065427283551cfa2f447e9871d1172202445f883f0d161c54aee8387293e34741f240999fa6065434587152bba0eb404c838709ca11fc70784c915d20b72264caf704b6388a23fcfd30e2a065434595dd070e0d545c5847f0a5a2ba469c447f8e2a13940ca83550d1657741d680991fa61c7445c8bed08fe13225c5cfd3032a1a2c38a95dd075a02641c384e50cfa1324574825b1d452ba638e88bf107e33ca264c25b1e910d566a48ba31af20654272848515d23f4c38096a5099201a45c582dd0e2a1a2c7e987171182221c45c884108e21d6c60185430e2a1bb4a388d9b2c7e3ebc7dd8dbb1b660d54329864898070a44145808526aa504421f8c53141d2e2e6c58db316ef013c0534ae989ca367a264cc43032a30b4574868b09ca01a45bb82cf0992319c7e98b8b17021c0438b88c1110e22e4404949d05ba058c68744c99fa61c0438b88c1110e22e4404949d18ce4aec24286f71702315c64e8c591a1e029c0b193b50992435a5bbcc2d09ca06543458291010a2ddc6338b8b97023f4c38087171172210440488bb18c21bb4a4e847f05ba273c0858c5918060e1c21f4b77a5760dc464e4ae989ca3222264c4c92afd25a638b88b910125c44b938bab0d9a1c623f1d4732e210656272848516ee3f4c38e88b910121f8c4b48c39032a361c6728cf508e21c54a3883051f5d06562728b8b19de14d40ca8ae898730824b888bab15c925a661d971120f91f8e3768fd30e3a22e43f196a510820b74a38872b1b66029c1c38d9f174632d46bc847112d11f8e3978d9f174632d43f18d789807029c5dec07118fd2dde7e984e50e2a0c14911848518c251c416e8c591f5d2dd6345829091ab2bdc33e82db17a23cfc59946039b6636246cf8d490e56376a300cd791b2e18041cd81368c035be465a90c72c49147e36584bb1df501a602080a7009e01a2287c4e50eed013e8e7804f089d0b760ab8bbd28e101a602080a714ee48c431e8b7524562354bcf94cf0c0e320c30082d10e2a0c041c386870b6a58cc7e986f716ee33dc02480691a32295461c8f370c060b7428f851d15a6143c6014b778e3a22e4430922316ed2dd60208a77246218f405386070e2a0c041689241008229dc918863d0c0e320c30087151fa6488c5ba83011ca61d646308c591f5e51c2729c041014e0eb41d2943a8c031bdc82384a70ace18041858e52a48f1c4c5624c838e2a48c402085b514ee181c4739097014e0b44180863d1fa61c7445d8c8324833ac467b420185c20802641c6ed2446320c5e08d9a990731ac4e78c82975f0824b554b779ed646ec5d74b6d8e66490425d86d3248e333c5bb868516d9491e610868518094906606868518b948ee376923b234a3ae44e78ef6a47704dc91d4ff78d823fda91dcec71d1e482c68852318082461e0538a770e2a42961fb8648a0fb32d45c78cc9293e2bba473c60523de3e2a287c5430a1e239c3478f8a840329dc30382009f0f1dd483e4cbd8d021a0c65e4c139f0e304a836c6fd0e524adc38c88b91826461c3408c0a9fa7187c53b800e9e2729dc05383fb05a233da609cc130d0a318a72ccf131e1e31ec7e98d088cef17fc30784c5080a067a288ce59194102ee05d85110ced2c0e5819470a08f1a848874f27a64e4b0c1464e6da14a4de25a5cb4b08162cd26a0d4272a2e19ca634cd4120d930665c18c690112306272cd0471cdd1d9e76e8f2f08163d6a300c5bb0d42185430095b48ac7187c30a8d4289073924736840b1cb1120635486a7018d0cce4d681d50ede3fcc2b1848309020ccc1988f270ece1aa416942d7809a0b5a61acc351879469675c86851a0930fe9188c92987733243428dea88eb128449a8474912728d42b1855b1e42075c4494c35986e30ec61a91a5187d48d6372866ea4671a046f552318d02319a911cc170d0a319a67dc41b1f1533b6676890719f5485e30f8bb9001d47ce8f98d34a4233c0c1cc8ed49f931c4c7e483cd09f1483e25395e4a40f583c7b44a2b945646da1cbc2bd2c0d09861cb826094db29b47754d0b88161afa2e0c6e50b8255523e3c49f09ce342a15cc2390f8e0ae28ffc6710ce6170420d51f38d0a3baa8ecd1cf0096113a8e6c1371d7147267a186811da546ce68e8b249d835be4a384ad795ae3b0279bcbcb0102247c79b8032a08b23d482251a58c4205ea868cdf50a9314c46f243bd8afa15241de50c18d021cd2774d60f1dd13b0676f86851a5112362468ec0a1571bbcaf15045923e40da627c313152e0cea029c4cd00a52c76a13933f0cdd26be6278fee824b2c744d78b2080a7) (q (ReplayFast.packedGroup 6 0x22344048861091a147caae94191bee3614b188d008a3f147c794448d8e2e22e44308ceb026e12343418cec87ef005498d8cdf075e0e1c38b88b9111a21843af83f7221a2a6c57c863516da55723c4c20922c116be347892689931b948029524884f22e41b7c717256e0dba199c1271c5a2b04886412b999a04aa0efccdd00661ba41e884e2838f1924aa440998dda24aa034c9f3184100560ef8069002a010404c868b0a821bdc0e3409983be01a404c803c83bf01a40ef801484031dbc9c841df814e58cc1298201099102662728015802a01a40ef8041066640b42d78603084e1dbc59f974f0131109e00a81df0c060ccc8168fd3084d180e57b8e228b5f0ccc03481df0079109e7139470866701a40ef80410dee14fc873801506661fdc0ef91ed1fa63b02199c06903be01043ba8715167e0ccc00a81df00821bdc7c386791fa608966fd8deb1d3e38aa0efcfd3002a029c1c381df044a109c53b83f70e2a16ba213d02d1bf637ac7078e071c5638d47f084271b3516be30383770c910f961d583a314f50dde2da88e7212d0896034853b014e29dc12981531ff639141fb8fa883bf005411287f70d0e01a437b8fd30e2a094c47686032446366c62241c7a722077c24483a5075a180412b828b069e26ca00ac1c707ca16bc00a83768c03293c2a08033099a288a1bbc7011fa620542e34015802a01a42d7804107ca0dda2e3c4ff25da1c621bbc6f70d1614ec90c8ec902a62a249ba822f1c162bb41d88377150116be0348253002b01a400a83e5007913fe644852d18cd11fe3428d9a802b00547e987010e2e22ec0e386ed244611fa264c541075a0e9401984cd029e391200ac0690dee14ec2da80a72c66054c7fd8e0b149e0054a0184d90dd511fe64089cf18cd0f96034853f0dee0f94345847f2782010223fc3e504a601a221fc25300810f9621f806907ca010438a8892887f13941f28fd30e021c5c45d843f29365be437695010f0510fe1f2806909fe01021f2c7150d0e29dc05383e5099242921f2c4e507c908062da820087f70b746cb89cf1af10f9611280a7070e29dc7e987010e2e22e443088bb087e1e2441c923b2a021ca4342863d1a65089634380690dee58cc0538b2b0a7e054c7fd88c51c1600542328bdc838f0fec03483e5038e11fc16d87011fa61c5438b88b7102600f44fd81df044a12262a0822f200a2832112c9fb03be1bdc1d383a5075a293c11284890bae538a244c1df149e1504aa48e7b15c6047c51143fb89ca071a1f2c71500d2071c1f280a7074e0e1c23f87011fa61c5c5d788bf107e094c6728d1b19e633d21f2c6870dee2cac1f241c780d2180402083fb0d161bdc23f85c7165620547e987010e2e22e434582db0dda071c1c3822f0b3e1b9c36f85b311621224198876f279912267e987010e2e22fc44c848909263c745808eb889133cf479a868d1e65071e24b8fd30e021c5c45c88a110da218419e868b04c6056c561843f038e0cc42448f151dee102c2d74489aa9a04dc5a4443fa39a3b1a0e3cfd30e021c5c45c88610f122b0c24b88c1110e22fc44c884116025534261813702363c9479a868d1e6638c474784890eb6123c0e3843e96033f4c3808717117e226478a8f011dee1a347f08f111c62489a561ce21026e39ca3c4cf3d026e3c722e3c06907f6171c30080410e2a14ec37b868b24323b2459f81df02a62a24aee979f1c163464540460180d2094c1fd45c780d214ec34586f70e2a4f04300804086672b0c2ad833287f701a41fd8041007a13fc0ea853f08fe1c047e98717175e22e4430886d1a5e33d468287891a210fee38a8069014e0e1c53b86070d0e11fc7e986f716020fec2e34b018e021c5c5d788b910c220e668281371a210fee29d8ffb02a639147058a411f520d2c1a783fb19ed180e34386f71656171a23fcd7900d220e42a086f708fe01045bb868b2432180c6d98fd30e021c5c45f8899107e367c58085b321e208bc6b38b8b870e33ca5bbcd790e0211fc41c8b771b66362c6d9872b2102367a5bbc06900823f4c38a84f1060a0a8c011831b17363fcc2a1934b112636ea580cdbb0d1a36ba544c53b151203d40a99375045e0eac1d18a3d15d3293cab946038d16180a41cc47f1fa620e2561c1d51e422e6c48bc3050045224e0ea8ce2907336cc6c5872b0e0235e46c485310e311e26aaf88391eed180e37b8b2a87cb29dc05383a70c0e0f9412982d088ff11fc38a80690c03094c2e3c30114ee181c0538f1305a20f9223fcfd30e0201a434380a70dee2cac2e38d8927221c5c3b783a708fe367c45f883f1172210453b87150c9217b405383870c9a3f4c6bc8dbb1ace14b423883e11fc2104421b45c780d21a1c37b80a7070e1c047e987171172218409b85c7014e1a1c03486f7165612c47e987010e2e22e44308601070e35c448b460188fe01a22e3c76f2a6e365a23fc25305bb32d43428d7885530464a7293ff0e2d02667e9947080d302645618099211e11fc7e980691e2a388411540698e0211fc7e980690e2e22e44048b011232445a034c7010132423c7e985c71af201a46b38717072222e44308991098501a62e38c2d08fe36cc30187010132423c0348fd30dee0b743458f871c62431c6cb8daf092608a41548dbb0e2e22e44368a1885bb171c616847f1b6601a404c908f0c06) (ReplayFast.packedGroup 6 0x4adc45c86fd0e520f2c1f085a315cd03ce24680151db64adc46088871e163d647668f430d624f142bf8f2d036a14ec07946b18a862bcc7a1448d8d120dc42278ec900fa025423f8a5320661b9c48f814f28150a8e0218069002a12344d687750e2a4e44278864b12f2245c18282cd050a268c1518e81099a0cbc4578a2a891b010c95b88b9111a0ef40348015091a2604358875f0847319c106956b08462cc408b8eb68ebf0ef402180690a7e075424680f30d6200544c092b7117622e4394875e8f7f319c106956b1dcd1d7e1e586ed2a96273c63646b1802a01a4021848d1302075429f86fd0e5203cc7798718891b26b459786dd0db212321e5c5310d61010e1e592b7117220241de80150ebe010a311c25b239e013c8ec8019003a01c43d586e72bf2502a021c3cb0dfa1ca400a96a70e320ef403480150e2a30fc4c0862306e2473c02791d9089e0c1400d801d008601c411b87ab153616ec322475f8c6a1d7a3d5c1e92066106a3afcd9b0fd2318231acc3f01f648ca311cbf52cc63c2a1e5c3bd00d2005431186f90796260431a875f2a96319a3afd54b1b3618de29a8b808c6b3b6c37c83cb214e18d2311c3bd002a18dc31189912b111ac634096928c6f00545d686fd0e521c6478b96671e15188e61f86228c6b1bf439489810e31188eaa58f6b1b35165e3808dfe8a8f0e646c6448d8d123b241b8844f20662bec23f43bd877a36ea208c6f9079504be2a1812e87db321c632817b18e90f867a48ee702f63c521dec0150e2a50dc6bc83ed07c20ef4208447f84b61b8418b920d08c638da1ded2b71182221c45f883f117221044468d9f044a0ef21f6c3e11af2139437e83ec886f35e4208cd9f02f636221f6c9071b110f8600a8da887971a2468143bd89ce359a112c6810c460f82099cd7507323612034c015026601a411283338f7e3d82112c2250c3e003c38a81ff106d089639481c1044a0ccc31790410e2a50dcb74903c866718bc38a8837286e40f463396e90a6213c485f42258e2a003c41b861f03fe08947668ea51dfd089638a8fd083ff0f3477a8c5a83832b84692406987da005437681c103fe304c112872900d24ada0ffc01507da07040ff8ad7201e0cccace8dba86670f2c6c085cf197107fe00a83ed08fe07041de89f51af21bf40e092b711722024199888d13ea1ca40ff854709ce35821dec01507da070495b88b910120ccc39483bd0f5632a21dec01507da070495b88b910120ccc37e87290a8e0ef21f0c52d0eb611c41c98a470a8a10dc20883e0877b41c46e98cae83830ef40e08224877b18dc95b88b910120ef43af8cf0877b4adc45c88090dfa1ca41de86850a8e41c46ce962f1c190ef668b852d077911fe1f6801508fe304c1128729256e1f8c45c88030f4a3084613817b184511fe1f6801508fe18dc24686b10b2e37bc5d78d7c8b2f0e640bd89591b46384c6ad8894891b347c67c817b1a1111fe00a83ed091a4adc45c88090b2e4adc45c8809091a349423f875e87db0fb400a84e5102a31ec60d8c9718d6311461883990c6a5284a5a481598261ca495b88b90fc6200c4fa8c2c9007302c6028c0d0a625a4a3f1cc6318e214c483643ed89ca0fb231bcdad1c362ebc69443ed87da00547b08d370c6e256435883992b3a35f2358d59d1b1918de44888bf0e2e56749d943ed89ca005495b88b9111a0fb431b89f512b236241cc8d788c6f4adc45c88090ebe1a146cd875f0a624344b888d8287db4adc45c880907da0cccaa58d9b195614c465443ed99fe33c429883bd9d4a366a125d637173104ce00a8715296e005431b813318261bb41128729256e0704034c8b9049627d40348c268497304477e8c0a844b306c64b959d186107066428c630a5a41b2099c01502662b5c2ed87e2826718dc11285db002a1c541828133038232d410586b083831c5410686b082674adc45c8809067a0fb47528da902665c4486a8d9a82674adc4608887116e204c45f883f0fd62bac68b8cc51a42261c678898505b608a429683bd05f60bdc01e813306360c9440a81210cca3434a0f81c11006092a40ac49f09ce54945c58ce087db3a941f647e38fc6403c9598db12b3a34b23f1cdad1c361f8c69447e99b36552cb52475f9ae65c446f246b18c8a459a31bc4e50449165e1998d9a87db4adc45c88091b36478485196a3293e165a112c0150dda08941f68c9b0e524fd445c88090c6e4104609884a8c6f18bc3148d211b4a5c4470a43ed844a176c00a8717117220241f68c35208241b431acc1b192e58c4618451f860a0d721f6c015044a0fb42468715002a19141828fb328e1123676696371ae10fb600a8ea486671a0c65e868101f632a2112c3330bb6005438a848d060a08940118fc3296e0a8c01182ad063614fc0ea89ad002a1c5438b88b90a3e0fb42a18ff325ca27221f6c86d10c222349a58e5910760fb479887a51a29147e323919f0c6e268c54d4225891a005428f8ea50e2a52dc1128d9b1a6e36ec6518f611ece1fa4358451f975a3dacb1b84fc891b1c5400a83330919125e03f80830a35123618284b709d6049c0c5864722ce44348cf8af91582082c31b4333802a1c54a5b8387092e123400a931b0bb6337c199853b07ef054c72243338e2a0c1400a94b70c8a533c1fb94110665125e27583ae891b125c2ed87171172)))) (q (q (ReplayFast.packedGroup 6 0x80c3408dd30c5a0cf40208979071a187c7a38332871b1ca480885871761092e00982030d024acc5f48ae4836f004c10180990d02374c3168979036e13c484741b784061a045724099a86a1a040098203273e14d4b528b9901320e345d340bb88ea06dc23a80bb0496153423a85350d02158c0094587801e1bb43c19021246e0b9cb1782d918b637722b1c2030dda40f4199872928451536a1a847489fb133c028930d024507ae34083930b0e07aa23ac24b0a6a1a040098203273d11b674d8a668497092c236862f177602ec5c2446d9746004c1019614871b1be4009820325664e7c5d0847509f9092ea4080998026080c34092b7117222342ea83930e8a374c8ad8099172a13c4b5240138026092c00a8eda8497004c00a854d0496003c1c6846d09ca5a9c4018563022616943958b568b4b1534125846d09ca005400780132d4e51c22b1c013002a5a9c0078d9317e511b61258562871b092c0098015173e20fc6d9872b001e4d1a125c54d0c6e16941258623071a004c00a96a708da1b0c3498d248d8711b4009801516991a4e0448f7b2dd9092e125854c8c6f13942a645a5802a004c6d44563802a26022a6c013002a151e5d68cac88db004c00a8bf4871b010c00a80131cc90c7e1cc84c085cb1bb441088231fee212a125c0150c463a92103d3d524c60dc20a4c31b057a1e2a087c6f9094224d423640998d022e646cd85470d81004e00980992c6e092c27296a48133052404c80130c5e010c02082070e021c5c45c88c31012209c07d82e5089e0dc406d82bd260e043c1a042e58c5e32a440a854c840f34ec919954a837b13ec8f741498132004c0218dc10e0218bc6a7947301f5026600986812a96052404c824b2d4a13f437c847509e2224204cc1490a6a1a0400980992a9618bc021804104962e445d392b70642230c41397610c462e1a0a4c681002618bc360839307324e7c6cd954b002a2b2c0a487b3111206f20a4c0430082005465286231a7902660098043013258dc29a8b9281331a04009954b0026010c02086810c5e010c9cf86c104160e6465386231aa1004e63380430082193400a86810026188431b8149036e2e046218c9901323d2c350856303825044ae541b78e2a16920a4c01528690266651896f12d60262009c0131ed61394630401382921a040db8dd3040e0844ace80430e2a0c040208d9b0d82200c1c3839907260e3408582e5063e1a4c38087b30e2e1cb47b88157116e204c9ec80130d8601c42788c7c8d8731bc63d8c6d181a1db429b85828d2756740218041186e188c603431f96f22dc403887b30e5a2dea0dbc04302920104619804316e656744498c090c46311a0a4c043002a052429a8b6e82931a0460f86c107320e4c6cd8715183a2b2c61187b309e206da087c31b2419004e38087171186209c45c88090f96043c96293c924a6004c3c0831f063a1e143e28149253631520dec0430e2a35640dbc1dd06061a4c7cd40998dda1ca45be8321238e06dc0de8099117a0a6c22a94988d831bb436486c30d825222449c5350d023a32448c681002a25e41c9813509ca2652444c4f11b110476068811c907f427c6b9483b8d0222241c9900290732cb459d8391164104965948124902b1a0c3408ca890073c6436086cd2a8d1fa62e28ee8882700ac20947e38dea3c323dfc53915d90a8629c82a0877b1a1c1de475f8a462b6235dc5251c491ac639590948d3f1cb49c245c78a523a22069c0d32001162e38890fa892f0c2c47943ed892e1aea1dec0c513cd0bce0598c1481e7056c179404380860cc407942d38ede3a9a079c0430e2a0b4c3b7851f059e0b34bb280f31a9a1842079c0430e2a0b4c3b7851f059a03cc1de871129f10ef674c804281e70b4c02180150176123407942d380860ef416983310ede1c5428f947b25ee1acc38783050d3d0b4e00a8043017603cc1de83310e2a1aa43b7851f05a60744b6f43bd80860cc474c422b8e2256f205dc76f0e2a003ca5b85630e1e1a842dd94110ec602ec338873d2b2503ce1de8043002a03cc1158c3f0b8e30fc6168c610ede0cc424e83ed1b2631021f6cc3f18c21c0438b88b907da1c047f687b30b16042c396872b070e2ef21f6cc610dda3be41f645c798c200546148b7f187a598c3d98c710e56188c648422b802a010c3b783bd066212744c080f30456552c00a8043077a03cc3b78331093a36cc39596a513021ecc6a4422b802a1dbc198849d13025a9c70c822b1eb115fe3408d78893b096c8af8ffe8847567460b43bd877a00540798ea50afe552c630959d1822301c60587011fda05ec38b842302161274606457f985a5a9465a854d84164e7a211d59d0e321cb460743e1841234921dec01501e60ef43808e18877b324c6d48ea512d234920aac6a125b503ce2a6804280d31a8447c404380d2010c007848d0e2a00540348043001e007c1b8825b239e0b3c00e94b70b7643b481987ab1d36294c0aa8316808703cc02183bd044a552c65142a3aa9631aa112c6811dd903ce02180151ec1010e1518043256e22e444683bd00d20054246898101e60f843df86fd0e5208942d193190b8d089695b88c1110e22fc41f88b9108222347a4822509ce3a8a1f0cedb256e23044438f430d621d6c2738e9c81e700540348043091a260415192b7117222341de80f30846) (q (ReplayFast.packedGroup 6 0x205e43388b28d931bdc45045138d92086a229c5df075d05862899370828f0584078807700ba114c14d93130f8a280c0a3480d9c5204cc70c47ad83a2031a3a4c21b1f4a124624894bc8bfb444410c44a5824212922c4cfd7025d12462488dab2db232da248cc951b56349a1f4c02b1ade337217bc53f1ccd0aa60d98a0a825f0aa40978d670c3e3aa44bc800f23ca29da154c12f1d5237641548eab033e005410196ab1acd0aa60978ea912f2359c0978ea9256e22e440482a9040658bc6ec42a9825e005475442498e6a59bc38c41578a660aa2097cb251ace13b474a8e7d0a5a04bc74e868102ae3764ab18aec825f04bc592417d8e16245a097cd6709d2376416d82491d5613b474a812f0dea3a1c08b870d07d238e43b989171d42315c114817d0636234417b90f70a86151409390571d1d05f61ae835f1f8643dc0be81270e8610264008af285ef1c1417b881711510fa616d83210f5904be1f48ea11bb2315c114840919ca09242488203042e08542fe85891bb2092475587051ace0b6c403881305ee0c6c8e8840919ca1a2c38683e91d421bd450b8157025e1d2475185430b6a096c3708ac50212030455d45fd964a37646b395cd022e2bb2248c2ff0ee60fa47508dd918ae08a4592840919ca1a2c3868d6704923aac37a81570f463a8c5b085a9025e527c5e284e92a6e3a1c747849317ce217c551412f8b521c1416d880d100e22648e8881317ce17f4b3c82fb09220eec09747a3814e094c02745898d1e3e8c5b04409964a37646b38409101e204443384e91d0e359c13186f302ae1c942768e950a561cd444a954c8813334c57643e99bb2359c31d83e92aca19e40ab84ed09d22c947438e7f2ac50fa66b3815704060fa433c84ed09d22c9474a87a31d0d0fa61018d672a5a0e1c27684e9164a3a5474381172e8109266b387091bb20b6c1248e392e662c9427485671d0e323474742b58e120fa4b99876b0dea1a2c15a84d710f50ad61988ae10d161d8cb998af70d6602c415a8361051a4a0c2c442499bb2067c2048ce512a6187c31d8ea118ae08a41244953a6ae259244ac89523cd102619e84090dea1dac0cf868b0e8614842748e871bb20b6c37987090c3e18ec7508c5715f624645e2953704a639f47478ea30926254a57dc7070452067c40688071132204c17b831b0ec62b843478dc51d452bde5708e8484935c44160824895e71a1c01e4a6b8a56045c5358adf9012218456f4aed89d23a1a573c20300852b86129849c95bf0ba4369968695b310dc3d548f991f2399256bcd1105823202565c25b26052b0e10b8215006504163759209020a2c6a54dc189030a03e49fc4a8989d2049a540c4ef00de01b40578019027904368fe81bb021a397a532c63b2a91291e09980409457417483085032011288e00786fd0e3111963b7833108ca1272358d40b0dce07a2312c5270d6117ee24f83a5075a341a2d0c6250b4217ea1c6c8b9116e21b48e8838c93e7049c877447b87b211ea4d6cedf1bca0c8472141a7935a27cc56f41a5834a069caf04a0daa2a19a4ab386b693e70b0457749e796aa2c1c1908b12935b0b0458c4997818a4bba4cace4d06292616a84841a832b4c9c0ca806e92df5454939496b81624b624b4c8d1279e29124acce3b178e2c9c8188d689297117435b492b8e760d8a493c4692629245e31d872691f3324c1608d2491e712a465984e308c215ca473c28f015a0a420aec15d223a057485b90ea918b5e7c2dcc68b0b7208542f440d981b2354a45ec54524b23dda457d41f24ae3dda450c6871655225e2da8108912b0e1c5dc489388be252a448c1f10561088611093ab2d3d191e323806b153522366df8bd6911348e40b6483f858232d240ac8152522305a40ac20b041e30b2401cb431e0606ec5f047818e720d8a36dc5410242382ca9243a982420ea4a9244c5875e131235ccf4f169e3aa202fd5eb00bd1ab612c82708c6b020403e828c8c37095cbc245d58182030c35c43ed829e0c62138c53b02a20fb2099c271026618b42e284eb12f109c6099862f0c5a1c542e28979286e2b6c273862f0b8a40f48e588b910c2202485f9041022e55342e595cc83931dbc198827103925ccc35687628ac719147d8447f886e238a232c47f0f350a061828fb082671c542e280430d2604cc3b783310a3e5d9416782cd04ee35347ff41338086080c38e88b9101204cc1408dd2886f00c4ab742818b8a18d20f5cb0514a504ce02181331af2080c2e281eb0ac504ce21b81330b8a010c04c82030d261c7445c861b02163a0414080430b8a1a4c09982030f02374a099c0430b8a02640ea853f2222087c0f981f7006226b410186930afe4ecc38b92b3112e22e46d9888d0d122cbc20890290baa19d458286db0266118c74d846508351e16240920c8f0317144c092330afe2994b5546658a82054c33281211c1601c23afcdb5027a0b8c18a46c9850e399a361c99706311a4e10d80428c6f56bca0886148b5f1c542e294368b4b55c457f458785b2080c103456389ce25e22a6c331093911d62dd86a12b5e0f34a0895b4871b54842d794d484971d7c792852f17c502662e28098836f096c87686a5189d02ee1018dd32d5648ca04cc0bb0c5e026463340bb8176004c10196ab0026080c9198dd2817735e404cc0bb013206dc6c3824b0026) (ReplayFast.packedGroup 6 0x36a41f39217074e5db21f3cd7909ca367c29683e705ba366c6dd83b11b52150437c803d0d0e1d0c6a487b30e5a365c25094030eae19921f3c3b11b5210fc1d88da909ca0fac6dd83e704a613946bc8d9f0a5a0ec46d483eb1b760b746cd43eb8a821dbc204820087cf1ca46bc84e51b3e14b488b8a22876304cc6bc84e51b3e356457f85af0e3a23044438d130743139c0974369809603e40ba8122852b08a4000428d812a0a32115d05b20c906562288194844754b4a16887b00aa4d220f1d52d07ce21ea0e5c203285907063798222831b14ec45441638436058c6928da90612072a0b1c1c1031a20540b18cb51d4a374a0b1c18d0382078c40a821b05a208ac6ac883f02c508ae0c681c12b3907fe29f801283c7108c61641c1831a470c10d861f038252dc41b800f286e0c0481e81cb0d0658c4317820f1022319c7d087350a6207fc63b41cb85a223e43c48c92831b0b44288821b0922058e184916082c327642ad88fd057627aa0afc76f1fa9051e70e8b6681ab1ce43c0939b06bd034e2b7822a8153460c8e085f7237902468c285f3237d02360ac8019005e26ca02fcec5081900ee1fa803b0862017a01cc4e70909000681a803900024c9c81a405d885226a2006d48508fd0006000800d22e603ac81a400d800200341eb806f2069003681a90c300ba011c8ac808d22fa172c006809107e245d2048c43100760d9c1d0829510550236000937a81171ee40a0405d8002480201cc3ff22f100360378001889203548bd80a92282285c8bc8579088e022c064807501a611e4429885110ae1e543ed800d039602340008039031e456481a92c322da0afc048400d828e43dc0549141001a02bc0ad815f00b9034e50b91790862034c8b94147942e45e406a917b015245042bc84470116032401b8163031a45cc0698f050119034e0068a1722f202cc214951122ed003627d8449001a034c0ad903501be45040b190f7008a487a069c0d3084a430c50b917901aa45ec223800d0116032405785790326058488a818d22e6154443c87b1202e43dc0a39034831b10c47828db682c3040409e414787f212fa06ad03502c2051c8b980d7218600ec50b917908620fd441988430f2a03520b0c4d722e9051e422903481ab035c86180df2282231c87b80c9015e02341b4815b02be13ec02ec5052245003650b91790192078c8ba8425218600348b9843107d5003681a80df228203848b68425218601d450b917903c645d4222805d001a0324059804907f211ec214917706ea51d40b083b109f6448c266818d21ee30940a387c522fe4c4c06a865e88f740d4070916d084a430c50b917903c645d4222808b019211ec8ac8aa1238911ee81a800d1f4e0fe402484d909a24b9c37585d907650fae23d8855106a0fd21b4c0c9015e231c0468c5106d10a5641883f483c7135c006ca1722f245ec006857901a502861f784dd09a61822006d17b014245d421290c3001a034e8a080a981be40d2006c07500ba285c8bc808b01a6003450b9179088e022c81a80e122da0a6414a917122d602a442a8853106a1e540f1926522ed078e50b9179019202c433580d5238a45649e88263061e11f404840d5886223841ba9172801b45fc06a916d01ca450402e808b142e45e41f588d310aa214427981e30d360032279c08b106a3e021f5d14100ea285c8bc808b01a5035603a805d142e45e4223808b019202bc14d80d510a21e7c80f819d2246369c88a40a1a2f602841f5917706f640d4070916d05360a548bf88e122d511f60af912287d7285c8bc844708fa214c421879507d645b4070903487d7285c8bc8fa705320a6c14a917122fe45ac21290c3085247148ac81f309e645cc02a903501be0fac4b2914089e723942818a0a87d702cc055837307d600cc1ea92150c1a333223ec08b142e45e406484790852430c06d8fc722d902860508449a186109606b90348153022c50b8fc722f1028650b917922f6111c04580c900ea137c88a8059033a1e7c054885109f611e421480a086d343dc3ec917681170f5c50b917901663e9c562808b22fa0f7c81a917301c2035c06f837309ae45b4861914107aa137c269917b0af2064c88a805906d20a6414d829522e245fc8b5830b0c1d0da650b9179088e01d40648787015210a427d80a1a3de45da045cac507ae285c8bc80b301160284302917309be135c81a9427222a45ec07080d701be45dc21284f300b245b4861914115561e4c41481e3031e0da400682950c9a1d1498b916a81172b141eb917f15aa45ec23e917309be445402c819d206a285c8bc84490192038406b80df22da430c8a0829b00ea4a74045447d95aa45ec50b91790892032481a80e101ae037c8b690c3228210c4555857908f92b5626b8ac587ae285c8bc903522ea0f64758917281170124555842922ee0dd404583b1099a43da555d1c524424562045c3b30116177c8ac4a1781c640d2505c30f22451f660ad815f224603e43ec4965918e43da454c15304b622a22dcc5b91cf61904bcf46ad8d120a4499580950d59254e1018fd2922f2de4611811315a904360868cd8872f06fc41387d3068a0e5cacf48b39b7e354a454d09120d122863788aaa8dc31a2412d920d0dc2457ca2d84630cd247c46a9488f8a46223a444c52f0226527c0dd8888912b0bacb08880f0ba6))) (q (ReplayFast.packedGroup 6 0x48142c09767194505b602b810b01ce2e040968c890a5e203c3e88167028605b44438807247e0cd46338365072e10b421985810a8623bc64085450a022864651439798ce48dc4088c2d01ce2e040968c890a5e1bcc4b88735139e1cac640821719390d9602b805127010cd60738c4b06ca2b6a073c0e7187e488c95d82531939039e6218c2d00ae042ca4e923701ce319c37989cf2f2232020e5c05702160bbc61640e7988630b4651872901ce30fc02b810b025a13fc3bc40e799461ca409684ff00ae042c61680e72446172a073c253193a4aec3458ca30e5204b427f8057021630b4379924f14462174464878305b2328445291d1246e5ce417681cb1931015e0738c43066a13a4650813300ae324a073c397066a1504096857709d2139c1838adb1b4221140978e1d18b2039c82f4577872e3f9c19a439f8e72239c0d44397866a176456d436597020e5c6164335985a04b463b8939066a44046504057985a015c00a433589de0cd21a4cf8329390cd663b812d191204bc37a8939185a2b6c08b8349038606ec6258b810ee60cd465183651902316445e43658e52194c616434995b631dc61681170e1a04b46448577073e1dac5358c4b066a197464085f50692310c7c983648cbb30b42d88c42866b1c3463b8c2d025a32243b58a6b06690e7e56d8c77185a045c0968c890dea24e46518729115e3204621839f18961dcc32e8365985a0b6c56d812d19122e041b28889199e10d46334653aa6e19e42e5457795b631dc61681170dea43bc3918653194604b46448c77185a2b6c08b88af19023e3c49c8c430cbe2e0492285768cbf30b432ed5370cf21de2329cc77185a045c0968c8921de1c8c386865314d62e0419acc4b188630b463b85b1066a3202329cc2d18ee045c621949f248a203a1c7d633071d00ee1ec803a863f14c418f45a58a4e1692313c6f91a05183629293828c1316cc5324605809a36e20efc71303bd17062da85c086ef0ddc30a45f98a6624922d2c67d2ac115be2698954885f16ec32e412d95b630b40968b810ade312c1cbc113072d04b621784e518ee2b6c2fc8ca30c0a04b42d24605822e30b22fcc045190213b465094f5185a139463b95c515b517ce277812e8adf10bc2f98adb0ade310a2f9c7150b5f16bc56d45e5872204ba2e5c77918850e5e1cb84ed0b5d0e5e5c081b9067a32240ee852f0bb231dc0938f8f06ca19e4922880f104a0bb417483450406172c3698c17097a0e5c43445d989d216ba2e5c52f04d609b4b8545af994216bc61645b78406004a2d7cb81053a310a2b7c1d50a7e15bc7408183264e36d495c8e1c8adf042c2728c7709da15bc4338f770b4b12dc640439f873e070c6448c2d131e10be2768ca0873f0e7c21784e518ed10be2178c810a4a13b4650966718590e7e1cf8c7729a2208c45d93f509d23282217c55720ae2e04ad48c2c873f0c8438287290de212c464489390386371c2a185451902169482b8b8112824e941cf842f18cd169674188688aef203c48c8c2c8adf23048e58ca087d316cc37b868b1cf610c41f492468ac3268cb96806e84931bb4124455b8e024d4419082031fa61e2a2a8c2e11ff914462da81e91e462c6a282cb0f1c2100862d4802089e719f4a4a44d187ae18ac84c904282bf1a84387815e898b1bdc54e44bb960a1d04510438f842e1e8a0d3c1a715b505866699563101e1b2c433968682471c948844061822e0184aa6410f901203ea022d397098a15842ad876d0ca625b4308870f02461dec020830f021e24d453a804509da1454567933d1f21048e02284c50ac21c3c51a81612a810116bc884c5008a16cc3878a75206e049a022c5370ab6549c262838f21361344bc88a750246049c02286f9094212ec33b44d18a6e156c5ea851b02a6049a25dc4c50ab61db43298577097513162ad853709d61bea25dc3292c11123e262819e88ff2b3c04c8af888fb189c097447b8902266223cc3a7242d11266df931c888f2d2c5b1443f80a222b2218cdbd0bc910961c88612884737dc6398d852e223402206c5b70bd1102629a86850f050fee93792d115090fe6197836087eb49bc20d43eb99aa40321d8c6f72be10e86248916686ab159482b42b19d3643b2119d355153507160e285f90e9501360268d9707620e846c482331b660d541298ba3056236ec37e85a485630d541d882331b661e8c61682150b6a1a1c38a89011b5e0ac46a4822900020c041cec3310ede2b821aac04d0dda34fc45d83fa84670e84326800f1b1201346cb85250e5a0d5202ac6f721cd01360268db30e56445c00783a11b1235e42989470809b0ec402689c5042e0052026c3a11b1235e4298804d1b760b7477f404d87621a1c00a8203074236246bc85310dda271410b82dd196a0fd49ae8e55049e07cc6d786ff009a34644df8ba3011208cc13986cb0fea22ec431871707d612ea026ccb505ba0ec400a82031af20154028804d242e47e4a758ba3117202241ce43f5938a0ec400a8217196a0b741d08d891af214c41fa8055008e0144026921723f22e8c0448f7528e10fd620c89c5076216d437b8a4f241d085e2da81e9042a085c791841900650fae1c3921687cf09541968316876336a4a1a83a11b121c7445c88051af10e36249838c87430e842728d9f1af20ec45d18c2d091e06ec57f43b18762) (q (ReplayFast.packedGroup 6 0x15040c387bf2936139c1c3818309ca13a418380412eaa39d47b296e30baa162c3a59345240e0df411c850080d7150427284e901f21be42c18777091a139c01584e5034215040c3848503061be42c183570d12127ca9286db0b822c741d9827d0cea23642ef86a88057139408f84e9093e068436d854101f21be401586890b0610bc0f4825b20661ddc04183170976294a015c11f09d2127c0d086db03c200ac55b8794805713a427384e503c21ae424284cd0a82068424f86db00d6047c07c8283005611bc32487ed2382062c34585ea805700ac38985bf07a20e12141c56f05060c1c2c4428394420f9c20941e1809a139c272848505060684150831506360782150c041001e1c7445c880902160b6457382ea8507133408f849f03421b6c2a086f905420a0a0f0c1e101f2003c38e88b91012133401584830d160d62241c04102663d821acc11f021613a424f81a10db6139c24484c90bc6080c32482eb05b21e320f0c04103420f9c00784e709ca1214266811f09d2127c36d85410df24d2c69185430d1e4f94141802b03c21a2c24484c90bc619247f48713220d078627384e90a82068424f86db00d613340f0812e850701040998a2114821e54210807d270e409c538868b11e228ca0f0c3050f1101ae954806b01ae06120d0c4e903c201fc0d08121023e16fc07c895d00fe048408f85bf0e2636d40a9814b149e0f4427284cd11e507860d084e7097e00e4273812f09ce07843248305172d078626681a1893e54940f08373003a00bc2728db501f21be40d0871320d606b40a98573018a543c31d41a186b2139c27281e1090a150424f9525003a0ecc1d28031034213a46da8643031604bc24181d102e20a0c166879f23ee4a343238c5885070a0c1484483890a26bc8d9879e876721dc03580d703110d6624f952503c20e9421b434faa664062141c2890e72120a0f0c1e104a612720f0c14f0342139403f854109ce127c37c81e1012a1d2c019868b1586095c169834f051507860a584e50342150427484e70df206241d9835927162004141864b106e07821d9c14f00fe150424f83b30522170cb508ac3043d0ece2a084e90342139c24f95250e721a2c1d996a10512120e187851e8343127ca92854109d2139407c84e7060e153402081a10b161d2c0c4951524e61ae4241458b89d2139407c83798eee27ea0d0c5411b6a1394274849f2a4a0e1c18380411eda0e94903858b0312068473a9515003a0de41b9802f006201fc37c81532dc615ccab481df189e1ffc98b8f650a03335485585008b1702140b893551c3a04bc59a8b5b16a614b43778cfc8a9b150427484e501f21be43bb8582893b127ca92854109ce0ecc3a596a1089d125e1ea8588888f0c1c0ee9157053f2ed404c8ac68053005c01440f9888e1a2407c876f0402153207cc44704b61a2414f939101f2502c18b86e70ea903e6223829f2f22139c272848509d22404129818b0c860c1c2a08df904c6052c07c86e7061a1eac0f4878506ea47bc04988f681f30a7c0a7844709ca15046fc868927221c4424f86f9138e248407c80952d420e7a14fc44704b62404274868909ca139c24f86f90c460c1c2c58485092e1274af289c7152e154c14f8d4102b2067c0c5944f236d127637c8711093e482422386e705c64cd418681e91636133c39d849c892f111c27389010b161ecc12d86890e22502c358831723de125c83547b384b656cca05831705c60ce409e458ba076162a223c4e9088d1e0e749828a898b3d141148e0e888f1c442238a110081111e3c197910f061394273849f098a0c1c223896f0d72120ca9292a920bd120e43b905e8073139401c444789ca139c2428783098a150427284e7093e1ae43888881060e454c22391a70906070c7a744c58f06150427284e7098a121435c88370f3f192c18291ac8f07285427284e7060e07745da84850d72454a2e1d2d7052109660188258805300a4b19878284b31a242e1825883ef1a2410f81f704b309643a7479595d200ca3a5cf392a49111e8748447234d07863a581e08f13192c5cb47878316190c6e747838e82087c3f7477b942606123a7c6711b2219d23a5c04313461ae41b4c485210d03e6344849f0df23814a05825b01f20da4471828e8e4731345c181bf19151aa625c812e8c3739bc7a7959f18010b4e30d803c81a70b4c3888abd01a61aa46a6417f82fe24aa37dc2431fbd19dea088fc3051519a62f0821a8ccb14c410686810732225232fd2e507f106564dc8741032919767be944c8ca7128403888d90a3918ee05c85bf124d18968b1916f048638222ecc9ed0625172e50780568b5f16bc2e5913f048e450a2e5c243048245222d7d13b2272091489e4581822e22822bbc5b51436225c33488b28a03470c76e8f2f1eb618947b144ff89d224e2219c93910b910b691b88bb2c5e254c38b43c3841a0bb41e18817101d0e5e31d83e886cb148c2a2874e82db245c08a811716dd039e101801480af059c0738a8900ad059e07385ae825b039c5c0812d1912059c0dd8ada82cf30b402b810b02ce5274621416781ce015c093816d1022203c19a8c2d01ce2e040968c890a5e1bcc0098ca10ee6059c61f87350e521cac651854d1939059e19a877300ae042c0738b81025a322429787d102ce050c443868b09ea54c40978c8118b2) (ReplayFast.packedGroup 6 0x5960a5815302732aec210413582e205d40bc86f50b0620043a1827f0272059446c81352a4a01c4251842082cb121403d8079228a46340b4857b14f904e627a8135927205a2008c011022b13b455a410fad024efa082d3bf10d6323a074c68904b607aa008c0e900222ad4087810509d22942082c105134e01ec03b89b5072213bc4d0410580f601dc9df886f10c626d45518104821f26c448484e909de24e45218a07022e28a403d8075021d03a60088a8314b213a46cf8f01121a045c8244011956a03a448680e90ee61bd408a80112a6e23aa08ac7730a5e05a4a988aff120614bc03b80750232323c3e688630986041627785e511fd03a63b986f500ee01d407484b1127205a4a9b810509de04d40dd811502ca1f3491b8863275212f436982e913420e444d3413580f601d449489311266045c087c4710722130c1cd8438820b01dc03a8d9f13ca414449e40e996161dcc37a84e900ea24e44d589db02d22224a9b8936819f14bc2968932802313fc0b4400b8b8a1c5409980bb0022014c68d80cf00a602ec00585c501d222744bc40e98a86026408280e9177e33a2074c52d01d1041629685c5033e03a6316883a819f014c67a80bb02661714064c715002102ee00585c51272033c7808b45019239dc8e480ba819f002c06780e90ff605ea074c00b0b8a25e40678a47013204cc0298c9f09263b1c0c68cf4819f03246ef91cb1172377c6b6810f18b90326067862d0191033e00585c512f1032649c883a817718b444d408f948e026405d825b0d120dc422782070fde0af406d809505c61e2c23d831b16d5002e047800b0d02139c49c80c900d6366a064ce2b1e3a24e434083990969002e099808f148e0264029800b1c96390466884e71c7a4fd4344818d1c7e15141c686e70d75002e2738ed3011e0f5c02989390192002c6f78ee52c0a22e44048d7d01f631aa005c133013233d4523800b1d6a377c3108321269615140c68eae8017291c04c813327ea22e445b88c110da4744443800b1bce27544eb818d1bc254844e98fe1283e3e1434d81971549002e2ed8a47203a1a3c81493f5116e474488f854b0a862304443857d06423b444618827102622fc44c80992aae07142d381b503860af414d80cf1d8628a451392a70452168400582f4819f14ec356911104e103260298cf5148e16ec769808f01321c5434480c9044a48cc75c832127ea0e3446b8ec70a863f22064c08f12723bfc1518d7c811f291c04c81330b8a1c5404784e7127203248e48f01019e0e646f18ecf2c721cb4bc88ebe819f04d47a240c98266291c27387150b8a023c064804d0132033c340817b157e1884bc88f32819f1a0449c80990b8a1c547ae94710e5a5e4477b40c98e2a181438a85c50266291c047921b09ce032449c80992a9651c4396979118bd032675c92330afe0b6c380872f01321bb4b5587170b9222e445884932f223b1a047c4750d12058a035c62f0396310a02fc6db149d014e2e28133009f098c024c71502c5005e00b8b388077020404180b7017223ea008c011005613940ee40118602004401584e5053d00de12c821e802301ac85d8011005603e427382630072454c0978037229e07bc029914c806f454c0678075006e4534809939507be1e4c8ab906709be135c9be89bb222645548a3914b00b2079201bc3732d690046035802b01f2139c13184e503ba0c1c14f8f9b21de3e6485d8037009e453c024915108960db401d84fb11ea14e481d807120aa017c8a9896b23d6004419d8e1d0082481c8a589e717de207202fc0cf0852017c047403b89ce03e401584e5060e077414f90ef00d642ec027914f00924544064836d089600dc7cd82630962092c01d848522a6033c214808f0f2e1e4c41a8829077e0f1c20783dd0c9a010490390ab0ecd00ee85d842b0076454c243896b067605648a58ad3135a02645e940c9853e0c1c0ee84b1289e4534215803b22a6121c4b5833b229626b404c8beb1669012601584e5053e0774183806b009e453c85d84e709620124064802f289e182c8a6803b22a50326273802b01f21394024829f03ba0c1c035804f229e42ec25880c9229a00ec8a98791090e25ac56540c9aa225bf406280c31595012620384e5053e0c1c0ee8539207601c43e38387268a295458d8049002638744ac8b5b16a62cd4340846a809f00ac27281dd01f2139c24f82630df2137c26e84d7019257f48f794270b7601c44778105009d03268899155033a43bc07790bb00ea45442268139269a032407489bb01c6451c8a58e1d05324a1a09cd151222645540ce90ef01de016485d8037000a454c067844308520a4c04787970f62405409c81a10f8234c20d0c325063a392a002cad321de454c8aa90bb223600148a8406b86061394015890b03ba0a7c809402b89ce127c2a081a100561394a92818700d61c4c0f08da1198e138c2c583730e95078603587130a8200ac24f95252eba07842d985fa83c306842a0802b03060734273806b0e26061c24f952509ca13a407c874b289e194c1be813d20d64ab432583c080d713a418281e10342150401584e7093e1b6ca9283b3030613a437c806b0d16192473d938b04762a2c02b406b8a8200ac24f84e70342061c3a5837d00d61b6ca9283b309ca13a407c84851bd21e1a0f0c0f900d6127c01595250342))))) (q (q (q (ReplayFast.packedGroup 6 0x2605f8011000e2ad403b807b00ea002453789ff037e171c24984e914ad002603b807b00124f243e4923f245e298c003c007013e272c04f8ab5000600440228929133a367c9e481bf0fa220949ed85f4813f2ad4001801100ee01d406e89ef013e1dac0518135019e27dc64781191afd04d606e80a3156a027c9e481bf0fa61f44445882506860c6c72e95e08147027c02289ef01ba01dc03a8135101e1f4405187f102d504d6051949c813f27bc06e8007026a027c543413580ea2224491409f800e037455a809f02d214d451f40dd800e2ad40018949008a1dac49e80dd019f54c4067816881bb0044001892f000e2524022893d156a1dac384893714d623aa051c0451b3e044c4864007802227f405180070e5202fc29793c90fa628e406e810f871e2a4206ec6ef218102fe00189428147001c3448729156a000c1c7809f145a29cc340893d0a6a1bbc03b807b00ea217439a884d0fa610f40b583870732042c0388f00813f14dcae4400780122aa40038a39156a027c001807b00f2250c53e85350a6e517c4008a90813f1dc453e40078e52000c0678a39128619f403d807927921f3c3e988a5000d002600889fc80072ad400884ed0012298c04f876b000601dc03d872d0146148c0b49391021e1bcc06e897513ae02fc4ed410f8e5a01dc03d8973134e26ac342810e81bb027c3b580030146148c0b493910e5a03744be8a250d0a07044ad40dd8de61dac05185230e5a01dc03d93bf10de21cc91b88cb13265c443428956814701dc03d898313ca367c516852702d24e4478093bf10de48dcb888962813f27f4001809f150e260c4f28d9f06420b6c56e8962813f000c4fe80090146027a05fc6852b6d027e4bf89e11362027c16d8add12bd028e4f78ab9064201dc03d922f256a3b4204fc9e1064229ba02fc1171e0100260a98003007a3fec37a807300121c243b595370cc605a449c84a100be40da004c003007a27f4039809f127229f40048992813f054c7fd84a10db605345ee400980122ae44e18a390e521bcc342885c801301ec03a884d157227bc4e18a3906421c1437986850e9a50045be40078cb61af439a40038012000c37a80a3000e1c24ba29779130a096c06e830d1711001e051809f0012000c03a8079017e04d40d18139219a001c20f87a10f35001e0018075000e01e422b95152196062485c85790a823c0448681171b3d04e6187825b0302545420f41358006002405180bf01ba108420f80c3157503762278253241a540c56c40bf80ee01d403c8ed70d5e096c85840a3800601d404f8007001201dc03d807921924134187825b21b602fc06e9515031242f4290854102ca04d487080a3121223fc48189150cfa079a09ac07700f601d403c874721c6117486f8579145a29640b88a7881bb000c03a807b209a01e4864830f21b6052c12d800901b902fe82686f500ee01ec03a80790ed6578452284e90a861a3c49c81690e8605cc85e80a3121223fc6a38914814701ec03a813f09b642ba04fc00900061bd403d807500f2027c864904d06220c3c12d82550296436c05180bf01ba1c243b585bd1d09037603a807b00f24324974857321c6408c87040bf813e028c001904d02ee01ec03a800909c242f403c90c9061e436c0a5825704b61bd40398a7b024224e40b4874310361dac73692e90ae6437c87190e10af21d1c54340a3800641340bb807b00ea0024270807921920c3c0a7825504ae096c18880730a0e028c53d8121127205a44cb881a814701d403d8073003a1f8c2df837f153e11bc86e82392189027e0048003013e030c2308139089e094c20a805103ed027e20f844f04b2094c9094009800614ec0a9818d030a5454274893900e647e40a9904d02d2575c4e6853b02a606148fc81510a325134374829113be0c52001c0dd0ed604d4049809504c61bd404f80090006028c039807700f601e40cb80bf2ef2449c13e827902f24484304912b0b8a08fc892824104261f74a95417980e61bd409a80dd0ed602fc04a8093032e01dc03d8079130205e45398a5d151a1fe435f40bf8126025429d898d2a6e02fc13f856b062e0cdc063417980e6025404981970ed61bd403b807b00f25de4893827f0e864e442908178832f502c12d82e3062e0ce423d41798dde01dc03d807913025de47cb88c928be48fc52693bf14bd059680d893900ee01ec5378a3f14ae1bc49df923f119219f43408aaf04a62a6206ec0dd00ee01ec53e89fd1572298c917854510e6237c88f89ee81bb04d453e89fd14722ae4277812f08e2037419089ee81bb14ec06e8093012a01dc03d8079226e44a489982b3017e11840d98a2e81bb0374990413582a6059409a876b0e72025403d814b029e05ec0bc85430ae611a42748a7d1472065c55c8aa914c6294433e84952d1e04bc54f863f1b1d065e03985bf15c62a7c4c08ab900f65a3c554417b885e07a20bcc165026a1dac53e86f50e1a2ae4531814f012a01cc03b807b00f248bc2a28871231e229413e8311061e095c89a8a7b15c64b9c11741718cfa1afa0b2c1350ed61abc0b28171026a1dac3578739012a05e40a88271082e10bc0fa87e482f304d43b586af04b20254039814b029e2aec0194171826a1dac39c807302e205d60498095031a052c0a7825b06e20ac412c842f111905c609a876b0d5e) (q (ReplayFast.packedGroup 6 0x3fc0178019012e46b489891a3235246c402e90d9264e2ab204bc1030202100c7bf85fe800b040408184df076206840db861f09de040408184df02761c4c1d880ff01ee009c01680b301c2036c0728097080a13ac56981810c32136c27383870b76540c5ed8005001e2ffc5f28bb510062fdc24d8a95092106de30f83d70202040c26f8713076217b407b802d036e025c00086190b76003c0e29109220a43fc22283c5048a18e20e2c61f09de2d9c0e28a8b09ce31e408b8c2e838b187c07f80f7003200b49019327216606045c1821f232506de080810309be0ec40d0c61f0032480420284e72635067e39c82c906be4b9407292f8833b0e6410686810cca1b4436985d321060c7a0bccb8d0ced05c611c823f03f60c620b2ca5b0625057e0be873928590536276893882732b5c72b408f9e7a023c2f98f3a81130224ad0408f811e04cc09a8f2c811f023c0248135802a080c6cb8119abe6381a08acd971a225674796408f822a023c0058f2c811f045419f804112021a247998a091b2e3cb472b82c70c425404172808e822b005410a82030082144490b8d972d56381a012c331004a2404370407baa6a01ea082c22920ee134206ec11715bd033e701826704d24582064c37b0706187205dc3d9025d027e389952880f74c9c4d184510f020a4203cd04320fe17dc8464077aa920dac3244075a8e230ecb5582dc80e70cbc0a583f903060614a368316804b0cc43b7846504b63ffc9068093062e06b42404011923a161c81040099af62e940448cb6800f485ca384003800e254400181cb000f001c55c80030012004445c89ef0e021c5c319862f020a38cc54f85bb11b6208432695c303f21a3c7fc87e70ce225dc0678986800f04140048003002222e47198a9f120201344c9800713dd00460828011040601e404f80250006002419e8013031a01cc92640118022041403c86891012000c004833d02721be403a899b13ae05ac17380bb13d20b6429e93332c2a06dc5e740759012004409c810500f21a2401280030e0258bc38b861f00ea02644db85b5071e3a2c3d54075805601e2039c07910da000c362870102f200ac4ed4011813e01e442087cb020a002419e807300ee01d4008818d042e01ec09a89b7191e24fa03dc07700ea269c6478932802301ec03b886d277e12c440480112c5e278204fc07b00ee21b49df807910820414004833d0006004c0af813501b901e604f80791326270c1078a9080f3027c3f9807500f2032413986831521027e3f98003002a080c04f40c99012053205dc0030016046204fc00900ea01e44c98d5700ad00964e1809f10da20243f9807700f601d403c80c9033a009410182ed05ce042c3698071022a02ec13981651451045603b807b12f604544bf4025833a0324001809f117621b440487f30dda01d403c801500261504b8c819f02e2292c4bd802512fd067e082807300e2054c7fd8121023e293c8498032833b03240048003013e22ec42087f3020a0cf4376807300f601d403c8387033a005400985411522292c4bd8681139e10f44bf852d02a63fec7f889831c16293c6e880451791067640487f3040658bc4eb80bb12e905e603b807b13c224b4294850c81930414404809f0012000c0b5833d019105c603b807b1462045452e416b8f46080c0b4c2e705b202fe1c78552813f027c05f8a2482cb1ccc28640bf813e02fc03d807710da4efc3e5810500120cf403a8a29134e323c0c6893281bb063451440bf81ba02fc4bd82030fe60024001871500ea01e413782c102cd037654887f3001201d403c897b149609d44a6409f8006027c06e8165002a2a420b2c8090fe6080c05d814d92e658bc4ba40dd80f601dc436814d277e057c10180dc82bf0414004833d00060054009818d14b9037640487cb020a057cb1780dd04a627a20afc86d020a01cc4db8217002105364048003149200541018139935658bc4ed40bb80ea01e4502409f916e474445d88410fe60024001807500f21a0409a80990176276c09c95c30e8a1a3c04f897d04e6082c4ad409f820a002419e868904b648340c6809e8273000c3768a57008a273c52141158a4e1432082c00300120cf40204009800627f40048104819f5044263400993fa270c48d805700122ae406780030e2a38cc54f810f860a39e2004c00914c6033c00186fd256e5714319921714a20e9c0974009800627f409980cf00ae27bc38087171c662a7c5488003001e18cc7e9812f040611e40878a3914a2264c0af86850a62002455c40cf93fa033c08a413580f601d43409416823327a4b1789b6822b000c082c1331521033e45c8809019d037603b8075125a323c4ed40cf938627bc00180e72c5d02fe00a8002802301dc03d80108147096c2bb401193564efc4d8400980061ca4376807500f24772001c01113fa00240018992801300244e1820900ad00264e180090582015a004c0bf00ea01e413787f5246e0bb4089891a800f0b6c03a8079058208241184003956a13a408a80070006004403b807b00ea00244d8899d1252367c4d58493037e171a004c115156a00243b58709000e004403a80a3019e3c04481888913b5033e0678a5913f229ac48440cf80ee01ec03a8104814704540038003002201dc03d892f127624dc9df88750fa60942004c009022a29f204fcfcf23fd) (ReplayFast.packedGroup 6 0x4b427284e70c86111a02ec09900ba3d82034c05d00d20ccc02080691a86187c03a8615012e1d04344801303e2127c110409780d2187c02086371a8501a603485b72d5501a638080990e2e230c413805d0082025c6d68da506820d1418d80691aa9025e02e80991b5a01d461482c101f232c202ec0a50082026402e80970e2a52dc87688f8814b0c847e240978b4e208c45d91ca80bb029419080410e021c5c455934b116e230c409882706820a6c22a83210c9a53440c980d10d3a207c43e805d012e016c17a40a5845a026419085ed0e021c54a5b81cb151e2fd438b88ab269608a445b86991e82204c0c981b9014a30ac17a87b1044908b62f687010e2a52dc727422585be402a10bc04104b61a2418b844f02ea004a096c5ed1a85032e0968217044a08b41f88fb101963eb410b86f70db21b5c37a94b700ae1864123940f1f3d08b62018216844b1bdc37a864b0dea1bdc827419196d2045c78e41318c0a015c40a83e0825b1bd418240cb81961b640968217210a100c098412d8dee1bd4325883705010016002813c81971bdc37a86450dee1bd4a5b822d1f620d4c7ce83471f6e064437a812d1eca1b6439b873d04620b3411c80c32a8a08948f881090fc23efc11f81071f563e3402d85f701963ee41bd82510d323dba128c2a70186017443f841b09f615a44668fbc847308b409682311f620d1caed86d70dba1cdc54a81fb27aa0892118c6f70dea1d22116c6f70dea52dc1848fb0844b1bd423787ed1f7d04b609695bb044a3dcc37c80750dea0dbc45c86051e220f2c7704225825a1bdc7aa412d8dee1bd4a5b812d0db21be403a82250e7a36fc084823f1f561bdc70c82290dee324a096c6d90df201d4112873d1b7e042411686f90dea581445c86210c0a1e940968d04845b188437f89070c421be403a84270c421cf436c86f900ea36fc084822d025b09dc7d286f50c0a0834096422d8c421bd430287a519e9089637c8075001e11bc7df82250dee291c7aa42258df201d437b82250d22120a112c6f7148e3d6210bc6f5060a3dfa10ac2530145084e66b803c83ef08a414a872521f906de6608d9e81cf039cb5541158d0e16d438a91870c9206da03ac715022a081c03a812706120774086921c832f0b8484941699ff6293c6ae407583ae081c0b4871502c658cc00a926f0fae01d429d8153245217340194075840e04540b4871502c6005410181d70e22065c303861f12721d141bb80750c91065e34385b50dee2ee453b8431010e2edc3eb92d117961454353951082d3075c10387150d12094c0c6825b1202059c14786451a860c0421b9063008e07da0b3c07d012602540cb814f029611ea029cd0500a63c2a08ac167022a05a43b6853f03ae160c103890110021c54183856282d31db429f81d71202200438a821282ab14fca54411582ce055410a804503ae05a408a4215808a1d1404781d70c5a05a47964155a6e60c6c0eb815502ce081ca7a804d042a39446fd8f1105b613ac23e954716820be47a042158e2a0134a7a81d702aa1cb429281692b8a084c7358718842713ac0c541698dee1a1c4764167809a059c0b480130406082a0b4c01304060114109416782ce1c540eb890102d252dc38a86050e2a11fc4cf416982ce026470c416782d2059c026416982d2075c480918704065aac026416983ae58cc30f81e082cf075c4809187040605a440888c31c3e1c547198166842757cc3fb420f98765d2a105d5f318762b920ebc2070081069629f858281cb02447e040d3a3be02463b783312eca1c444d2851f011b13bc38497330b1e02442c8953509d21c243d787252e66023426b82b5091d033e8d9905e81231dbc048870f0d423f52054ce03019e09948674091812202a406980e5296e0cc4103876f06ba3ec40b287110b0600a44d2416584360e82072c0a901221912069c305015302443b78709034a0cc4bb287af12d21d8c4d284810e4a009406f821b0b950246b1980910b6a1a1c1ce8bc306621c9453b843125a20592048c1d701a612142da8687040e1dbc7b286b90c9229dc2f1889105fa024435380a901f213e2054c5b50d0e10c453b86f7010e483c1fd4091812202a2069c39d066216d434386f701a61904af08709010e412c5db40d381a6039418287a681a758cc06941d7ac66075c06942078e2a285204fc5b3013e4d242f141fd927237ca03ac3d7011e1cb403a41ef927207ba0fdc76508d21d8a0abcbf5009a055c78541f982661c54026880d17ea0a745ac41ef801e2c0a0f5c67f11aa5cba0f2c7150c0a57ccb8f4079865601e2048c0910be217bc8c041bf8e463d9428282291b9606fc5d941e18d1616d4791825b26ba2bd4a1240ffab86447c22a832105b6209c408878f06820d0cb17922d01a2064c07f41c78e5a4daa0e2d24f0da61ed20dbc43125a1056637482d92982133a046c76f0e2232ec936833111d200f459e857102b25994046412b8dee04aa087c2b5021e1b9c0e3410f8c12043a001c003269d068600181fc831f000c94440a58006029209dc003031d040e00194fa8203000c11640ff80060b1204bc0032a15017600187a8804f000c989401980061df2002c4db09ce0404081813b076203fc07b802f004e13bc275800508c6540c20e84ab1d361cfc7c8847f20725d52002c103000a0f5c08084df0762))) (q (ReplayFast.packedGroup 6 0x2482103c0cb1f6907fe06586d483eb032c6b241f3819623b20f5c0cb15e1072e065834a8373032c59541a181964cca0c9c0cb0a2905ae065947682d3032c6664159819649a209cc0cb2a1d04d606592e68243032c90c40e781961d0a068c0cb0dd502f6082871500ba080c27c87150c0a2ea4af995ed1bf6045c586405d820a1144272812f004e034405e805d0e3a22e4404816b0e2a0c1424281b720bd0346073810504063b2c08282030e2a082c302405d89ca041406896f90e2a0c1400781d701ce009c376812f090a04842ef805d0e3a3f5c7d788b91ad6092c42540d18e2a0c140eb804101ce009c068848500ba417a090c485001e075c8d6805d820a080c0db800f0e3a22e440495f300ba389c5d586030e310476065948b043219240fa8b2281cf032c01380e7020a1c54097802b026a1b2424281210bbe04740f981f508a20c145db910f0972509c3fe860e8243032c01380e7026a1b2424282070d0e16d4b198541020a1c540978f79060a048408f84bf1fae137c26984d715a213740fa816911c6077c8f783ce826b032c015802701ce16d42a0810504061c54097830709ca121409a92171ef21c7425f88b91fae202456881590c0904d624283070d0e16d409783a5075a177c08e802d03e607d42288bb7221e1d3c82284b908c6485208ec3ad0431039e01580cb2df2009c082800f03ae01042a082030e2a1bb43028a1d0e2e22ec0738deb007a4f042f089cf1382023a073c7150c0a003c0738026823301d495b85970e2d041600a802682075c4402b40a583d6589a02ec6c70dfa1c041738d4a804f013c005812f0c5a026408c92b7117221840138b1f096e023a013c12f009e18b408c86fd004e017403a8103008204740828d3d13ba377c0529614823b04bc027862d02324adc45b881311722024081800b0aea02640ad804d06421bf4b17949d042235dc3c5811d1e81046602e804f004e01d4097862d01320104376871d117222ec09a8d8d1d7a567434089cf0232342209ac809100a37bc59b8cd31af904660c6808e820b01d469e8dff13ea32fa081c04f0016040c25b8098820704bc027862d004e023c02e80751ca22c7c43388c1256e515c6e6405d809e014e272800a809f3864027802700ba014c0158d24809f009c0274071ad5640bc3c54053804e013403a8217116e204c45c880900a601c41318105020637d48c58e50820b085c4618827116e204c8e888b910122c24487909d162a447cb1797810b4e0a5c12081a080e301d402986fd0e52085c45c880900e2056c4618827116e47440828b09121e427459d8aeb162a447cb1783411a46555c0c9826d05860afc22a879d031d041603a82171186209c45b8813117220240818e511bea35dca68813f2939040e03a82171172202406e8cd30a91014e03a8102804f04d409c80270266081c02981039c362d744c78f0e80a704cc10382171172202403887290dfa014c5848b3b05de042c73596c9127214940ea9541011d014e37e8053011e571408240538266081c10b88b9101201c402981d5020637d48ea82ee8207045c0e5407195f20464a4e89d12b61014e1038133042e22e449c80dd00a5009e2728715101a04bc099813500e2023c0dc8f4305b61c041038133042e22dc40993d91182221c8e888b910da22ec37681c71ec2148c2a28ed12a423f84a0f875b064e0c942be84770206009c42387c5266248bc284864f0932103a0dcc2070266085c8c482ef011e04ccb658e0d2e46151436982d91b8501c60998139026a081c272807123120bbc0998e0d1bca3a9429681b880e314e409c810b00e20fdc0ff4217a7ea2b220ffc4a10a72004c50084fc83f33c2c48c8bf483971c54177880c83731ca438a970f101904e609c81f88293054c047413982721c5401584f88273032c09c8b2f001e04d438a8149256e22e440481cb021606e440641cb819614fc0ea8775275a0a1c02141b995ce57320a4c133040e3d8209cc139026a04cc1038f89001e004c10196ab1c2e478446782488273032c3ba81350266081c09786890822160c7c381ff011e080c09c86fd02922f647a98bcc8293032c3ba858303fe080c208813502661c545498df5106e5aaa09ccbf91e1e109476f4135826636a208ccd83293a37d2082c1331e1502f63198056813f04bc04f848526923caa047c1191d8e023c09a812f09d204e42388485017a17141c98395075e2c4205ecd971d8e04d409781490722041408c808f09d224e45a480bd1a21052657e808e820b023c27481351e5a1a2c2dc82230476015c09a808f09d2088c0978e071e660a5439281048273046404784e912722d247638135025e38046cf8f0105b6045c1c8965e817b045c05e946105b628ea09ac4ef011d0466276808f9e7604640478040814b080c1b88149042d023e09a81191e76395c19a8e07014a04e4047855b1b2d023e047863301ce365a052c253014904d608c8f3b066a3cb4163954b1b2d046679d81331b2e3cec796801504060462096c63d07d103ce2da868726ba1d3c1ba8415003a0fec05340498b8a0122068c68b0c4d029605280d11e76026479640d1814a04d479d40a589da3c9427489391692365c5f180f314c21ee440480dd293a37c204bc2b50d160e5c10a405d813201747324069a57e16ecb0e405d8e2a01a42f6805d00ea) (q (ReplayFast.packedGroup 6 0x5660ac82b883df159c047404784120a5402341ed88e204ba0f0d63303c1079617183ec81034bd40404007800e09020ebc0071ebd06fe00381be82cb001c0b24009800e00220a3c007028d06660038b668327001c30d418d800e3d920bfc007183105ce003953a82af001c9084153800e1ae20a8c00714d9051600382608267001c3f44119800e47ca08ac0071db1044e0038bb4820b001c56740ff800e0b2a07ac0070fd903ce003920681e3001c55b40cd800e2ac205ec0071cdd02960038eba8133001c6f64081800e392203ac0071dd501c60038ed480d7001c6004065800e37f202ec0071e9d014e0038f6e809f001c777404d800e3c7a023c007199500fe0038f1a806f3d340634027800e3b8a00cc0071ed100560038e288027001c69a400f81021802006c151011d002e250808e800f02f400384e700e9001e009800f006e005400386870a7e039c129806b01e6097c2cd85fc800f002c003808e8017003c01b80150026094c0354007801a004c007803704a63a5c45c8861000e3ddc27d8809004e005410184e7001a015c21186292dea2162003c007001a004c007803704a63a5c45c88610d0e009c00a85b507ae19340058019026e101c1c3803f26ba3e2c1de87e125a64b444a58441008e0194417400782160134009800f032e1cb401b82532c66009c00a80530fae14842a08a3d234a001a026c04d036a1c54009800f006e094c3438027002a00342da889100ae05cc073877706ae00042ed924d11722304404888709ce3c04211941f045237fa026c04d0026053c39684fb001e009c01b801504a603cc12f82050bfa187c2908541234a51c2026c00f006e00540098253032e013a00cc10b09f6004c007803704a600540ad800d026e0e1c90b836f117221b49df860d0286066407881450f861f1400c80f3009a4b4c0c0404d84a649bc506951519f5006601b800d070e485c1b788b7001a176c3cc8037001e0e1c5dc803f09261cb40268687004e00542da88910026094c0ad87150dda0c14000805b03da014c1fe83ef003205fc066838b06ce434a027d293030101360078037002a004c12992f70b6a1a1c035800d07ea1f8201bc037009a1a4c168404d801a010c38a8645006e015c10d83052325010ea08823b11a25e1201bc00f04b61a24009800d00ae1c54a5b803b031a0dbc45f87eb00861234026828d006d013610182bd0499010e38a800d296e002c1b788b723a2230c322800f0d1205e402b830101fe4d6470c40418a8a3c02013c0270026003400787150d0e16d412980a5022a192444b910f08620aec4d94013801a003c0098043009a01c4020404d89ce010c00780130d12003403a80a28087002c02784e70a8d010634480a28027013400680570016004c02080430c522fc4b318f0680870104009810480830264009c05700260824020807500ba11e41d389c12d562f041074041801a176c02180412159010e00685db00ae004c10496ab1c56010639480570026082400686ed00825aac21690b50812474a020c00d21522ec46f58c3b26b5004e0098203001a015c6958b8f1c6622e440482ed02262bba006c0f5001e096c2dd81e920661a24020800b009e1c4c27383cd01a2550c77a82e30442187c021800d086e0b5c3d591f902ad010e007804300910416005815681a3034481981e91b3207a412d819281eb010438a869302c5029693780148083054c05e400f81ea1c543028041023204cc052868b020a080c49c800f2e965aac30141059c620412052c041026604640528153020a36cc1018939001e0794ba540a5823224e4007872b007a075c95b88b910120294a3841d782321cac0eb970303f9054e00a871b03e2131a099c1d70bb6046449c8041001e005410181330c065aac88b4133801e1c64ba5937e823313ac05e40f589ce0172020c0410132002c10b40998016139c02740418082002c027800f256e22e438a8e190c0a002c40484e703f10106020809900aa1a4a04cc00b009e075c7c4809909ce07ba04cc00b1eb2002c0078119256e22fc44c804103ae015c38a8099011e14ec07a880d0d1a3d540a98a2102660d54529413382a60f9c4a3851705a60c5c3738c49251a299a04cc00b1e86002c027800f02324adc020957706360b4c0218edb0132087c9e286e907523c2a08cc1d700163d8204cc8bb00161514b4e86bb00563c242058eb280e3017403a406b8a76054c029c5cd26810126344828b08920a3a005c053026609240358049148e002c0998075175237ac7768e47064201c4026406b8132012452380750d1200ec3768681031a023c3968527049601ac960811884971a041cc853100d61b02108c211011d01260998048849318bc19a421780ea3d8207fce151b4a398407f8f5680ab14fc02a84eb042d090678d8f6907123baa10bc02b09da14fc0ea8775042e010c1d789b9106e192c1309074805b00b46b142278e52148c2a2822711921b1491f88a682f7053c12d817b03d219cc14685bb27cd08fe37988c8831b054c29d825b031a0c5c25d82f314a508e60b3844e846304bc1c88eec845b46748cc8503225908968ca916904d643920b6c16d154d06963a08290808b011404740cb81960692110c0cb0f0508660658582842f032c28940a181960282006c0cb0019077e06581de8423032ca9b420b8196) (ReplayFast.packedGroup 6 0x3340498084819b0034047823b0f29021603f8055001e045429f909104c20aa4071805280ff021410f814900fe0334042821f02921ddc07380e9062e0c5413f86e905c6061c134808f139a0074015812881d3003c0eb80cd0266021410f814900a6038c13f830b132a0612071c31b0032087c0a483190dd21b8c3738269011e101cafe80c7211249fc15b861d03190336042821f0292096c3588219062e020c13380e90eed02160298729001e075c3778085019a096ca0583170dce0c6c3f3805d022a1a3c1b240cd803201c4042805300ba005403a840b0a8a003c0eb85a30dde1c1406686d305b2535418a88730636237c768408580ba003c0eb86ef00a6050c30280850032168c01585450e52005401f870505b6124c91e97a6819b01d4205869f092600ac01f40858c0a148c02981430e52003c08a80cd241a1a3c04240cd801e0454029814303ae1bbc18d8226815b00ac0f380a4810b38bc11f407f87ce288403bc217010a023a020c28d1331003e1298027001e01dc51b80ad019a0de402986050de6006403f818d01ea010403a407f80ea006401f840b025a054c03f854500b90336056800f00ee28dc30286f304a60064395802702b615d408381ad00ea149c39a88cb104e213c0e486970d2a033405e84e5025a00fc07185e50e8e153c2c085a506860a0c0c741c9801e014a0d6c6050d1601d4293840b0de61cac4e788cb119248dc439889f0caa196436786d1049e476c173814304060c5c9668dd4820f02b4007860504a60064013818d01ea041c087c72b0042149c7f241078b521bcc395804f0e06041c12784e5014a03242498525063659b48f14107a3ea149427280a481931bcc02780a50e0614947ca40c78a160c5a056c00f00ee28dc1298019004e052410f82a71002150c3bb825904c2164c2e881850126031c12a81e506320c5c3ca86e90dc61ad415b8269080e03240c6968f00a501de007805500ee052410f82a707ce2884042c249049628ba03fc5e50c1a4f4c2d24077805601da03ec46304e101de02a800f0c0a094c013807700fa29fc3798019031a03d403f407d8e26063407a846f015901de08388c500aa041c0a98085031a003c129801900fa0e1c03b407d82a6121400c8075007e102c2f291b500fa330c1384107810a29fc0c640ad890a054c2f6864905264702042c253001e17b407a80550c0a1bcc00c802700ff01d402980418816083c020968e80fb102c75691b504e2118c064407780ea102c2d28849247e014c02e9587007d003e345800f0242087c388807d2e65003e180808504a201f403f868b03e601c430286f304a6006403b80b30186265c1458291049e095c04a800f031a398c03a4091890a02b2007c68b0e1e375c3558e312b5653b41b9800f269101de042868b012201dc14840918d16094403e80850122094c138807f03e60254049848b018e052c19c8a41081a0e8c056c153052e469a03bc68b010a094403e80911baa095c129807f03e6181400c8027057a041c05681ad06360c54087814f0dbe1c3c03b41ad80e21cac20080bc821f1a2c3b28769073e1acc2d98dd71c6207fa056c107015a095c042825100fa01fc37382e306160c4403b90a10c2102460f980b1252a0cdc14585d9055e1b8c3b4408584a21a2c0f9860504a60064013820300e21cacb4d801480ff1a2c03f80ab016e18d491282d480fb1a2c0f9807d010a5d8c03e80910a8618143798253003201d4071d44b007d0246042868b03e6094c9c883ad074a1d5c1698a68810b1a2c0f982530ede0cc407280910e225d9416981fb07ca2a540e481ad021d01f6129807d0ede0cc407280910e225d940fd939d152a1acc0d68dd680fb01f405c80c50166353203ec253003201d4205829b0d1607cc038872b004e038c042807d012a024c15881530876213401581f8856307cc6a69295066e2acc1e489b281c701d4129829b0d1607cc00c8309081623c424580e320b9094630282530032009c0a4821f10020a9c12682510eae1d4c3a89765062e0c5412782550dd20b6437380c704d2024c20395fd2e76061cad5822f0216063410182eb0b5253da153c21f029209b4006808f01061b941c0868b0f2a2b0c70585e884db052410f826c800f050c0038148835b0cbc0d683f9173a0c5a151c0c3016602e444942a1958601da14fc40b00e90a7629885e509850496092883885371184138428599ce01d206dc36301ce036c14280d484d7435c8c8826b22c90a6688c813f22a50a5e8d58503225d0a560eb820d0c090a4e140805680e3148c2938070851f085c0f7808e825f0f8c097428787ba04ba141c473025d0a06315812e84fb18c4097427787be04ba13ac3db025d09ce27d857284e313ec20f426f89f61082047c519011d09b628d808e84d314740474267882e023a132c419011d09862ac808e84b3157404742518ada023a126c56b011d092e2b2808e849315a404742418aae023a11dc4ad011d0886257808e843f14ec0474217894e023a04bd633012d0856343821482e30adc0b841df8e0e492a039c1cd00e501662df81de8007016400141c99c0a0722092c5c50249083e2d487030e520084205849311460ee4acd927e840b149c68541fd840a13940fe4205807e14cc03541fd80ba14bc03541f99b2a10ca0f8c393025d06c60a381b10279)))) (q (q (ReplayFast.packedGroup 6 0xc543af86e90dc61b9c15193010cdd00de06180b3000e117c23094d906a20c543af95688063002c003803d0062065c0068021005e06142e880370136035c501837b00760c5418c81cb0cd607d40c68171045500ee003800b004200f4018802f030a174401b809b001a280c1bd80af04e6060c9429568806f001c0058021007a00c401785d1030a003401b8273015e026a01bc00b000e00f40188021005e060c2e88185032e00dc06b803b039615540058007007a00c447d830b0ba2060c0cb800d0042010407b809103ea06349a187e102e2419436f80011cb617c483140418416247c38987e08077001c0058021007a00c401781850306174401b80af032e0c5437382e3250a01643f04037800e026a010ca37037200ec01e400d8016087c0068083015602d405b80b9146e09b40dc8a2e801b087c073800d006e01040cb8021009a1ba41108315063200cc1598b16809b087c2c6808e8083087c020821704d1010600681b9043e039c00580070082023c2c981850ba2087406380b10135010600680370476107201bc21f04c20212006c21f01ce002c003803d00620034133826d04d211a491a4031a52a0c6418b86e72c3d003610f8007007a00840cb80310306174452780330632003411082690cda13640b440318eee00be0e687ac8017002c017402184760994134400b800e04640f9805d0e5a002c01f86050efe0662007c00702c5002e0038013000e046400a81f3000e00f4100800b0c0a1bcc02e81c7246e040a005d7630a8205240058269032e1b6c1328a68800f00ac0038021001e00b401b802f8292087c1474021800e157c01580070c0a003c020876d03e601140178339066e0cc40eb802d0cf619340aa87110ec21a3c03e8199060e01340e989d90b321aac233818d009e0084451886300ca0e1c018406591e20254489827f0d85013e04c80a50a4a0582026c007005e0cc418380410eda14fc0aa8339066e003c2ce89c9028a0ebc11990588083001c0178331005a1934007802b006e052410f808f04da003411d80830f2a1074a8a85d0806f075c49c872b0dde19ec465886702a200c609b803e805f001c0178cbb000e039416682cf2eca3532017c00f03ae00b433d802f049e01040188543005600dc0a1814903ce08140524037800e00bc01b827b03e65d9412a8279008200c40158939001e075c01685a30cf61bbc026829f2819013610f824d0ef5010638880068063001c3b280310ed100de0178255049e5d9401680070c0a003c0eb80370cf61cac01592db277a4e7449c8d4d03de1ce4049829104065a6ca2f840b013100de017824f001e075c01680070d1e168c33d86ef00564dcc49c91f48063003c0eb802d0cf6168c017824f0d1e001c377873b0eda1d4c01b83150dd200c40474037800e1db400781d7005a19ec2d186ef029200c603891f4805f003c0eb802d0b4619ec00383170626050c0a486e3005e00c439c855080631d943b185430d1e339c056402f86261b8c18b81490286003c0eb802d0b46001c01787390eca1d8c2a1868f050900bebc28237000e0c4c37386e30dd20c5c007802d005e0c0498e8dd512ce4b240b581a90966051a017c64d055e1da41808a67031a52dc32289e30f6e0faa016c007001e0064480823902ce52dc32294850f36009418092c320c5001e03f8055005a052c0a78007061e00bc00c80cb0d1228dc3d092dd008100be00781d7005a01fc0a481430dde139403a8989007d001e03f84e5005e4f5400781d7000e00b2017c02d029200bc249803e805f01fc016814902860154017886f11ba00c400c868902f64834203868f277e013472895c300c900c643791db00e900be0078605005a05240a181d70dde00bc00c85a312c2013c32b8098805f48dc03f860505b200b402a960b0d1228dc0ba844e805b01fc29f800f03ae00dc0168317062a093c12d860505b20b8c00c85a30062228c91b802f09ca0204ae88182810314fc094818704fe166c073402f8a7e0254ae9402d80fe00bc060800f03ae14fc02a90910032168c0798037146e02040f2802d0c0a093c018889f0e5a00fc292823e818314fc2c785d0810301fc007853f00aa00bc84880f303661ad418d8037146e1e54040942906761b8c37382b70c0a441c00c818d01ea043c064408189ca01fa017c07f09ca00ba016c53f023e13c4016402f863600dc396807f00aa003c0eb86ef022a03040da802f010202944c58e50810301fc0078115006e1cb402a81d70dde0e642928080805f01fc02a80c103a600bc0668037146e003ca148fcf060e1b8c37382e30616076450d813d04e208b47e683ae818300bc03f8055146e14fc2e881832bae2f72018c4f300e900be01b807f00aa28dc29f800f0182030c0e781af035617440178a030f2a047c18383b7045a13ac0a2402f80fe14fc2e8803700aa28dc0078031005e139402c84eb0d6e05141d7818b0c8626641388904819b12a401b86e9281601fc02a8a37019a003c18c82570a7e038c04a827f0f2a039c2cd91d681c714fc02a8187094a03f42758145061208b2066c38104dd00de03f853f006e021610b808e806f01fc02a8a370a7e00dc0c280cd03a60212066c53f062e0c5412a86e913b20984047403780fe015451b853f012a024c066826101c6096401b40e380fe14fc02a8a37012a) (q (ReplayFast.packedGroup 6 0xe44c88023129d00e600284ed09de00bca9a8009024e05b45a38fea805f2bfc01780370012049c01c802d069d00e600287250012049c2768d9f15fe13bc99389a308a20ffc036806f003602c4946803903762e1c5b782250c4a09144c890f88073002409385af02da43ca01bc0050012049c38687730e4e00dc70e82ab000a0a640914037800a13bc2768037168e417a01bc00509de54d2018c0050ee638749be8362805f0014004812715fe13bc276802f2a6a2d1c1918fea805f0014004812715fe13bc3b9802d069e4c9c4d1845106c20a24187815d174500b600284ef09da1212015c2931b5d009e02f8d9e804b3fbc37d8fdc80473f6c002872506a6076c7f48a1e804300244c84019800a08f409c86e52b2d005e00b908720e609d483d4017802e09dc143906e802f41d405d907e8027001437289110c32565c11a8e9b256100460ee810d13e50036006800912720044009800b05263c4473480158386003a009c0051b5e13bc1494011800a002430f870b0e4e1ce4277827d002600446d44013800a187c277827d0e161c9c39c80090026394473281170b664264a968fe302d2426a009c0050c3e13bc13e870b0e4e1ce40048939001a070c0078f0b002316cca96815f0862027a007c11701ba022a006c0051b3e187c004870d09de3c04393827d0526045c39c8f431e8a16cc84c952d1fc605a466f400b89de0016004800d04c600140298729006e18140058022801b00fc03a85310016001402987290042004a005c1190cf201d401f8015001a179430282db199e002a006c00d004e0454078800f0756005a007c027022a00ac33c94b90429003601f849300ea0454013864d005619e401681e1014601ac00a863d0c0a17942fc400b801e01aa003c59f28610016002800b0012006401580070c0a1cac011400b801a1cb4004802b0d12002c30280250de607f439a882700d602f4008803e8053179409b400d808a1a24017800d1202096c0bc94b70c8a00941808001037e455c45a80d8804b1a240128029024100beb1985b5005d00ae0788115004e04642da802b005f02fc0f489011e460b8413282a080570464003802b101e219c3e88009007e124c03a8119004e04543998679020a130421a839d032600c40d0402b8e22046401381150076181200bc5b5017e005c0f4402383fa00540828778802f099452740058c0a002401f8017001e001401e87410056149401181988057085c1208149011d008e08b800500321cac01381c4802f18140fe800902e600fc009806b002a005c05e949d101e1f44011805d011201d2011c0bd001200fc01180532b520662011c3490089005e00981fd002e0124017401780ba0054004860502e607f4a4e923702321bcc3bc81c70e52014c0f78cba801313a400484e7106e13a4272802309ce181401581fd0072080c00481d700b2005c24281531f5e173a01cc4e509d200e42738152804713a427380090c96008a01cc03909d20024020829500ad010600484e709d2013200bc00909d20452004c4e9060a13a427384e502a6121482f84e72a6a139c9aa84e9033200242728153090a44248a9813f223236d40c080fe8013005c02084cd09ca002430f8bb90079002627484e709ca054c242849f0082047c00b800900a2016408e91ac8083002421f801789d20024273849f00564cd425f830507620634324829320c500262728009009e139c274848502a60c1c0ee811322a5002627284e7009e13a4265849f090a054c02c9165099a029c00483b1031a019407c87110c0a1dbc0ac809d008e05fc020400989d2139c02c84cd014e009c24281531f5e013c00b832903fa042c24f82d90dc61b9c683822f009601049278008809f013c26680a680cb03d48d7405989d20c12027c02b13790136325916880931ca4396804500a501060a9848521ad00160028687001d00ee2da80d127f61e8a018c119004e096c0138119022a00ec07c8030807716d402440318e82045401385b500621c440958605017a046439d820301a23c8c57082d906020c6c40581b51e4e06c2018c741001d00be08c8021802a008402b400f80ae001c08c800d001e00fc292872d006e0054010c1c10c09003e0028007001e06e42a0800b006200340dc803d0b6a053c0108541093e177483c8032801f4e44005850e800b00140074023860a0592002c30501a6014c0038005296e19140b2400581a6008c003803d00761d0439d821f0a82008403484f90d4a1a8c7ec802f1256197c7fa8273000a0f342a0821f0e26075c0a390611ce2138c0bb82070a8a550c0ab822c8077001c011803d0b76034c01d800d006200840a580690d4a3a6c35181d100820c3418781eb140619d2020c35b1fea086c09890248077001c011803d0b761ce4039803b2eca0d741af92f703a2067c236403b8e26001c011803d065a00ec0e8834d00825d74017821b02620f4ca89937b204901060038023007a16ec01b816f24ee065c946924314ce1984054403b8e7201cc38980d30046001c01e81d706c6035406d92f701c206140c48149061a09cc62d820720c241642a281568047001c01d800f03aa0c1401184eb01aa139407083af028a416201dc1b9001d00ce019825f179619d42318a02806f001c009400d82920032018c007006202cca6c800701ce00dc061803d06a2) (ReplayFast.packedGroup 6 0x3c0200bc0050012000c4c88013000e0bb440785e50f7613b4004800313223b4c599814103762f42003c057002600241048d050bca33d2001c00509da001400f802716a2000c01c8b588007009c00489390006201c4078867005e00140078b0d00122d0439280130ee62004345821f0046005c396849316be0e1c0038be6800700140098027161a00245a0801f00ae1dccb888aef10021a2c10f802316be000c42f84ef0051000e38380570452124c396868b00260b6c409801d17ce077c17d8111023616ac2d6819b0005009e002801f001224e402b80130ee6009c432885f114a48fc0158dfb13e2045c0ce8e19005e025c1cb88010c06388c70f821f0816124cb148a191c5500ae01388691022002401580311e0100ae00280570026009c43488112e22007c004802b00623414345802302f200ca018ccd3002500ae00280570026009c43488112e220b6c00f80090056045c3328d2509de065424285e503da0ebc839402b80ae004c01388691022002407d8f0a804f001400f80090062009c0158f0b1e0200e6277800500ae003c3928009090a07c413e81ed075e46e2015c0050056004a018c005002600240158dfa804f001400f800900ae004c3b9802f10021a2c10f802302f213bc0138aa3006208a4788402780123c040138f7680673c4411484ef006300140078725090a07b484c903e805f001400787250e3e1dcc01e96330d0e2ee42da8a770422021c09a84310fae00ca015c11709de0a7200fc005001224e402b80130ee63ae46f58b33022e00ac0178f772a9a087c00f867909de1d7476d8801038233d2017c0131bd62ccc0048eb9022e556a015c7310d9a1b2ca49801280470014004822303c6001200ec005001e1c9400995cd2c8a2f9a007c0050056008c0048127001e13bc7f18eb107fe01bc0369103221202cc00e80bb07aa4412007c005001e2d9401784ed1e8500be002802f0012008c4c8812700ae2d9442d8013041a336c87a9353220500be0028009004626440938b6510b600ba007c00500ae531c30f8b6510b6008c004802b024e003c017cf0b005e00c2007c0090aea24e4009803916b22fd40dd800e8073336c1e14031800a008c004812716ca004c10d859521e900be03d8fe2805700244c88023800a008c046800509de001400480311e3a37ec38280230ee6075475c8f01005607b40178545111e46ac18d84db06ba0bc44168236805f07440ea802f007e4572018c02303aa0024005893903a206d401c803b007e00c47698b510bca009c3de403f843e05241f380768077001401181d50ee6002400595530056004c7a8823103223bb40f681230fbe466a01cc1d503a206d4009915d005e00e40188e2b0b622da201cc0091272004c7078ed316a20b6c2f28037804e597a018c013283e22bc441811710c200a4599402f843e052403b832d04ba0c5a016cdeb033a3862015c00509de008c0ea8484804700143b983630016008c16b802d090a0014011877306c60b5c015802d80120bda015c0050ee60d8c011800b23f6417c002877306c6008c16b800b23f60024aa98e672366114c10f858909ae137c0de8e1d1456053ca264023800a002c3b9835f0012008c02a84850056554c016922b0fbe417c8d992ab006100b6002802300aa1dcc00580092aa60d8c015848506be0ab40ad833d0b12135c01695d7007e03b4803800100b61214830905f20ca0a94809813b0fa900b600284850b12137c3b995530062033a015c023001601ea011c0050ee60d7c1b182ad1032001400580230ee60d8c5cd800500120ebc2c4801309da135c81280632bed008e002877306be0d8c005927d055a2d9401187df275a06240c095530e820c3c069803d0bae0422011c00500462d943b9836300162e6c97b835f24fa002401585e90e820624aeb8496805700143b9836325ee002c5cd86e701421622011c0052116531200fc0050ee6084200cc4ed0009004e00284ef09da367c6608012802f00140048773098604dc10889908027001400b801309da13bc00c8a8106d1006600284ed1b3e004c26d84ef0e4a0064242905e803300142778009264e12fc4d184512a6a0ffc03d910b04d600ec5604017800a004c26f84d509de015c13e861f005636a477a83b080270014277870d0046006430f801f298a005c0e881cd14e200b4017803708b6141c2718013005500b600284ef001200b46c485e51af100b6002800909da24e46cf8017036a1c3400c861f298a13bc0158585110a20f41a9953500ae09f4097905320e636a41dd824710f61a2c334902a802f001438680190c3e008c57f84ef001200ec016834f002e00ac2d981690bcd005e00280190c3e1dcc0118aff007600b41a7803f076a13b46cf84ef0012199c32e801720e6135c1f98038806f001427784ed26990066002802309de1c3401b81d12a6a0104a629087005e29c4062845908ba006430b807918d23512020c00509da1c943ac905e806f008c01d802d006d00fe0048650807700142778773264e12fc2b089a308a226e4036806f03021d0410f81a5003a02c40598a03061e039447d82128073002461185e5184100de002905f0e4a421a017c00509de13b49394023800a2bfc2778009024e00dc01795350046001439280211fdd008e0028aff09da00dc277802f2a6a0d4c0da8009024e))) (q (ReplayFast.packedGroup 4 0x15c77082291bd5008e0f684c500ad001e0048019000d00160be80048007000c72840218006399200fc003163100760018dc88037000c17f40178e420012009c0031ab1004600284ef002254d482f40118022005c010910880230044422905e8023002400b919b20be001400993550352554c092922126fa2dd40084017897e417a009d05f000a13bc0028013097e442454082988027001400180df264e4a9403395352622480407591092232459400d8035233603bc27b840307e2077473a93f3235a468494681a306ce00048cb82f104860402008c003034e3f2a006c003001a418a007cf0119b63c0449c80371b3d001e00189910021000e00284ef002e0014007801f0e4a001c3459099003a00240018991024e015c009802302f2009410186130bca37ac770829303ed007e00e8013003e0b6c66785e519b63b6a00fc0090006264402b802d0025007600480031322015c009801d17ea06745e8401d800a015c0078003128a00244c88007024e1c9434590991fde0a041cb8bfa800f00140018057002600240038017003a2e3c5d88209159a0534030401d80ae004c667861305b608246644017800a0024001899100262f7c5a08dfb293e203c3dd801c800f001400180091322004c00382ed101e1eec00b8bdf168200760a081bb09da) (q (ReplayFast.packedGroup 2 0x2d42004c013002200640018d9f2366383c7a182db0012003a009c0190909000e00c80030016002449c8485002207b48d981b7002a3ae2001c01d002600240014013803e002c009852b0002001c00c8057001a00140108cdb041a0182006c73b002e26e400640018016006424280110046010c00040238046) (ReplayFast.packedGroup 0 0x1b0016015c00c80030002001c0048005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38281 : (runProg 6 (evenMask 217) (s38281,get4 s38281 0) p38281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h91 h93 h94 h102 h107 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R Z6761 u4 4),(R u1 Z3 1)⟩,⟨Z859,(R Z4472 u102 102),Z859,Z859⟩,⟨Z1863,(R (R Z5054 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2642,(R Z5481 u91 91),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R Z6868 u4 4),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z4666,Z1114,Z1114⟩,⟨Z2061,(R (R (R Z5169 u56 56) u84 84) u120 120),Z2061,Z2061⟩,⟨(R u62 Z2789 62),Z5664,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4010 u76 76),(R Z7128 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z4797 u76 76) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2308,Z5272,Z2308,Z2308⟩,⟨(R u57 Z3022 57),(R (R Z5771 u56 56) u120 120),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4226,Z7613,(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2478 u64 64),(R Z5375 u90 90),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3323,Z6029,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z6794 u4 4),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z4510,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1922 u102 102),(R (R (R Z5077 u84 84) u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2668,(R Z5502 u91 91),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3803,Z6893,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z4700 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,(R (R Z5699 u56 56) u120 120),Z2862,Z2862⟩⟩,⟨⟨Z484,(R Z4046 u76 76),Z7314,Z484⟩,⟨Z1560,(R Z4843 u76 76),Z1560,Z1560⟩,⟨Z2348,Z5298,Z2348,Z2348⟩,⟨(R u108 Z3114 108),Z5817,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4267 u90 90),(R Z7749 u28 28),(R u71 Z733 71)⟩,⟨Z1735,(R Z4947 u90 90),Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z5401 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,(R Z6363 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z6815 u4 4),(R u1 Z45 1)⟩,⟨Z971,Z4558,Z971,Z971⟩,⟨Z1977,(R (R Z5098 u84 84) u91 91),Z1977,Z1977⟩,⟨Z2706,(R Z5601 u102 102),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z330 71),Z3863,(R Z6949 u28 28),(R u71 Z330 71)⟩,⟨Z1193,(R Z4734 u76 76),Z1193,Z1193⟩,⟨Z2161,(R Z5214 u91 91),Z2161,Z2161⟩,⟨(R u57 Z2938 57),(R Z5726 u102 102),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4104,(R Z7413 u28 28),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),(R (R Z5320 u90 90) u91 91),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3207 126),Z5839,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z776,(R (R (R Z4301 u56 56) u90 90) u120 120),Z7848,Z776⟩,⟨Z1788,Z4995,Z1788,Z1788⟩,⟨(R u121 Z2550 121),(R (R Z5432 u91 91) u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3443,(R Z6713 u4 4),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R (R Z6845 u4 4) u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R (R Z4638 u56 56) u120 120),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R Z5141 u84 84) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2749,Z5638,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z366 71),(R Z3895 u76 76),Z7024,(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4772 u76 76),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2233 107),Z5252,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2956 121),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,(R Z4160 u84 84),(R Z7512 u28 28),Z657⟩,⟨(R Z1656 u94 94),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2435,(R Z5356 u90 90),Z2435,Z2435⟩,⟨(R Z3258 u125 125),(R (R Z5861 u56 56) u120 120),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4339 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1839 u44 44),Z5019,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2605,(R (R Z5456 u91 91) u102 102),Z2605,Z2605⟩,⟨Z3500,(R Z6737 u4 4),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R (R Z6769 u4 4) u28 28),(R u1 Z13 1)⟩,⟨Z875,Z4486,Z875,Z875⟩,⟨Z1874,(R Z5060 u84 84),Z1874,Z1874⟩,⟨Z2647,(R Z5486 u91 91),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3763,(R Z6877 u4 4),Z267⟩,⟨(R Z1123 u94 94),Z4674,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u126 Z2807 126),Z5670,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,(R Z4019 u76 76),(R Z7132 u28 28),Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4807 u76 76) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z5276,Z2318,Z2318⟩,⟨(R u121 Z3045 121),Z5775,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4232,(R Z7647 u28 28),(R Z704 u94 94)⟩,⟨Z1713,Z4927,Z1713,Z1713⟩,⟨Z2484,(R (R (R Z5379 u56 56) u90 90) u120 120),Z2484,Z2484⟩,⟨Z3331,(R Z6063 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z6799 u4 4),(R u65 Z29 65)⟩,⟨Z926,(R Z4523 u102 102),Z926,Z926⟩,⟨Z1928,(R (R Z5082 u84 84) u90 90),Z1928,Z1928⟩,⟨Z2675,(R (R (R Z5506 u56 56) u91 91) u120 120),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z317 7),Z3824,Z6898,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z4711 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5197 u90 90) u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2866,(R (R Z5705 u56 56) u120 120),Z2866,Z2866⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4059 u90 90),Z7338,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),(R (R Z4849 u76 76) u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2358 62),Z5302,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5822,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4274 u90 90),(R Z7757 u28 28),(R u71 Z742 71)⟩,⟨Z1753,(R Z4954 u91 91),Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3390,Z6431,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R (R Z6819 u4 4) u28 28),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),Z4567,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R Z5120 u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5606 u102 102),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z334,Z3873,Z6976,Z334⟩,⟨(R Z1206 u56 56),(R Z4746 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2173 108),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2942 57),(R Z5730 u102 102),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4119,Z7442,(R Z625 u29 29)⟩,⟨Z1638,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1638,Z1638⟩,⟨Z2409,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z2409,Z2409⟩,⟨(R Z3232 u64 64),(R (R Z5847 u56 56) u120 120),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z780,(R Z4310 u90 90),Z780,Z780⟩,⟨(R u107 Z1793 107),(R Z5002 u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2567,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2567,Z2567⟩,⟨Z3451,(R Z6719 u4 4),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3715,(R Z6851 u4 4),(R Z189 u76 76)⟩,⟨Z1082,Z4642,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R Z5146 u84 84) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2758,(R (R Z5644 u56 56) u120 120),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),(R Z3974 u76 76),(R Z7058 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4777 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5257,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u121 Z2963 121),(R Z5748 u102 102),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4172 u84 84),Z7559,(R Z676 u30 30)⟩,⟨(R u1 Z1666 1),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),(R Z5361 u90 90),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R Z3263 u125 125),(R (R Z5869 u56 56) u120 120),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4347 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5037,Z1847,Z1847⟩,⟨Z2611,(R (R Z5460 u91 91) u102 102),Z2611,Z2611⟩,⟨Z3506,(R Z6741 u4 4),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R Z6782 u4 4),(R u1 Z17 1)⟩,⟨Z884,(R (R Z4501 u56 56) u120 120),Z884,Z884⟩,⟨Z1897,(R Z5066 u84 84),Z1897,Z1897⟩,⟨Z2658,(R Z5492 u91 91),Z2658,Z2658⟩⟩,⟨⟨Z271,Z3780,Z6885,Z271⟩,⟨(R Z1128 u94 94),(R (R Z4683 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z5179 u84 84),Z2083,Z2083⟩,⟨Z2836,Z5685,Z2836,Z2836⟩⟩,⟨⟨Z450,(R Z4026 u76 76),Z7158,Z450⟩,⟨(R u93 Z1490 93),(R Z4830 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2332,(R (R Z5289 u56 56) u120 120),Z2332,Z2332⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z5780 u56 56) u120 120),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4241 u56 56) u120 120),(R Z7692 u28 28),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z4937 u90 90) u91 91),Z1723,Z1723⟩,⟨Z2489,(R Z5391 u90 90),Z2489,Z2489⟩,⟨Z3341,(R Z6130 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R Z6806 u4 4),(R u65 Z33 65)⟩,⟨Z942,(R Z4531 u102 102),Z942,Z942⟩,⟨Z1937,(R (R Z5087 u84 84) u90 90),Z1937,Z1937⟩,⟨Z2682,Z5588,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z321 71),Z3835,Z6920,(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z4721 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z5202 u90 90),Z2136,Z2136⟩,⟨(R Z2873 u120 120),(R Z5710 u102 102),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z496,Z4075,(R Z7360 u28 28),Z496⟩,⟨(R u93 Z1583 93),(R (R Z4855 u76 76) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 Z2365 62),Z5308,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3182 62),Z5827,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4283 u90 90),(R Z7766 u28 28),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2525 57),(R Z5411 u90 90),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3425,(R Z6562 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z6832 u4 4),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R (R Z4579 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R Z5128 u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2731,(R (R Z5614 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R Z6993 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5236 u102 102),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u57 Z2946 57),(R Z5734 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R (R Z4131 u84 84) u91 91),(R Z7447 u28 28),Z632⟩,⟨Z1642,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1642,Z1642⟩,⟨(R Z2423 u43 43),(R Z5342 u90 90),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3243,(R (R Z5851 u56 56) u120 120),Z3243,Z3243⟩⟩,⟨⟨Z798,(R Z4323 u91 91),Z798,Z798⟩,⟨(R u107 Z1805 107),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2584,(R Z5446 u91 91),Z2584,Z2584⟩,⟨Z3456,(R Z6725 u4 4),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3738,(R Z6857 u4 4),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),Z4650,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2041,(R Z5151 u84 84),Z2041,Z2041⟩,⟨(R Z2767 u125 125),(R (R Z5651 u56 56) u120 120),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3980 u76 76) u84 84),Z7075,(R u1 Z392 1)⟩,⟨Z1358,(R Z4782 u76 76),Z1358,Z1358⟩,⟨(R u108 Z2279 108),(R Z5262 u102 102),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5761,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z680,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7588 u28 28),Z680⟩,⟨(R u1 Z1675 1),(R (R Z4906 u84 84) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2446 107),(R (R Z5366 u90 90) u102 102),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R u126 Z3302 126),(R Z5915 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1853 108),Z5042,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2620,(R Z5465 u91 91),Z2620,Z2620⟩,⟨Z3527,(R Z6747 u4 4),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z6788 u4 4),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4505,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z5071 u84 84),Z1914,Z1914⟩,⟨Z2663,(R (R (R Z5496 u56 56) u91 91) u120 120),Z2663,Z2663⟩⟩,⟨⟨(R Z295 u102 102),Z3789,Z6889,(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),Z4691,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2842,Z5693,Z2842,Z2842⟩⟩,⟨⟨Z459,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7252 u28 28),Z459⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z4835 u56 56) u76 76) u120 120),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z5294,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5785,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4254 u90 90) u91 91),(R Z7742 u28 28),(R u7 Z720 7)⟩,⟨Z1729,(R Z4942 u90 90),Z1729,Z1729⟩,⟨(R u108 Z2498 108),(R Z5395 u90 90),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3376,(R Z6309 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z6810 u4 4),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4543 u56 56) u102 102) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1946,(R (R Z5094 u84 84) u91 91),Z1946,Z1946⟩,⟨(R Z2691 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3859,Z6934,(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z4727 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R Z5207 u90 90),Z2154,Z2154⟩,⟨Z2877,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2877,Z2877⟩⟩,⟨⟨(R Z519 u43 43),Z4084,Z7398,(R Z519 u43 43)⟩,⟨(R u93 Z1595 93),(R Z4860 u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u126 Z2380 126),(R (R Z5315 u90 90) u91 91),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3201 126),Z5834,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z770,(R Z4294 u90 90),Z7810,Z770⟩,⟨(R Z1764 u102 102),Z4987,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2542 121),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3433,Z6646,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,(R (R Z6840 u4 4) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z4623,Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R Z5136 u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2743,Z5630,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R Z6999 u28 28),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z4764 u76 76) u84 84),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5243,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 Z2951 121),(R Z5739 u102 102),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z647,(R Z4150 u84 84),(R Z7491 u28 28),Z647⟩,⟨Z1652,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1652,Z1652⟩,⟨Z2429,(R (R (R Z5349 u56 56) u90 90) u120 120),Z2429,Z2429⟩,⟨Z3254,(R (R Z5857 u56 56) u120 120),Z3254,Z3254⟩⟩,⟨⟨(R Z805 u76 76),(R Z4330 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z5015,Z1819,Z1819⟩,⟨Z2596,(R (R (R Z5451 u56 56) u91 91) u120 120),Z2596,Z2596⟩,⟨Z3471,(R Z6732 u4 4),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R Z6863 u4 4),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z4659,Z1105,Z1105⟩,⟨Z2052,(R Z5155 u84 84),Z2052,Z2052⟩,⟨Z2772,(R Z5657 u102 102),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),(R Z4002 u76 76),Z7102,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R Z4793 u76 76) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5267 u102 102),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5766,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z687,(R Z4210 u102 102),(R Z7592 u28 28),Z687⟩,⟨(R u65 Z1695 65),(R Z4911 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z2463,Z2463⟩,⟨Z3317,(R Z5958 u4 4),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),Z4439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),Z5046,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2635,(R Z5469 u91 91),Z2635,Z2635⟩,⟨Z3533,(R (R Z6754 u4 4) u28 28),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z6762 u4 4),(R u1 Z4 1)⟩,⟨Z864,Z4474,Z864,Z864⟩,⟨(R u108 Z1864 108),(R (R Z5055 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2644,(R Z5482 u91 91),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R Z6869 u4 4),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z4667,Z1115,Z1115⟩,⟨Z2074,(R Z5171 u84 84),Z2074,Z2074⟩,⟨(R u62 Z2790 62),Z5665,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4011 u76 76),(R Z7129 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z4802 u76 76) u91 91) u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2310,Z5273,Z2310,Z2310⟩,⟨(R u57 Z3029 57),Z5772,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4227,Z7625,(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R Z4919 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5376 u90 90),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3325,Z6030,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R Z6795 u4 4),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4514 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,(R (R Z5078 u84 84) u90 90),Z1923,Z1923⟩,⟨Z2669,(R (R (R Z5503 u56 56) u91 91) u120 120),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),Z3805,Z6894,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z4701,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,(R (R Z5702 u56 56) u120 120),Z2863,Z2863⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4047 u76 76),(R Z7322 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1563,(R Z4845 u76 76),Z1563,Z1563⟩,⟨(R u62 Z2351 62),Z5299,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u108 Z3116 108),Z5819,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4268 u90 90),(R Z7752 u28 28),(R u71 Z736 71)⟩,⟨Z1741,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R Z5402 u90 90),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,Z6379,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z6816 u4 4),(R u65 Z62 65)⟩,⟨Z974,Z4559,Z974,Z974⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u120 120),(R Z5602 u102 102),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R Z6961 u28 28),(R u71 Z331 71)⟩,⟨Z1196,(R (R Z4735 u76 76) u90 90),Z1196,Z1196⟩,⟨(R Z2162 u44 44),(R Z5215 u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2939 57),(R Z5727 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R (R Z4111 u56 56) u120 120),Z7421,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z4866 u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z5321 u90 90) u91 91),Z2401,Z2401⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R (R Z5840 u56 56) u120 120),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z777,(R (R (R Z4303 u56 56) u90 90) u120 120),Z777,Z777⟩,⟨(R Z1789 u43 43),Z4998,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2551 121),(R Z5435 u91 91),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3445,(R Z6716 u4 4),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R (R Z6846 u4 4) u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z4639 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R (R Z5142 u84 84) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2751,Z5639,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z367 71),(R Z3915 u91 91),Z7026,(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4773 u76 76) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2241 107),Z5254,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z2957 121),(R Z5745 u102 102),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,(R Z4163 u84 84),Z7517,Z663⟩,⟨(R Z1658 u94 94),(R Z4899 u76 76),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2437,(R Z5357 u90 90),Z2437,Z2437⟩,⟨(R Z3259 u125 125),Z5862,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4342 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z5033 u56 56) u120 120),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2607,(R (R Z5457 u91 91) u102 102),Z2607,Z2607⟩,⟨Z3501,(R (R Z6738 u4 4) u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R Z6772 u4 4),(R u1 Z14 1)⟩,⟨Z877,Z4490,Z877,Z877⟩,⟨Z1879,(R (R Z5062 u84 84) u102 102),Z1879,Z1879⟩,⟨Z2649,(R Z5487 u91 91),Z2649,Z2649⟩⟩,⟨⟨Z268,Z3764,(R Z6881 u4 4),Z268⟩,⟨(R Z1124 u94 94),Z4676,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5176 u84 84),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 Z2816 126),Z5681,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,(R Z4022 u76 76),(R Z7134 u28 28),Z440⟩,⟨(R u93 Z1484 93),(R (R Z4809 u76 76) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2319,Z5285,Z2319,Z2319⟩,⟨(R u121 Z3046 121),(R (R Z5776 u56 56) u120 120),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,Z4237,(R Z7650 u28 28),Z705⟩,⟨Z1717,Z4930,Z1717,Z1717⟩,⟨(R u108 Z2485 108),(R Z5380 u90 90),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3333,Z6079,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z6801 u4 4),(R u65 Z30 65)⟩,⟨Z935,(R Z4524 u102 102),Z935,Z935⟩,⟨Z1931,(R (R Z5084 u84 84) u90 90),Z1931,Z1931⟩,⟨Z2676,(R (R (R Z5507 u56 56) u91 91) u120 120),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z318 71),Z3825,Z6899,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z4712 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5198 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2868,(R (R Z5706 u56 56) u120 120),Z2868,Z2868⟩⟩,⟨⟨(R Z491 u90 90),(R Z4060 u90 90),Z7347,(R Z491 u90 90)⟩,⟨(R Z1577 u29 29),(R (R Z4851 u76 76) u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2360 62),(R (R Z5304 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5824,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4275 u90 90),(R Z7760 u28 28),(R u71 Z745 71)⟩,⟨Z1754,(R (R Z4955 u91 91) u102 102),Z1754,Z1754⟩,⟨(R u57 Z2521 57),(R Z5406 u90 90),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3413,Z6442,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z6821 u4 4),(R u65 Z66 65)⟩,⟨(R (R Z995 u4 4) u28 28),Z4570,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R u7 Z1990 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z5607 u102 102),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z3874,Z6977,(R u7 Z336 7)⟩,⟨(R Z1207 u56 56),(R Z4747 u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2175 108),(R Z5220 u91 91),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z2943 57),(R Z5731 u102 102),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4126 u84 84) u90 90),(R Z7444 u28 28),(R u93 Z628 93)⟩,⟨Z1639,(R Z4881 u76 76),Z1639,Z1639⟩,⟨Z2411,(R (R Z5326 u90 90) u91 91),Z2411,Z2411⟩,⟨(R Z3233 u64 64),Z5848,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z782,(R Z4311 u90 90),Z782,Z782⟩,⟨Z1797,(R Z5005 u102 102),Z1797,Z1797⟩,⟨Z2576,(R Z5441 u91 91),Z2576,Z2576⟩,⟨Z3452,(R Z6720 u4 4),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3733,(R Z6853 u4 4),(R Z190 u84 84)⟩,⟨Z1088,Z4643,Z1088,Z1088⟩,⟨Z2030,(R (R Z5147 u84 84) u102 102),Z2030,Z2030⟩,⟨Z2761,(R (R Z5647 u56 56) u120 120),Z2761,Z2761⟩⟩,⟨⟨Z386,(R Z3975 u76 76),Z7063,Z386⟩,⟨(R Z1312 u28 28),(R Z4778 u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5258 u102 102),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z5750 u56 56) u102 102) u120 120),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7568 u28 28),(R Z677 u30 30)⟩,⟨(R u1 Z1668 1),(R Z4903 u76 76),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2441,(R Z5362 u90 90),Z2441,Z2441⟩,⟨(R u126 Z3291 126),(R (R Z5870 u56 56) u120 120),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4350 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,Z5038,Z1848,Z1848⟩,⟨Z2612,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z2612,Z2612⟩,⟨Z3512,(R Z6743 u4 4),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z6783 u4 4) u28 28),(R u1 Z18 1)⟩,⟨Z887,(R (R Z4502 u56 56) u120 120),Z887,Z887⟩,⟨Z1908,(R Z5067 u84 84),Z1908,Z1908⟩,⟨Z2660,(R Z5493 u91 91),Z2660,Z2660⟩⟩,⟨⟨Z287,Z3782,Z6886,Z287⟩,⟨Z1129,(R (R Z4684 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2838,Z5689,Z2838,Z2838⟩⟩,⟨⟨Z452,(R Z4030 u76 76),(R Z7192 u28 28),Z452⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z4831 u76 76),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2336,Z5290,Z2336,Z2336⟩,⟨(R u121 (R u107 Z3058 107) 121),Z5782,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4243 u56 56) u120 120),(R Z7695 u28 28),(R u7 Z714 7)⟩,⟨Z1724,(R Z4939 u90 90),Z1724,Z1724⟩,⟨Z2490,(R Z5392 u90 90),Z2490,Z2490⟩,⟨Z3372,(R Z6131 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z6807 u4 4),(R u65 Z34 65)⟩,⟨Z943,(R Z4532 u102 102),Z943,Z943⟩,⟨Z1940,(R (R Z5089 u84 84) u91 91),Z1940,Z1940⟩,⟨Z2686,Z5590,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R Z6922 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z4722 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2141,(R Z5204 u90 90),Z2141,Z2141⟩,⟨(R Z2874 u120 120),(R Z5711 u102 102),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z499,(R Z4079 u102 102),Z7365,Z499⟩,⟨Z1588,(R (R (R (R Z4856 u56 56) u76 76) u102 102) u120 120),Z1588,Z1588⟩,⟨(R u62 Z2367 62),Z5309,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3191 62),(R (R Z5829 u56 56) u120 120),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4286 u90 90),(R Z7768 u28 28),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R Z4964 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2535 121),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3427,(R Z6563 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z6834 u4 4),(R u65 Z70 65)⟩,⟨Z1046,Z4582,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5130 u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2735,Z5626,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R Z6994 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4755 u76 76) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5237,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4142 u84 84),(R Z7448 u28 28),(R u93 Z635 93)⟩,⟨Z1649,(R Z4887 u76 76),Z1649,Z1649⟩,⟨(R Z2426 u43 43),(R Z5344 u90 90),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3245,Z5852,Z3245,Z3245⟩⟩,⟨⟨Z799,(R Z4324 u91 91),Z799,Z799⟩,⟨(R u107 Z1808 107),(R Z5010 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,(R Z5447 u91 91),Z2585,Z2585⟩,⟨Z3458,(R Z6726 u4 4),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R Z6858 u4 4),Z194⟩,⟨(R Z1101 u30 30),Z4651,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2043,(R Z5152 u84 84),Z2043,Z2043⟩,⟨(R Z2769 u125 125),(R Z5653 u102 102),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3986 u76 76) u90 90),Z7077,(R u1 Z396 1)⟩,⟨Z1361,(R (R (R Z4788 u76 76) u90 90) u102 102),Z1361,Z1361⟩,⟨(R u108 Z2280 108),(R Z5264 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5762,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z682,(R Z4191 u90 90),(R Z7589 u28 28),Z682⟩,⟨(R u65 Z1689 65),(R Z4908 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,(R (R Z5367 u90 90) u102 102),Z2451,Z2451⟩,⟨(R u126 Z3303 126),Z5947,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4362 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z5043,Z1854,Z1854⟩,⟨Z2623,(R Z5466 u91 91),Z2623,Z2623⟩,⟨Z3528,(R Z6750 u4 4),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z6790 u4 4),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4506,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R Z5072 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2664,(R Z5498 u91 91),Z2664,Z2664⟩⟩,⟨⟨(R Z296 u102 102),Z3799,Z6890,(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),Z4696,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z5186 u84 84),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2843,Z5694,Z2843,Z2843⟩⟩,⟨⟨Z460,(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7297 u28 28),Z460⟩,⟨Z1553,(R (R Z4838 u76 76) u102 102),Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R (R Z5295 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5786 u56 56) u120 120),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4255 u90 90) u91 91),(R Z7743 u28 28),(R u7 Z722 7)⟩,⟨Z1730,(R Z4944 u90 90),Z1730,Z1730⟩,⟨(R u108 Z2499 108),(R Z5396 u90 90),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3378,(R Z6311 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R Z6811 u4 4),(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4544 u56 56) u102 102) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1948,(R (R Z5095 u84 84) u91 91),Z1948,Z1948⟩,⟨Z2694,Z5596,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R Z6936 u28 28),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R Z4728 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u44 44),(R Z5210 u91 91),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2934 57),(R Z5715 u102 102),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4091,Z7400,(R u107 Z532 107)⟩,⟨(R Z1604 u91 91),(R Z4862 u76 76),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 Z2384 126),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3202 126),(R (R Z5835 u56 56) u120 120),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z771,(R Z4297 u90 90),Z7815,Z771⟩,⟨Z1765,(R (R Z4988 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u121 Z2544 121),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3437,Z6683,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R (R Z6841 u4 4) u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),Z4624,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),(R Z5137 u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2744,Z5632,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),Z3882,Z7003,(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5247 u102 102),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 Z2952 121),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z652,(R Z4151 u84 84),(R Z7502 u28 28),Z652⟩,⟨(R Z1653 u94 94),(R Z4892 u76 76),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2430,(R (R Z5352 u90 90) u102 102),Z2430,Z2430⟩,⟨Z3255,Z5858,Z3255,Z3255⟩⟩,⟨⟨(R Z806 u76 76),(R Z4331 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1821,Z5016,Z1821,Z1821⟩,⟨Z2598,(R Z5452 u91 91),Z2598,Z2598⟩,⟨Z3472,(R Z6733 u4 4),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R Z6864 u4 4),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z4662 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z2053 u56 56),(R Z5156 u84 84),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z2777 62),(R Z5659 u102 102),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4004 u76 76),Z7104,(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z4794 u76 76) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z5269,Z2295,Z2295⟩,⟨Z3018,Z5767,Z3018,Z3018⟩⟩,⟨⟨Z689,(R Z4211 u102 102),(R Z7594 u28 28),Z689⟩,⟨(R u65 Z1698 65),(R Z4913 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,(R (R Z5371 u90 90) u102 102),Z2469,Z2469⟩,⟨Z3319,(R Z5959 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4458 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,(R (R Z5048 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2637,(R (R (R Z5470 u56 56) u91 91) u120 120),Z2637,Z2637⟩,⟨Z3534,(R Z6756 u4 4),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R Z6766 u4 4),(R u1 Z7 1)⟩,⟨Z869,Z4476,Z869,Z869⟩,⟨Z1867,(R (R Z5057 u84 84) u90 90),Z1867,Z1867⟩,⟨Z2645,(R Z5484 u91 91),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3760,(R Z6872 u4 4),Z247⟩,⟨Z1118,Z4670,Z1118,Z1118⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5172 u84 84),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u62 Z2792 62),Z5668,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4012 u76 76),(R Z7130 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4805 u76 76) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2313,(R (R Z5274 u56 56) u120 120),Z2313,Z2313⟩,⟨(R u57 Z3031 57),Z5773,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4229,Z7626,(R Z702 u94 94)⟩,⟨Z1706,(R Z4920 u84 84),Z1706,Z1706⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5377 u90 90),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3326,Z6031,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z6796 u4 4) u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4515 u102 102),Z917,Z917⟩,⟨Z1925,(R (R Z5080 u84 84) u90 90),Z1925,Z1925⟩,⟨Z2670,(R Z5504 u91 91),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z3806,Z6895,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4702,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5193 u90 90) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2864,Z5703,Z2864,Z2864⟩⟩,⟨⟨(R Z488 u76 76),Z4056,Z7326,(R Z488 u76 76)⟩,⟨Z1571,(R (R (R Z4846 u56 56) u76 76) u120 120),Z1571,Z1571⟩,⟨(R u62 Z2354 62),(R (R Z5300 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u108 Z3117 108),(R (R Z5820 u56 56) u120 120),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4270 u90 90) u102 102),(R Z7753 u28 28),(R u71 Z739 71)⟩,⟨Z1746,(R Z4950 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R Z5403 u90 90),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3386,Z6394,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R Z6817 u4 4),(R u65 Z63 65)⟩,⟨Z977,Z4563,Z977,Z977⟩,⟨(R u7 Z1984 7),(R (R Z5101 u84 84) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5603 u102 102),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,Z6965,(R u71 Z332 71)⟩,⟨Z1203,(R Z4739 u76 76),Z1203,Z1203⟩,⟨(R u108 Z2166 108),(R Z5216 u91 91),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2940 57),(R Z5728 u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4112 u56 56) u120 120),Z7428,(R Z620 u29 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z4877 u76 76),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R (R Z5322 u90 90) u91 91),Z2404,Z2404⟩,⟨Z3211,(R (R Z5844 u56 56) u120 120),Z3211,Z3211⟩⟩,⟨⟨Z778,(R (R (R Z4304 u56 56) u90 90) u120 120),Z778,Z778⟩,⟨(R Z1790 u43 43),(R (R Z4999 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2560,(R Z5437 u91 91),Z2560,Z2560⟩,⟨Z3446,(R Z6717 u4 4),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R (R Z6847 u4 4) u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z4640 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R (R Z5144 u84 84) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2755,(R (R Z5640 u56 56) u120 120),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z368 71),Z3927,Z7029,(R u71 Z368 71)⟩,⟨Z1296,(R Z4774 u76 76),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5255 u56 56) u120 120),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u121 Z2961 121),(R Z5746 u102 102),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z674,(R Z4166 u84 84),(R Z7526 u28 28),Z674⟩,⟨Z1659,(R Z4900 u76 76),Z1659,Z1659⟩,⟨(R u107 Z2438 107),(R Z5359 u90 90),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3260 u125 125),(R (R Z5866 u56 56) u120 120),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z811,(R Z4343 u91 91),Z811,Z811⟩,⟨(R (R Z1844 u4 4) u44 44),Z5034,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2608,(R (R Z5458 u91 91) u102 102),Z2608,Z2608⟩,⟨Z3503,(R Z6739 u4 4),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R Z6779 u4 4),(R u1 Z15 1)⟩,⟨Z879,Z4494,Z879,Z879⟩,⟨Z1893,(R Z5063 u84 84),Z1893,Z1893⟩,⟨Z2651,(R Z5488 u91 91),Z2651,Z2651⟩⟩,⟨⟨Z269,Z3776,(R Z6883 u4 4),Z269⟩,⟨(R Z1126 u94 94),Z4679,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2081 u120 120),(R Z5177 u84 84),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z2821 u102 102) u120 120),Z5683,(R (R Z2821 u102 102) u120 120),(R (R Z2821 u102 102) u120 120)⟩⟩,⟨⟨Z444,(R Z4023 u76 76),(R Z7135 u28 28),Z444⟩,⟨(R u93 Z1485 93),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2320,Z5286,Z2320,Z2320⟩,⟨(R u121 (R u107 Z3047 107) 121),Z5777,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4239,Z7673,(R u7 Z707 7)⟩,⟨Z1718,Z4931,Z1718,Z1718⟩,⟨(R u108 Z2486 108),(R Z5381 u90 90),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3337,Z6094,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z6803 u4 4),(R u65 Z31 65)⟩,⟨Z938,(R Z4527 u102 102),Z938,Z938⟩,⟨Z1934,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1934,Z1934⟩,⟨Z2680,(R Z5508 u91 91),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z3830,Z6900,(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z4716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5200 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,Z5707,Z2869,Z2869⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4063 u91 91),(R Z7354 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),(R (R Z4853 u76 76) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2362 62),Z5306,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z5825 u56 56) u120 120),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4276 u90 90),(R Z7761 u28 28),(R u71 Z746 71)⟩,⟨Z1758,(R Z4959 u91 91),Z1758,Z1758⟩,⟨(R u57 Z2522 57),(R Z5407 u90 90),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3417,(R Z6494 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R Z6822 u4 4),(R u65 Z67 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4575,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u7 Z1992 7),(R Z5125 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z5609,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z3875,Z6979,(R u7 Z337 7)⟩,⟨Z1210,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1210,Z1210⟩,⟨(R u108 Z2177 108),(R Z5221 u91 91),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2944 57),(R Z5732 u102 102),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z629,(R (R Z4127 u84 84) u90 90),(R Z7445 u28 28),Z629⟩,⟨Z1640,(R Z4883 u76 76),Z1640,Z1640⟩,⟨Z2415,(R Z5340 u90 90),Z2415,Z2415⟩,⟨(R Z3234 u64 64),Z5849,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z787,(R Z4321 u91 91),Z787,Z787⟩,⟨(R u107 Z1799 107),(R Z5006 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2581,(R Z5442 u91 91),Z2581,Z2581⟩,⟨Z3454,(R Z6723 u4 4),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3735,(R Z6854 u4 4),(R (R Z191 u76 76) u84 84)⟩,⟨Z1089,Z4646,Z1089,Z1089⟩,⟨Z2032,(R Z5149 u84 84),Z2032,Z2032⟩,⟨Z2764,Z5648,Z2764,Z2764⟩⟩,⟨⟨Z387,(R Z3976 u76 76),Z7069,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4780 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5260 u102 102),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7578 u28 28),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),(R Z4904 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,(R (R Z5363 u90 90) u102 102),Z2443,Z2443⟩,⟨(R u126 Z3293 126),Z5871,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1851,(R (R Z5039 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2613,(R (R Z5462 u91 91) u102 102),Z2613,Z2613⟩,⟨Z3519,(R Z6745 u4 4),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z6785 u4 4),(R u65 Z19 65)⟩,⟨Z897,(R (R Z4503 u56 56) u120 120),Z897,Z897⟩,⟨Z1909,(R Z5069 u84 84),Z1909,Z1909⟩,⟨Z2661,(R Z5494 u91 91),Z2661,Z2661⟩⟩,⟨⟨Z290,Z3783,Z6887,Z290⟩,⟨(R u7 Z1132 7),Z4686,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z5181 u84 84),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2839,(R (R Z5690 u56 56) u120 120),Z2839,Z2839⟩⟩,⟨⟨Z453,(R Z4035 u76 76),(R Z7217 u28 28),Z453⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z4832 u76 76),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2339,Z5291,Z2339,Z2339⟩,⟨Z3071,(R (R Z5783 u56 56) u120 120),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4248,Z7725,(R u7 Z716 7)⟩,⟨Z1725,(R Z4940 u90 90),Z1725,Z1725⟩,⟨(R u108 Z2491 108),(R Z5393 u90 90),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3373,Z6215,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z6808 u4 4) u28 28),Z35⟩,⟨Z956,(R Z4540 u102 102),Z956,Z956⟩,⟨Z1943,(R (R (R Z5091 u84 84) u91 91) u102 102),Z1943,Z1943⟩,⟨(R Z2687 u56 56),Z5592,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3854,Z6926,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z4723 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2143,(R (R (R Z5205 u56 56) u90 90) u120 120),Z2143,Z2143⟩,⟨(R Z2875 u120 120),(R Z5712 u102 102),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z514,Z4082,Z7375,Z514⟩,⟨Z1589,(R (R Z4857 u76 76) u102 102),Z1589,Z1589⟩,⟨(R u62 Z2368 62),(R (R Z5310 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5832 u56 56) u120 120),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z758,(R Z4288 u90 90),Z7803,Z758⟩,⟨Z1762,Z4979,Z1762,Z1762⟩,⟨(R u121 Z2538 121),(R Z5413 u90 90),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3428,Z6583,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z6837 u4 4),(R u65 Z71 65)⟩,⟨(R u93 Z1051 93),Z4586,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1997 7),(R Z5132 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,Z5628,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R Z6995 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4758 u76 76) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5239,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u57 Z2948 57),(R Z5736 u102 102),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4143 u84 84),(R Z7450 u28 28),(R u93 Z641 93)⟩,⟨Z1650,(R Z4888 u76 76),Z1650,Z1650⟩,⟨(R Z2427 u43 43),(R Z5346 u90 90),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3246,(R (R Z5854 u56 56) u120 120),Z3246,Z3246⟩⟩,⟨⟨Z800,(R (R Z4325 u91 91) u102 102),Z800,Z800⟩,⟨Z1814,Z5013,Z1814,Z1814⟩,⟨Z2586,(R Z5448 u91 91),Z2586,Z2586⟩,⟨Z3469,(R Z6729 u4 4),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R Z6861 u4 4),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),Z4654,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2045,(R Z5153 u84 84),Z2045,Z2045⟩,⟨(R Z2770 u125 125),(R Z5655 u102 102),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3988 u76 76) u90 90),(R Z7085 u28 28),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R (R Z4791 u76 76) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2282 108),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5764,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z683,(R Z4195 u91 91),(R Z7590 u28 28),Z683⟩,⟨(R u65 Z1692 65),(R Z4909 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R (R Z5368 u90 90) u102 102),Z2454,Z2454⟩,⟨(R u126 Z3306 126),(R Z5955 u4 4),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4422,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R (R Z5044 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2629,(R Z5467 u91 91),Z2629,Z2629⟩,⟨Z3530,(R Z6751 u4 4),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R Z6791 u4 4),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4507,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u102 102),(R (R (R Z5073 u84 84) u90 90) u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2665,(R Z5499 u91 91),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u102 102),Z3800,(R Z6891 u28 28),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z4698 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z2848 u56 56),(R (R Z5695 u56 56) u120 120),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z462,(R (R (R Z4040 u56 56) u76 76) u120 120),Z7302,Z462⟩,⟨Z1558,(R Z4839 u76 76),Z1558,Z1558⟩,⟨(R Z2346 u125 125),Z5296,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z5787 u56 56) u120 120),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4263 u90 90),(R Z7745 u28 28),(R u7 Z723 7)⟩,⟨Z1732,(R Z4945 u90 90),Z1732,Z1732⟩,⟨Z2504,(R Z5397 u90 90),Z2504,Z2504⟩,⟨Z3380,Z6342,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R Z6812 u4 4),(R u1 Z43 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4546 u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1949,(R (R Z5096 u84 84) u91 91),Z1949,Z1949⟩,⟨Z2695,(R Z5598 u102 102),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z328 71),Z3861,Z6940,(R u71 Z328 71)⟩,⟨Z1182,Z4730,Z1182,Z1182⟩,⟨(R Z2159 u44 44),(R (R Z5211 u91 91) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2935 57),(R Z5716 u102 102),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4095,Z7409,(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,(R Z4863 u76 76),Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R (R Z5317 u90 90) u91 91),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3204 126),(R (R Z5836 u56 56) u120 120),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z772,(R Z4299 u90 90),Z7825,Z772⟩,⟨Z1771,(R Z4991 u102 102),Z1771,Z1771⟩,⟨(R u121 Z2547 121),(R Z5417 u90 90),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3439,Z6702,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3703,(R (R Z6842 u4 4) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),Z4627,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2013 71),(R (R Z5138 u84 84) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2746,Z5634,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z364 71),Z3883,Z7016,(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z4768 u76 76) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5250,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 Z2953 121),(R Z5741 u102 102),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z653,(R Z4152 u84 84),Z7506,Z653⟩,⟨(R Z1654 u94 94),(R Z4893 u76 76),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2431,(R Z5353 u90 90),Z2431,Z2431⟩,⟨Z3256,Z5859,Z3256,Z3256⟩⟩,⟨⟨(R Z807 u76 76),(R Z4332 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1824,Z5017,Z1824,Z1824⟩,⟨Z2599,(R Z5453 u91 91),Z2599,Z2599⟩,⟨Z3491,(R Z6734 u4 4),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R Z6866 u4 4),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z4663 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R Z5165 u84 84),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 Z2780 62),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4006 u76 76) u102 102),Z7105,(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R (R Z4795 u76 76) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2300,Z5270,Z2300,Z2300⟩,⟨(R u57 Z3019 57),Z5768,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z691,Z4215,(R Z7595 u28 28),Z691⟩,⟨(R u65 Z1700 65),(R Z4914 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5372 u90 90) u102 102),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3321,(R Z5970 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4459 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1861 108),(R (R Z5051 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2639,(R Z5471 u91 91),Z2639,Z2639⟩,⟨Z3545,(R Z6757 u4 4),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z6768 u4 4),(R u1 Z12 1)⟩,⟨Z873,Z4483,Z873,Z873⟩,⟨Z1871,(R (R Z5058 u84 84) u91 91),Z1871,Z1871⟩,⟨Z2646,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2646,Z2646⟩⟩,⟨⟨Z263,Z3762,(R Z6876 u4 4),Z263⟩,⟨Z1121,Z4671,Z1121,Z1121⟩,⟨(R Z2078 u102 102),(R Z5174 u84 84),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z2803 126),(R (R Z5669 u56 56) u120 120),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4018 u76 76),(R Z7131 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4806 u76 76) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2316,Z5275,Z2316,Z2316⟩,⟨(R u57 Z3033 57),Z5774,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4231,(R Z7633 u28 28),(R Z703 u94 94)⟩,⟨Z1712,(R Z4921 u90 90),Z1712,Z1712⟩,⟨(R u108 Z2481 108),(R Z5378 u90 90),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3328,Z6055,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z6798 u4 4),(R u65 Z28 65)⟩,⟨Z919,(R Z4521 u102 102),Z919,Z919⟩,⟨Z1927,(R (R Z5081 u84 84) u90 90),Z1927,Z1927⟩,⟨Z2674,(R Z5505 u91 91),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z3823,Z6896,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z4704,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5195 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2865,Z5704,Z2865,Z2865⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4058 u90 90),Z7337,(R (R Z489 u76 76) u90 90)⟩,⟨Z1572,(R Z4847 u76 76),Z1572,Z1572⟩,⟨(R u62 Z2356 62),Z5301,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3119,Z5821,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4271 u90 90) u102 102),(R Z7754 u28 28),(R u71 Z740 71)⟩,⟨Z1752,(R Z4951 u90 90),Z1752,Z1752⟩,⟨(R u57 Z2516 57),(R Z5404 u90 90),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3388,(R Z6410 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R Z6818 u4 4),(R u65 Z64 65)⟩,⟨Z983,Z4565,Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z5117 u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2716 u84 84),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R Z6972 u28 28),(R u71 Z333 71)⟩,⟨(R Z1205 u56 56),(R Z4745 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2171,(R Z5218 u91 91),Z2171,Z2171⟩,⟨(R u57 Z2941 57),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,Z4114,(R Z7434 u28 28),Z621⟩,⟨Z1637,(R Z4879 u76 76),Z1637,Z1637⟩,⟨Z2405,(R (R Z5323 u90 90) u91 91),Z2405,Z2405⟩,⟨Z3231,Z5845,Z3231,Z3231⟩⟩,⟨⟨Z779,(R Z4306 u90 90),Z779,Z779⟩,⟨(R Z1791 u43 43),Z5000,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2566,(R Z5439 u91 91),Z2566,Z2566⟩,⟨Z3449,(R Z6718 u4 4),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3713,(R Z6849 u4 4),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z4641,Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2757,Z5642,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z369 71),Z3947,Z7038,(R u71 Z369 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4776 u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5256,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u121 Z2962 121),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4170 u84 84),(R Z7529 u28 28),(R Z675 u30 30)⟩,⟨(R u1 Z1663 1),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2439 107),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3261 u125 125),(R (R Z5867 u56 56) u120 120),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4346 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1846 108),Z5036,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2610,(R (R Z5459 u91 91) u102 102),Z2610,Z2610⟩,⟨Z3505,(R Z6740 u4 4),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R Z6780 u4 4),(R u1 Z16 1)⟩,⟨Z882,Z4496,Z882,Z882⟩,⟨Z1894,(R Z5065 u84 84),Z1894,Z1894⟩,⟨Z2656,(R (R (R Z5491 u56 56) u91 91) u120 120),Z2656,Z2656⟩⟩,⟨⟨Z270,Z3778,Z6884,Z270⟩,⟨(R Z1127 u94 94),(R (R Z4681 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5178 u84 84),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2825,(R (R Z5684 u56 56) u120 120),Z2825,Z2825⟩⟩,⟨⟨Z446,(R Z4025 u76 76),Z7155,Z446⟩,⟨(R u93 Z1487 93),(R (R Z4811 u76 76) u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2323,Z5288,Z2323,Z2323⟩,⟨(R u121 Z3055 121),Z5778,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4240,Z7675,(R u7 Z710 7)⟩,⟨Z1720,(R (R Z4934 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u108 Z2487 108),(R Z5390 u90 90),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3339,Z6111,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z6804 u4 4),(R u65 Z32 65)⟩,⟨Z940,(R Z4528 u102 102),Z940,Z940⟩,⟨Z1936,(R (R Z5086 u84 84) u90 90),Z1936,Z1936⟩,⟨Z2681,(R Z5587 u102 102),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z3833,Z6911,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z4719,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5201 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2872 u120 120),(R Z5709 u102 102),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z493,Z4071,(R Z7357 u28 28),Z493⟩,⟨(R u93 Z1582 93),(R (R Z4854 u76 76) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 Z2364 62),(R (R Z5307 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3181 62),Z5826,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4282 u90 90),(R Z7762 u28 28),(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),(R Z4960 u91 91),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2524 57),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3424,(R Z6551 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R (R Z6829 u4 4) u28 28),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z4578 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5127 u84 84) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2722,Z5611,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R Z6982 u28 28),(R u7 Z338 7)⟩,⟨Z1222,(R Z4749 u76 76),Z1222,Z1222⟩,⟨Z2187,Z5235,Z2187,Z2187⟩,⟨(R u57 Z2945 57),(R Z5733 u102 102),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4128 u84 84) u90 90),(R Z7446 u28 28),(R u93 Z631 93)⟩,⟨Z1641,(R Z4885 u76 76),Z1641,Z1641⟩,⟨Z2417,(R (R Z5341 u90 90) u102 102),Z2417,Z2417⟩,⟨(R Z3235 u64 64),(R (R Z5850 u56 56) u120 120),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z788,(R Z4322 u91 91),Z788,Z788⟩,⟨(R u107 Z1802 107),(R Z5007 u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2582,(R (R Z5443 u91 91) u102 102),Z2582,Z2582⟩,⟨Z3455,(R Z6724 u4 4),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3737,(R Z6856 u4 4),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1097 u30 30),Z4647,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2035,(R Z5150 u84 84),Z2035,Z2035⟩,⟨(R Z2766 u125 125),(R (R Z5650 u56 56) u120 120),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3978 u76 76) u84 84),(R Z7072 u28 28),(R u1 Z389 1)⟩,⟨Z1355,(R (R (R Z4781 u56 56) u76 76) u120 120),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5261 u102 102),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5752 u102 102),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z679,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7583,Z679⟩,⟨(R u1 Z1674 1),(R (R Z4905 u84 84) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2444 107),(R (R Z5365 u90 90) u102 102),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R u126 Z3294 126),(R (R Z5872 u56 56) u120 120),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1852 108),Z5040,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2619,(R (R Z5463 u91 91) u102 102),Z2619,Z2619⟩,⟨Z3524,(R Z6746 u4 4),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z6786 u4 4),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4504 u56 56) u120 120),Z909,Z909⟩,⟨Z1911,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1911,Z1911⟩,⟨Z2662,(R Z5495 u91 91),Z2662,Z2662⟩⟩,⟨⟨Z294,Z3787,Z6888,Z294⟩,⟨(R u7 Z1135 7),Z4688,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z5182 u84 84),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2840,Z5691,Z2840,Z2840⟩⟩,⟨⟨Z456,(R Z4036 u76 76),(R Z7248 u28 28),Z456⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z4834 u76 76),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2342 u125 125),Z5292,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3092 u44 44) u64 64),Z5784,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4250,(R Z7736 u28 28),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z4941 u90 90) u102 102),Z1726,Z1726⟩,⟨(R u108 Z2497 108),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3375,Z6271,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z6809 u4 4),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4542 u56 56) u102 102) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1945,(R (R Z5092 u84 84) u91 91),Z1945,Z1945⟩,⟨(R Z2689 u56 56),Z5594,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z3858,Z6927,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z4724 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5206 u90 90),Z2145,Z2145⟩,⟨(R Z2876 u120 120),(R Z5713 u102 102),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z515 u43 43),Z4083,Z7383,(R Z515 u43 43)⟩,⟨(R u93 Z1594 93),(R (R Z4858 u76 76) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 Z2377 126),(R (R Z5311 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3200 126),Z5833,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z761,(R Z4291 u90 90),Z7806,Z761⟩,⟨(R Z1763 u102 102),Z4985,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2541 121),(R Z5414 u90 90),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3430,Z6594,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R (R Z6839 u4 4) u28 28),Z88⟩,⟨(R u93 Z1054 93),Z4587,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2741,(R (R Z5629 u56 56) u120 120),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),Z3880,(R Z6996 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4761 u76 76) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5241,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z2949 121),(R Z5737 u102 102),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4147 u84 84) u102 102),(R Z7451 u28 28),(R u93 Z644 93)⟩,⟨Z1651,(R Z4890 u76 76),Z1651,Z1651⟩,⟨(R u107 Z2428 107),(R Z5348 u90 90),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3247,Z5856,Z3247,Z3247⟩⟩,⟨⟨Z804,(R (R Z4327 u91 91) u102 102),Z804,Z804⟩,⟨Z1818,Z5014,Z1818,Z1818⟩,⟨Z2589,(R Z5450 u91 91),Z2589,Z2589⟩,⟨Z3470,(R Z6731 u4 4),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R Z6862 u4 4),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z4658,Z1103,Z1103⟩,⟨Z2048,(R (R (R Z5154 u56 56) u84 84) u120 120),Z2048,Z2048⟩,⟨(R Z2771 u125 125),(R Z5656 u102 102),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3990 u76 76) u91 91),(R Z7097 u28 28),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z4792 u76 76) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2285 108),(R Z5266 u102 102),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z5765 u56 56) u120 120),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z685,Z4207,(R Z7591 u28 28),Z685⟩,⟨(R u65 Z1694 65),(R (R Z4910 u84 84) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,(R (R Z5369 u90 90) u102 102),Z2458,Z2458⟩,⟨(R Z3315 u120 120),(R Z5957 u4 4),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z847 65),Z4431,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1858 108),Z5045,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2632,(R Z5468 u91 91),Z2632,Z2632⟩,⟨Z3531,(R Z6753 u4 4),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z6793 u4 4),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4508,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u102 102),(R (R Z5075 u84 84) u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2666,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z3801,Z6892,(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R (R Z4699 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5188 u84 84),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2850 u56 56),Z5696,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z473,(R Z4042 u76 76),Z7308,Z473⟩,⟨Z1559,(R Z4841 u76 76),Z1559,Z1559⟩,⟨(R Z2347 u125 125),Z5297,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u108 Z3107 108),Z5788,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4266 u90 90),(R Z7746 u28 28),(R u7 Z725 7)⟩,⟨Z1734,(R Z4946 u90 90),Z1734,Z1734⟩,⟨Z2507,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2507,Z2507⟩,⟨Z3382,(R Z6362 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z6813 u4 4),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z4551 u102 102),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1950,(R (R Z5097 u84 84) u91 91),Z1950,Z1950⟩,⟨Z2700,(R Z5600 u102 102),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),Z3862,Z6941,(R u71 Z329 71)⟩,⟨Z1184,(R (R Z4733 u76 76) u84 84),Z1184,Z1184⟩,⟨(R Z2160 u44 44),(R Z5212 u91 91),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2936 57),(R Z5725 u102 102),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z547,Z4099,Z7412,Z547⟩,⟨Z1614,(R Z4864 u76 76),Z1614,Z1614⟩,⟨(R u126 Z2390 126),(R (R Z5319 u90 90) u91 91),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3205 126),Z5837,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z774,(R Z4300 u90 90),Z7826,Z774⟩,⟨(R Z1787 u43 43),Z4992,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2548 121),(R Z5431 u91 91),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3441,Z6710,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R (R Z6843 u4 4) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),Z4635,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2016 71),(R (R Z5140 u84 84) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2748,(R (R Z5635 u56 56) u120 120),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z365 71),Z3885,Z7022,(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),(R Z4771 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5251,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z2955 121),(R Z5742 u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R Z4159 u84 84),Z7509,Z654⟩,⟨(R Z1655 u94 94),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u107 Z2433 107),(R Z5355 u90 90),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3257,(R (R Z5860 u56 56) u120 120),Z3257,Z3257⟩⟩,⟨⟨Z808,(R Z4338 u91 91),Z808,Z808⟩,⟨Z1830,(R (R Z5018 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2602,(R (R Z5454 u91 91) u102 102),Z2602,Z2602⟩,⟨Z3498,(R Z6735 u4 4),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R Z6867 u4 4),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z4665,Z1112,Z1112⟩,⟨(R Z2055 u56 56),(R Z5168 u84 84),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z2781 62),(R Z5661 u102 102),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4007 u76 76) u102 102),(R Z7118 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2304,Z5271,Z2304,Z2304⟩,⟨(R u57 Z3020 57),Z5770,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,Z4223,(R Z7596 u28 28),Z693⟩,⟨(R u65 Z1701 65),(R Z4915 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5374 u90 90),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3322,(R (R Z5990 u4 4) u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z856 65),Z4467,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1862 108),Z5052,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2640,(R Z5472 u91 91),Z2640,Z2640⟩,⟨Z3546,(R Z6759 u4 4),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38281 ok38281)
