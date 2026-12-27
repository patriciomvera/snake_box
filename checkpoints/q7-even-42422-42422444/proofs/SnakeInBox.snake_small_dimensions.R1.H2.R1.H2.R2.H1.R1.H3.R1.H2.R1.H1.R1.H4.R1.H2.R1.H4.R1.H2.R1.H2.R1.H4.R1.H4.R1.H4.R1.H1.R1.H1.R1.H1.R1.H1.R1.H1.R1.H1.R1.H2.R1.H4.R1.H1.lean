import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s18129 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7305577262904345001996) (lf 548869) (lf 548869)) (lf 4362477613) (lf 6241869901) (lf 3424597)) (node (node (lf 11879456905) (lf 891803995751366694) (lf 11879456905) (lf 11879456905)) (lf 106115691421881) (lf 128108474425509) (lf 8412697168098940895260)) (node (node (lf 103914654638221) (lf 1071957877390688292) (lf 103914654638221) (lf 103914654638221)) (lf 15638143175) (lf 1007715) (lf 125359358771296)) (node (lf 126455515504802) (lf 15101206735) (lf 140204310388959) (lf 630578722877046792))) (node (node (node (lf 10000375941) (lf 8560027917512914272268) (lf 10000375941) (lf 10000375941)) (lf 16644571321) (lf 123710025195679) (lf 3457381)) (node (node (lf 7748434236364146507923) (lf 127555698081896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9445602264933595545776) (lf 131407277777063) (lf 9371810775139363586092)) (node (node (lf 14966595743) (lf 7969786166841337839658) (lf 14966595743) (lf 14966595743)) (lf 1044953874766020744) (lf 1108019663920054450) (lf 112162668904506)) (node (lf 10994520702001000833058) (lf 51132995625029) (lf 3449251) (lf 5682263782215928414216))) (node (node (node (lf 112710479126669) (lf 6125012668180596998164) (lf 112710479126669) (lf 112710479126669)) (lf 855787295844221082) (lf 53332287299617) (lf 3219847)) (node (node (lf 5972860937) (lf 6493992592248802672672) (lf 5972860937) (lf 5972860937)) (lf 1613893) (lf 16712016101) (lf 112162668904506)) (node (node (lf 123708011454623) (lf 909835988728627270) (lf 123708011454623) (lf 123708011454623)) (lf 44535388872717) (lf 141303956299993) (lf 8043735291414593568844)) (node (lf 11068532859376786243596) (lf 188022797303890) (lf 3391773) (lf 828747002958528520))) (node (node (node (lf 1433759) (lf 972862191974416410) (lf 1433759) (lf 1433759)) (lf 140200686117051) (lf 1859683) (lf 112160655638556)) (node (node (lf 837756402579759250) (lf 8560262115688654241824) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840311429) (lf 7315497005) (lf 119860458373196)) (node (node (lf 12013854883) (lf 8560262132181328658494) (lf 12013854883) (lf 12013854883)) (lf 7449862223) (lf 2105589) (lf 9150593983432754987092)) (node (lf 4228243499) (lf 1794139) (lf 3350935) (lf 855785093397463048)))) (node (node (node (node (lf 1335443) (lf 8559955859918876213260) (lf 1335443) (lf 1335443)) (lf 105564995961004) (lf 6510321693) (lf 3424599)) (node (node (lf 14027202705) (lf 972870988067438634) (lf 14027202705) (lf 14027202705)) (lf 106115691389089) (lf 130307497435301) (lf 116559775957036)) (node (node (lf 846764701413228684) (lf 7969786164642314584102) (lf 846764701413228684) (lf 846764701413228684)) (lf 15638077637) (lf 679987) (lf 1867876)) (node (lf 3288653861) (lf 15101206673) (lf 1153061708850118878) (lf 101166881923120))) (node (node (node (lf 13221666949) (lf 7969786150348663422988) (lf 13221666949) (lf 13221666949)) (lf 16644571321) (lf 140202699612319) (lf 3309935)) (node (node (lf 117108525670533) (lf 1044949472826425424) (lf 117108525670533) (lf 117108525670533)) (lf 9445602263833815416992) (lf 9076870068535266394278) (lf 8043735273822407524396)) (node (node (lf 12819095703) (lf 891813893100847152) (lf 12819095703) (lf 12819095703)) (lf 1486230763086635074) (lf 2040053) (lf 9371954898024021098554)) (node (lf 11611234467) (lf 102762974726248130400518164) (lf 3195149) (lf 8559955857719852957704))) (node (node (node (lf 112711552835717) (lf 6493992585651732906004) (lf 112711552835717) (lf 112711552835717)) (lf 12685107373) (lf 123710025179345) (lf 3473789)) (node (node (lf 50029859676187) (lf 828753601639006240) (lf 50029859676187) (lf 50029859676187)) (lf 15369543875) (lf 15906463915) (lf 125356808634426)) (node (node (lf 123708011454609) (lf 1071965575314260038) (lf 123708011454609) (lf 123708011454609)) (lf 130306155323533) (lf 9445854497302812360920) (lf 9371900864724097204300)) (node (lf 103915460059301) (lf 8120967257) (lf 3162411) (lf 6125057697579801018376))) (node (node (node (lf 1140957193) (lf 855771900197453856) (lf 1140957193) (lf 1140957193)) (lf 140200551866527) (lf 15369789635) (lf 125354795368476)) (node (node (lf 981886983952621714) (lf 7969741127546529169444) (lf 981886983952621714) (lf 981886983952621714)) (lf 1468229558850871362) (lf 15906676941) (lf 1671244)) (node (node (lf 8338730055520019054755) (lf 8781695132953935151192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040730831) (lf 2007229) (lf 9371954915616207143002)) (node (lf 11879702699) (lf 104576584825608357357895706) (lf 3547567) (lf 936849886690279432)))) (node (node (node (node (lf 1089541) (lf 765694409420652556) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 1826911) (lf 3490139)) (node (node (lf 10403094675) (lf 936845489583292464) (lf 10403094675) (lf 10403094675)) (lf 141300197744801) (lf 9003074083391570215076) (lf 126455380754476)) (node (node (lf 2214846491) (lf 891813892429758502) (lf 2214846491) (lf 2214846491)) (lf 15637979273) (lf 2007251) (lf 139653412798566)) (node (lf 7046832167) (lf 6107603027) (lf 1148553160883421374) (lf 127555697860712))) (node (node (node (lf 9664798852) (lf 738672812193251348) (lf 9664798852) (lf 9664798852)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 3375481)) (node (node (lf 954848892909928580) (lf 828752501724708890) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624713411) (lf 1908841) (lf 8265123224305089069100)) (node (node (lf 1318945) (lf 999900284157935664) (lf 1318945) (lf 1318945)) (lf 14698520779) (lf 16712130791) (lf 119859653066816)) (node (lf 12550758563) (lf 119311307415701) (lf 3211535) (lf 747680010642702344))) (node (node (node (lf 918828891648401540) (lf 8560036929110215540756) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992669) (lf 123709622460577) (lf 3408255)) (node (node (lf 87421711769747) (lf 855785095008075808) (lf 87421711769747) (lf 87421711769747)) (lf 14295867589) (lf 130857723248842) (lf 116561118134336)) (node (node (lf 1008911880453062800) (lf 1044949475108126800) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1062962225558880396) (lf 9445854496202495295672) (lf 9371927886321861476428)) (node (lf 6936768500368374268044) (lf 6510288981) (lf 3440941) (lf 8560027915313891016712))) (node (node (node (lf 3288604689) (lf 765702106673135652) (lf 3288604689) (lf 3288604689)) (lf 1144019871287591070) (lf 15504007331) (lf 139648446742556)) (node (node (lf 15944730714125) (lf 7969786163542802956324) (lf 15944730714125) (lf 15944730714125)) (lf 126457663250626) (lf 13503584176538181550126) (lf 125358553464916)) (node (lf 125905692565637) (lf 14966972615) (lf 69826438225983) (lf 139653010145376)) (node (lf 11745452199) (lf 122610245066907) (lf 3195211) (lf 8191327221019652587528)))) (node (node (node (node (lf 9463472261) (lf 7969714092754625363980) (lf 9463472261) (lf 9463472261)) (lf 102266595197074) (lf 8523604059) (lf 3490145)) (node (node (lf 12013723795) (lf 111063023665226) (lf 12013723795) (lf 12013723795)) (lf 106115288670369) (lf 57731273252903) (lf 7084387488397454164012)) (node (node (lf 6375596059) (lf 1044936279760633894) (lf 6375596059) (lf 6375596059)) (lf 15638143113) (lf 2023603) (lf 8265006138411358617658)) (node (lf 7046733833) (lf 14295916691) (lf 17249018081) (lf 6124949611188743929864))) (node (node (node (lf 9887797112474236461060) (lf 855766402505097236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 105015911276699) (lf 53332690051105) (lf 3473785)) (node (node (lf 1237138) (lf 936849887898239002) (lf 1237138) (lf 1237138)) (lf 14161600707) (lf 8121032805) (lf 9371972904725949218860)) (node (node (lf 6510092321) (lf 972881985465417790) (lf 6510092321) (lf 6510092321)) (lf 1679437) (lf 1693419988130267224) (lf 9371972915721065496640)) (node (lf 26941055131661) (lf 1098995421161226388) (lf 3522841) (lf 855766401699790856))) (node (node (node (lf 1216014783430770704) (lf 1044936278552674324) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8523358271) (lf 1013431976446263456) (lf 94568469331996)) (node (node (lf 120407060603027) (lf 972878685319921696) (lf 120407060603027) (lf 120407060603027)) (lf 14295801989) (lf 130857051963562) (lf 126456722931776)) (node (node (lf 11476967587) (lf 1044957171689521246) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 1007725) (lf 126457528238156)) (node (lf 8707709974640019669132) (lf 136904298930389) (lf 3424567) (lf 8560036922513145774088))) (node (node (node (lf 10805715085) (lf 972867689532555300) (lf 10805715085) (lf 10805715085)) (lf 175926223028272) (lf 59930162520133) (lf 8412634117704157593628)) (node (node (lf 88521223397525) (lf 936849888569327652) (lf 88521223397525) (lf 88521223397525)) (lf 13356277897) (lf 17114718415) (lf 139652204838996)) (node (lf 1026915284114751620) (lf 12396644407632502292496) (lf 141304358953199) (lf 136354877866086)) (node (lf 16040452263) (lf 122060489179290) (lf 3260753) (lf 6124985642184786214924))))) (node (node (node (node (node (lf 1204357) (lf 7674512144379207122956) (lf 1204357) (lf 1204357)) (lf 35737416605713) (lf 6241869853) (lf 3490133)) (node (node (lf 14026940553) (lf 936839992025153574) (lf 14026940553) (lf 14026940553)) (lf 106115691421873) (lf 130307766132933) (lf 102266124582956)) (node (node (lf 103914386137229) (lf 8191291207615796346916) (lf 103914386137229) (lf 103914386137229)) (lf 14564253833) (lf 1007699) (lf 126458870415456)) (node (lf 15436406946) (lf 15101206733) (lf 140204310388927) (lf 747674512212148236))) (node (node (node (lf 11074117765) (lf 828753600296828940) (lf 11074117765) (lf 11074117765)) (lf 16644571321) (lf 140202833862863) (lf 3506533)) (node (node (lf 1220629) (lf 130854232965230) (lf 1220629) (lf 1220629)) (lf 9445602264933595545760) (lf 135805324288167) (lf 8412634126500250615852)) (node (node (lf 10671579287) (lf 972878685991010346) (lf 10671579287) (lf 10671579287)) (lf 1044953874766004360) (lf 991349) (lf 8265096210403906191418)) (node (lf 1342104577880981547) (lf 48933972254741) (lf 3514795) (lf 6124985639985762959368))) (node (node (node (lf 112711552868493) (lf 7969687075554907602964) (lf 112711552868493) (lf 112711552868493)) (lf 855787295844155546) (lf 12986944728738600517712) (lf 3391869)) (node (node (lf 5972959241) (lf 8191093047033168429088) (lf 5972959241) (lf 5972959241)) (lf 55531042086981) (lf 136355080093924) (lf 116560715481146)) (node (node (lf 106113677893777) (lf 972886383511928902) (lf 106113677893777) (lf 106113677893777)) (lf 114912724082829) (lf 136905775456473) (lf 8265096220299510841420)) (node (lf 97318390292645) (lf 1777753) (lf 3522845) (lf 6051252706886319079432))) (node (node (node (lf 1695903) (lf 738678309885607968) (lf 1695903) (lf 1695903)) (lf 140200686117039) (lf 6913040483) (lf 116558702215196)) (node (node (lf 981871590655615122) (lf 8560289137286418513952) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377182341) (lf 1941733) (lf 123158993305676)) (node (node (lf 15235080355) (lf 8560262142076933308496) (lf 15235080355) (lf 15235080355)) (lf 14027448523) (lf 2105581) (lf 9371954912317672259668)) (node (lf 4228243495) (lf 52232909840411) (lf 3375425) (lf 882806691161735176)))) (node (node (node (node (lf 1597587) (lf 8781316788803793485836) (lf 1597587) (lf 1597587)) (lf 97318457409680) (lf 6241820749) (lf 3490135)) (node (node (lf 1204243) (lf 101166882144304) (lf 1204243) (lf 1204243)) (lf 141300197744825) (lf 9003074085041039229124) (lf 119858310889516)) (node (node (lf 846763051944411276) (lf 8560081975002093977638) (lf 846763051944411276) (lf 846763051944411276)) (lf 14027366537) (lf 13651140117477859147826) (lf 136354743648356)) (node (lf 2617548809) (lf 1008921229322190992) (lf 1153061708850118846) (lf 134704671424600))) (node (node (node (lf 13221798021) (lf 936849886958714892) (lf 13221798021) (lf 13221798021)) (lf 1531963) (lf 1144037465621479630) (lf 3482023)) (node (node (lf 85771907383428) (lf 999917874599149656) (lf 85771907383428) (lf 85771907383428)) (lf 4765294659) (lf 8781695141208057757862) (lf 8265096202707324796972)) (node (node (lf 14966579351) (lf 909828291610361904) (lf 14966579351) (lf 14966579351)) (lf 120410416455883) (lf 2007269) (lf 125356808634426)) (node (lf 12550774955) (lf 119311307530437) (lf 3260685) (lf 693636815114158088))) (node (node (node (lf 112711552966797) (lf 6494001592850987663380) (lf 112711552966797) (lf 112711552966797)) (lf 12685107357) (lf 141302345490649) (lf 3506557)) (node (node (lf 50031738724379) (lf 7969741125347505913888) (lf 50031738724379) (lf 50031738724379)) (lf 117111747289283) (lf 16040878283) (lf 126456320278586)) (node (node (lf 1008894837821505680) (lf 999910180299456586) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1062963875027697860) (lf 9445854497302812360888) (lf 8265123241897275113548)) (node (lf 95119232770189) (lf 794713) (lf 3195179) (lf 6493992579054663139336))) (node (node (node (lf 2214731789) (lf 936836693490270240) (lf 2214731789) (lf 2214731789)) (lf 864796144299262110) (lf 15369789603) (lf 126454307012636)) (node (node (lf 1286173) (lf 8560036937906308562980) (lf 1286173) (lf 1286173)) (lf 13893165251) (lf 15906676909) (lf 139651667968076)) (node (lf 1351717) (lf 13893198023) (lf 1941693) (lf 136354072559706)) (node (lf 11879702695) (lf 104576584816600607743361050) (lf 3195205) (lf 972878683709308936)))) (node (node (node (node (lf 2483134469) (lf 792716007184924684) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 6510338139) (lf 3318163)) (node (node (lf 12013707411) (lf 972874286602321968) (lf 12013707411) (lf 12013707411)) (lf 106115557171377) (lf 9003074085041038983332) (lf 1409068)) (node (node (lf 4228128799) (lf 936849888703545382) (lf 4228128799) (lf 4228128799)) (lf 15638143185) (lf 2007219) (lf 2031736)) (node (lf 7046750217) (lf 745555) (lf 17249067257) (lf 1103509466550960216))) (node (node (node (lf 1155085) (lf 747680011448008724) (lf 1155085) (lf 1155085)) (lf 11585104751532957843482) (lf 1144037465621381278) (lf 3408249)) (node (node (lf 116558702747780) (lf 828753601236353050) (lf 116558702747780) (lf 116558702747780)) (lf 14161584323) (lf 66527500755045) (lf 8412724198492798189612)) (node (node (lf 4362346525) (lf 1044936280431722544) (lf 4362346525) (lf 4362346525)) (lf 14698537163) (lf 17114783975) (lf 123158187999296)) (node (lf 837765199746654370) (lf 1098997070630109380) (lf 3244303) (lf 765694409152217096))) (node (node (node (lf 918828892453732493) (lf 8560081965106489327636) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564735) (lf 141302345441441) (lf 3441023)) (node (node (lf 102815008792731) (lf 891813892027105312) (lf 102815008792731) (lf 102815008792731)) (lf 15369609413) (lf 130857723248810) (lf 119859653066816)) (node (node (lf 2885984291) (lf 999917876880851032) (lf 2885984291) (lf 2885984291)) (lf 1062963875027648652) (lf 1040507) (lf 9150593979034708475980)) (node (lf 8707709976289488486564) (lf 8120901717) (lf 3457325) (lf 6494001586253917896712))) (node (node (node (lf 5436088337) (lf 792723704437407780) (lf 5436088337) (lf 5436088337)) (lf 1144019321196232862) (lf 1859779) (lf 8412553052910864777244)) (node (node (lf 18143888187405) (lf 8560081973902582349860) (lf 18143888187405) (lf 18143888187405)) (lf 14027382981) (lf 17114718439) (lf 126458065109076)) (node (lf 94569074278532) (lf 16040714439) (lf 1720444884832075870) (lf 126459138850916)) (node (lf 12819226795) (lf 122610245001371) (lf 3342667) (lf 675621317361434636)))) (node (node (node (node (lf 10000343173) (lf 6125057699778824273932) (lf 10000343173) (lf 10000343173)) (lf 170428463464486) (lf 8523603999) (lf 3514795)) (node (node (lf 14161207443) (lf 114361558548560) (lf 14161207443) (lf 14161207443)) (lf 141300197695665) (lf 61029808136231) (lf 102266124582956)) (node (node (lf 10805829787) (lf 1071957877524906022) (lf 10805829787) (lf 10805829787)) (lf 972891882010476680) (lf 1859795) (lf 8412580091001303466042)) (node (lf 7046832137) (lf 14698569923) (lf 17249018049) (lf 828739306377019400))) (node (node (node (lf 9887797121270329483268) (lf 936831195797913620) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105015911211163) (lf 53332690018385) (lf 3506553)) (node (node (lf 1294487) (lf 972878684917268506) (lf 1294487) (lf 1294487)) (lf 15235342531) (lf 136904835916005) (lf 126455380754476)) (node (node (lf 87046201075363972919820304) (lf 999903583229689918) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 59928820162635) (lf 206716307144808) (lf 126456722931776)) (node (lf 24741897609229) (lf 1098997070629994644) (lf 3162395) (lf 936831194992607240))) (node (node (node (lf 1302673) (lf 7969930269934786052116) (lf 1302673) (lf 1302673)) (lf 8523341883) (lf 1153045214564909216) (lf 9371720694350722990108)) (node (node (lf 120409073885339) (lf 999900283084193824) (lf 120409073885339) (lf 120409073885339)) (lf 15369543813) (lf 1941613) (lf 1572928)) (node (node (lf 12013838499) (lf 1071978769453793374) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 1007709) (lf 8265123246295321624660)) (node (lf 8707709976289488437388) (lf 16711885013) (lf 3522871) (lf 828759097586614280))) (node (node (node (lf 11879456909) (lf 792724803949035558) (lf 11879456909) (lf 11879456909)) (lf 175926223028256) (lf 107598678076773038304280644) (lf 112160655638556)) (node (node (lf 88521223397517) (lf 972878685588357156) (lf 88521223397517) (lf 88521223397517)) (lf 14564335815) (lf 17114718383) (lf 123159932829786)) (node (lf 125355869642884) (lf 1513262256791076880) (lf 141304358887647) (lf 139653412798566)) (node (lf 16040583343) (lf 120410617757850) (lf 3342673) (lf 6493920523659648335884))))) (node (node (node (node (node (lf 1335429) (lf 7969660049559096819724) (lf 1335429) (lf 1335429)) (lf 106114751783085) (lf 6510321749) (lf 3539285)) (node (node (lf 11879587985) (lf 972868789044183078) (lf 11879587985) (lf 11879587985)) (lf 106115691421857) (lf 130307766132901) (lf 105564659515436)) (node (node (lf 720662262378037388) (lf 8191327236412815376420) (lf 720662262378037388) (lf 720662262378037388)) (lf 15637995657) (lf 811091) (lf 1835104)) (node (lf 15436464295) (lf 14027432081) (lf 140204310257855) (lf 134702523645972))) (node (node (node (lf 13221601413) (lf 8560036924712169029644) (lf 13221601413) (lf 13221601413)) (lf 2031801) (lf 140202833862815) (lf 3211631)) (node (node (lf 5704491029) (lf 972881983183716414) (lf 5704491029) (lf 5704491029)) (lf 9445602264933595480224) (lf 128108608413863) (lf 112161729380396)) (node (node (lf 12819095707) (lf 999900283755282474) (lf 12819095707) (lf 12819095707)) (lf 1663051) (lf 958565) (lf 8486457139288823463994)) (node (lf 1342104577880973346) (lf 102762974726248130400632900) (lf 3547567) (lf 6493920521460625080328))) (node (node (node (lf 95118293049477) (lf 828750302298767380) (lf 95118293049477) (lf 95118293049477)) (lf 846779546229620890) (lf 12986944728738600517664) (lf 3416479)) (node (node (lf 153937533730836) (lf 8560027928508030550048) (lf 153937533730836) (lf 153937533730836)) (lf 11953868503918561476612) (lf 16040960203) (lf 119859250413626)) (node (node (lf 123705863938193) (lf 999907981276201030) (lf 123705863938193) (lf 123705863938193)) (lf 130305886871749) (lf 136905775456441) (lf 8412670172889455689804)) (node (lf 97318390292621) (lf 8120901717) (lf 3277089) (lf 6125039683181291503624))) (node (node (node (lf 1695919) (lf 747685509140365344) (lf 1695919) (lf 1695919)) (lf 140200686117023) (lf 15504023779) (lf 119857237147676)) (node (node (lf 981886983952629915) (lf 6494001601647080685604) (lf 981886983952629915) (lf 981886983952629915)) (lf 8412670172895966150788) (lf 1941709) (lf 125358016593996)) (node (node (lf 12013887651) (lf 8560289163674697580624) (lf 12013887651) (lf 12013887651)) (lf 14027448519) (lf 2105533) (lf 123159932829786)) (node (lf 7449468967) (lf 104576584825608357357961290) (lf 3440961) (lf 891813890416492552)))) (node (node (node (node (lf 1597603) (lf 738672811656380428) (lf 1597603) (lf 1597603)) (lf 105564995960976) (lf 6241820701) (lf 3391835)) (node (node (lf 1812111379) (lf 882802294054748208) (lf 1812111379) (lf 1812111379)) (lf 106115691323553) (lf 9003074085041039229092) (lf 123156845821996)) (node (node (lf 846764701413179532) (lf 855785095410728998) (lf 846764701413179532) (lf 846764701413179532)) (lf 15638143173) (lf 2023669) (lf 139653278580836)) (node (lf 7046750245) (lf 1728595) (lf 1153061708849987774) (lf 118759604838488))) (node (node (node (lf 1122313) (lf 1044936278015803404) (lf 1122313) (lf 1122313)) (lf 34638576050203) (lf 1008928926708908190) (lf 3391859)) (node (node (lf 116558702747794) (lf 1044953870872936536) (lf 116558702747794) (lf 116558702747794)) (lf 5033746499) (lf 9076870068535266164902) (lf 8412670155297269645356)) (node (node (lf 14966841503) (lf 936849889374634032) (lf 14966841503) (lf 14966841503)) (lf 13893214411) (lf 2007253) (lf 9371972912422530613306)) (node (lf 11745452195) (lf 119311307530389) (lf 3326221) (lf 720658412878430216))) (node (node (node (lf 774704907479523460) (lf 828753600833699860) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953559213) (lf 123710025179297) (lf 3359103)) (node (node (lf 10404368998033204142098) (lf 8560036935707285307424) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907840311491) (lf 16040681643) (lf 1523770)) (node (node (lf 1008911880453079196) (lf 1071967774337515594) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 936861435992506508) (lf 9445854497302812229816) (lf 8412697194487219961932)) (node (lf 130304007577765) (lf 991321) (lf 3260715) (lf 828752500516749320))) (node (node (node (lf 5435957261) (lf 972865490509299744) (lf 5435957261) (lf 5435957261)) (lf 1144019871287689390) (lf 1892579) (lf 1277980)) (node (node (lf 18143888236565) (lf 7969759141945038684196) (lf 18143888236565) (lf 18143888236565)) (lf 15503777987) (lf 15906480301) (lf 119860995244116)) (node (lf 6778363941) (lf 14966972619) (lf 140753864851644) (lf 139652607492186)) (node (lf 12819243183) (lf 104576584825607806998102042) (lf 3342661) (lf 999900281473581064)))) (node (node (node (node (lf 4630618117) (lf 101165137231884) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 69825498701915) (lf 3408225)) (node (node (lf 14161191059) (lf 999895884366594096) (lf 14161191059) (lf 14161191059)) (lf 106115557171361) (lf 61029942616135) (lf 136350985551916)) (node (node (lf 6375612447) (lf 972878685722574886) (lf 6375612447) (lf 6375612447)) (lf 14564335753) (lf 2023651) (lf 2080894)) (node (lf 3288637449) (lf 14698586323) (lf 17249067233) (lf 5460866824533992112136))) (node (node (node (lf 42334217805837) (lf 792716007721795604) (lf 42334217805837) (lf 42334217805837)) (lf 103916399648923) (lf 1144036915530023070) (lf 3424633)) (node (node (lf 10604437650) (lf 7231871359099246788634) (lf 10604437650) (lf 10604437650)) (lf 15235326147) (lf 7047274597) (lf 9150593961442522431532)) (node (node (lf 6509830173) (lf 8191327243009885143088) (lf 6509830173) (lf 6509830173)) (lf 14698504387) (lf 139654621749478) (lf 9371954901322555981888)) (node (lf 1417261) (lf 1098997070630109332) (lf 3293455) (lf 792716006916489224))) (node (node (node (lf 918828892453707908) (lf 855785094202769428) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362592315) (lf 141302345375905) (lf 3506559)) (node (node (lf 120407194837147) (lf 909828290536620064) (lf 120407194837147) (lf 120407194837147)) (lf 13758931077) (lf 130857723052202) (lf 123158187999296)) (node (node (lf 2886000675) (lf 1044953873154637912) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 1007707) (lf 125358016593996)) (node (lf 8707655931444491223180) (lf 8120967257) (lf 3522861) (lf 828753600028393480))) (node (node (node (lf 5436219409) (lf 101166076837924) (lf 5436219409) (lf 5436219409)) (lf 1581121) (lf 1859747) (lf 102265050841116)) (node (node (lf 10478164982626875818004) (lf 855785095276511268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 14564253893) (lf 16040911055) (lf 1736788)) (node (lf 125355869642914) (lf 16040845519) (lf 1720444884832075838) (lf 136354743648356)) (node (lf 16040452267) (lf 122060489244874) (lf 3178833) (lf 5903624713299868942348)))) (node (node (node (node (lf 11074084997) (lf 828752500785184780) (lf 11074084997) (lf 11074084997)) (lf 20804255794) (lf 123710025195727) (lf 3375461)) (node (node (lf 12013756563) (lf 118759605059672) (lf 12013756563) (lf 12013756563)) (lf 141300197630113) (lf 128108608643239) (lf 9371783753541599313964)) (node (node (lf 10805829783) (lf 7969930279830390702118) (lf 10805829783) (lf 10805829783)) (lf 1044949476048404616) (lf 1859763) (lf 8486367067296275890234)) (node (lf 1333122666856742920) (lf 14698569875) (lf 17248821441) (lf 8559919828922833928200))) (node (node (node (lf 112709673787525) (lf 972859992816943124) (lf 112709673787525) (lf 112709673787525)) (lf 102816351084699) (lf 53332690018337) (lf 3539321)) (node (node (lf 2214764553) (lf 999900282681540634) (lf 2214764553) (lf 2214764553)) (lf 14161633475) (lf 15638257893) (lf 139649520484396)) (node (node (lf 106113677910173) (lf 1044939579503476798) (lf 106113677910173) (lf 106113677910173)) (lf 44535388921869) (lf 206716307144792) (lf 9371981922920320254016)) (node (lf 26941055082509) (lf 6376071239) (lf 3277083) (lf 972859992011636744))) (node (node (node (lf 1433745) (lf 8191327227616722354196) (lf 1433745) (lf 1433745)) (lf 106115691405487) (lf 1153045214564843680) (lf 102265050841116)) (node (node (lf 120409073901723) (lf 1044936279357980704) (lf 120409073901723) (lf 120409073901723)) (lf 125908377247941) (lf 7315693645) (lf 139650862661696)) (node (node (lf 15235063971) (lf 1071984267011932264) (lf 15235063971) (lf 15235063971)) (lf 5302214727) (lf 893021) (lf 9371927890719907987540)) (node (lf 3288719403) (lf 16711950553) (lf 3359035) (lf 7969786148149640167432))) (node (node (node (lf 14026940557) (lf 101166211055654) (lf 14026940557) (lf 14026940557)) (lf 1441187619047604256) (lf 107598678076773038304280612) (lf 8412670146501176623132)) (node (node (lf 86322065875085) (lf 999900283352629284) (lf 86322065875085) (lf 86322065875085)) (lf 15638077639) (lf 140203773452463) (lf 1785946)) (node (lf 843815) (lf 14027448525) (lf 141304358887615) (lf 139654620758136)) (node (lf 1450033) (lf 6510321755) (lf 3375445) (lf 7010429357724455305228))))) (node (node (node (node (node (lf 1597573) (lf 8191020978444014092300) (lf 1597573) (lf 1597573)) (lf 106114751766673) (lf 6510321741) (lf 3359063)) (node (node (lf 14027071633) (lf 792727002972291114) (lf 14027071633) (lf 14027071633)) (lf 106115691389105) (lf 128108474179749) (lf 112161729380396)) (node (node (lf 846764701413228692) (lf 828759099599880230) (lf 846764701413228692) (lf 846764701413228692)) (lf 14564335813) (lf 811059) (lf 139653010145376)) (node (lf 126455515504802) (lf 123709085556881) (lf 140203773386943) (lf 101165808181280))) (node (node (node (lf 11074183301) (lf 7969759128750899150860) (lf 11074183301) (lf 11074183301)) (lf 16644571321) (lf 140202699612367) (lf 3285391)) (node (node (lf 117108525670547) (lf 972888580253483082) (lf 117108525670547) (lf 117108525670547)) (lf 9445602264933327044768) (lf 9076870068535266394310) (lf 9371864818334892130348)) (node (node (lf 14966579355) (lf 855785096081817648) (lf 14966579355) (lf 14966579355)) (lf 12175256455500821782594) (lf 958549) (lf 9371927876426256826426)) (node (lf 11745468587) (lf 102762974726248130400632852) (lf 3178765) (lf 828743704423596040))) (node (node (node (lf 112710479093893) (lf 7969714097152671875092) (lf 112710479093893) (lf 112710479093893)) (lf 12953559227) (lf 12986944727638820388896) (lf 3441021)) (node (node (lf 1269787) (lf 6494001599448057430048) (lf 1269787) (lf 1269787)) (lf 14295802051) (lf 16040960171) (lf 123157785346106)) (node (node (lf 123708011454621) (lf 1044943977549987910) (lf 123708011454621) (lf 123708011454621)) (lf 112713566560397) (lf 136904835801273) (lf 116561923440716)) (node (lf 130304007577771) (lf 729173) (lf 3408169) (lf 8560009900915381501960))) (node (node (node (lf 113261375897744) (lf 101165808402464) (lf 113261375897744) (lf 113261375897744)) (lf 140200551866543) (lf 1876195) (lf 123155772080156)) (node (node (lf 981886983818403986) (lf 828753601907441700) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630279) (lf 1941677) (lf 126457528238156)) (node (node (lf 15235113123) (lf 8560289168072744091736) (lf 15235113123) (lf 15235113123)) (lf 14966989007) (lf 2007277) (lf 9150593986731289870426)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3522881) (lf 909828288926007304)))) (node (node (node (node (lf 106663500726404) (lf 747680010911137804) (lf 106663500726404) (lf 106663500726404)) (lf 105564995944592) (lf 6241755165) (lf 3440987)) (node (node (lf 10134659219) (lf 891809493309505584) (lf 10134659219) (lf 10134659219)) (lf 141300197744817) (lf 9003056068993060733092) (lf 125355869110316)) (node (node (lf 1302559) (lf 882806693175001126) (lf 1302559) (lf 1302559)) (lf 14564237449) (lf 2007267) (lf 1884262)) (node (lf 3288653833) (lf 696403) (lf 1153061708313116862) (lf 134705745166440))) (node (node (node (lf 9731907717) (lf 720658413683736596) (lf 9731907717) (lf 9731907717)) (lf 11585104751532957909034) (lf 1144037465621479582) (lf 3252619)) (node (node (lf 116558232961156) (lf 7969714100451206758426) (lf 116558232961156) (lf 116558232961156)) (lf 13356277955) (lf 9076870067985174806694) (lf 9150539918246993887276)) (node (node (lf 8191210140627843104918) (lf 972878686393663536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758980291) (lf 17114800375) (lf 9371981919621785370682)) (node (lf 12550791339) (lf 117112149942421) (lf 3162383) (lf 738672811387944968))) (node (node (node (lf 918820095555379332) (lf 7969741118750436147220) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953559197) (lf 141302345490593) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 8560081971703559094304) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 125908377182403) (lf 15235375275) (lf 139650460008506)) (node (node (lf 1008911880453079184) (lf 972891881070067792) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1062963875027697804) (lf 9187586568371679461560) (lf 9150566957436944203852)) (node (lf 130304007577741) (lf 66526963769429) (lf 3391789) (lf 7969732104954111623176))) (node (node (node (lf 2214731785) (lf 747687708163620900) (lf 2214731785) (lf 2214731785)) (lf 1144019871287689374) (lf 15504007363) (lf 136349911810076)) (node (node (lf 18143888236557) (lf 828759099465662500) (lf 18143888236557) (lf 18143888236557)) (lf 15503843527) (lf 1957999) (lf 123159530176596)) (node (lf 125905692565667) (lf 16040714443) (lf 2089087) (lf 126458870415456)) (node (lf 16040468655) (lf 122610245066955) (lf 3227975) (lf 1044936277747367944)))) (node (node (node (node (lf 4630683653) (lf 7969687071156861091852) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 8523620447) (lf 3440993)) (node (node (lf 10403111059) (lf 104465953898558) (lf 10403111059) (lf 10403111059)) (lf 106115557105825) (lf 61029942616103) (lf 139649520484396)) (node (node (lf 4228112411) (lf 999900283486847014) (lf 4228112411) (lf 4228112411)) (lf 15638077577) (lf 2023635) (lf 7822284280641524072506)) (node (lf 7046832165) (lf 14295916739) (lf 17249067201) (lf 6051162634893771505672))) (node (node (node (lf 9887652997286160605188) (lf 101165137297428) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105015911276715) (lf 1843297) (lf 3449251)) (node (node (lf 10604437650) (lf 8560036932408750424090) (lf 10604437650) (lf 10604437650)) (lf 13624729795) (lf 8121032807) (lf 125355869110316)) (node (node (lf 53330676293661) (lf 891817192172601406) (lf 53330676293661) (lf 53330676293661)) (lf 981897982156300482) (lf 2039929) (lf 125357211287616)) (node (lf 26941055131685) (lf 9002984002601856041108) (lf 3490073) (lf 101165137199112))) (node (node (node (lf 385055) (lf 936849887495585812) (lf 385055) (lf 385055)) (lf 69823350956091) (lf 1153045214564909264) (lf 3539327)) (node (node (lf 102814874558611) (lf 936849888300892192) (lf 102814874558611) (lf 102814874558611)) (lf 15369674949) (lf 129757540335786) (lf 125357211287616)) (node (node (lf 11208532131) (lf 1071975470918910040) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 1007675) (lf 9371972922318135263308)) (node (lf 8707709976289488486540) (lf 15101272277) (lf 3359031) (lf 7969741112153366380552))) (node (node (node (lf 9731940489) (lf 882795696984981540) (lf 9731940489) (lf 9731940489)) (lf 35738356162593) (lf 1876069) (lf 105563585773596)) (node (node (lf 10478164982626875817996) (lf 891813892295540772) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 15637995717) (lf 16040911023) (lf 136353669906516)) (node (lf 125355399856260) (lf 1712209) (lf 1720444884831944766) (lf 139653278580836)) (node (lf 12819226791) (lf 122060489244826) (lf 3211601) (lf 6051198665889813790732)))) (node (node (node (node (lf 13221568645) (lf 7969732107153134878732) (lf 13221568645) (lf 13221568645)) (lf 1573049) (lf 140202833862875) (lf 3391845)) (node (node (lf 14161240211) (lf 122058139943006) (lf 14161240211) (lf 14161240211)) (lf 7121298999747529801888) (lf 135805726957799) (lf 105564659515436)) (node (node (lf 12819112095) (lf 8191327237512327004198) (lf 12819112095) (lf 12819112095)) (lf 1044953874094915720) (lf 1728691) (lf 8412634134196832010298)) (node (lf 1400875) (lf 1744981) (lf 1157564758855778496) (lf 675621317092999176))) (node (node (node (lf 95118293082253) (lf 1044917586855002132) (lf 95118293082253) (lf 95118293082253)) (lf 855787295844221098) (lf 53332689952801) (lf 3187075)) (node (node (lf 5972959253) (lf 6125057710773940551712) (lf 5972959253) (lf 5972959253)) (lf 8338874188302428700867) (lf 16712016103) (lf 105565599039546)) (node (node (lf 123705863954589) (lf 1044942878038360132) (lf 123705863954589) (lf 123705863954589)) (lf 59928820162629) (lf 141303956300009) (lf 139650862661696)) (node (lf 11068532857727317475340) (lf 1540282755513466950) (lf 3326235) (lf 1044917586049695752))) (node (node (node (lf 1695889) (lf 101165405749274) (lf 1695889) (lf 1695889)) (lf 106115691405471) (lf 1153045214162190496) (lf 105563585773596)) (node (node (lf 120409073868947) (lf 8560226086891635212320) (lf 120409073868947) (lf 120409073868947)) (lf 117111747289221) (lf 7315693613) (lf 116561923440716)) (node (node (lf 11476983971) (lf 8191246185913173721150) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 1711434936395595868) (lf 123159530176596)) (node (lf 4228259887) (lf 136354476007636) (lf 3391803) (lf 8560081958509419560968))) (node (node (node (lf 10805715081) (lf 882796796496609318) (lf 10805715081) (lf 10805715081)) (lf 175926222913568) (lf 107598678076773038304034852) (lf 116558702215196)) (node (node (lf 88521223348365) (lf 1044936279626416164) (lf 88521223348365) (lf 88521223348365)) (lf 14027382921) (lf 1144045712428351662) (lf 139652607492186)) (node (lf 11678310562) (lf 123709085573325) (lf 141304358756543) (lf 134705744666728)) (node (lf 4362477615) (lf 6241869909) (lf 3391829) (lf 7231790286609372577804))))))
set_option maxRecDepth 524288 in
private def p18129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe541fa4a83849215b253bc3ff14ed17962f2827a9503051409f806694ff0f1453c4a7d8356134a501ca030a7129ee0d5823e94f3280c4b840f7826e03da53bc39107d527960f9823b13c929d603c806694e7000c0b94a719386019a537c02702ed29b623684d094d7108c0334a6989da0d42533c3f112e92996048811b01f20382524c4e31491298e07080e5013e0fd251ec05b04150aee044820a853b11d451e422d86ce10ca0f0c2bb057214820d2c1e1045a069214bc29d052e15b20eac1cf03a92986044820c8b5f0d6c2d74a5f801202aa52ec2930ad9296e27284d694b3000c0184a5788ce122a52ac1ef0415294e096826a94a3097c0334a4f83da04b4519499b825a266a526c4e703b1291e1ba8a4694970dc4178499b83f6266a524c46709ad291e2c389e0948b009c05580b300120b5c0bc4a43868200e2145c28b0ad927860fd84fe93b704b421649ab855e0bc24cec01d0061265624c82ab05d125fe1b282f083ab0d2402841d183aa15ac0e8497b89ca15b2325c58703f609c2322c2d309d226fc24542b589ce075a159c2b5056614822bec1fb0afa09c2321c593132919060478a01016d18fe2a9897a8c6f14a44ce462b804e26aa314c55713c1189e01381728c43154c4ed43ed8aaa0fb21f4c55507d10f962aa83e48753149c1d443a78a4e0e9a2b9c5530ae508be2ab822e87d715541f543e78aaa0f9a30dc55512fd08ce2ab82328463155c11843a58a4e0e922bac5530ae911fe292847e88f7149423d447d8a4a11f2304c6370c1117a632286428b9f19142e745c18c8a17022d7c63f0b5d179e2f485e68bab17a42ea45c38bd2170a2dcc5e90b71186630d86188c23186c308460b8c36182a301c61b0c0517b631586208bc317842f646138c2618a22e2c6270b8917ae32085ea8abf192c2af46438c86157a323c6470abd284e2aa8a128aef154c2bb49b18a5226c22a8c5290aa126662948998891b14ac24645498a5215221dac52d0769122e295848a892714ac249448f8a56123a248c52b09210eee29683ba876f14b41db43b38a5a0eca1dcc52d0771152e294854a8a9f14a42a7454d8a521532520c5950ad928fe274856c947b11cc0074a3b823a02ea518c11d146126062ce824d130128e6276834a946f1134153c12108650a7e1538565053d17ce2f085f28b77169c31f85ba8b97002c17241a58b9606924d6c01d135905ee00c817a946b00740a84a3381120d9c0334a31816e28be0018150945b07bc10645f183da09ca2d8c06504e5016602c85b10c8217c2515c07b03d6019a514c05f00ca082a513c3670869289602f820c8c5b016c030820a8b5f16bc02c450b8c8a18b42854a23804e02aa2fac08f14410dee2fa837a944304ac05b4a1f82b2075a50ec0230396286e0ac8172932701641bd89930b5d28662f2827e942f08941514a15811e02d2509c3fd0726104c1f34a0f80c2283a29dc5230a752846100827e8bbf19142ef4a0f80b60832506c01b02a1282e00d89ac9413021410645fb8bf617842d645e58c6a1792503c1eb02fd281629d8a038abe18cc32286429403016c4f549ff811e02e229ec52307220f4c1ff853c93fb07ac4ee46178c2e1112306c6450c1918d631b86348b6b16d402c49fb8c16186c32a45ff8c8a17fa4fcc147054915de20b857693ef12cc32449e18426096c118464f80f22782326c64f0c9a272a4fac36900cd27ce1ba843093cb0494139462f80ee18ba05ac1290169172e02c89e50b95172631f85c893e304a405d45dd8c9e17724f7c06304e516a632085a893db051c154462f803201322d9c5b300b117be31785ee93d7006c01849e986c6019a4f0c0ff13c1279e0fb817e8b7b189c2de49e58c8216c20bdc077006105d60ba800502f5278e04b80e893c3008402649df80b6017413949dd82ae05fa4edc57513b325e429c49d7800e00340b9426f8102082a136c26f00c209b22edc52d05a20eca2d2c5a50bb527560b081630a41270e12789c28b4705f4442453d874e180c29e85a30c75274e296856c93a3102409a8444939f01041a949c7938e17724e6c065086526864d0800e8bc7178c2ebc64f0bad272e2a985768c0318dc30049c98a5e162a2dbc5a30b6d271e32786308bb3051c22f45a18b42176410e49c58bfa181e32786069387050c020810893830f2c1e049bf8a1e26124dec1f3036526ee27482dd069526e62728331069526de29c89b58886185e31a86370c2d26ce29583b29363164c2a541c982b207240d949af84c209024d6c0810061263e15b898e8aa316642a849ab815600240bb49a9849209124d3c05b00be10b24d2c597134709342b649a182b60574290499f8a5e10aa4cec5490a620bc24cdc37500cd2666298854e82a301fc018414d82a2016c0a649978a5215424cac5290a5e15324c9c63f0be926460f784fe931f0dac19b445588aa15b2217c59d0ad910ae2178063085526361b18336931713b4288898984a215b24c3c511130b093c2b6498382be06ca324c5230a7611f4319861f8c8a187a2e9c55f0ba618ac324498189da15b24bfc3fd07cd25f61c0838900cd25ee29d857512f318c44bbc64f0c9925d604f80e292e70f241e2875e92e3148c29e496f872e0e64007496d8aae084c12a822e830f057c0f8818692d70ff42aa841307260f9229cc5230a71) (ReplayFast.packedGroup 6 0x2f222dcc6050b7203125e7c52f0b112f360118054970f092c5c34bcb848e2af25e4c3f7178f14442b645d386de019a2e1c5d3037d09f6011804e81ef170c2f38137049226a411f80c704a603dc13e803303fa075a5e2c39d01be0fda5e1c4dd09652e065c0858c809301240eb496b8c6618344b54bc192de0ecc1da82b1014e003a5dfc06304e12a2616f8a88977b093455e4bbb812202aa532ca6508b5179612a85e4971b164c5c64bb98016001c0574bb7801203a25dac38500cd2ece29485990ad9286650c8970976309642ba4baf8b2e1622311c39307d5180e301862296fb14cc257465396fa194a5d6c2d316092e461308b909757154c502453d814a14f25d4c00702ed2e9e286856c87530f3c1d44ba5840e076a5c8c59717212af62948abc974701840a74ba18c9a25c25cfc38307ba115a5cec38505aa0d4a2f2c5e512e10b861708b9b82e212425ccc2e106a52e5e2ef896c972b07a41064b938c6614e207ac13701e92e3e1898b8e972313342c74b8f85f612aa5c6c52f0b192d960ac817690bb211c42d843f10b92c962a98a788f1708843c54b1b879229e254ec3d5164906962728a9c822f045c0d244b389662c6a572c36715c929ae0938a6a9677139c5b241eb83d62cea0e4c56b0391290e0368a4295bb07b456e4af3871e2bca552c393154918fe291863e82c305840c14b6d824e2db22fbc1270bed2d8e03d8b62971709644e5464b825a192a0eac07d03a926be12389ae952b138c54a409f824e027a5aac59316a9299e0938a669393164c4e4498383e2260a5c4c0db07f12e1e06d8b8587ee147c1224b7f8ac62dfa5c1c37503ea019a5c0c519047d2dfe1eb845696fb18d429d4b7b828e11722e3c1eb030906760ce8abf0c3e171a5bcc009000605da5bbc15703052dd623384e309192b3e56784d2915f01f402948378b2a163240cc027016116a62d48819115d0fc641b87b6813f027c1f84b73872a0fda5b8c12701652dbe238800e93b327642b94b6d86da0fcc21840b5812e02d25b5c4e508e60cbc2684b698cb205b43344b67825209c25b2c1ab03a52d8e0e28b61804a01322f5c35905560d0400a806d078e0f2c16285eb06f11d861e383cb079a1d825afc4dd08f52c6e2318b1b0a75205e1ff83910749182e2b9897912e117de1f980e28b5303cc0768816820304042b643bf877e182c2fb408d8b5200da00bc01701192d762458b5b8a360ee25acc6390a71297614d8a5c96af193429d4b558a5e1522537c3ff15f11f7e232848c8fb31f7c3ec44ad890e29ba255c4ad0a2a12aa5a9c33109a12d46276804b06a52d3e12b89ca969b101422249b18a5e26c2581c4df16052d2e275856c96930e3c1d24b478312062c3ee4849831e03044244b458a622d0e25f8548906f219c05e8836968309644e58b3f84f2195e2f386568fbf06243ef4ac784a22b1a41dc0bd1075214e130824705491e9642987a50326212a59ec18f031623ba4e2c9c513812cee0188b39800a05fa2f1c5e304f516ee28d851f02d1046604e8093020d0236036811901e20f8c52185bb01192cde1d980ae876f001c006896f076d2cd6031805f029d2cce0e3820a868f0d1c598c2b1066d023604680f101990fc61f880e8965f27540bf4b2d849615b2595c07901f60132594c2b10052003a593c2e3004e1242592c1390bca14e2591c149070e1172590c2510212043404880e8963f031c1184b1d8cd202943784b1b8c66187c23d4b19848e15b258bc5330b11268e2ce89a292ff0c7c4bf832293f315ac2b189f88393119c52481c909a12c561988350960b11945824b138ac60cb41a74b1187fa10541f242db84a213b402581d685930b2416d800e8b97000c2e54b0f84b209ea586c02500a92c2e298859b0a952c26209889e960f10340528af4960b12f42454b0382da11fa2afc55f08892c061c1845e95ff102c53c4afd885a163a309c3d7076516d630985b495f7148c12d863e95f30e441d34af7826a211a57ac38f078e0e9a579c40d078e02941e089c5074d2bc61ca83fa95df155c2f445a18b42194a576c21d12e216962d2863c95d715542f44ae98c3e17a4280847c903303c440c4ae783d62b9a0b3c56102cb05940b3852095cf055c0c04ae588662b8e02d838a95c302241c54adf824a08ec0704add810a047c0334adb868a15b256cc08515af04840334ad583d2082a569c15903652b4608f81ed051a09aa326c64d0c612b3e26c84e5066d2b3601380ae8abf18642af434989ca134a0d0c349155d054e0a981bb03412b2e2ca85889593081c12684ed0086075a107c123012e02da0e7c1cf00f60142104c20f00ba0822563c04b02192b163898ac389721c22560c2a9149e117a55fc46308f92af62cd856c8167024407040ad8166000c0564abb85a20eea55cc51b09152ade1ca85da956b0e541d941c983ea0722559c37509fd2ac603e838a955f01f40284aad882a2aae1fe844495530e541da4aa78bfe187c23d850507492a9620c83ec95470e541dc423384ae08ca550c0db02152a76233833107ea2a742684a9f8b3a115a54ec4ef082215ca54dc2dd09212a660d589a8952f10441fb4a9588ce1342549c14705452a4619883f4951f036c1fb49b385ae26ca546c6030bef18ec4b845eb8bd617da545c52b147d2a2605483b8950f11ac234800e950b)) (q (ReplayFast.packedGroup 6 0xfa6158836f04a20cdc1a382db03de0834042800f158e0244084421189de08421dbc43307ed084625880cf09820fa20eec46709ce135c0678211076e07722c9ca8100ce00fc590457d873a0fda1f4c7130d9a1c5436d82570c7d0ede02582db066207bc106805b028a2c82108c25103b2074c01f8a2c83bb033c29584e704a215b45d9846709ae0dbc277816f02e2084424582b1066e113c0ee8715167e1b6a0eec25109ce119c26b836f019e2ecc295856d02de05c4108848b05620cdc27783b709ee05fc0ee426d8322066c3ea41dd844209b438983e903b9127e29183c515fd0fa6366871504b60644486421184220cd41f4844f873a003a1f4c33506de119c29583b709ee127c2908219150204621dbc00f01b20fdc227853502321482108c36f08ce14ac19b800b057a0864290849f0a6907763668afb0e29033e128846709ce06ac26983b7019e036c5c2864b0485033e29584e703ba033c12882110ada164c389421184220edc295846709ce06ac26984d706de077419b82b1091609442b684c10b3d08460ee80cf09ce09445d9871283bb0edc23384e70356135c269825100960b8416d832f03b207bc0b7820d010a003c06b8108819f119c27381ab09a6135c1b782510a560cdc158848b0c2215b42ca80cf097a26420d1c6530ae5033e0d5846709ce134c1db852b09ae0dbc19b82bd0562122c12886110ada0fa410885950a6e0884258800b064a06d40eb80cf0786114c29c86310bae068c1dc80fd0486094c10e41a384a207740d140cf8766033a1f4c251135208fc069857c83bb306425883c30a7218cc30680c714ee2a9437c41a389de12c41e18622819f165425884ef019e068c12180c701a603ec07e853b0c6618c4306897703ba0c5c22c841107d215cc3a441dd816e0fc20d1c4bd13c1033e21b83cd045603ac497892303ba068c2e685bd0b8a19542be810f01a6033c45d465581d6090c49c80fb11b209dc03881130275184627384670356135c269836f066e0edc29b82210016184402d80b7085a2c2438245838b061482311c7310eda096431046118a6e0edc23384e70356134c26b836f04a214ac308859f1505184627d806704d230e21dbc46709ce06ac2698c3d0c4614ac61b81ab08ce139c26b84d306de1d44128832509de0edc61d8a510486031c5de874f0ed60e4c1f586110caa2f3c3be46238356119c27384d709a60dbc3a88c3505c20cbc5f943b7876e06ac23384e709ae134c1b78751186a147c12883250a560cdc158848b14a2090c0698067040a075c07e83b90356094427387511876294412184b10a7218cc30680c7186e13bc3a086230a7218cc30687651426105c4ec4a5184ba294261ec75104a2036c5c2899b04850ede1db852b186e25ca61dc4fb04c2019c61cc0d3048530de27389a2986b09444d4823f01a60974033475184a200fc10381d6876f0f0c23384e70356134c26b836f04a214ac2b683b70a3e26ca1dbc251135208fc06d828f05b6075c19b80fd068e0eda3a4c7510e9130ce0f7858a98630dc41904c2f81b60fea616c45708be108c5404beb8b3a092c5f54c29883230a2615c25904f130a61c983c0984f0e441ff80c707ce29dc208832508b203ec1a645cf8b9e06fa5a1c531168530960a38b00968716641ee8b42960316641ee8b0097df092c13480d304812fae0a38bee96df0c941f5426784ce2fac11f4b59870e0dfc0334b1b8a462c6a237c46f16dd27ee5c589fb078111f65ac847c9847101437a4c218bf60de25acc5ed16b126d606389b48ed32f8c03347638ed21d8a60fc04702191d7620283fd0eb9284e509876c983b10143544bb586da10b21bec37d17692bc606d8af08c130e4c20986091425306e0f082f09833041c0848021015d15d6245802b02e50ca64b889790ae9016602c832895fb165c57e4c17813602e260ac5330b15304e043814f00c60e2a592c5231649258e00289629823087c4d84c0f804a042a164c2c90915300660083fa8dbf101c20286de981b017c21949b58146041a3adc3770822110a3a5c56309251d063a587408e8726d44b847418e86101c1fe87408e871d0c200875a973313a40238b989817080413c4c0986ce0cac1a543a9880a0ea2603c0d7015d258e00480ae91c3258c470843f12cd30165f9823e9807021c4e74b0996121bf2600c36d08652ffe1d9856315712ff620b84130dfd2fee1ea870497f3047c0834bf7896e1c3a5fac24117e7085410b800e97e309841514bef84c2285a5f6c63d12e12fae0fa858a97d3158c2c54be780ca10b25f2c59704c2163225dc4bb0a9d2f8e0a182a497c3145c1d58548979f10642b94bad89d22eb259fcbb104b22cfa5e4c0c707d5274620b89d08c13183c30489c09723164c5e74767848e2e442cb8bc881eb102407a475387260f923a7c74f08020ff43a9474f8ece101c3a742df808e0b7c1a94bdf97be199c20186fa97bf0ff4204866494f3148c53c4bdd9226063c3f44a038a46280a5edc51d047d2f665ec86e3081e199a5ecc40708121982334c6e5081e19a25ebc3950056009c1dc47498eba10043a446a98d520ff43554bd589be17a24b5c96b0a711d461ff840b0ea12f4e1618aa697a30ffc20286fa8e970ffc20584050e951da61ff84050ed107ae04081ea979309845c049f788c627da302c24b01b6) (ReplayFast.packedGroup 6 0xfd2421caa71725129e27984a6904f07dc59747d989d612323e8c07f02951ece16e83b28eeb0dd45c2473d86622e2238ec37506da29b2385c127104d195e29984f30951086e0be821a8bef17dc3ec87d08bef17dc0c7818b11e517de4758195121504ee21f813a8beb15ac08445c9801a00141258c048b5b2e4452789c88ae710542b94077882626da00cc01900ed169e01483b2845f096c109822e8927139c0d58243047e147404e85f709ad112627484928757024404a83f684eb07d45d2422b8e7a096c38e41cd839a23fc4998189123107360e68197031a241a0e6c8ef0322239a0bcc597167e16320a9c657161d044e2cc83d90a9103ce402884301de211a02bc06b00ad02ce0b6870a80d712dc25c877280af1dd425a8778806f04c42ce852d006616b422483b108be116c2fa8c7b00ae093c3d5856d15b602cc6368037050e31dc63a403780d616b422483b10bea03cc02b81310a5a1674127856d08b600cc3d58adb016631b4009845f005209d421b82a5058e0c2463e8153036a00dc2d585c50276044c3dc41538112082c0f781e90c2211d426c40b382621674127848901660a940e68174816704c42ce845f08b6139c244817902ba05641c4899b09b1015e2d68449076217d40798275086e14b452281b5134613ac02b862b18d9015e0358013006e169c2d585c90b8a04ec0878057022604441d58091016608ac0a987b30186222411d88a48f671ee456f87b2948b16b422483b10bea31e45228c6c98f71edc061889c98f3167409884490762117c184843704ea16b40798449076204c42ce845f08b617d463c801318f606ec0448c7d15aa1eca63ec0c3033222b263dc06b006e293c2d585c50276044c3dc80c3114931e62fa81310b3a11241d8845f0b5a31d45228c6d18ef06540cb83090f7d2916522844898eb1ed4061889298db1ebc0618878976f13dc0d684d28beb16740988449076217d422d47ab849e04220b2c165036511262d681310b3a112405f83d708be116c3d5876c95b72b6c531c36d07e62cc24dec1250476298a430c00901711126098859d18da16742d6813110c22edc22487ab018620f2430c131176e1e7c3d5c44902560ed41cc80b68f4305944de40f381e60ec401480eb0b5a2eec01480ef01d602ac04783ab90c2030c3d540f381e60f5c1da40f3826216b407980ef01d616741d5845b14ce1e84061884298e7084c1184c71824e0382637c12b017531b61eb845e8567003400582b28b5b04c42ce85ac8bc30c2c22f45ad86160c3c22f41f18bc216b20afc15f03e205fa635c53118d3061403080ba815f006c0574c6780fe053a1b5c36b056e0bc2632c1ef144a2642628c4e318a1318e20f83f6955707e40c246b588262aaa0bcc02b02f11abe35783d10d691aae1ea83d30d5531862728abc98bf25bc1d94ab1866a0fd21a1c343156131761e28c3b12e1025e5fa8097001d316e24d8497128d2cb62728b2c98b3046c04389e898af046c0704c5593aa060a629c2f1001a060a148c291050a15b2628c46709a5313e16b84eb160931362368a7c8b4316842bb4c4b9286126448a4b1f84262c7a624c4070bd1311e06d824184960902622c32509a1310e19883fa98830b441dc4c3f89ce269261ec135105d086e109821a987718cc2ff8b4894f7092453d4c3994fa06ac5ed4a7d89ce29f261ac2d716092cf62cb8b3c94d3012c5344b7b8b3a2dea170c4ed05c12a6e2748a9a9677092459d4b1589ca2c524ecc4eb13b11c9e2a987269093062c4244bd58a4a2f52574c52515d13066103820500cd2fc62008646976f0f5c22d44fd8a6613f42c54ba5810e27d25d1c32b07e92e160f78ad8967f0994131806693f31654131858b03de27e259ec24717e12c8609b8409088919363268538961310544e54aff807e2e92552c4d3130612ba539c8bb0415028628b8519014101de03b8050859f11a4167848a9487093c0a3810c945b101c58d4a13872a0e6407449d988d605bc246496980ba2e8a4b0c11b01d124e6086810901222b32491c00f01ae2fd2119c0c7046509e60db82788e4f15542ab8726924315c447a48ed8aca0432414cbb70365209e0968240903f207c4908829037623c240fc81f036e06f4413481f903e06e44764233833e08ca486c405088d15f606c857c917707a40f784d28c97119c246864b0056122a2bac0151485056e28e815b0ae91f6e09280e88efb0024539476d907a1ef405e886c8ed70af419b411988ce04623b2c7eb125e063c48a40d181a2041c08e80a08ec7095c13d475d866a2a523a7c93912a615c44ab474981aa0fda0e0c4e103810ede1db87cd167a239a3a0c75d0ec5192e23384d7143612321dbc64b076d046608c84d28e6325a44b0857112cd1c5e0fc81808cab245447d818b0fd5194e06c83fa8c9706540c487d48c471fbc499818f123118464b7800f014e0ed22e6c4110345113e025834e87d324e4497827711b10ede4838b3d0fb50ace10c82b2856300a4057426d84b61c5a108c0d507f5024e04980950a410776136890703261f6a08cc4e708ce0844246816f091600ac26b82b103ba0dbc128852b07d2113c2b6859f076e119c295853109ee148400780930232027408583f7024229d21dbc1dd09ce119c26b821109161234015816f07d20ac4227836f09fe018400780d9076d))) (q (q (ReplayFast.packedGroup 6 0x13dc53642c993b20b22337c66f014a1bda5e9c6290d7d2ede12a8c72976b10143334b9f862a0d4a17bc49105ee123238cc25717411abe3578718952f031c54b457784b615da408c46d10212d4e26e8b52892709242494b9d849e2f8a57fc24f15fd266e2ce899a8caf11b432b447188e22eda1a1c3630685295e2cc8b9e93c7138c52b41238246278a53fc52714fd248e1258922964710dc60e49a18b3a2c8a01ec03d17391ff61f987fc9053009c4d0472f815602b40148ab4851f08ec02d805d0fb620a4048872e85070a0c147856c88df02a4053846e975707dc0c24843880e0b0c1e7884296bf110c1f28377064a0d2a438c255013508f62cb8870809313b411e804917e5185e30b897093570c8c4d58320961712fc5854b4d84b6084c2d043d182720f445a6409b84260872047c08f01360ed2560c59d049e2b043fb4af989da23aa4dac39115f226d41f34b5388162f4a5a5c52317552b8e2958b4a95af0cc42b184d709aa146c2bd83f495ab2b54033842902f12b5621384f9175d2a4e0b68708902313cc53684d909ce260a0dbc4d709a207d427f4033806606dc4084a538efa2062526c085029d28160af818503ee08fa444c1b102d121c6438858c8a17148c50242e984c221c45f242c589c60ba20f8c597048e222201cc5570426142a00ac015058a07c401c49fd8b561d8e28d8c428873095c5928971174218f421c85e70ec527d61e48970889f0e5419888470771072e23385ab09d20ba458a80230396113a250c4a11555221e169844890e3165c15182a10eea162a019c033036e21c40de8886938f07dc52949a98cd60294379405380f2014a4cac59d163126060318ae29187042401081068c8f009c011810a8a03191c280847a90c3139c5de404f8042013a304c7070c121bfa1a3c4d703b20dbc1a3442188421d22428c4e516a520be2868980901b00340d981f516d5202e1e78a029013139c0d5824903b1201e1618b5e8b6f140432440c58a7203142db863a900b002c00380aa90071bd4052866c8ba707e42e9480186da2b5a3ffc38306a51ff60938bb48ff7049c07447f9849e043238bc71709a51fde2ce824f1525170e2708035081e170a3fac32509de2a523f9c25b04260f3457645f3871e0b0c20583a48b7f04b421945bd89ce06ac26b45ab8662296a227c04d00fa26e21f1c24b13a50c9e276844e81df217c0778814819b093c152400186b601b419e83e3019a16fc2de85f30b560c9c00080388b5f01cc2d7479589fe0dbc26b45ef849617ba39cc07b038a2b522f7c047124516ce0af89fd03b10d8600f803085d3119c24841e789ce076a087c089021d078e2c085208253162408ec51509a101be037882e821f07bc4fa406f80de1e5408788010fe60c0c0958361100d01be0f3810f100201bc3fc830103262022087c739100601bc3fc810f06b21fcc094812b023a1ff440387f503c601cc2d985ef0fee1e541de880502fa0ba40c982ab10120c343ff47f78e72200c1ac87f3021e01bc3fc811d0fea01cc09487fd03c616cc2f7812b100e1fdc1de88048fef0c641878809132a1ffa39cc06f0ff21fdc3ca87fb10121ce43fd880900de20323fdc7f7062e1e523fbc9c710120c4c0f3406f80b601840bf800502ae00c43ca806f10161fdc0cc8195101226a43fd436180b601840f38795006200141b0817f0ff10d8640281e70f2a21443fa805b006200743fb8361031a20221b0c0c30f2a0c141de880080df01bc0f3c8050fe6030c08e87f480df293403087f300de21843fc406f86c2271c40487f306022004037810f02521ff40f385b30bde31c418688c305d131c624d8301100129363fa811d0fe50d861b0880702561fca4e3c06103261fe443087f29353016c03084a114aa08340c3824d14992186430817e8e731ce43fd48e58102019a461c2ab0ffd214651887f2905f02ec3f9480d83221fe239cc18d135a1fda397c251007e0432396c4410876230a38dc4df09ba1a9a115c22b04aa1cba38cc73904aa1cb2357c25904b61c6a350c25904551a66357869904b61a82357c25904aa1a72311c25b0e3106ee06080c3105d06e61248622836f06e40dd81b7102506e640681b910e51aae35586ae8fa7196405286888f9b001402747cb80560b92058c02901611e2e294878a8f930dcc17847c58f8a23fc48c818b0fdd1f163e28193031a1f323e2c8e703321f52311c9a9024a08fa0eec1dd0c451f0e05286708f530c542fb47a58f4a22fc0c987c28f4b06640c687c483371e940cd87a9031e21423d1c09d01c1066e0cd81910f4517de2fb87d311ca1f242fb87d311ca1f2a3e9c5f7032e06640c687d28f9306443e4484b849e02b22d4c971138e25b2079c5a901e5054e0a98b8a8337064c0cd884a931313b44c448e58326066c0cc88e49737091c12144a78a6611b42534b8589d2122a5adc2dd16b62a6a5b8c3fb18e20fd23b4c2510ed1037e00780df17e90cae276820518322d64195834e965f119c00581ab042e29f452489a906de037c19b42e389d60b8c5cd4b0f8356092459d81d900f6013a56fc46b02de2a6a56dc32d06952a9e1b789e0949f0cb426849b7936e1bc2522c70102da1a324dbc16d0d111da660c87689337051c22d490b89ce11b4269490788da23ce27984d291d714b44c4488984c20a82423c3fb16e2) (ReplayFast.packedGroup 6 0x32c6207850a995f104c2804ca7833e08ba631c1330ced2f6e5ff87e303b12f262618954950f02a40538a868db305f436c48378a2e20da5afc40914052c3e0b686848ccf04cc33340d1817202ec04c80d0818b028c06246778cce19da03bc3c900ed04ee039813a8473146411c45d98b3a1762414c3af10511f9e09287e6901709245ed446988d232ba280c3fd16bd0d1e1a384d2846b149428040f7881203da024c235009116de202880a8ab315642db45af822a16ba54ec4e7161d04ee08a813a8c97138c325411989ce0462333c1390ccd1b8620186e08473147c11c8c6285cb00a417246998d322a723a6c147148602443d5474787ae0894560474585822f22377c05b194d1a8638184050de51a062b1856503a5023e04780b88cff1a04207874c891b13a4246467b8cf61d1c207867e8cfb0b441a940dd81ba19f41fc851f0e1519f606e83fa84571a8411546798cf21d1433e461b8c362f4a36fc6df0dde102c3714679881a102c33c42cf85ba0b3a13ec27d03a501e603c81d6908f211c5544239883e08e441b46818d02100433c474d88061d325f3c8170df919ee206840b0cf52c8e0308be68d63094457146a996461aa41ff86b08b131f245258588995f0b345c24cad8c6625c25a7c023004e043240acb4f0cc61024377444985ba2e1212bc6cd0e2a095c36d42cf896213a440a8449014e0b3a655c59d130932a6506845f071227aa55cc49f0dd120a604a82b0859313ac16447b380ba01941c5428b85020a2a167c4b1059e14ac245851b0a2a20a238bc1870e2d1c8e1e4872284fb09f40eb415b8a3a056a246c2dd15721eca0adc15b091930266048432989313746244745881e1d12028c00300a1329e09e824f01aa230e46180510f55211e1ca8846981b016c6064ca58a5a0e542904c3983fa2ed60e98c8b03ad169e2d383b4882b0ff420a8742905320a41dc4b4f881a2ed23b4c419169d185e1fe8616883b155c5ea4333883a0ccc1fa437586ea1da212bc2570651182e20b83c90c151d6e160875a8f4f092461c465180f61e9a118c25b1612105406582310ca111e61c8847898e7012c08445dd84b625dc2ee89cb082231cc0638b72994716740a380cc9583051c560899a99432bbc31944f589ea13dc0334c9f8a5a261230bc3c90c2d29962ca83951552318c20f8a6487570eac397486381a630623bacc6d10c50a362cb828d0ee91ede4458875032a1eda3fbc2250fed25864b0810a993b08941544af181d21eaa2c9c423084a098c2c945e386622bc204dc2550272178c04d407787fa01da0ecc25103b12fe60928bf8985b266c61684251465132620f84c88c2f104c30b4c9b883e2a42616c5951859326627689a498b3012c5638b5114d231640854b9389da2ef25a9cb5317252f26128804b14d2042c1928bc8954b11b45524c97849e3182479c4e511e511e601c8479102d0766276804b03b12e5e0cf8b96992b11b427984d897b706ac5ed85bc961b092c06d8af1066a2fd202ac055161a008c1624a47948e08ec6214a4789ca0cc42d584d508da291a5c4ca910e7a146c4de4b8786ea10ca4dec3310b5626f41fc4ab181de2ac40074605883e146c28a83f50996201a264cb890c0a13245c34aa184962a8259ec29d0a412b2e2798c4c900f107c5654603900e180c2f94ad985d207c459e851915b206bc6434c9389e62c5a070c33109ca2a441fc8987073a0382648c41f0b2a116a5cac4e70ad927b623684f309a6158c58b496192c204323f3c23b01c91f8e0428b94818b0f3406247c19286245424d89568f4f167412789ec8f3724143f8818b123d005e3d387c10f361f8c3f380170fd9323e112829e936b101420a89b4991314ac27589a298e314b452047c7878e2d223d7c7b103121eba1ecc18b10f5044e08983d90a2e0ed23d2c7a5118a1f1c0c588cc982b0f8419b427984aa09e44b64bf18aaa2fc2607c3c90c2d2ffe128804b09da076a5fec5951829210e26e884296bb0ffc4da43b187620ac251cc5310a99239e47b88e7093624024d9c4f316f92596428851b1521238e0ca87d6913300a460742e9848e0ba211ecb3f0479059626884d703ea059242fcc6f13e22e3240ac4e905ba2d723a5c4c105ae0f6c5ff8548891f13043a584c10a921454247476b8a2e0f6c4d9473f88d6055c24645a584aa086c2d284b68c5f28e431745fb97fa322437d45618ac215a415443ef91c611044b2439b8a420d5e1f7836d0ed50cf635e82010e7d00ee1ab833d06f217ec01d411192de0ee2077c39d0736003a000c86710be226440a889f01de04440004819898231c237bc4670dee06da058c81901621242646c5bd06de29f2645c02302ed1e8e27384750352134a15ac24903560ad211cc12504721e8a644c4190e0d1d6e4dc875b1521321e1308c85848e08fa4bcc97112f22ec246fcc8511be10ec4704c85887a2382641c16d0d2d32064ae8c5b12311dd62c587750b1931fe2cb8261019931f60d58c5096c30d3c5b0834a8d4b137c26e86a498f30e640554c778f66146c54d4c758aaa155c362461b8da6197c06586be8463177c30682310a12186a638c2d313c530761e78a6e97c713cc53644b7896e14ea3efc4bd0fbd2bb647d892f031224524ecc2d30589084e12a821315d9054e208813102a51f0e3e186f88e431c8426e872a8def)) (q (ReplayFast.packedGroup 6 0x25dc38285770d9919a6270865b0dd219e433446738ce61ba45ec8b5a8d1f1ba4343c70510861bd2339c6730cf314b461b46738cf62d6c37446698cf21bd232dc0550e1115662ac850a8c730f5c55a87588bdb1b9c16186f289c30154561871500aa17b431c86690dd2138429d86330d4a18c43038553152e154c3398bfb0fe630a4363865b0df519ce5ec8bd48cd31a1c02a85ed09c21a942a98a970d19196e1ca86ef01b628f2270c70d0dca154c32d84e1152e1c0232dc6b3080e2f9a31cc5ed00aa18e438686f90dd6210c383463980aa17b436f86730dbe1adc3ef86e48bdb17b4334859d0a6e18e411287471906015435c865b07ae014c5df881c8cb7156432d8cb10d4d18e633480550e1917b633480550eee1af42f68b030df20b0c37545ed8bda18e429d46698d4614dc3a3868f0a7618cc30f855300aa19a458182c107ae2ad43308bd48cd314b4334468f8a6e1d1c02a868f0d4a2d82351c0550a7618cc30f86a30d5a2c0c37a82c30dd11ab637284e116961b9420586f08d471a8c3528b4b0d12102c34346a38d5a1a8c2058be78eaa2d2a5dfc671006a1baa5b0cb4b0cb2103c34346738d4a2d2a334c6730cd2136c4ca47c597561f12334c66916952d4e127806d844a0a82028c8c314a2014201dc06d00752bc62778c44950f146c54383b894c7000c054896080a31f6c02889089187051c12788c29213051c3a68af090130c345df47e38b2e327a3efc4e116951d661d486fd17e21ba2381c309061a115a25ec41f0eb111665f386f480ab0b1416b8537097a08845ba890909c6015422c86f510120f3c36a87df19861c0c06785a50d8d19561d48a0288b314dc110846716ea242416284e300aa14ac32a83c316a6094452081190fbe0c2418883b718ca1f8c39c84d108b2298c08444bd858a12f416b86f4897b01541cf84e30a5632ac36f82c505823314382853b079e30ea1d4c69309c21ba202ac2c5058230c4662853b0c6617fc02a87050cda1bd405283a880ab30c433d8cc516ea12f448484e316c214ac387817d13461ba433680550d26138401a87830a15333657786c2999713ac29589a491f708943e247eb91f61fac0ca892e99932ad421a4a6f8dea29bc37e4cc7900601ba1a3c0cb0df9078e12481ab068d027619888510b5606a400780ef07f62a4404e81e296c30f34404c5370ca9009654e8025101119565ba82c5061a0c4411089090ca92d4e5ba853704422424661467f866221440db82eb06d22d8233cc3d316a519ce29d86310aa619cc3aa850a8ce719fc33985dd0cf133162588b7499872dd4162831104120eda4e8c3cb13a133061be835296fb05ec18b834c93db0c3c5be435793da0d5c64a4b9f89e631425bec56b02f62e7a457c31106a5075e0bd89ad03ad014e02988af08bd178600f81510bc101ae258865700d5276e196806681c706e4071490b89f613e4033481182be22123b9c5c701991d662cb8b7b07120e0459f8ca30b1e13ec10542ef8a6613cc649858b05de276a395c4230a2a16146518739039e001c56744fd8b2e098c27e421b84361d6426e87728c0b13cc0af890b0e5508e61ca860504710bbe279846d05de0db44088b7c92fb081414c897d08bd15ee1988c4307f2146c2bd8850997f138c0c189090e7d30c616b82c497d312c44f1498d87062632135c59509e6242c6498bfd034e09aa4decb59069d20ee61889aa87d316fc1f442bf857e003a3ddc4d709a213ec569474990761eea309c2c10c2509ae212826a898f131c4de412593e231bc2c640e581ca0494093858c885310a43a4471b953a008440442bf81de0afa35cc71b0d711ca614e8729001d271e18883b2937311840fa498385820ddc4dc43eb81960faa395c46d09e614cc4c189ed09a6271c5f4469b8e56137c34d4757976e1d5c4b64723878a1c8a4fec313061a26e24dec7a10b1520de20f8605193626f441b469f89ca2902311c69f09be1cda12ac25504b2188a3abc19f018e27f235cc75709c21ae265ec2cd001d32ee20884ef12c9300629d863317aa1af2434c86901861ee2138c42100cd09162368349130612a211fc23f04e208fc0928244977f0c2422f4a3780ca2efa406cb35146d1cd62398729901a29ca12ac72904aa1cd2175c05d00be13fa15fc335057d0ade15b82eb036d2d1e15f82eb05da06da136c25904d912ae4c184aa83eb139452d81f509a10c6e3d9831a94e70cbc52d4a3d98020fda3aac6a50d6e13843aa47f1853a1fc251cc4e50fe1281e1978a48838300d40e049ef90f2062c442491b89ca0d42484c15f09423142474c59b1471238e471849709322522471c911092a246a3f8c79509a502160428a7283eb07d40d947cf853a134a38fca0713ce0a92376c6ed168e1f3c0c788f08ddb242447188e88dc3241449a81950fe117c6442818f1125052e02e8061029516c603289ee854704b42d885be83db0aa415185f103da28f2330c661081e1b82339c71f081e19ca331c6ed0cca0ffc33146ed881a100c3764cb98ce2103437c4cb785a22a8a65ac3c914052d6e26e8b4a9643193c026838708bd2b7e29d82358c6618d430f823488f317fc23c481796b60b7456f817102211d16537881701461d1254bc4070a15198633084010cc903d65908a9701e9101636184050d8d32ce33684030df908e629982390a41) (q (ReplayFast.packedGroup 6 0x25ec286851309ca09844d78c8704ce2f942c5812714d613345ac8149137a0d2c5b182a48807137c65c8668874f037c11c8403106e0f3433185390dea1bf431983910bfe200c1d3440399721b3c2ab8c0086af149463a85e886ab15cc5788b1086670cc42de880b0a360452177c1ab14f632345648a5084630cc4272839505a22a1462181271811037e17780df17be037c177853b0c6225dc1aa866d0dfa1c14118857306662c2206fc0df04720cc41ab851b0b7a08bc36643578a7618c44bb86330bbe310c54880c7082218a44e581a30667094c27787a70d99037e177823901be11b4199839506ad037e11c833105de139429d863112ee18cc30f856f0cfe146c230847308ea2a4420889cb04a60d5c1aa855d08f60b04227891b0772091c01080de86af20541aac53b0c66154c5ea869285df08e417784e5134619e429b8225015a200c3c242ef8aa614ec3198525055217a411c82ef08da0d541ab8403081a08bc36186c507570e541994357847208bc33a43558b3a1394123899513a61444331833390a22a4427785cc845f14ec31985df15f608bc277819f06910bbe2a9853b0c66149415485e904720bbc336840d0aa614ec31985250bd218c437a86cd0bba32ca177c59d09ca15bc123899513a6143c33f86628553137c349423988ee08e2141c1ab189a13dc11f426b851e156211cc6e915861374071816b0ab2103c5ec867b04d619c429680e302d627dc2ac866b04721982135c0e302d6137429d86330c3e11fc160856f15d209ac1998bd884cb085413240e380aa038c384426b89ba19ec5a5857715bd038e374826b01c619ec5ec86610a5a08e41ca82830c262f0a071c26b081e0d5c25c867b0cc219c429d82590c6218f42ee85e70cba302c071865884d7137425c8adf05860b042ac8b4b0026015429b82210a1614ec3c882a909860d541778acb04d50aa626e84b90552320c07186f886af004c1ab840f0cbd0d5e26e84b90026156456f850b02da0b0c2ab86850da2038c35f4355802614dc36d814d0446199c3c3433387ae2ad433042ef8c6a148c31c86f48553148c3678671066614ea147c21b0e110a0e373840f0cd509be1eb859d051204b422f880907023322132c475111108d61288c588203138c080420788da23ca0f2c52d12f507162398a7282531dac3a54115948e2e22080c0650ded027e20888de80db0a3c3f3406b87562aa2028c7d309be2c72009c055050601ac0368051013e004c1308265020209bc485410184c6081a046c24f0b2e3272009c28300a2027c08085970026099458b84e70e3a3062009c2830b2e0154035806d00a2027c130823502022b44143826304ca03ac29b84c3175623fc48c88dd18320d544ae81e5036a15bc273811506da28cc1b884d512a2316c0e2807309e220b43128013011904561aa895d03ca15bc4ac8129022a263c1b18c5b12a213c403985b482030154141806b00da0144080809e84df093c0a18aff007e17d408680910fb5040612785370b2e139c57f81db167e09bc1b684d10a1e0402137c4e7049e14dc2cb8baf0a1a04060808c9c846b0a0c04f826300a20154035806d040f139c57f89a50a1a2b5204fc0510a6e0a0c02a806b00da165c5a98207049e027c485813d142d027e27385970b1614344c2405180aa0a0c035806d00a214dc27984fb013e08940f8409f8a6e13ec127859716a6082c0a18a1680f7093c2cb8b530b1618b4514850d14822bf2028c07b00aa0a0c035806d0b2e14dc04f826304c2014411282ef00aa14dc0f8cbab0986196c13781cc80a30984132890903e22dec21182250ca201420f8c07d155e230c00187da813f093c2cb8b530b16163c3168a290a1a10b45f589090e56290203dc2830b2e0154035806d049e14dc25e81f104c6098411289f106ae161456a8143055201ec084809f0ffa08d45f18c950ace131a32dc4c30f890d5e0f882830b2e27c429b822500aa01ac6498235898622820f8c5370506015403585970b16163c29984c3044a31bc450406b8b2e14dc02b806b0a6613cc236815f0b160d5c2698567104d01b6351828303e201b432d824d0b2e139c10d8bd90a4614ec319823513a6333211ac52317b218cc353884317b21b8c16182348d4f2bbc360406d8a6e0a0c32d821b00da07c4126859700aa139c33c84f30cf6130c353421b89ba1ba2036c28303e21a8c02a853700da094c126859709ce19e43d189e7043614cc536846d1366201c4c7421b8cf614ec31885d70a6e130c10d86a78a161dfc2b6421b84361c82351c1f1049a1a8c141406d849a165c2c78423084a306403646a38b2e1a1e13086738356124c5c041f18cb601540f8875517b21a4c334c16d0ab107c614186690a6601543aa81f10a6e196c2cb869302da19cc29682390dfa0394366866d0196089445846738cf61562334c53700aa130c32d869302da089447f4333881e32820f8c537050607c413080550cd2171c2618a290c5a0ccc0f788e511f507c611281f08cd313cc5fe433384c2165c2c78423044a2b62138c33304e1038e0d58a9d004a1c6c0018007154619a428e80e3153119a62de8c8d066d15de16186f885070a0c38a44e18e1610ca141c0550a6e2b1437484e109ce19a432d86730d0e14b435182830aee1a960d5880b17361e9c1b788628d472cec2bbc53b0c62) (ReplayFast.packedGroup 6 0xf402085370119010601e817701be004c12781ef03e201044e18089139e043404882b083e3098c10541ef89ca004a0bbc0df049e14dc01e8597142d01ee5d3858d0b16049c0f78a3301d20fcc1a7403d81be004c03d803d08ee04b609e812d040a30641be832d064d04b6276804b05b62ffc0d481a702ee0b54660407b81be004c01e807b0a6e25cc09641ed8d4a0ad20d7c30d06262d42096cac700961eac04882b1041e02bc1128b5111420c4c63d88d881f71c1c2db86f881c3020c4e7403d81be004c23b84e501c200f4042850f08e611d4148892305aa09d2042c537044a050c09e817509ca02140d781151556130c0e6403d81c211dc0ba801309ca037c29b803d0a1e11b41a3828b04ba07c205bcb6b069206c4007403d81c214dc03d801309ca037c1278477044a03ec05b84c3022a01044e1803d180e043208ac4f5035d02de0ba88ff016e291207dc62d04be0a7a05bc8dd049e03741178959087e25441be825d016e2282070c07b0026037c08a8131027a03844b980fb0a7218cc31d861903e9045600984e501be084403d801301be093c29b8225025a0d0c0f6829f0b5618b439c8114868f093c23a84730bde248c13a8029021909d623a84730a3a139464285ef099e0d42138c331185d06be272834909a206bc4ed422f89ca10c44f98a4e81bb0cc4428873d01ba2e1a0fac693065610740fa40fb8a3613941988a91188603ec116834e81c3037c0a1813d026214dc03d801301c20dfc393822f0d5209c4501422f8a7218ec30c8633045e07d636386cf155a1b12070c4e5066221442d581f509ea2e0c13a8005036e03841fc8b2b162504b600984e500f6037c127812d042308444df412d825a0d0c19885ab13ca0fe21a1c53706850356272833110a2035427a81b6842301ec06f8013068e146c1988c430422036408a804705390d0e1a1837f8e461aac29d822f0c650d0e29c86330c1a17fc06f834306fe08be20e822f0e810d0e36383430d9d035619880d507f10d1e4b9834686ff1a3434b8689136a1a2a1a3c2a90e4e0cac53c43438d8626d43624337855212cc34886cb0d421072195cbd10de907ce272834314b607d426881ad06d213d427f411591da1eac04882b1162a03a203dc0df0026051c08a807b009620bc3d5832b024e07cc201890880f7037c29b859d049e13944bd89870a1a326c1958423084a01ec0208387139e290c3a682b080f72cfc485807a86572dec4d0837f02f1045606f80130a6e0cdc08a41f3828e012c3d5812709da0cac1f982db194607cc4de4337809613b42ce89bf028e1eac3a6898b08060cdc093812d01d20cac651433795221f6c3fb41158026037c08a83c30706176210ec2250f1d045629c86330c1a17fc06f81470b3a004c127853709ca25ec10e8987082209cc19b825302290cde289824f0e16328c6238a29086909ce2ce824f028e08940f6427188ee1a6c11786bc822b2d5c08a86f916ba1bfa096c12d04e607cc0fd8348843b037c009838316f5004e06f8477068e004c19b84e70fc505761d382051859004e0ae8477068e004c33c8bfa8027004c0b5821b0a7618cc30f847f0c9211844fb815d078611dc1a380df0bda1a3c273800d049e051c2ec8c37169e14440bb815908e21d4426b8271131900360068ba882bb004c0ae80df049e0cdc0b5821b08fa141c28280df0a7218c430385d7043a1c5420b83c0843b1c1c3f98c29043a1b1c37d8253042d0cde347815d802611dc06f8147049e2d3c0bb815902ba00340b58347043614ec4fb86330c3e139c61b86790f4611fc26b87510a2217b41b784f508420cda1d3c1471336328c6488c7f0b2509061d38922842f036c58680a911322a8a05bc20f016e085c12040b5942a02d4083434782ea004a13fc4e51216293a11cc331108d07f63108cbb0c99037e06f853708ee2b1207bcab707ae08c206fc0df0a7618f431981fd0472149413f866d068e03dc6598aeb0df903de2f384e508ee137c36d8693049206ac1e780f70e090f3e26f869304921bf42728c710a7a1bd21a3c63b0c32139441b833117c60d1c36d87050e1e102409b83c90966260c223434789be0ccc349427f81be08e4336853b0c66177c36d86cd0eae0d1c5db4215833e241a0fec0df0472085438a853b0c7a179c318897708ee09fc36d8c2b176207f42778b3b056a1e8c645427f8a7618c44bb86330aa61b6c3498b8b17622f5420884ef12ca32ca10ac0df047214ec31985df04fe08543668bb7068e19b213fc6dd0d7e2f4c1e7822f018e1d8a10ac7570d9903de09b80f704fe085461c43cf8c361b7211fc1ab047d0e9e0d88c0481bf12e406f83a7079e14b411c84ed134a1c52201c4ed1346144c28782ee879f0e9c126840d0b2e1a1c2068597080620541268239079e2b7c160804318ea142a021c597049a13b4198897b162a1434287804309ae069c56a43cf8a4a1bd438286cd079e14ec319863b0bfe11e430c86fd12f614443ad8b48881b037c38a44038472037c38a88370dea19b429e86fc874f100c11c83a70a5a037c27287150b2e2c6415482390a7618cc30f840d17be0d5a206c3950662113c5b882c1001226e423d4403874e1a4c06f852d047213944ca871509be20dc63a8cb30a150e9e34983a7102a137c33443a7874e08e406f840d08061a5a206c59d048e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe2a985570d3903f6611870481f7080434940f782da1a4a075c0ab15450376116834c81ab2a8c05480a7053a0afa05ac32f14d10236396890280e31c143668557196901a62ed8c791575011e12584e505be090427282cb065e0d2a00ac3cd002a004c27280df08ee01a4128804b011a01c43c5898907061ffc1938b1305a20b545bc833112722b34023407181be004c034808d04a2012c00a847700e2114c228844d03ca262c5bc8b51064e2b3454882d5065a011e023896080e3012c12883d7127101a600a806907ae01c2034c06900e314dc0098227041200542728477097225541c1807102f622ba038c1750fd501a600a80130a6e082406f847700e201a40ba84b908a6089c05a878f11fe24cc4bd89ed032a1fba05ac145027e089c261831908da13d41a4815f076d01c61c1801480d314dc0098227002a037c25c80690aca117463788a113da089c272830d0ffe040c1f840698a6e004c1138209002a139406f833900d210dc07589330f1e23744a880710ada112c05a406993fa0c6429b8013044e037c0348107041e0fc2034c0a300d102d64ac835b06f217e42e2813b04ee24f405a88a080db06a40ec40698a7218cc2ff8a6e802b12e400a4039865e2fd200ac01301be14dc23b8039079a012c111801506622c540368326802b02340068b790096094411184e5067203ac06a839f11d60b442cf8a6916a20cb400a8acb09e6298c30287a3171e2f0200ac4c305e22554416893f128e0c5415587ef00d2005206ac25112722b34085896101a6293415a408d809609442728bdb03b22ffc5638109034e06a45308091069e2ca41a9406d860e0c244aa404783560ad40e28add180900e606f8039008e035411840478026139406f803905a201b41e6853708ee011c12583e30b3e0234261846d022a2f8c27982070a6601840698269065e06c42c888010bde0422046c0130a6e0aa423b817504461e4447f8a03148a0ff437e4047802614dc29c82a908ee05d4111808d008e10ac06e85fb02da23f2023c46d041218142798533008e2bb206ec6850d321a3201cc2a901f6004c29b8973044603dc19889730a72139406f80dd010a2f8c01c84630d4103ee009853712e6088c19582a901ef14e431985370a4a17a41ef878c81bb004c06f80dd0aba156c07d81fd04da16dc12a40dd849609c428d80dc81ab14b427283950bc60cc45448c431522036414e88510b020592046c63300260d5c04680d513ee1c3a06ac63d0bce18cc2ef80d507fa1b1413c86d281ab18f42f386330bbe1b5413c86c6811b1a2c1fe868c807318cc19b8525080a1bd41d08038810b13941258085178e09c2042c0db0af501ee2be8ab080db0e144e74047895e0c0425440138972004a020c427174500f6272832d06d20d2a009c03d008219e4009803d05a2037c0238143027a004c0208a6916a20d8c4f48c19034e0b6a023c013007a0b4406f803d0026010402587ab041e2b1c053824f01aa14b464c8a6916da25ec58a832f001e06a416d829b0bf6227a020c0df008200f42968013049e11dc02384e50522021428d847315120902023c03d00260b4400980df0082051c03d8143027a00f4127847700da0ee465b851b07322584023811109ca07cc1a5832d00ce06b43e785d302ea16ea036c01301be01040a3807b028604f401e80a7015203fc272872912362c541a989e9025a06b403687ce808314dc020859d007a037c2968013165a01ec139404181be093c009803d01aa01ec020808d09ca0d1c120839705960cbc5a340e985da0ada06ac0a9183d0236009803d05a2023403d803d0a7618c430383b907762a8c1c683c30bf60f02046c013007a0b440098735007a037c05480a7001e13940468471053a27fc03d804101aa145c1ca842b025a03a409780fd06a601b42728aa505fa0912074c24f09ca284c08489c314e207cc56d40d580261cd401e80df0152029c00784e5011a11c414e89ff00f601041d98231085604b406a812f01fa0d4c18982fb00da12ac1a440d589ca03a41be8adb14e102360098735007a037c05480a7001e0a74296824f12f6010403d853708ee02341ca83ad085604b41e683af01aa018403184ff09861cc206ac07b002600f429680df049e25ec05380a9053a1cd4007808d09ca010429b8a130212270c0f9834b065a019c45d8c8e811b14dc29a84e502ca059c19887cf025a01b627785fb0345010601e80df00f6004c129808d008203dc12f846d022a017c4e1806d018e071456784ef0c7e1822020c08d04a601ec01e80df0026093c2d889df0546010423780d5025a17ec5ab412d8e4e1c1c60083fd0dfd01065fc82d10081023601e80df00f6004c12785370a6a0234272825d025a307c08389e501ae1fc2096c52d014e02a414e8a39036208dc4b78b3c811b14dc03d8535007a037c2968013049e11dc2d882a309ca1cd414589e112ca02344f287a1020e0eb41e68bc8811b14b4567851b0a3a2a2459e80a718810106020810680f700f400980df049e165c0f2404194260ee201ec0df002611dc01e8041025a13b41278597174e3264289808d137e262c0258ac70f5602440bb807b054905de3ed88510b0e2a42046c597049e09845f7826717ca0dd42c54041807a165c06f8013049e14dc020813d028608940f789bf174e09fc11e404181be) (ReplayFast.packedGroup 6 0x12c38283d505ba2fa429c863112ee036438a80fb0dfa0e540d240fb85ba2fa429c863112ee2a1c54d84e9082a15cc1bb84ef06a6287426940d985ba012c382812d01f61bf2025c1af0e2a0b745f48133079a14e431889770c6618345438a9b009604bc36d80d90496178c37e839308322f3c5ab84ef04a609fc5b58241018e191a06cc7150d9a03643b486fc835f13a416e813317d20f3429c86310bae021414583e30db606a643886cc82f30e1c4e741378c62181c614413385ba072c37e855519662fa41e68059140504560e486cd064a0faa07dc2dd17d201dc1318377064a26ea02cc2dd17d2016438283d50a7218ec30c83d505ba072c37e866d026a1ad202cc2dd03961bf41628be90aba136c336852d00b2167458c83930a7625ec36686330392032c3068b6e80b31b6c02c871505ba157429d863112ee18cc30681cb0dfa10641c98bcf0fea0f92064c0df0e110316099866c80b319b409980fb0e0a031402c88371965031628b8515002a1c2416e8449077212c40624059879a03ec382866d010a0ce44b88a190c6618f430685e704f6094c0ef858d0822107c37e855507261d4c53c83e7077e0d7415684db019603244e986cd04921a4c101805881f719b420481370c2e303c37e8411072a2a42042c1790b2a25cc65686f5010a1bf41c8855501f616544b980fd0e0a158c2ff860d08b20454160869317aa1c244f184b10a7218ec30c8cae810b03ec2ca89730b2e1b6c4b8808515ae18cc5cb86cc81f716544b985970e0a1b6c3368137002a17943848a190d9a06e407d41798b2e005438486db0b2a1c1416e81790cda072c09b86170df905e600a870908ce112425885950e0a0f540bc41a78e260b3c00a870882f3158c29c863b0c3218cc30680150e120b7409686fd08260e4c280416782fa01ca0a7c46509c62e7c5528ad305ed048e1ed87ca823328a408c411587221d12080c20f18de0402033c70901ee05d410486db01f608a44774043987627d2020c597049e0a2c2728abd0fc626144c380410852010c0a1814700ce13f4261805707be1d843c940438b2e13940218115130e01044c2824f157a048c11285608247093c2cb8ba703ca04662cb820b167e30ca08ac59703b22ffc2768a6916a22bfc4c581e9085227a2021c28b008605d204fc09f07de2382080cc1707ed03b6317834c812b02b40558095076501ce43e807314762322039c87d041e04643ea81010246213405f891514b20c3c48788b3109a03b45108917062a0c0c489816700e610fc08a817b1045048e08c87d5020227aa08cc0bd109a27fc43e4115868230842ba410180b602ec43e40d98662040205ac59b0982191204ec0ef0ca6003a049c0d9073a310a036c12b0459012e128804b158e31cc048806c809705e412884eb0a56119c4bd804b00da024c04e81190af2134a04ec04b00da069c2958467012605e4053825112f613ac0d48a350386087c16989e30a7e2eb40d781150ec21d92036c09d08ce0b84139806d001d027616680b48097069c0a782510096042c40b81a708ce0b84295897b019e05e440c859f013a048c1ef8761044622720d3c52b04a225ec0bc804b09d6290422a81191626069c54041a982f22f6a0a7c179035213ac005800708d20b3415e8c03029e06bc0308b37046906a61698a6882f314ac64c804b04a213ac233897b02f211243ec8bad12720a5c0a1813d05b6069c033832d162606b454a417988ce0b841288179158e31cc04881c503b20b140d48cbc838b121c05a827282f313ac2958297028604f45ff82db090e069c53489e916a101261268a7b03561e9c4058493038a14641218ac906de05e44c8804884fb093427381ab0f4e202c249876706de0bac4c8827c856b329c628412f8a5604ba155cb1d002a19ba151c3dd14ae0e0c41d41118a4a044214fc00514bd02ce05986948517093c2958597147d0a0e29884ba84ff13bc2b88a95064a0fb20f1c46705c209240d58a7d0b7a281c6028bf3154e0bbc141402589d6119c06781ab058a078c2d5802484f3033c339416582ca1cda13ac41f072a2aa45328bc5151e1cba139c17102de003a138c48116f109b60868109012202ba134cb0f0dad03362cd80cc84cf19dc09a8c630e65098e1e4896a83db09242cb826103da19ca096c085066229a4096423f8b2a1322080ca4902022b4a0fdc2d308ce2eb427481b7007a2a520dcc2490a560ccc2338c7d03560b840e28c0517e607ec54c81b9047e25d42c1425f87ae2aea12ec3830cf9095631986310c1a25dc1aa4245815a211211ec0b90176000c02d8030846f24d444a83bd111d084610887af032a063c437411f823e04845c642318182212441941bb8eda06ec11880bf0f5908c60dd879e845f223c44888130bd62232113c905126a062448f41e183c21622108c87307b21ed2103c869114908160328a2483fb229441c80c10f7107d652680611411066e0cd81f503fa03043da81910f6107f62f887d703221f720fac8ad01821efa0f9c15f0b8e07420f8cbab155627220f7c56511da042c08d8c6683cb02244e741ad86d213fa0bbc319138d059e488835f122d059610086b6828b04dc486413f89d611ac0b784908277146c171896e80f301e413e412f89c632aa096c4e908ce0b1419887ba822b055c38b41118a4e1bc2081c5251891)) (q (ReplayFast.packedGroup 6 0x13a414582dd09020eec5938094808728ec4f882a4807b06343cc4039904220940c5879c806b248447e402b91c63202013cc830e19009605988fe804727fc60b80d0803314b44d28b3f08460e045bf4015803209b2009c025002a1b6c36680130dea0f4c1094015802a00940138035004613cc27e8533029d008e01a802700261bd401186fd07fe155400a870f17ee32fc0be802b00720a2c1d4850a8073009436680230dfa19b4065801508ce138c01380130dea1eec3be8a53064a039c53b8841116e183c2438635116a0e8c29c4035804e165c00a824d15c5009e01287150d9a096c38a8015004a1b3400986f5078a25c4194863309de177c15a402580461bf400a8467004e16f46468a7d09de009438a81e316622fa420c81a2804b009c00a802502de119c12484e30a6e2b2c387871702fa01cc11082610b2e09e2013c01509c6004c011852b0a46009c1258035148225cc4b8863500722a2c3ac40398046148c0428758806b004c37a83c5004e092c00a84e30a561c5401a856d19561b6c23380130dea008c37e83ff12e22c94319863d075217fc30685e708b229bc16080a3058a05e401e813108a6115413d834b1732309c1298038807b092c5a78107018e035c0698a77016e13d4192803d036d00d600a846709c6008c37e80130dea1c144b9804712e1009e00986f5078a009a015c9d900a9009e01180150026009c5f482c1151a1162013c5390c7a179c01386db0d2603145084027802a008c00980270dea1bf41ff85550a5616741238a3f0ca9009e00986f500461bf4382897312e218cc2ff88031839008e00980150a56138c013802b049a10bc4b987050096008c38a86f50dd2102c592840b18ba105c19f87428057012c1d480230e2a154c0098ab90de9009e01187150aa6004c37a804b0dd2102c01383a914fd009e0118715002a012c02a80710d9a009c36d80130dea10441e28718804f008c38a86db002a012c02a80710d9a05bc0b880ef00261bd41e2897104ae18cc27783f70bbe08cc6284023802a138c29580230b2a290420f8c930e1e009c4d182490db6169436640278046165420f8c9300261bd402586e908160ea401386cd0aae2fdc28540278d26012c00a84e30046107c23380130dd2015411f8bc50cda2f340588035198d008e00a804b00aa05ac00986f50dd2102c2918973008601c41d4869300ee29240cf8159004603bc617866d006a170c0df85030ba218d4300853900b20e92011c69300960ea400a805502d61ba4015802700462fa455085390cda18cc01a85ce80ef00540258055008601c434983a9002625cc23384e302d61bd4374840b00ee0014015801d004e008c5f48aa10cda00d45018bed0f0217540e08b05031e1c5c3c14077866a00540258055008601c434983a900261c1437a86e9081614dc5f980770362321c36d820904022c6c114878880ef0054021804b00aa05cc038c4670b7a05bc0b88b2f066a003a02cc2c117d1010e3668557002625cc382801509c61bd402586e908160154295805917d2010c29c863b0c3201c44d2813f02e21b6c24f833f028a110c336841100f501c636685570dd20ea451640598582010e00989730e0a1bd402586e90816010a025c01500b20b4c0254059866207ec00a404b825a072a00ac0130dea1c241e289710c6617fc2f980150dd1011e1c882548027011c374804b0e0a101c00980e302d60164038826b0e1101c6023801301c619b4025870500e205bc09d82d7189e1c3c25b86330c76170430c80770dfa2a8c0498bfb014603d436d4077808e01c40258c4f0e1e12dc31980590dd21c1420385230aaa01dc131833b0bd1024e275852d134a274438a4071808e004c071877d05ae01c42aa86fd17ae03aa038c04707520164374804b152e1c1202cc01301be0164384401380261c2402c80470dd2012c382840701260ea403880470dd2012c382840701260ea45a5871500261c24296824b09c615b428585550dfa0e54547857f042d024e009870909d6094429b80930db6012c29680cf172a14ec366859f0c6616942ef870f042a25b2049c0130e12024c38a84e30fc5024e02380130e120154025870509c6119c30584ef18a2134461a82d702b20c941b5826301aa1bf2009c0130db6011c374804b0e0a101c1e489710c6618ec30c81390c2e111437e8411072a2a3c36685570205012e1e6804b0dfa024c38a83d704e9024e02586fd008e024c02a8bd70a5a032406c84e3132903663f986cc81931b6c4bc825909c6119c2778ba109a61d74208819f02b2003c2d48bc50d99024e02586fd072a1c2400980df0db625c431986310bbe25dc2eb80930e2a2e2c12c8411151e2dcc58f86cc812708fc0d4404b80961c5409b89708097011c37484010aaa14b42ca8393009619b4071897114f218cc26d83a9051e18345208a830229016616b8be8809716541f080470a4625c431a804b0e121ac43ac404b808e1ba4291821b17e1011e29b804b00b2139402380850fc62be4033404780961c240098715008e1c141ea805900961c2429685370db6167c57c8b2d055210e4366404780b214dc272852d1956069c04986fd0a7618c44bb86db0ed210641c186cd16ae094c0234093872a024c1d58a8905390166064804b85ba2fa4025870507aa036433681cb0dfa155402c8b5e81b3) (ReplayFast.packedGroup 6 0x15241b084ad168a060c43081190421010653385a717760ed201ec9a902fa2214440887f101e17ac4414039815a04ea01bc803006720fc0c6884f077a220200cc59b0a52016c00c802180aa05d200cc04100b6166c019845b08be01ec09c8b430a5200642a28809004200dc108806700d2015403d8287052618b45138ab5015a042406d80390eea01ec01380e7040e03ec0be825b078e1c9201cc77510ca062c3d640378b3600e403440218b3600cc22f8389168600a401080d30f9a060a010c07b0082166c019845f027214a41088a5d03aa00840dd40198082016c00c859b0066117c1c4807b02722d0c01485290a9225fc28b804d076a0b6401c8211006e0a1c038804e8073034c14f8182806f1e9401b8039007a1e5c0c9881a807b066401e404d8b3604e401482e50375010602d859b0066116c208845f071204e45a180290a5200b40bd8ca9133a0c5c0898a4300aa1d54026804080b7166c019845f0712016c2f08085933a123a02dc59b00663224094813900b61df456681ba80b713045ba40198b3600cc22f8389000e00c409c8019058e2ee40dd4019800e166c019845f071200c402d831f00d2201400c8bb880d3166c09c81ba80cf166c019845f0712116c03d84250126046202dc59b0066117c09c805b05fe0bcc005800705722cdc0dd40338b3601ec0198295098215242718ba68067019c019405b9686166c02d4067828e01ec14c859b02722d0c654829f0c56060c108405b822a0bc41c08a9e80a706140328c528067166c29480550065014641a81891065010641889a9163a05f407140338282051c03d82990b3604e45a1802900a605d4019859b00f604e45a183bb008217840f880ce806705d4019883100a226a458e817d01c6030443c40418b3601ec09c8b430776044c55485e10e0610d40678065030900ce0a7806f107a20d41e381bd0d1100a62cd8b93005204dc09c804101ea00cc2f083bb018a295c208813b009b2da457989b6806700a4062804100f6166c014813903760a240fe814905322e4c09b80cf02be03d45a1806701ae060c06a8005009a00ca020c59b00522e4c02080ad010a31842b5825c80833094014c59b0a5200a40208069049e2cb40a24041805205ec0728c6f0e0a0f2c2cd8041013a02cc02d8127006203cc0028b450306168c33540b381ca00a4020817b016a2d5418880b306da2c5421640b5845a3034219836106da03b204ec1210fa10106014817b01ca093c085810d02361ff403f80b306c22d5406e402980f60394637859b0a5200a406f81ba80531c141e580e51726166c01489a7133e10ac020817502321bb4023cb4503e1010605a8047015900a601484e9016a2f2c11c80ac8053166c2948041165a00a2020cab7015900a638280e518de04042978b9302ea0f2c2cd8529130a0104159802910520d1404e89d501f5039664b80e482032e4c0808683169a1a5a080cb9302ea0f2c0808775004e05b45a686c882032e4c03d82990c9e1bb40af803281cb039408087050b3614a403580ad027e25ea0a7c7d302da2c7209fc07b07960a0414a8b8d1156105c3e18af70ce103962cd852901ca093c596813f02f605140868a2f12c1051608381030bb504fe5c987050796039405a8175049e008c2cd804b01f62d14069404b80f61c141e58299009617ec37040e580f61c141e58b9301ca27fc056829f0c4e31dc034813f0532052c0bf86ec827f0f2c3ba8b69026a21b2072c7050796166c09f817b047a051445585fb082614bc5f2866501ca03ca0a2c07b0e0a0f2c14c814b009628d40a885fb1672089a09fc70507962e4c0a28abb027d05164f880b901762e34004877d00c217ec0bf879a827f02b438283cb0376012c2fd88aa8277200c4184139947631bc22d4137818a05d2099c15f0b8e074a097c3c707961d7a096c5290a5e078208ac371149612fc31b4107815a05ec506826c820705ec5068a011426042207dc9ef0f7903d61278023028e290c0bd81ba81df224c0b5818910220742075c59b168903a6430817481cf31b43d8819513de030c432829910f5038e25a819c814313ac1268515047a075c4d682a5059227940504069815a006c03440df852a25ea067c1bb0532033a06cc17d0e1d035e0c381611756321206ac68304b61a5a067c0cf0dd9034e5d58772819b17dc5d580cc81a300343e5897e80f7166c4cb807b09821c2203dc0d111d2166c2a6816700f62ddc6358875049a03da068c8e90e1d01ee5d585c70541019e068806700f62c0414a821e80cf034412f80570986034c2b4856b04a232ac03340d181a21a7a069c22505562162068c0d100ae130c10e40d18a521a7a067c2310f5e08c43da40cb845e224a064c0c90196231c0cb88cc819706340c488ce8193230445f81911189031e01889df16aa089204ac095077503162608b01110e28d45a182a2816f2ddc0f940b386222df2058c0130e25024e14d897c810b0084590407d88e603a203dc3dd0c8500664cd85d918de2b042948147049e151418b81bb014e02a45d9807b0a3e0e5404287fb021201c403e826f00320682042c99b0bb20d9c0a3824f0b3a1c2c21a815d13f20aec429407b828e167440483b280ef168428489fa8093012413e40718bb232ac0ea8ca280b30f6c3894055849a2e52025c64305122e32023c48d18ee))) (q (q (ReplayFast.packedGroup 6 0xf40068017003e015c00985970f1e01540ba8024803f003401e84c2802f0894006c03d0b2e001c297811f001a098417481f10b160a344858547005201fc0ba85f6801b00fc27d811f0a5e001c01e859715560a344858ba500fe005c14a85470bee13ec08f84f914ea05d40068b7909ce007c0918219025a0c7200bc11f007e242c0a1807f09f62e94297828d155613e453a8007007a165c4d8830d024a0f6c05683b700e605d45bc824d09ce01e462b82a1099a161c4458bdd031e005a01fc00713922b4401e82891362165c18c828503e214a45ca8175076d00f666584e30a560a4423384e30a5600f42608b8d0a5e056c1cd864a807b004c3bc8cbf044a059a01dcb67012d00e651b85be806f13041698b850a2a153a019c10f0b5900a6130802915960122017c95909322512014c261049e165c0f681ab17021e9c01f8243024e242a011c3dd000d00863a4886a803f287c0ed401981ee1ada008c929126e09dc46940078b362d14003400f82ae322a003c00f003e00cc00f800716aa0c1418b831103e20064007812f047a05ec011807b003e001c008828900fe04f448589c88023093c0bd810c800f01ec00f817b00420a6450587f9003e00840408031000e0064007812f06c2282c0f589ad047a05ec014859b005e22ac00882ff062e00dc01c40118b3601ec0148019001e007c0bd823d025e00840f58a0b01020d840188007005e004414c803d06d60bc44538a29036a200c037885b10ba00ea01ec59b00f600a400c800f003e05ec11e812f004207ac505808106c200c4003802f0532010a017c11515ca008e01e883c80430064007812f003e08f40bd80290b36008c4f5803106c2267400280070306010408a8ae5005e0064007801f025e008c01080310082166c382842b08220444002899d13d605ec07e8529049e1fe44c28aa102620a9c26d806503ce06cc40f80ff0abd010600c801f047a003c0978023006200140c1899d044e00840bd88790e0a105c0778026805f21e401e80508047006400f800f025e05ec2cd805d00be020c017807f181a0bac0c2802300821fe402384c10a92028450d8c50808f0064007812f003e08f40bd8029001a1f2c1788043807a21743824041815a02bc5bc857d098217ec4b3891f032224d2011c01f001e008c019c84b020d008e02e81850032003c0978c0d044e007c03f823d02f6008c17c831110f200cc3fc8802804701740c28019001e04bc6068227003e01fc041805f00460dac17882b90085008e00c800f025e089c00f823d02f621e406581890e0a232c21f891c80430d84042401f803e130400786f50e121c3c00c800f025e00a400f84b108c6180c374401f801e0064014807b0b36007c01180d10bee0a4c010804115c20d9418f85cb0562033a021c3f50bf501062cd807b00520064007801f004603442fb829300420c8419182af05ca033a011c04f030a1ecc190401f8046007c5ba402389d62ef2010c0190052166c05d804300c62b844d5401f801e2ddc3be80b9159a0132007c59b003e003c1dd80a900f601040a882990042093c0118029003203ac108804f06360612020c59b168a007c00783bb0152093c62f81290b360ecc01080230032034c4308265020601043ba400f801e01ec02384a10b36057c2a28b45058e05840c1818502c601946528ace808f01ec00783110042007c12780230032166c2948211193e0a64241877500aa010652283cb01f5003e010801f049e01ec2cd854917c2146428a8531174e0ed42d3800f02f60d845058a0d058e2e742fa80d30c22031c11d8168801f006400f80210b3615242988be1076a029c2d38b55058e003c02080cd01f204f451e822d0095010600f859b17c2169c1278549174e145428c8021003200a402d8089071628a430881c702d1003e00f859b049e15245d385310a2a146401089ab0642019402f800f009e05a459985f68043007c127859b01d200841d98489090e2e9c2a4402181d2007c2cd85170a92121464f401f803e166c2948041008e121c0104047803e01042cd8be1008e0ed2026c07b03760a640cd4047853e18ac31384891779010600f81290c560eea00fc01f077627fc020806b008e006438285fb079622aa00fc04700320104035859b003e013402d87050bf60f2c3cd405b968a171a026c01f00f6166c047804d00b615145a280190a5231540c28829029606ea02dc59b0a922f842988183053e0ed2027c0530a6212942a4404d811e084400fc047008201ac00c859b047a0be41858311003e0d845a2815100ba02040c2804d009e027c2fd8197046d013e00c8704809b0324020801910f21c1421e808c808f010403d859b16aa14bc5c68b91024a0a1c2508211062201ec0208b8d050e166c297812516aa2e4425082110776006c04a404180f600642cd852900820e5421589a7008e0a1c4e4805514a9011e00c8041072a2c8c215859b0a2e152402689dd02fe011c14f83ba809b006402083950856166c28b8549134e0e64294804f00aa0132027cc6f008e08444f583ba808f31bc2cd8311008e0842026c1751446121c1dd404180f6010463780190b36169c1da80ab053e0134430877d009e0ed45a28183042227ac0bb8b551819013e43083fb0a520a1c52e84c50c5a272451e404d876a0a7c1d98c6f0032166c4cf842b134e) (ReplayFast.packedGroup 6 0x5c01180ab12520dac03584d0802f003c03e40118046003c012807d0022029c258800d02ea005c02580f711de0134010802d0185008655f861d12ee2e2c0104017813a104422b40118052005c007807d008a003401b8011064a192a022c017008a003c0ba807d004a02ac02580f711fa23bc02d80db009a0614473404b81a62d040474017801e01f4029801705e2275c0e68305076d005e1b98371015603041b5800f002e00343254017802a003c0128175002e02cc5228259087624ea022c00f02ea005421d8a45077a23da01ac073015600d444b400f801e01cc01180d8806b05f405a400f806a057c022805901260324025800f0d0101660c18aab0f45011606580cd145500d60af80b70126032402585630aca16cc02c4025804a02ac01185c700e605f43bd4025804602ac3bd8167004a31a44454025804a060c0fc80ab0f460352012c18502cd0046055802500222b943d98981129627a4041808700690046055802300220094022802900ea0d64032806700e2036c4a6836d086604ac451407192b6252c26284cb099a1e52033c0ab0046019c039805b12b6252c2668aa7124a24ec0aa8117117a083c44f40678156019c02d81f912b5019e011818480cb02ac00a802300220094032806700e6061402d81f71275019e24d83cb0edd019601180ab00ca020412c877a80cb00a40328067093601cc01180d70309019e05588db11aa0db4219812b10cd019600a84410e090116495893106da10cc095888a804b00441de80148023005400880290f662604012894113d2020c04380710fc9009601183250f6602ac0d68025013e015c2b1811c804b0c5c3f280d100ed004600a80ab0022110421d802511a50046494807501561dc402281ff0022234c032835b0836264a032c0ab004b251405482a6802324a402281ff00ea02ac0988011004a00cc4a2402586b616bc1bd4015802a008e03f80a4802b02ac00a8953181a016c04680db0042009454a8023030e1d94576801d16c900960558c0d06da019c1f4402389aa13642b18515009500560558023002a1dea011c02512aa008c05584a105d602b43b2899d15d9008e20880650f82008c5d5874e804700944aa80ab001a008c27380ab030e0374025851509a503762b28187004604cc573805880cb014c0b34025804a01944ab8495092e250c629807280cb12c404f856301562aac0358c4a804b01940668185004a24ba03cc0790edd036e02d8ab280ab25242b88936800f001c02a4079800e01e2034c00700d10136003804c8077001c01d40b1800e1b6201bc0370161035e003896881ab001c19e40d3800e0592068c0071825033e00381f4819b001c10240cb800e283a064c2830161031e00381ee818b07c405840c3800e188a060c007146d02fe42f80b0816b001c11540b3800e09a2056c00718c902ae32180b08153001c59a40a78aa202c2052c999016102861ee80b0813f265c058409d8b3202c204bc543016102562a080b0812714c4058408f800e1cda046c0070419022600386dc8103001c39d407f897e02c203ec007041101ee2a580b080af153c058404b8a9a02c2022c0070e65010e00386be807f0944021810d007e01140e74047800e30440584039800e2032019c007007100b6058859908be054c22b4029805200b43f440299136001c019817b0052235c320820f020a015c33b402d800e011c46b803312d207d4016892c808f02f4023402d805a2f740ca89dd11f100ce05883dd129e00cc023c85713fe226a019c0bf0182235c3f480299462226a013c007043d008e0038175004e0cf410488f08043001c36d401f800e200c03d4015882e1dba006c4c10161000660a8000800f0234374801f008e02c4011870500fa03f404680070b36007c297800d024a02241c7801500420b0418682f50f8e129c2fe81f101b2181c432843f138100860588693005205d43848a93058621da00ac0b1003e14bc2cd8125011a008c003807f002a0bec18387b3130200cc2538029030a05d43d440158162007c046800d0b3614bc092808f049e01f400a80b1000e0234006859b0a5e049403f8021009602043138b7480ff12c4189807e809702c4025852f0b360494046800d00fa0c740108bb9109602042c4871f0cad012e058859b0a5e0494046800d00fa001c18783070b960ec4010401f80fa1bd4058804b0b36024c271801e812702c41c780230e0a001c1e187150e12105c4e285f2811f02c4011870500fa02b44018c3d0cd902360588c97009701f437a866d0162008c0258704811301f437a4085816207c406c8072809704d4025408180fa258a03fc0b11136151c454407d81620f6c003407b829a099c1224055816212c438289b10db6015438a4079816226c43bd80550e7501de4a180718186234a037c7e111ea0654493406b80fa1f22034c4b50d5d019e400805b80c2273202ccbb502ae1a0202bc82b117203c442b40558796105c12c80768053119c01440518afa1bf2027c15f03062eac2e4404d8d76080439d404b814a2c1c1e385b880931274251803c803f007c4c24047803e30fa021c01f1311010600f8c1a807f007c2b6403d803e1482009c01300b100d64a987ed0186236a014c4c109c6122a012c19100e5007e29480b0802f00d4480400d8b2e003429984f30b160a2458580b0801b)) (q (ReplayFast.packedGroup 4 0x1840048181000a032c0ee4005847a0006000800f000e01fc45040018022003c38280010102005c0b38b4d009e010a000c00d00260064379800f00021c1400280148033003c00080190e0a003400980fd07a218542ff8af501460fc444f8085007100660078705082e005600a8017816202240628072802b0044042871102ce026c02786ce800b05f412c801500e50006008800f02f600040638005019e00fc03e4005801a0c6400b8005030600740e64017801a003c01883190606017402f8047030a13fc01580788003003418a802902f60c3c008800f003628340098319006202bc5dc804700be3034045809100a217d40708000802300340098010802b2eac2e38b7700dd004600f800f814200360078015014e00340ba8011062e005c01183b718d21eda00ac0ab002e004400780150042003417e831702ea006447b83bd0f6e01b447e401995260062010c01500460044055809f00ae159428c802105ce0ef40128073005a0d9c019822d09c204ac01a402d802e008c007802f009a24c2012c01500420ef401180ab030a31a402d889e8043015c28c809f0aca158c011800f004a02ac010804d005a06140c18bab00a62aac502805b0e7e01544af8069128d00b60108073005a06444a3402d802e004417f81dc8043015c28a809f0ac6) (q (ReplayFast.packedGroup 2 0x264001800500920602002c001017602e4001800d0002305c04c8097007a00140658271076d000e00080b90132003460b8007012a00f423680010172002c00180090176018400680bf000e159401d809513e2018c04c8a3b13fe00140c084ff008200ac05a87e110aa02f44684007800202ec05c807b0126) (ReplayFast.packedGroup 0 0x138001182e02ec05c80610012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18129 : (runProg 6 (evenMask 217) (s18129,get4 s18129 0) p18129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h56 h64 h76 h84 h90 h91 h100 h107 h110 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18129 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6894,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u20 Z1193 20),(R u62 Z2356 62),Z3710⟩,⟨⟨(R u71 Z366 71),(R Z7220 u11 11),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1633,Z2590,Z5030⟩,⟨⟨Z692,(R Z7530 u28 28),Z692,Z692⟩,(R u100 Z1852 100),(R u57 Z2942 57),(R (R Z5397 u26 26) u90 90)⟩,⟨(R (R Z966 u67 67) u84 84),(R u100 Z2061 100),Z3254,Z5955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6957,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2431,Z3780⟩,⟨⟨Z436,(R (R Z7255 u11 11) u28 28),Z436,Z436⟩,Z1654,Z2646,Z5246⟩,⟨⟨(R u71 Z740 71),Z7639,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1869 100),(R (R u121 Z2964 121) u125 125),(R (R Z5539 u56 56) u120 120)⟩,⟨(R Z1044 u5 5),Z2141,Z3333,Z6732⟩⟩,⟨⟨⟨Z288,Z7055,Z288,Z288⟩,(R Z1496 u125 125),Z2472,Z3868⟩,⟨⟨(R u12 Z561 12),Z7400,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1712,(R u100 Z2706 100),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨Z794,(R Z7748 u28 28),Z794,Z794⟩,Z1937,Z3103,Z5709⟩,⟨(R Z1102 u30 30),(R (R u43 (R Z2212 u11 11) 43) u59 59),Z3452,(R Z6769 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7184 u11 11),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1583,Z2507,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R Z646 u69 69),Z7484,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1757,(R u62 Z2792 62),(R (R Z5365 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),Z7792,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1997 7),(R u126 Z3200 126),Z5772⟩,⟨(R u7 Z1143 7),Z2295,Z3613,(R Z6839 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6899,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1230 u84 84) u120 120),(R u62 Z2364 62),Z3719⟩,⟨⟨(R u71 Z370 71),(R Z7234 u11 11),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1638,Z2605,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R Z702 u110 110),Z7584,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u100 Z1856 100),(R u57 Z2947 57),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z971 20),(R u100 Z2074 100),(R Z3258 u125 125),(R Z6495 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6988,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2443,Z3824⟩,⟨⟨Z484,(R Z7285 u11 11),Z484,Z484⟩,Z1658,Z2661,Z5269⟩,⟨⟨(R u71 Z748 71),(R Z7690 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1894 u5 5) u53 53),(R u126 (R u121 Z2992 121) 126),Z5571⟩,⟨(R u117 Z1056 117),Z2162,Z3373,Z6746⟩⟩,⟨⟨⟨Z292,Z7084,Z292,Z292⟩,(R u126 Z1535 126),Z2485,Z3877⟩,⟨⟨Z603,(R Z7413 u28 28),Z603,Z603⟩,(R u100 Z1741 100),(R u117 Z2755 117),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨Z804,(R Z7753 u28 28),Z804,Z804⟩,Z1966,Z3118,Z5716⟩,⟨Z1107,(R u43 Z2248 43),Z3517,Z6793⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7193 u11 11),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1595,(R u121 Z2541 121),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z651 u69 69),Z7497,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1788 u3 3) u36 36),(R u126 Z2815 126),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z859,Z7851,Z859,Z859⟩,(R u71 Z2013 71),(R u126 Z3206 126),Z5822⟩,⟨(R u71 Z1158 71),Z2319,Z3620,(R Z6843 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6905 u11 11),Z35,Z35⟩,Z1235,Z2401,Z3739⟩,⟨⟨(R u65 Z418 65),(R Z7243 u11 11),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1642,Z2611,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z7590 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1860 100),(R u121 Z2952 121),(R (R Z5411 u26 26) u90 90)⟩,⟨(R u20 Z977 20),(R u57 Z2089 57),(R Z3263 u125 125),(R Z6563 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z7039 u11 11),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R Z1470 u30 30),Z2451,Z3858⟩,⟨⟨(R Z491 u90 90),(R Z7310 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1692 65),Z2666,Z5285⟩,⟨⟨Z758,(R Z7694 u28 28),Z758,Z758⟩,(R u117 Z1905 117),(R u121 Z3046 121),(R (R Z5629 u56 56) u120 120)⟩,⟨(R u117 Z1067 117),Z2177,Z3384,(R Z6751 u11 11)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7105,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u126 Z1546 126),Z2498,Z3882⟩,⟨⟨Z626,(R Z7444 u28 28),Z626,Z626⟩,(R u100 Z1749 100),(R (R u117 Z2766 117) u125 125),(R (R Z5342 u26 26) u90 90)⟩,⟨⟨(R Z810 u76 76),(R Z7761 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z1975 u110 110),Z3123,Z5731⟩,⟨Z1123,(R u12 Z2255 12),Z3530,Z6804⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7203 u11 11),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1604 u91 91),(R u121 Z2548 121),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z657,Z7518,Z657,Z657⟩,(R (R Z1817 u67 67) u107 107),(R Z2851 u53 53),(R (R Z5376 u26 26) u90 90)⟩,⟨Z909,(R u71 Z2021 71),Z3231,(R (R Z5851 u56 56) u120 120)⟩,⟨(R u71 Z1167 71),Z2334,Z3663,Z6878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6942,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1282 u90 90) u91 91),(R u43 Z2413 43),Z3762⟩,⟨⟨(R u65 Z427 65),(R (R Z7251 u11 11) u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1649,Z2623,Z5222⟩,⟨⟨(R u7 Z720 7),(R Z7595 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1864 100),(R u121 Z2957 121),Z5514⟩,⟨(R u20 Z986 20),(R u121 Z2119 121),(R u126 Z3302 126),Z6718⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7044 u11 11),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1485,Z2458,Z3862⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7357 u28 28),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R u65 Z1700 65),(R u20 Z2681 20),Z5302⟩,⟨⟨(R u12 Z777 12),(R Z7737 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,Z1924,(R (R Z3092 u59 59) u64 64),Z5642⟩,⟨Z1079,(R Z2187 u110 110),Z3439,(R Z6755 u11 11)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7135 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u27 Z1560 27),(R Z2502 u110 110),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z632,(R Z7449 u28 28),Z632,Z632⟩,(R u100 Z1753 100),(R (R u117 Z2771 117) u125 125),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z7766 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),(R u62 Z3181 62),(R (R Z5744 u56 56) u120 120)⟩,⟨Z1127,Z2280,Z3575,Z6816⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7211 u11 11),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2566,Z5006⟩,⟨⟨Z679,(R Z7526 u28 28),Z679,Z679⟩,(R u100 Z1848 100),(R u117 Z2865 117),(R (R Z5381 u26 26) u90 90)⟩,⟨(R Z915 u90 90),(R Z2052 u36 36),Z3242,(R (R Z5866 u56 56) u120 120)⟩,⟨(R u71 Z1174 71),(R (R Z2345 u110 110) u125 125),Z3692,Z6888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R u62 Z2358 62),Z3713⟩,⟨⟨(R u71 Z367 71),(R Z7222 u11 11),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1634,Z2598,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z695,Z7558,Z695,Z695⟩,(R u100 Z1853 100),(R u57 Z2943 57),(R (R Z5398 u26 26) u90 90)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u100 Z2067 100),Z3255,Z6051⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6961 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1443 u76 76) u90 90) u91 91),Z2435,Z3782⟩,⟨⟨Z440,(R (R Z7256 u11 11) u28 28),Z440,Z440⟩,Z1655,Z2648,Z5262⟩,⟨⟨(R u71 Z742 71),(R Z7648 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1870 100),(R u62 (R u57 Z2966 57) 62),Z5544⟩,⟨(R (R Z1047 u5 5) u53 53),Z2151,Z3337,Z6735⟩⟩,⟨⟨⟨Z289,Z7064,Z289,Z289⟩,(R Z1497 u125 125),(R Z2475 u64 64),Z3874⟩,⟨⟨(R u12 Z564 12),Z7408,(R u12 Z564 12),(R u12 Z564 12)⟩,Z1729,(R (R Z2714 u84 84) u120 120),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z798,(R Z7750 u28 28),Z798,Z798⟩,Z1954,Z3105,Z5710⟩,⟨Z1103,Z2242,Z3458,Z6779⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7188 u11 11),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1588,(R u57 Z2509 57),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),Z7486,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1758,(R u126 (R u117 Z2803 117) 126),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z7844,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2007 71),(R u126 Z3201 126),Z5773⟩,⟨(R u7 Z1146 7),Z2310,Z3614,(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6900,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1231 u84 84) u120 120),(R u62 Z2365 62),Z3722⟩,⟨⟨Z387,(R (R Z7238 u11 11) u28 28),Z387,Z387⟩,Z1639,Z2607,(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R Z703 u110 110),Z7586,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u100 Z1857 100),(R (R u57 Z2948 57) u59 59),(R (R Z5406 u26 26) u90 90)⟩,⟨(R u20 Z973 20),(R Z2080 u120 120),(R Z3259 u125 125),(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6996 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1447,(R Z2448 u107 107),Z3830⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7287 u11 11),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u1 Z1663 1),Z2662,Z5270⟩,⟨⟨(R u71 Z749 71),(R Z7691 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1899,(R u126 (R u121 Z2996 121) 126),(R (R Z5574 u56 56) u120 120)⟩,⟨(R u117 Z1058 117),Z2164,Z3376,(R Z6748 u11 11)⟩⟩,⟨⟨⟨Z293,Z7096,Z293,Z293⟩,(R u126 Z1536 126),Z2486,Z3878⟩,⟨⟨Z609,Z7419,Z609,Z609⟩,Z1743,(R u117 Z2757 117),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R Z806 u76 76),(R Z7756 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R Z1971 u110 110),Z3119,Z5725⟩,⟨Z1108,(R u43 (R u12 Z2249 12) 43),Z3519,Z6795⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7197 u11 11),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1600 u91 91),(R u121 Z2542 121),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z652,Z7499,Z652,Z652⟩,(R u100 Z1792 100),(R u126 Z2816 126),(R (R Z5372 u26 26) u90 90)⟩,⟨Z864,(R u71 Z2016 71),(R u126 Z3208 126),(R (R Z5835 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),Z2320,Z3633,(R Z6844 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6906 u11 11),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u43 Z2402 43),Z3756⟩,⟨⟨(R u65 Z421 65),(R Z7244 u11 11),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1643,Z2612,(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z7592 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1861 100),(R u121 Z2953 121),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z980 20),(R u57 (R u43 Z2095 43) 57),(R u126 Z3291 126),Z6694⟩⟩,⟨⟨⟨Z247,(R Z7040 u11 11),Z247,Z247⟩,(R Z1471 u30 30),(R Z2452 u107 107),Z3859⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7322 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u65 Z1694 65),Z2668,Z5292⟩,⟨⟨(R u12 Z770 12),(R Z7695 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u117 Z1911 117),(R u121 Z3055 121),(R (R Z5635 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),(R Z2183 u110 110),Z3385,(R Z6752 u11 11)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7126,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1553,Z2499,Z3883⟩,⟨⟨Z628,(R Z7446 u28 28),Z628,Z628⟩,(R u100 Z1750 100),(R (R u117 Z2767 117) u125 125),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z7763 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1976 u110 110),(R u62 (R u57 Z3125 57) 62),Z5736⟩,⟨Z1124,(R u12 Z2258 12),Z3531,Z6807⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7204 u11 11),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1605 u91 91),(R u121 (R u117 Z2550 117) 121),Z4973⟩,⟨⟨Z663,Z7520,Z663,Z663⟩,(R u100 Z1845 100),(R u117 Z2862 117),(R (R Z5377 u26 26) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2022 71),(R (R Z3232 u59 59) u64 64),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u71 Z1169 71),Z2336,Z3670,(R Z6884 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6946,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u43 Z2420 43),Z3763⟩,⟨⟨(R u65 Z428 65),(R (R Z7252 u11 11) u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1650,Z2632,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u71 Z733 71),(R Z7596 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1866 100),(R u121 Z2961 121),Z5515⟩,⟨(R u20 Z989 20),(R u121 Z2126 121),(R u126 Z3303 126),(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7048 u11 11),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1487,Z2459,Z3863⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z7358 u28 28),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R u65 Z1701 65),Z2694,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨Z782,(R Z7738 u28 28),Z782,Z782⟩,Z1927,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z5644 u56 56) u120 120)⟩,⟨Z1082,(R Z2188 u110 110),Z3441,(R Z6759 u11 11)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7163,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u27 Z1566 27),(R Z2503 u110 110),Z4936⟩,⟨⟨Z635,(R Z7450 u28 28),Z635,Z635⟩,(R u100 Z1754 100),Z2772,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7767 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),(R u62 Z3182 62),Z5761⟩,⟨Z1128,(R u100 Z2282 100),Z3579,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7216 u11 11),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2581,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z680,(R Z7527 u28 28),Z680,Z680⟩,(R u100 Z1849 100),(R u117 Z2866 117),(R (R Z5390 u26 26) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2055 u36 36) u56 56),Z3245,(R (R Z5867 u56 56) u120 120)⟩,⟨(R u71 Z1175 71),(R (R Z2346 u110 110) u125 125),Z3696,Z6890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1210,(R u62 Z2360 62),Z3715⟩,⟨⟨(R u71 Z368 71),(R Z7223 u11 11),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1635,Z2599,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R Z700 u110 110),Z7561,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u100 Z1854 100),(R u57 Z2945 57),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u100 Z2069 100),Z3256,(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6969,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2437,Z3820⟩,⟨⟨(R u12 Z453 12),(R Z7261 u11 11),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1656,Z2649,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z7649 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1871,(R u62 (R u57 Z2970 57) 62),Z5546⟩,⟨(R (R Z1049 u5 5) u53 53),Z2157,Z3339,Z6737⟩⟩,⟨⟨⟨Z290,(R Z7072 u28 28),Z290,Z290⟩,(R Z1498 u125 125),(R Z2477 u64 64),Z3875⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z7409,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,(R Z1734 u36 36),(R u117 Z2748 117),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z799,(R Z7751 u28 28),Z799,Z799⟩,Z1956,Z3106,Z5711⟩,⟨Z1105,(R u43 Z2245 43),Z3472,Z6780⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7189 u11 11),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1589,(R u121 Z2535 121),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z649 u69 69),Z7490,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1763,(R u126 (R u117 Z2806 117) 126),(R (R Z5367 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z7846,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2010 71),(R u126 Z3203 126),(R (R Z5820 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),Z2316,Z3616,(R Z6841 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6903 u11 11),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1233 u84 84) u120 120),(R u62 Z2367 62),Z3735⟩,⟨⟨(R u1 Z392 1),(R Z7240 u11 11),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1640,Z2608,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z704 u110 110),(R Z7588 u28 28),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u100 Z1858 100),(R u121 Z2949 121),(R (R Z5407 u26 26) u90 90)⟩,⟨(R u20 Z974 20),Z2083,(R Z3260 u125 125),(R Z6555 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z6999 u28 28),Z141,Z141⟩,Z1461,(R Z2449 u107 107),Z3835⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7288 u11 11),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u1 Z1672 1),Z2664,Z5271⟩,⟨⟨(R u71 Z751 71),(R Z7692 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u117 Z1900 117),(R u126 (R u121 Z2997 121) 126),Z5576⟩,⟨(R u117 Z1062 117),Z2166,Z3380,(R Z6749 u11 11)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7097 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u126 Z1541 126),Z2487,Z3880⟩,⟨⟨(R Z621 u5 5),Z7421,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1744,(R u117 Z2761 117),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z807 u76 76),(R Z7758 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R Z1972 u110 110),Z3120,Z5726⟩,⟨Z1115,(R u43 (R u12 Z2252 12) 43),Z3522,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7198 u11 11),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1601 u91 91),(R u121 (R u117 Z2544 117) 121),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z653,Z7508,Z653,Z653⟩,(R u100 Z1794 100),(R u126 Z2818 126),(R (R Z5374 u26 26) u90 90)⟩,⟨(R u20 Z877 20),(R u71 Z2018 71),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5836 u56 56) u120 120)⟩,⟨(R u71 Z1163 71),Z2321,Z3641,(R Z6845 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6907 u11 11) u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),Z2404,Z3759⟩,⟨⟨(R u65 Z422 65),(R Z7245 u11 11),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1644,Z2619,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z7593 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1862 100),(R u121 Z2955 121),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z982 20),(R u121 Z2115 121),(R u126 Z3293 126),Z6713⟩⟩,⟨⟨⟨Z267,(R Z7042 u11 11),Z267,Z267⟩,Z1479,(R Z2453 u107 107),Z3860⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z7324,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,(R u65 Z1695 65),(R u20 Z2670 20),Z5296⟩,⟨⟨(R u12 Z771 12),Z7727,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u117 Z1914 117),(R (R Z3069 u91 91) u107 107),Z5637⟩,⟨Z1076,(R Z2185 u110 110),Z3388,(R Z6753 u11 11)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7128 u28 28),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u27 Z1554 27),Z2500,Z3885⟩,⟨⟨Z629,(R Z7447 u28 28),Z629,Z629⟩,(R u100 Z1751 100),(R (R u117 Z2769 117) u125 125),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z7764 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,(R u62 (R u57 Z3130 57) 62),(R (R Z5740 u56 56) u120 120)⟩,⟨Z1125,(R u12 Z2261 12),Z3534,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z7205 u11 11) u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1606,(R u121 (R u117 Z2551 117) 121),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R Z675 u30 30),(R Z7522 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u100 Z1846 100),(R u117 Z2863 117),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2023 71),(R (R Z3233 u59 59) u64 64),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u71 Z1171 71),(R (R Z2342 u110 110) u125 125),Z3689,Z6886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6949 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2429,Z3775⟩,⟨⟨(R u65 Z430 65),(R (R Z7253 u11 11) u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1652,Z2643,Z5234⟩,⟨⟨(R u71 Z736 71),Z7623,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1867 100),(R u121 Z2962 121),Z5516⟩,⟨(R (R u20 Z994 20) u28 28),(R u121 Z2128 121),(R u126 Z3306 126),Z6729⟩⟩,⟨⟨⟨Z286,(R Z7049 u11 11),Z286,Z286⟩,Z1490,Z2461,Z3864⟩,⟨⟨(R u12 Z557 12),(R Z7359 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u65 Z1703 65),(R u100 Z2695 100),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨Z787,(R Z7739 u28 28),Z787,Z787⟩,Z1928,(R (R (R Z3094 u28 28) u59 59) u64 64),Z5646⟩,⟨Z1088,(R u43 Z2194 43),Z3446,(R Z6760 u11 11)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7167,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1581,(R Z2504 u110 110),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z641,(R Z7451 u28 28),Z641,Z641⟩,Z1755,(R u62 Z2789 62),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z7768 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1990 7),(R u62 Z3191 62),Z5767⟩,⟨(R u7 Z1132 7),(R u100 Z2285 100),Z3589,Z6835⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z7217 u11 11) u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1630 u30 30) u64 64),Z2582,Z5015⟩,⟨⟨Z683,(R Z7528 u28 28),Z683,Z683⟩,(R u100 Z1850 100),Z2869,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u100 Z2057 100),Z3246,(R (R Z5872 u56 56) u120 120)⟩,⟨Z1182,(R u62 Z2351 62),Z3707,Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1222,(R u62 Z2362 62),Z3716⟩,⟨⟨(R u71 Z369 71),(R Z7227 u11 11),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1637,Z2602,(R (R Z5197 u26 26) u90 90)⟩,⟨⟨(R Z701 u110 110),(R Z7578 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u100 Z1855 100),(R u57 Z2946 57),(R (R Z5402 u26 26) u90 90)⟩,⟨(R (R Z969 u67 67) u91 91),Z2071,Z3257,(R Z6311 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6978,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1445 u76 76) u84 84) u91 91),Z2441,Z3823⟩,⟨⟨Z473,(R Z7279 u11 11),Z473,Z473⟩,Z1657,Z2660,Z5267⟩,⟨⟨(R u71 Z746 71),(R Z7688 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1893 u5 5),(R u62 (R u57 Z2971 57) 62),Z5565⟩,⟨(R u117 Z1053 117),Z2159,Z3372,(R Z6738 u28 28)⟩⟩,⟨⟨⟨Z291,Z7078,Z291,Z291⟩,(R u126 Z1530 126),(R Z2480 u64 64),Z3876⟩,⟨⟨Z599,Z7412,Z599,Z599⟩,(R u100 Z1740 100),(R u117 Z2749 117),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨Z800,(R Z7752 u28 28),Z800,Z800⟩,Z1957,Z3117,(R (R Z5714 u56 56) u120 120)⟩,⟨Z1106,(R u43 (R u12 Z2246 12) 43),Z3509,Z6791⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7192 u11 11) u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1594,(R u121 (R u117 Z2538 117) 121),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z650 u69 69),(R Z7491 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1765,(R u126 (R u117 Z2807 117) 126),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z7849,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2012 71),(R u126 Z3204 126),Z5821⟩,⟨(R u7 Z1149 7),Z2318,Z3619,(R Z6842 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6904 u11 11),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1234 u84 84) u120 120),(R u62 Z2368 62),Z3737⟩,⟨⟨(R u65 Z415 65),(R Z7241 u11 11),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1641,Z2610,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨Z705,(R Z7589 u28 28),Z705,Z705⟩,(R u100 Z1859 100),(R u121 Z2951 121),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z976 20),(R u57 (R u43 Z2086 43) 57),(R Z3261 u125 125),(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z7038 u11 11),(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1469 u30 30),(R Z2450 u107 107),Z3854⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z7303,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u65 Z1689 65),Z2665,Z5275⟩,⟨⟨Z754,(R Z7693 u28 28),Z754,Z754⟩,(R u117 Z1903 117),(R u121 Z3045 121),Z5580⟩,⟨(R u117 Z1064 117),Z2171,Z3382,(R Z6750 u11 11)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7103,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u126 Z1542 126),Z2490,Z3881⟩,⟨⟨(R Z623 u5 5),Z7442,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1746,(R u117 Z2764 117),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z7759 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R Z1974 u110 110),Z3121,Z5730⟩,⟨Z1118,Z2254,Z3528,Z6802⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7202 u11 11),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1602 u91 91),(R u121 Z2547 121),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z654,(R Z7512 u28 28),Z654,Z654⟩,(R u100 Z1797 100),Z2825,(R (R Z5375 u26 26) u90 90)⟩,⟨Z897,(R u71 Z2019 71),Z3211,(R (R Z5844 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),Z2332,Z3645,(R Z6846 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6928,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),(R u43 Z2407 43),Z3760⟩,⟨⟨(R u65 Z424 65),(R (R Z7248 u11 11) u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1646,Z2620,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z7594 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1863 100),(R u121 Z2956 121),Z5511⟩,⟨(R u20 Z983 20),(R u121 Z2117 121),(R u126 Z3294 126),Z6717⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7043 u11 11) u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1484,Z2454,Z3861⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7330,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R u65 Z1698 65),(R u20 Z2675 20),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z774,(R Z7734 u28 28),Z774,Z774⟩,(R Z1919 u69 69),Z3071,(R (R Z5640 u56 56) u120 120)⟩,⟨Z1077,Z2186,Z3437,(R (R Z6754 u11 11) u28 28)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7132 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1557,(R Z2501 u110 110),Z3886⟩,⟨⟨Z631,(R Z7448 u28 28),Z631,Z631⟩,(R u100 Z1752 100),(R (R u117 Z2770 117) u125 125),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7765 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),(R u62 (R u57 Z3131 57) 62),Z5742⟩,⟨Z1126,(R u100 Z2279 100),Z3572,Z6814⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7207 u11 11),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1614,Z2560,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R Z676 u30 30),(R Z7524 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u100 Z1847 100),(R u117 Z2864 117),(R (R Z5380 u26 26) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),Z2030,(R (R Z3234 u59 59) u64 64),(R (R Z5861 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),(R (R Z2344 u110 110) u125 125),Z3690,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6955,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2430,Z3776⟩,⟨⟨(R u65 Z431 65),(R (R Z7254 u11 11) u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1653,Z2644,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u71 Z739 71),Z7627,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1868 100),(R u121 Z2963 121),Z5536⟩,⟨Z1023,Z2136,(R Z3315 u120 120),(R Z6731 u11 11)⟩⟩,⟨⟨⟨Z287,(R Z7051 u11 11),Z287,Z287⟩,(R Z1495 u125 125),Z2463,Z3866⟩,⟨⟨(R u12 Z559 12),Z7398,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1706,(R u100 Z2700 100),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨Z788,(R Z7746 u28 28),Z788,Z788⟩,Z1936,Z3102,(R (R Z5651 u56 56) u120 120)⟩,⟨(R Z1101 u30 30),(R (R u43 Z2210 43) u59 59),Z3449,(R Z6762 u11 11)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z7178 u11 11) u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1582,(R Z2506 u110 110),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z644,Z7481,Z644,Z644⟩,Z1756,(R u62 Z2790 62),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z7779,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5771 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R (R Z2291 u76 76) u107 107),Z3591,Z6837⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z7219 u11 11),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2586,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z689,(R Z7529 u28 28),Z689,Z689⟩,(R u100 Z1851 100),(R Z2876 u120 120),(R (R Z5396 u26 26) u90 90)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2058,Z3247,Z5947⟩,⟨(R u20 Z1187 20),(R u62 Z2354 62),Z3708,Z6893⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18129 ok18129)
