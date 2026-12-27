import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348502523915) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 900825483422728232) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 15034056790) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 8781415873493153955862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 900799099506311300) (lf 1026920779659116598) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 864785692227010604) (lf 129205167022243) (lf 129205167022243)) (node (lf 972888033719779464) (lf 1103509462792863776) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023607) (lf 8560262115688654241824) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 100066027552808) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 125351037157428) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 7010510420318724866056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 855785095679164458) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397517) (lf 1035937875927810120) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 1026932877709574202) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307497435301) (lf 104463000387596) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 7969885257028256448574) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 126454307283046) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 13690912808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 128657491050582) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726061) (lf 8781532967083465801750) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 123158188318784) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 119858310856748) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 134703329247300) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105533) (lf 7969786163542802956324) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 119858311430188) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1008908583326662710) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 7305703361494888349704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 909828291610361904) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 125358956576868) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 918844288031850560) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726957799) (lf 8559964871516177481748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178841) (lf 122059079008326) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 125353654517800) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 126458870415400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1117019166055792742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 24696963176) (lf 7969786158045244817434) (lf 24696963176) (lf 24696963176))) (node (node (lf 1187975) (lf 13691347030) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9150638997438796218412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 6051162634893771505672) (lf 1695823) (lf 1695823)) (node (lf 140753999085758) (lf 8781695104366632828964) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10805747849) (lf 128653330300980) (lf 10805747849) (lf 10805747849)) (node (lf 11437512780695877238806) (lf 1053954475205410870) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179297) (lf 8560172030501967134728) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 111062486171696) (lf 3457321) (lf 3457321))) (node (node (lf 158333969637392) (lf 864785690750451752) (lf 158333969637392) (lf 158333969637392)) (node (lf 12819292335) (lf 1117012567241195584) (lf 12819292335) (lf 12819292335)) (node (lf 7047274597) (lf 8781442893991406600212) (lf 7047274597) (lf 7047274597)) (lf 3441003))) (node (node (node (lf 1105927) (lf 105562176487476) (lf 1105927) (lf 1105927)) (node (lf 10920940888539839889416) (lf 1026915279751774252) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259986953) (lf 16442785800) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 12349341728) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 125359359058020) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 123158187737140) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7010456377123196321800) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1053944577855930426) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8634112154473037873206) (lf 12953526455) (lf 12953526455)) (node (lf 15772475619) (lf 90169349013516) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 972885284000301124) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 125351036878888) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 1026930672914841672) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047028777) (lf 5903651740395191353366) (lf 7047028777) (lf 7047028777)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 94568470110252) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 1026926274868150312) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 128657491853418) (lf 15235342531) (lf 15235342531)) (node (lf 130307900137643) (lf 96767089967126) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 352267) (lf 1116992772475125814) (lf 352267) (lf 352267)) (node (lf 8633913990596238000266) (lf 8633941012189639344172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044953874296242312) (lf 1103489671851704356) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 206716307161192) (lf 91270471270436) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 10469687336) (lf 14161191059) (lf 14161191059)) (node (lf 105564995961004) (lf 128657491050548) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973401673) (lf 7969741112153366380552) (lf 5973401673) (lf 5973401673)) (node (lf 3260687) (lf 108863060230186) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638229) (lf 14631403676) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844155546) (lf 123157785264186) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9003074083391570215076) (lf 8781541968785162420236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 127556100358206) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 94567060045864) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 126457528238120) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 128657893703766) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1067481769849749676) (lf 118757322850326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 1116998269764829248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 1026940573351444524) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478226456714) (lf 16443277380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140753864851644) (lf 891813892295540772) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10256777044238822162438) (lf 1053936881274535980) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 837769598262853778) (lf 1008911881861595190) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122060489179290) (lf 8781442887394336833544) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 1071957878195994672) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 125359359230052) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405495) (lf 8412616123096857378880) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 8781623065464292442182) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1053967664244621352) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 1117018066946818148) (lf 127007486189767) (lf 127007486189767)) (node (lf 974947) (lf 111061009776666) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 14630838358) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 123157516566580) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7010393326728413020168) (lf 7449731143) (lf 7449731143)) (node (lf 2105593) (lf 7305703377987562766374) (lf 2105593) (lf 2105593))) (node (node (lf 14563844233) (lf 900819991501799478) (lf 14563844233) (lf 14563844233)) (node (lf 101717107859607) (lf 1035927976699150390) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668512) (lf 8560181037701221892104) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309867) (lf 127555160834096) (lf 3309867) (lf 3309867))) (node (node (lf 12953329823) (lf 119858310512680) (lf 12953329823) (lf 12953329823)) (node (lf 35738356162593) (lf 1117015865776078912) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274569) (lf 107762072190996) (lf 7047274569) (lf 7047274569)) (lf 3375473))) (node (node (node (lf 581639) (lf 9060401204) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 918834391084875820) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 1103500665357533196) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007269) (lf 107762877497376) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 136354475335800) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 112163608395828) (lf 16040452267) (lf 16040452267)) (node (lf 680005) (lf 6125057697579801018376) (lf 680005) (lf 680005)) (node (lf 3514795) (lf 118758396592166) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 105563585953856) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 918839889582620730) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772442787) (lf 8560036924712169029644) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 112162400288808) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 123159933681736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608659657) (lf 87970996813846) (lf 128108608659657) (lf 128108608659657)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 102265051504698) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 112163608395816) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 128657894506602) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 882806692101259286) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1400971) (lf 123157785665594) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 981894681472860204) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 1103478676869480486) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956185273) (lf 8781397866791225835556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 126454307012648) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 128657893703732) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549304248486510664) (lf 6494019600652427411464) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227927) (lf 118758665027626) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228684) (lf 128656551936106) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107373) (lf 1117012566838542394) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 127552744914956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 102263641554984) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 125351037157416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1117019159478976598) (lf 1630279) (lf 1630279)) (node (lf 131407411994831) (lf 8560262110191096102934) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7527046286980775231620) (lf 109960491614280) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 1026943871886327852) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 1103509465343000646) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936159) (lf 104464611000356) (lf 17248936159) (lf 17248936159))) (node (node (lf 819742003734659206) (lf 105563585773620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347742228) (lf 900819986804178998) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195727) (lf 972878683709308936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 7305793455477668479024) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 1035953269090599012) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 1053954475876499520) (lf 12953575607) (lf 12953575607)) (node (lf 135805189808295) (lf 91269397528596) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539301) (lf 122060286967896) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221568645) (lf 900814492802809900) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 1117021358502264872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1035941177416278150) (lf 9150621013826612281444) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023669) (lf 91270202834976) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 15033524310) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 900822184887795764) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 81372987424776) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 8781442903887011250214) (lf 17249018049) (lf 17249018049))) (node (node (lf 14564139169) (lf 123157517402166) (lf 14564139169) (lf 14564139169)) (node (lf 105015642742935) (lf 1035947773277290550) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 122054918258696) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8781623053369664536624) (lf 3457325) (lf 3457325))) (node (node (lf 15100813469) (lf 1053936877918584872) (lf 15100813469) (lf 15100813469)) (node (lf 175926222913568) (lf 112163608510536) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032805) (lf 8560181044298291658772) (lf 8121032805) (lf 8121032805)) (lf 3482023))) (node (node (node (lf 1630343) (lf 126452897726516) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 8412535047308448284716) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 1103490770289606676) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147447) (lf 7969885240535582031904) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 1117018060974129252) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 1117002666804314164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 729109) (lf 7305649318299359805448) (lf 729109) (lf 729109)) (node (lf 3211529) (lf 8560262118987189125158) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 1035933477881299008) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 900822185827434554) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 828759097855049740) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211583) (lf 15570763880) (lf 3211583) (lf 3211583))) (node (node (lf 11476983971) (lf 1035927976698888232) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 1117012567778066504) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136355080093924) (lf 8560027923010472411158) (lf 136355080093924) (lf 136355080093924)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 14631010443) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 1026930672914726952) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713432342723) (lf 1117021364139524202) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062978719843958954) (lf 104463671476246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1206973497100812292) (lf 1116994971498381370) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1351106279510458380) (lf 123158993928236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 1103478677137915946) (lf 120410282221763) (lf 120410282221763)) (node (lf 9445854497302812229816) (lf 828759099465662500) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3556941829) (lf 819749700650844204) (lf 3556941829) (lf 3556941829)) (node (lf 3557187619) (lf 1117019159478976564) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 93467615510536) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 8781623050071129653290) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 125354795368534) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 1117015865373425722) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798918) (lf 6493929535256949604372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 8560262135479863541828) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 9060401192) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 126458467762216) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630151028807) (lf 136354476015736) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911055) (lf 828755800259641370) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 1026930675263766600) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 8486529189186280128556) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713499443340) (lf 16443621486) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577847487) (lf 8560181053094384680996) (lf 16577847487) (lf 16577847487))) (node (node (lf 14563942551) (lf 14631010356) (lf 14563942551) (lf 14563942551)) (node (lf 30239992635415) (lf 112162400550966) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070927) (lf 104462731952136) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 108863462883376) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1117021360918298730) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 123159933616192) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076843046387410583718) (lf 7010555462912068419604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 130857453863016) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 1035922481624170540) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 900814488306352172) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1103473177297993736) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023651) (lf 7010555469509138186272) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1116994970222805044) (lf 7449468967) (lf 7449468967)) (node (lf 1071978770998051014) (lf 7305586267904576503816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320429716) (lf 900822190525055034) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 1035951071812173878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 8781695088973470040072) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 999903583229689918) (lf 3375413) (lf 3375413))) (node (node (lf 15100813457) (lf 109955995041832) (lf 15100813457) (lf 15100813457)) (node (lf 106115691323553) (lf 1035940077903855688) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738601) (lf 122055723565076) (lf 66527500738601) (lf 66527500738601)) (lf 3473779))) (node (node (node (lf 79791760605864921497911300) (lf 864791193073483830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 1008908582655574060) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 1103503964563554326) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040055) (lf 118757993938976) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1117021359509012586) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 126457528238132) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 8781388844198808289288) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 7231916403891613597738) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 109961632464968) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 8486403096093294919738) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474425509) (lf 8781442889593360089100) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375425) (lf 1071984267011932264) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 123157785034792) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 8486529204579442917448) (lf 5033730115) (lf 5033730115)) (node (lf 136355080077512) (lf 6494019608349008805910) (lf 136355080077512) (lf 136355080077512)) (lf 100064618266635))))) (node (node (node (node (node (lf 286725) (lf 10470088744) (lf 286725) (lf 286725)) (node (lf 24741763391493) (lf 105558888153128) (lf 24741763391493) (lf 24741763391493)) (node (lf 15235326147) (lf 15034171596) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 828759098526138390) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1138699) (lf 1035927978913873974) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 981890283426283564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044945627757707400) (lf 1103473179177041956) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 105563585773608) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 15034171444) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 972878685991010346) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638235) (lf 1053952274437324872) (lf 103914654638235) (lf 103914654638235)) (node (lf 102816351084699) (lf 1053954475473846330) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041039229124) (lf 107761535320076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 8560181067388035842110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 126454307315814) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 14631403560) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907571875973) (lf 136354072559702) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 108861718052886) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 1026926277217255488) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577771) (lf 123156845740076) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314768067) (lf 2007224) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007277) (lf 8191147092427720228900) (lf 2007277) (lf 2007277))) (node (node (lf 47832447049751) (lf 123156846313516) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 96766150443016) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 12349472816) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 126458468204646) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 900825484362317888) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407277777095) (lf 8781325800401094754324) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 127556637229126) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 126452897726504) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 128657893703720) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 1117021365079048298) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317522337840) (lf 12349292570) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1302673) (lf 15034056843) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 900819985864507444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 6124949611188743929864) (lf 5302214727) (lf 5302214727)) (node (lf 140753998954686) (lf 6494019617145101828134) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 12416458901) (lf 136349911810100) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 119858981945398) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668568) (lf 7453376393276635529224) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195179) (lf 7969903263730184568880) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 900814488306286632) (lf 10805829789) (lf 10805829789)) (node (lf 12819292319) (lf 1026943873228505152) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755045) (lf 12349243412) (lf 66527500755045) (lf 66527500755045)) (lf 3457387))) (node (node (node (lf 73735) (lf 109960223064116) (lf 73735) (lf 73735)) (node (lf 10920940892388331913224) (lf 1035922479140732972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57730333745221) (lf 1103500665089097736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 1044936279357980704) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 126458870685798) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1026926274868150324) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7305604282303086018568) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845061103626) (lf 1116994972639232058) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136902151184567) (lf 9150620988537844842550) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 7969732107153134878732) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 13289062470) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 126450682724392) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1035937872303800392) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500509225) (lf 7010456384819777716246) (lf 66527500509225) (lf 66527500509225)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 10470121524) (lf 548875) (lf 548875)) (node (lf 55528088969221) (lf 1035933474257109032) (lf 55528088969221) (lf 55528088969221)) (node (lf 14161633475) (lf 136354073247864) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7969786155846221561878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 614411) (lf 900822189115768890) (lf 614411) (lf 614411)) (node (lf 8633913991695749628042) (lf 9150449846254446313516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 16443015204) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 7969741127546529169444) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 14631010344) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 136354072559668) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120901719) (lf 8191102041038283653128) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 8560181056392919564330) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638221) (lf 15034056860) (lf 103914654638221) (lf 103914654638221)) (node (lf 846779546229620890) (lf 123159933567034) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9003074085041038983332) (lf 111060070252556) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227975) (lf 8560262132181328658494) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 94567328481320) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 128656551526440) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 136354475212886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 122055857782806) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 1116998270033264704) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059277) (lf 1035947772606201900) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058123378647646346) (lf 1103509465208782916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17249001711) (lf 12349374500) (lf 17249001711) (lf 17249001711))) (node (node (lf 10256777044239291965446) (lf 1116987276057837612) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 169328347856932) (lf 8486367065097252634678) (lf 169328347856932) (lf 169328347856932)) (node (lf 120410617757850) (lf 855785093397463048) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293473) (lf 7231979457584931782704) (lf 3293473) (lf 3293473))) (node (node (lf 14966595743) (lf 126458870857830) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405487) (lf 119860459208768) (lf 106115691405487) (lf 106115691405487)) (node (lf 127008828350631) (lf 90169885884436) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 127556905664586) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 136348770959400) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1117018059967332392) (lf 22542605918217) (lf 22542605918217)) (node (lf 927851487757353094) (lf 1053968771675144294) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 118757591285786) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 14630871126) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1026920777309929524) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 7305541231908302716936) (lf 7449862223) (lf 7449862223)) (node (lf 2105569) (lf 96768163708966) (lf 2105569) (lf 2105569))) (node (node (lf 14564139157) (lf 112162401124406) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669479) (lf 1116992771199778870) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589619360) (lf 8781541966586139164680) (lf 140752589619360) (lf 140752589619360)) (node (lf 3375405) (lf 130853695766576) (lf 3375405) (lf 3375405))) (node (node (lf 15100813471) (lf 123156845396008) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028272) (lf 8634103152771341254720) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274537) (lf 8560172037099036901396) (lf 7047274537) (lf 7047274537)) (lf 3408241))) (node (node (node (lf 1122439) (lf 9328836660) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 819749695953223724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 1103472078591655956) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 7969876233336327274528) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 136354475368568) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 109956934729780) (lf 12819226791) (lf 12819226791)) (node (lf 679957) (lf 6272631650169745866760) (lf 679957) (lf 679957)) (node (lf 3547567) (lf 122056931524646) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 119859653607488) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 981890284365807674) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 6494019602851450667020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 13557497930) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 119858981683240) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 1026940575230492744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915977) (lf 8560009908611962896406) (lf 136904835915977) (lf 136904835915977)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563586388032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 109956934729768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778560579) (lf 136354475901048) (lf 6778560579) (lf 6778560579)) (node (lf 1071986469458690250) (lf 12349259798) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1663115) (lf 1026922978950807610) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1008916279237083180) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 16443031590) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835801273) (lf 6494019616045590200356) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 128653330300968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 136354475212852) (lf 1466419) (lf 1466419)) (node (lf 136904298930377) (lf 828755799051681800) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 127554758180906) (lf 3277079) (lf 3277079))) (node (node (lf 846763051944411276) (lf 136353133330552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107357) (lf 1026943872825851962) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 130851279847436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 118760409858116) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 136347495612456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47833655337027) (lf 125359359737956) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411994799) (lf 8781623039076013375510) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253969) (lf 119860190306376) (lf 253969) (lf 253969)) (node (lf 103915728511117) (lf 1035951071141085228) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 16443326538) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248936127) (lf 107763145932836) (lf 17248936127) (lf 17248936127))) (node (node (lf 12416376981) (lf 109961632350260) (lf 12416376981) (lf 12416376981)) (node (lf 1499191) (lf 981894682143948854) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 1044936277747367944) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 7453367408067613327408) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 1053967667600113764) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 119859653034048) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394310) (lf 6494019607249497178132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359079) (lf 127557845188696) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 123156846141484) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 819749693805723692) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 9150639028225121796196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 6494019613846566944800) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 125353386082390) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 123157785034804) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 6124994647185017716744) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 855785095410728998) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139145) (lf 1026920781068402742) (lf 14564139145) (lf 14564139145)) (node (lf 135801968320663) (lf 1053962171786805302) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 127552476479496) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 8781695110963702595632) (lf 3522861) (lf 3522861))) (node (node (lf 106113677893777) (lf 1116987273641295912) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 119860459274312) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258185) (lf 8781541973183208931348) (lf 7047258185) (lf 7047258185)) (lf 3539313))) (node (node (node (lf 1122313) (lf 126453166161972) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 8633895976193365557292) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125705) (lf 1103500665894404116) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798679) (lf 8560181050895361425440) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 13690912820) (lf 1450033) (lf 1450033)) (node (lf 5973254165) (lf 90169080578056) (lf 5973254165) (lf 5973254165)) (node (lf 3227913) (lf 8781695105466144456742) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 1053947876390813760) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 981894682412384314) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 7010555458514021908492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 15973417070) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 900822184887795752) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 1026943873765376072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108541542600) (lf 6494001593950499291158) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 15033663627) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 1035937872303685672) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907571876035) (lf 15034171478) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071985919098699946) (lf 8560145016600784257046) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 900825487650652224) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 1026932876770050092) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 16443113520) (lf 129206375243971) (lf 129206375243971)) (node (lf 9187586568371679461560) (lf 7231916400593078714404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312403) (lf 864785696924631084) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 1117021358502264884) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 7969759126551875895304) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 126454307012694) (lf 2214846487) (lf 2214846487)) (node (lf 864795044787617948) (lf 8486529196882861523002) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 108203214782563847118798886) (lf 7010438369321756573716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 111063962566726) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 14630871080) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 128657491050536) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 1035953273251348580) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 7969759136447480545306) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 8634103141776224976940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756131049612) (lf 1103503968992739416) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577716415) (lf 118758262374436) (lf 16577716415) (lf 16577716415))) (node (node (lf 12416376969) (lf 15033663540) (lf 12416376969) (lf 12416376969)) (node (lf 34638307581975) (lf 119860459126838) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 7305793433487435923464) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 7969885249331675054128) (lf 3309863) (lf 3309863))) (node (node (lf 1297071879269629968) (lf 94561490010152) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12819325111) (lf 1026940574693621824) (lf 12819325111) (lf 12819325111)) (node (lf 9076870068535266164902) (lf 7231916391796985692180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342697) (lf 8781695132953935151192) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 94563771777068) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 1103478674856214536) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7305703374689027883040) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 15034171531) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 112163071459380) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 82472499068936) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 1044936279760633894) (lf 3227907) (lf 3227907))) (node (node (lf 972878684649324680) (lf 112162669559866) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 1053965470321688630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 81373255860236) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 1044939579503476798) (lf 3391797) (lf 3391797))) (node (node (lf 15101075617) (lf 13690634280) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744817) (lf 1117004871196672072) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139051561) (lf 127553281785876) (lf 57731139051561) (lf 57731139051561)) (lf 3539315))) (node (node (node (lf 9740205152083120300038) (lf 864791193341919286) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 102816082649251) (lf 8412553061706957799468) (lf 102816082649251) (lf 102816082649251)) (node (lf 128106595131529) (lf 1103509462121775126) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712130791) (lf 122056528871456) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 1117021359777448042) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 136353133035572) (lf 4362477609) (lf 4362477609)) (node (lf 52232775720983) (lf 6272640657369000624136) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 7305703380186586021930) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539944263818) (lf 119860190478408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 9150485882748046737466) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681093) (lf 12349177868) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408193) (lf 107764890763326) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 1026922976333217832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 9150611991234194735176) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 828755799991205910) (lf 1925227) (lf 1925227)) (lf 102263641554955))))) (node (node (node (node (node (lf 548869) (lf 10469310475) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 119859652853800) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 125358956970084) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 7231916392896497319958) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 106507) (lf 1053942377423388726) (lf 106507) (lf 106507)) (node (lf 8633859947400709554314) (lf 1008911881190506540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 1103478676735262756) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 109961632350248) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 125358956118068) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 1044936280029069354) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 1117002669220626504) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 1117004870257147962) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003074085041039229092) (lf 108861046964236) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195205) (lf 111063425695806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 136349911933048) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 15034056744) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 125359358771286) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 8781541974282720559126) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1026926277485690944) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059301) (lf 1116987273641639980) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 134704671424600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007229) (lf 8560081973902582349860) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 1026915283510263852) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 918839889314185270) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244874) (lf 7969786148149640167432) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 972878686393663536) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 128657491460202) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 981894682815037504) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407277777063) (lf 7969687075554907602964) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211615) (lf 130855172161606) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483200005) (lf 126453166161960) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 136354475212840) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 1035953273654001764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696963120) (lf 7969849208440028119066) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433745) (lf 136353133158520) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 100061329932340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 6272523563778688778248) (lf 7449731147) (lf 7449731147)) (node (lf 140753462083774) (lf 828759099599880230) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14563942549) (lf 837769596718497846) (lf 14563942549) (lf 14563942549)) (node (lf 105015777091751) (lf 123157516828726) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958062240) (lf 108860778528776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 118759067680816) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 112161729118248) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084410014100092207262) (lf 1035951072483262528) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273498665) (lf 104463537258516) (lf 57731273498665) (lf 57731273498665)) (lf 3539307))) (node (node (node (lf 188423) (lf 13691314228) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1116987273641361452) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1103509461182251016) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108019663920054450) (lf 104464342564896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214731785) (lf 128657893941354) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1035933474257109044) (lf 11745452199) (lf 11745452199)) (node (lf 119860928987282) (lf 84671522357256) (lf 119860928987282) (lf 119860928987282)) (node (lf 3449251) (lf 7969885243834116915238) (lf 3449251) (lf 3449251))) (node (node (lf 1270031589404983306) (lf 900825489059938368) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 8560027917512914272268) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 972886383511928902) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 136347495333928) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 1053952271081717832) (lf 141300197695649) (lf 141300197695649)) (node (lf 108807751456828358694338600) (lf 84672461881366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 100066027552775) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 1053947873035026472) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 125359359623268) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 8560081966206000955414) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155211) (lf 900822189384204346) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 918844286689673260) (lf 1417261) (lf 1417261)) (node (lf 1486230763019452426) (lf 1103500666968145956) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 206716307046488) (lf 8191102056431446442020) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161207443) (lf 15033663528) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 125359358771252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 8560036922513145774088) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 8781541985277836836906) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 125358017052772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 1026940574290968634) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 118756651761676) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 108864805060676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 9060122664) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 14630436904) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 1035953265466703958) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960551) (lf 127553416003606) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 112163608911944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1053962171115716652) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478159274122) (lf 16443293766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17249001695) (lf 972878685588357156) (lf 17249001695) (lf 17249001695))) (node (node (lf 84023517546408279781031942) (lf 100066027552820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 8633941017687197483062) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 104465416306736) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 128657894113386) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 123158994092096) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805726941351) (lf 6494001592850987663380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 130855440597066) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 94567328546860) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1053968763756265512) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 1117019166458445926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 6493992592248802672672) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 15033491542) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1116992771199516724) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 76974940848136) (lf 13893198023) (lf 13893198023)) (node (lf 2105537) (lf 7969786164642314584102) (lf 2105537) (lf 2105537))) (node (node (lf 12416458889) (lf 100066027814966) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841255) (lf 123159933534262) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 111059801817096) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 8191327243009885143088) (lf 3391789) (lf 3391789))) (node (node (lf 10805813393) (lf 1026915279751708712) (lf 10805813393) (lf 10805813393)) (node (lf 175926223028256) (lf 9150620994035402981440) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500754985) (lf 108861583835156) (lf 66527500754985) (lf 66527500754985)) (lf 3441009))) (node (node (node (lf 1237127) (lf 15033491508) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 981884785868062764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 1103478675661520916) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121147495) (lf 8560172043696106668064) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1035953267949748324) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 119860189790260) (lf 16040452263) (lf 16040452263)) (node (lf 5570600981) (lf 6493992579054663139336) (lf 5570600981) (lf 5570600981)) (node (lf 3383707) (lf 127554489745446) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 123158188490816) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1008911882130030650) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 14497022040) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 123157516566568) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 1035947774485250120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 6493992586751244533782) (lf 136904835899593) (lf 136904835899593)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 109961632866376) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 119860189790248) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778593349) (lf 1117018065604640868) (lf 6778593349) (lf 6778593349)) (node (lf 1071986469458690218) (lf 972878684648833046) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155085) (lf 1035930178205564986) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 9150485875051465343020) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 1103509463195516966) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445854497302812360920) (lf 828755800930730020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 136349911810088) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1035953265466703924) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 7010528434717234380808) (lf 15101272265) (lf 15101272265)) (node (lf 3293463) (lf 130853293113386) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413179532) (lf 14631010390) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559213) (lf 1035951072080609338) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 8560262104693537964044) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 127556503011396) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 109960223064104) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 15034171432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56629748359235) (lf 126458871365734) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040943823) (lf 7010483408616565243930) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 123158725189704) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 1053965469650599980) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 16443441240) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248805055) (lf 8560172045895129923620) (lf 17248805055) (lf 17248805055))) (node (node (lf 10805764233) (lf 13691486260) (lf 10805764233) (lf 10805764233)) (node (lf 34638307680295) (lf 1008916279908171830) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321423) (lf 7305766411889671651336) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 107763951239216) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 1117018062383415396) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 123158187917376) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394278) (lf 93468420816916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408231) (lf 130856380121176) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 123156846174252) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 837764092583641132) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9150639029324633423974) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 8781415878990712094752) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 126452897726550) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1026922976333217844) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 6493929528659879837704) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 828750302433935496) (lf 1035927980323160118) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 1117012566570106934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459523) (lf 8191327221019652587528) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 100059182432296) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 123158994157640) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258153) (lf 111060607123476) (lf 7047258153) (lf 7047258153)) (lf 3359091))) (node (node (node (lf 9740061023700435124228) (lf 136348502523956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 7379535393577343860780) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 1103509461987557396) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798647) (lf 8781541979780278698016) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 1117019160485757030) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605737) (lf 14631403572) (lf 35737416605737) (lf 35737416605737)) (node (lf 565269) (lf 8191093033839028895752) (lf 565269) (lf 565269)) (node (lf 3260681) (lf 828759099868315690) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 1116998271174115392) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 1008916280176607290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 7305703363693911605260) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309887) (lf 1044953873154637912) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 112162668757032) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1053965471529648200) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 91269531746326) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060024331)))) (node (node (node (node (lf 1597573) (lf 125354795368459) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 1053952271081603112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 125358956118102) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726117) (lf 107762206408726) (lf 15906726117) (lf 15906726117))) (node (node (lf 112710479126669) (lf 105562176667712) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 1035940076024807468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 1103500667773452336) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105589) (lf 7305703376888051138596) (lf 2105589) (lf 2105589))) (node (node (lf 10537312389) (lf 900814493943660588) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 7084387493895012302902) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 828759097586614280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 882806693846089776) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 136349911810134) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 9150620990736868098106) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 7231799298206673846292) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 8560199086184591867974) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 15033491496) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 136354072559656) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 1053967671760863332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1076488969238724782) (lf 7231916395095520575514) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 1035937874786959432) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 9150611975841031946284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 1103509466550960216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040845503) (lf 127554355527716) (lf 16040845503) (lf 16040845503))) (node (node (lf 14563860617) (lf 125354795368500) (lf 14563860617) (lf 14563860617)) (node (lf 11437512784544503578662) (lf 123158994010166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 107761266884616) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 8560181059691454447664) (lf 3326247) (lf 3326247))) (node (node (lf 158331889238032) (lf 819749693805658152) (lf 158331889238032) (lf 158331889238032)) (node (lf 12819325103) (lf 1035947773948379200) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 119858310578220) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57730333745223) (lf 1103489669972656136) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023603) (lf 96767761055776) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 125358956437604) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 105558888153140) (lf 11879702699) (lf 11879702699)) (node (lf 712787) (lf 6051225685288554807304) (lf 712787) (lf 712787)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320429704) (lf 119859250954298) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651826838) (lf 1117015865104990262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 82472767504396) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1071961177267748926) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454609) (lf 14630158376) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 119860189904968) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032777) (lf 130851816718356) (lf 8121032777) (lf 8121032777)) (lf 3252619))) (node (node (node (lf 13490004101) (lf 900819990092513334) (lf 13490004101) (lf 13490004101)) (node (lf 129204361715875) (lf 8633913990591875072044) (lf 129204361715875) (lf 129204361715875)) (node (lf 128107668906121) (lf 16442982432) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712130743) (lf 127554087092256) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 94568469332008) (lf 1812111379) (lf 1812111379)) (node (lf 3288670225) (lf 14630436916) (lf 3288670225) (lf 3288670225)) (node (lf 48934106488855) (lf 6494001586253917896712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7453277332776530870314) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 123158725361736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 119860459159610) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909316706469) (lf 972878683977744396) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440961) (lf 7969876249829001691198) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 1035930175722176552) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8634112164368642523208) (lf 13356277955) (lf 13356277955)) (node (lf 61030076801067) (lf 93468555034646) (lf 61030076801067) (lf 61030076801067)) (lf 105562176487435))))) (node (node (node (node (node (lf 155659) (lf 10470121512) (lf 155659) (lf 155659)) (node (lf 29139809902597) (lf 123158187737128) (lf 29139809902597) (lf 29139809902597)) (node (lf 14161600707) (lf 126458468597862) (lf 14161600707) (lf 14161600707)) (node (lf 131407546245291) (lf 7305703369191469744150) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 221195) (lf 1053942377691824182) (lf 221195) (lf 221195)) (node (lf 8633913991695816810634) (lf 8412580083304722071596) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044953874296258696) (lf 134702523777060) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1693419988264484952) (lf 7305658340891777351716) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 13691486248) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 126458467762228) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777753) (lf 91268592222216) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 107763548586026) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186389) (lf 13691486294) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 119859250380858) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003056068993060733092) (lf 8560181039900245147660) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 118760007204926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 136349911965816) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 125358016593960) (lf 30239321546787) (lf 30239321546787)) (node (lf 1026932878649893058) (lf 126458870415446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906480301) (lf 111060741341206) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1035933476740448320) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 123159933452332) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 134705745166440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941693) (lf 882806693040783396) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 1035922482765021228) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 981890284097372214) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244826) (lf 8560081958509419560968) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 1044936280431722544) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 136354072854648) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 1008916280579260480) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608413863) (lf 87970862596116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 8560262136579375169606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 128651921014824) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1035953265466703912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 1053967672163516516) (lf 127007083520195) (lf 127007083520195)) (node (lf 24696913968) (lf 108861986488346) (lf 24696913968) (lf 24696913968))) (node (node (lf 1695889) (lf 136353133191288) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 119858981683252) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 135255903944894) (lf 7231916401692590342182) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12416360585) (lf 864791194482769974) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091735) (lf 1026920777310191670) (lf 105015777091735) (lf 105015777091735)) (node (lf 1153045214564909216) (lf 7969885227341442498568) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260715) (lf 122057602613296) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 94563771711528) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 1053965470992777280) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 7969849205141493235732) (lf 8121032807) (lf 8121032807)) (lf 3285391))) (node (node (node (lf 319495) (lf 13691346996) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 7084369473998944649260) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 16442818572) (lf 57729259970569) (lf 57729259970569)) (node (lf 2040053) (lf 7969849211738563002400) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 128657893974122) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1116998268757737524) (lf 12819226795) (lf 12819226795)) (node (lf 729171) (lf 87970057289736) (lf 729171) (lf 729171)) (node (lf 3482023) (lf 111061815083046) (lf 3482023) (lf 3482023))) (node (node (lf 10404224882845061103626) (lf 112163072213056) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 7379562422871689527354) (lf 16711688377) (lf 16711688377)) (node (lf 15772442819) (lf 91268860657676) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 1044943977549987910) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 900819985864507432) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 1117002666804428872) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 7010483406417541988374) (lf 136904835916005) (lf 136904835916005)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 100066028249142) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1116998268757737512) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 126458871251046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 8781442895090918227990) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269899) (lf 112162669420602) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 900814489246040108) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 1103509463061299236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956300009) (lf 8560036937906308562980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013756563) (lf 125354795368488) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 126458870415412) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120901705) (lf 8781397851398063046664) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 111062083518506) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228692) (lf 126457528680550) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559227) (lf 1053962172055240762) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 122055186694156) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 100064618266664) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 15033090088) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 1117018059967332438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943847) (lf 130851950936086) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980976582794) (lf 109960223178824) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1117012565899018284) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1103500669249847366) (lf 130305886871749) (lf 130305886871749)) (node (lf 17249001663) (lf 1044936279626416164) (lf 17249001663) (lf 17249001663))) (node (node (lf 12282159251) (lf 102265050841140) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 918844287360761910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312102153994270) (lf 12349145096) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195173) (lf 7969849220534656024624) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 136354475507832) (lf 12819095707) (lf 12819095707)) (node (lf 12953575611) (lf 1026932878112227392) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 7231871355800711905300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 8560262138778398425162) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 900814492534374444) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 1117019159478976552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 1117021365481701482) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1666396739890462770) (lf 90170691190816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 15033090059) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 864793387331960884) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8559919828922833928200) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 8560081975002093977638) (lf 17249018081) (lf 17249018081))) (node (node (lf 14563942537) (lf 119858982518838) (lf 14563942537) (lf 14563942537)) (node (lf 100617327796375) (lf 1026940574022533174) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 118756383326216) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8560262124484747264048) (lf 3440941) (lf 3440941))) (node (node (lf 12953329821) (lf 1035922479140667432) (lf 12953329821) (lf 12953329821)) (node (lf 1441187619047604256) (lf 9150639008433912496192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273269289) (lf 7969885233938512265236) (lf 57731273269289) (lf 57731273269289)) (lf 3457393))) (node (node (node (lf 1368199) (lf 15033524276) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 1008906383632285740) (lf 96218878664867) (lf 96218878664867)) (node (lf 110514274869385) (lf 1103489670777962516) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147479) (lf 108862389141536) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1053967666190827620) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 123158724673588) (lf 16040583343) (lf 16040583343)) (node (lf 729157) (lf 828752500516749320) (lf 729157) (lf 729157)) (node (lf 3178761) (lf 8191327237512327004198) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1026926278626541632) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 918844287629197370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 8781415867995595816972) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522875) (lf 14899675230) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 1053962172994764872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425608) (lf 90170020102166) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 109961632899144) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 123158724673576) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 1117019165116268646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071986469458493610) (lf 1044936278686892054) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9887652990688889487364) (lf 1116994971229945914) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458404) (lf 119860459044908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509478091) (lf 1103512761730449446) (lf 129206509478091) (lf 129206509478091)) (node (lf 9445854497302812360888) (lf 7969759141945038684196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3556941843) (lf 94568469397548) (lf 3556941843) (lf 3556941843)) (node (lf 3959857203) (lf 1117018059967332404) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 7305676339897124077576) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 8560262121186212380714) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 15033663574) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1053965470590124090) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 5903633724897170210836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 130855037943876) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 13691314216) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 125358956118056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 128657894621290) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 87971265249306) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 123158725222472) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 1117015864433901612) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131049668) (lf 16443572328) (lf 129756131049668) (lf 129756131049668)) (node (lf 16577847519) (lf 108862657576996) (lf 16577847519) (lf 16577847519))) (node (node (lf 12416458903) (lf 10469687348) (lf 12416458903) (lf 12416458903)) (node (lf 34638307680279) (lf 8486403093894271664182) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101321375) (lf 7453340364479616499720) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 7969876242132420296752) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1117019161895043174) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1026926274868330560) (lf 105015911309487) (lf 105015911309487)) (node (lf 8781695141208057757862) (lf 8781415872393642328084) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 130856782774366) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 1035922481355735084) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 864785690750517292) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166964805) (lf 1103472077786349576) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007219) (lf 828759099197227040) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 126453166162006) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1035930175722176564) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 7010438362724686807048) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 12349390886) (lf 3187075) (lf 3187075))) (node (node (lf 972865490509791368) (lf 1053942378832674870) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 1026943872557416502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181459491) (lf 8560262102494514708488) (lf 7181459491) (lf 7181459491)) (node (lf 3309873) (lf 972881985465417790) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454621) (lf 105557411659816) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 1026932878649098312) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500738633) (lf 118757188632596) (lf 66527500738633) (lf 66527500738633)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 136348770959412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 981886984891351084) (lf 129204227498147) (lf 129204227498147)) (node (lf 128107668906181) (lf 1103500666028621846) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986667575) (lf 111061412429856) (lf 7986667575) (lf 7986667575))) (node (node (lf 792721505079361672) (lf 1117019160754192486) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288703017) (lf 15034056756) (lf 3288703017) (lf 3288703017)) (node (lf 1531272257321074708) (lf 8560027915313891016712) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293449) (lf 7010555475006696325162) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 112163609083976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105016045559987) (lf 8412616119798322495546) (lf 105016045559987) (lf 105016045559987)) (node (lf 128108474425541) (lf 7969786150348663422988) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 119859250151464) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1117015866312949832) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093896) (lf 8560036930209727168534) (lf 136355080093896) (lf 136355080093896)) (lf 9060122635)))) (node (node (node (node (lf 1138823) (lf 125354795688036) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 1117002666804314152) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 126458467762262) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726093) (lf 8560172038198548529174) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 119859653435456) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1117004869317623852) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416439491) (lf 1103509463866605616) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105581) (lf 96768029491236) (lf 2105581) (lf 2105581))) (node (node (lf 85771907383428) (lf 112161730035756) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550856883) (lf 981886985562439734) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 7010555456314998652936) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 891813893100847152) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 15034171548) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 9150639005135377612858) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643239) (lf 82473304375316) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359063) (lf 118760544075846) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 125359358771240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 1117018066544164964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944113) (lf 96767358402586) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 9150620983040286703660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131000460) (lf 1103512765085892696) (lf 129756131000460) (lf 129756131000460)) (node (lf 140753999085790) (lf 8560262117887677497380) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 14564139159) (lf 126454307012660) (lf 14564139159) (lf 14564139159)) (node (lf 11437512784544503578646) (lf 1035940076695896118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490649) (lf 7969876220142187741192) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408169) (lf 8781541988576371720240) (lf 3408169) (lf 3408169))) (node (node (lf 1297071879269629968) (lf 837764092583575592) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12819325087) (lf 1053962172457893952) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841)) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 100064618266676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331929636) (lf 123156845461548) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933166964745) (lf 1103490769484300296) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 8781442900588476366880) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 136354072715384) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 119859652853812) (lf 11879702695) (lf 11879702695)) (node (lf 679955) (lf 6125012661583527231496) (lf 679955) (lf 679955)) (node (lf 3293443) (lf 8560145025396877279270) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320413320) (lf 123157785837626) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653868811560468630) (lf 8486529194683838267446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 87970325725196) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 13154844740) (lf 3473717) (lf 3473717))) (node (node (lf 8265006124671624773776) (lf 15032811560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 123158724788296) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032745) (lf 8560262109091584475156) (lf 8121032745) (lf 8121032745)) (lf 3375481))) (node (node (node (lf 13490069641) (lf 123157517230134) (lf 13490069641) (lf 13490069641)) (node (lf 129205167055019) (lf 918839888643096620) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874296258756) (lf 1103500666699710496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023655) (lf 130852622024736) (lf 2023655) (lf 2023655))) (node (node (lf 3422724115) (lf 10469408808) (lf 3422724115) (lf 3422724115)) (node (lf 4362477585) (lf 15033090100) (lf 4362477585) (lf 4362477585)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7969786166841337839658) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397525) (lf 1026930676673052744) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 123158994042938) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 1044936278015803404) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 108864402407486) (lf 3473729) (lf 3473729))) (node (node (lf 55528894275619) (lf 1053944574500093992) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 7969759134248457289750) (lf 61030076604459) (lf 61030076604459)) (lf 9060401163))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f443e147b98fa21ee23d7c7d10f5d1b8e3f986e28f671fcc3de47a78fe61eca3bbc7770f751cce3d387328f471f1c3d147298f8e1ca236cc7ef0db11e163f787848e5f1fbc397464f8fb6193a3eac7d90c9d1b8e3ea864e80271b8c00946df8dbe004a36dc6db00251b6636c80128dab1b54009509381ca018c849505b8202019482d5029812240a2810c0912041408e0489022a03b199c80e4ff38cce3fca80bc091202d129604984a48163023405840ad811a02b22c2c6690b0908fe037823e894f024c25344ab812612aa123c06f048d090e0378242848301bc120424580de0912145c09105150a0e0488282850b0244142428781220a1a7ecc0911fb10a2604882888d2b199c34a444d80e21132098c06d026102ae04680aa8153023405440af811a02ba2c1c6690b05162e334858a8b0f19a42c345898cd21622040c06b01011a5e33386968d37199c34d46998cce1a627e6c08f1f9905e6047817882ef023c0bb444f80e2113a228c07108a13ff62028ffc9fdf013c7f74fc380de3f0a862c6cb0d51430e31186a8a127424c03a50c1851a086285fc5670065418e3af87518fa21d427e8c0e720c51dd636983951fa1114e038845287e31e9c3ba43e987e21a841f447998eee1e6238cc7ed0e3142f607d8124a1770b0c85cc0ef061d42de1048fd6a16b0b7c18550b383d2087a7edc0911fb542c6035804f010142be26985bca15b14542a550ab85c60c3a854c7870ddd429e28a8542a107420c0df449187f612423cac7ef0f291c2604882dd01b512a604984a8817b02f43848126895b024c25650a580de0b7c06d50a3818e0364185400d8676003284fd09f09594286063830e8e6b1cd404b509f804a036a385c70b017942760318126a137030c06a830a892317fc2485051873e06ea381c70301791f5e3f887d70c9d1d5e031824b007601d239dc0e5049e0b2c006c0630eae1e9c39d8231001a000c828475780c61bdc38a87568e3b1c3438e5053802602f482986d8a13307ac16047918eee1e4284bc7750f4e1c8239ac7350179425602a82a720ab07ac10c47058e0a02f20b1c36d017a41540b15093a0d206ea38fc1e90e3d424603180df012e01dc847c6f30df909ae1b6826a8f9f01bc3e7508181aa4202846c08904d5422e12f90898e821f9a3adc7f10eb5421e17a83d08ed31fc43b4508580c603940cd81bb024a420e3868726a103030c187507f862e41023a4c0f5061d1c063a487a70e0141f60ed854aa0f71f8c3be479d8ebe1d063e887408dd31ba43ce47cf85be1f3a3b3c7670fe61de483cc2fb07951f8e3f287e2a0ef0d841f6479b8fe21e6a83ac31706591bb61e586ed0ecd41ce0eb83eea0e30c5c195506f8b863f5a836c31706e21d9c3f987df0d111b8607586e0a0d707a410c47398fba1ce2834c7270de71f74379506380ce093c83150678fe61d9a832d03f0d11418e01c80748eb71d6c19546fb8fde1bea825c64f20961ea2830c7370e871fbc3a1505d83ae0fca3c7c06720b91cd638187ed0df11b86046804b01511b5e493893f041e26c2002c7350e761b5c37086ef0f1e0012383c707017900160028078a0bf02f421f87070f171f743c5505d83ce08ca3abc07500020492388c70901791b7636e80bc8e1b1f7438847098e221f7438346dd8dba1c22105c6e10ead0016002843e840f1fb438642038406082c1038a608e3f0bac0378345047d1c4e3e3871e8dbb1b743898124a09b413439a505b833e049282cc5e9043d415e3f687348e371fbc38d47878fda1e1a82ac71b20a71fbc382417b811e05ea828c12500ea413e386904d8fda1bba825c7f30fa9088e04882229ff7024c7fd50498dc21cea3dfc7f10f7d088e17382868437086c00d82228eab0c0405e87550fda1c0a823c06f05d61f3e0f4823e8dcf1b9c3e7504580e20ff42275037803a00c410c476581e60c2a0bec08f02f91bae3758764a04f40dc3b341f583e607d433247e9872e409a374c6e90fd1410e04e84bea06340c43b35041865a40fe3f0903d8fe21d6a372c7e30dca1df41e5503b8cfa199c36883630d311bb63768778a0731de43b1c7f30ec540de3f98758a06b0c54115833ca06719e436050318fe61f7a817c1d70a951e7e3f9879ea05b0e1c1c4832505091d763f2875ca05702740ea8190a05307e41748284a04f074c04e8190a04b194c7ee502385ce0a0a810c2e50509407e30f849d096d40763648696a03700640178428a0330e1c1c5809103d60b9c142501783d60a941415015875e0e1a7f3c4051fcd404e04984cd080a12b2808cd4f1aa611746a2500f87220e2a806c0c3018e14f2805c1b50a7940263669007872a1aa2225c071089540163c690038f8e1c4a800c0cd01a600ca7ffc1ed03de19927fec071099a112a7fdc4cf09593fe626b80da9fef04242724ff5835614f27f9c67b0d353fc633386790d313fbe03580f301013fb6035847b01013fae07a83e1061d3fa633c867f0bdd3f9e04984cd09493f9636986a89fc7189c32a8fe187321aa27efc6551fbb0e5c3544fdb85d20a1a7ecc1f105053f5e34485711fab1f843d5c7f10f553f4e32a8fd18c4e1aa27e7c1090222063a7e6c11102f13f2e338868a9f931a2c325832a9f8f0be43234fc5863a0e7c1b74fc383e20b941234fc1976a14345d34fbf85f20a5a7dec22b04bd) (ReplayFast.packedGroup 6 0x47c4902881f10aa2022901c32d23db1d843f5868a90ab47dc42a481f872a48541f1881f242e203c01491ec903f485401482f32436207c8f6d1ed2252482a40fc671103e201c2e89202a43748541f19219872a485e33486250d5148561ca9213811a024416082bb0c4a1baa908c571241f1ebc3af520d862a0cb2905c395241302340478192a3ef0e5c046808f23ed47fe100831523fe0caa903c75d20e148161b391f123de203c40386710bbe0bdc901d1f922ee1f9a900d03d20e147fe3b087eb23f147f62a88570a3f7024c04785330a5147e62ef8688a3ef075c0c851f58baa15c28f9c2670c0547c641391ef872e023404781cf032147b61cb808d0122023c15d83e1032147ae00b8029043147a62ea884aa3cf03240138130a3cb1b3436151e3872a023400b8091005240248f0d12305851db613383750c061eec3b651df819602fc18746eb802e00a410f433f867e1a2437587eaa3bb073c1f651db811a023c0e88190a3b3032c05f830aa3af0b940f88240a3ab0b7c8e841f783ee07e433251d38d421a74192866503f20e2a8e8c1e90481473e03381e30da9473608080bca397039c74f51c981de0a8405651c78bf60a128e2c0f5238706a406d51c181ea06ac06d51bf89aa11428dec2dd061546ee0f58282a37306a417083d907893f261e6877b0efa40f43f18fc8a36f17442ba91b59faa1a222b9c5510ae546ce8d380db011e0e2a8d8d1410c0546be32191ad8dce1f9a8d5c03705221f1a8d4c61b0c3e1292009c7990025423e8478096a34f024417380daa34b187c30a51a385d608fa8d0c10f02f9467e36c86f0817b019405e471d833e059c38e8126a33b01748cdc57f043d466602e8032a32f0794149908ca32b1b2c35f51938ac646463418664a31f0c141ca8627013e0b028c6c5890c461894058518b8992163c21f518981b2031c120801b0101461e0d6810b026110be266842e8e23066c388812aa30b06bc1c082e707890c4615a80ef01590c2618880c50611460e3ae877ca3030ea418f8384a2ff029c0ca517d8a9e15c28bdc54f0dc545e636886a8a02f0ba480b444d86ce1a62217c4050899109e213801d085d45de3738646a2eb015c258917387fe10a28b8c0a702e2064a8b7c65f0b0a160c02e8401085145b613c900ea2d7027c25d51698ab6184a8b3c1d707d9459624e8524a2c705c429351618abe00ca8afc41f097d45763f0868aa2b719a486151598abe157401951578cb614928aac3910d51454e33791518d1641ee83d83cc838f07540e380daa29f0e741e6514d84f218528a5c14b031d452613c8384a28f0c5c1ba514583d60a128a1c08b011244f28a0c7e30f8144fe35d8386a27b154430240098e0e0024119513b8032086289cc08d032144de1fe846b089544d62cd91338f721f52898c1bb21c2025a897c057015544b61b683a6a25712a425683ff097d44a602c821ea24f10fc85480789ae70b3c16d8d72a24b00fc03280e1012e1ef410386f8a24719a410f51218ac2184a88fc03d08b610fc85480769e63447c79d84651e61447e22d845f1e6d447602580aaa237023c29a853301b600840bc5119835a042c0bb51178c4e12f288ac51f1f99444e28a8544a2230b84185510f812e43840de510d81e63fb60288feca217068c19d8124a1b7187486d510982ee05ec0888524a20f013c23e8080a17f15a485f510585c20c32399c6810d7d102620484070cc9058e04482d302c51b7e39986dea207100c214510183c61d5c118d04d046143fe1ee86a8a1fb187c30c5039a0720f2a87dc6350d7d43e62ad8582a1ef0e640c950f585c60c1a879c6cd0d8143c615a86a8a1df06dc1e250ed86da06840b350eb875a036a7fcc1b71ff11cc60f2826d0e62084a874c5610c31439e1fb843ca1cb040c09850e3837a0264870c6fb0e49437e26984529ff30bbc7fc50dd89a6114286dc55b0c31436683481bc8e030a4c38050d78af2199286ac31706dd409e838902706dd434e31184baa1a3137484e50cf865640f4866c77b07950ae615c82b70d511dbe1fe844a8c9f1dbc32750cb836e14f215fc2bf078943261fe8452a18f427483850bd89aa0ff4226509d8dc61d6215fc2ef0d7d0aee15f86a7057507be10c81ef0c31424602a80ed056e41b60c580a89fe3187c35447f38afe10aa3edc0970fb61bf23f8c3fd08551fbe31082c08e0301040f280970e0209b2201c403080219923f6c055057212d405647e58d220da23eec6c91fe11f6e37980748e631cc43a2477188ea42c23a1c6930bed0d763a1877086ab0d5432e835c8ee71bcc3b947d9810a1cd23e8c67120d90016034800484d702241354491811612423e3c08521211f0e2df90108f7b066c85e47b78336427239dc19b0e7501e6031807880eb018c03a407780c601da03dc06300f508c6033823084db02241364165810e05920b3c08702cd11060348440887f01a421f4097810a025a247c08b091d10f6034843c888b01a4222444380d2110a11ac067046908de03382368467019c119412d80ca04b2093c065024d04a6032812882570194095412580ca0492246c08b0919026604280988f5b1f943db47938fca1eb23a6c7f10e991b6e3ee86da8e631f7439847038fda1c0a36ac7ed0da91e0e3f687928f031e0c3c0476f8f061dba3b0c7830ec11d4e3c187528f77)) (q (ReplayFast.packedGroup 6 0x152a6a4c06b1a5d1ce66a484571a8110e616581e3052a1f6404b84390dfa1ce411952df878a34d262ec07100d6318c62f845718b94b7633c8694a5b7419490652d98c5e1b02967c025002a19a42154f5f81a203041854187830e01ac7af8dd89edf05c418f83869ebf052c69745418d024a120c3cdd9030e1044038814b2549061e9498dd908aa01c4037806d00c2009400a8f6f0a8214fc96780e502963d7c21592d50cd21aa40c38f631c26390c76b8461010e04047b887f31d5600ec0f187570dde081c36a84330f6d4b5e8f69074a5ab009400a842b0c4610a2967c14b1cc13dbe0a58f6ea5274a4c96752d3841221b2968c4550a354b3e67988e900d6143c6a78cf311d2143c96792c188aa11849688fb300de1fcc77492c11d754b4622d8f92a59f33cc47480710a1e4a4c7cf52cd8fc24b2e81e920ca5930cec7bf52c780e201bc77152c59f3e11a47d14dd99bb216ea961c025002a10a26ecccd108c2376c6688dd908b6372496192771b554b0e0378db12583092c41e4dd988aa334422d845f00de01b46ec8d9f1b6237246eb85411b4e03940cd87f31b564afe86c8756a57b1a1c95dc6e30fbd33460358cd0a57319fc2de52b78f1a1e2c8018707000e049a95ac4591a794ace0358d4ea56315642c2528fa51e3432957c5f90bee15642c452ad81a203042fc862506154aae2a7856e801b0b5c00652a980e23e7a953d03d066116ee0388dcc8b6f16ec32c85b698df009400a8669085631ba952cf632547116c7af47f3804a00543f9400b801611120c3c021002a061c08f52778afe49da950c49d0c250ace1598306a53f0cec16b8710a533189c05384bea5271154948ccf30a354a361fd848ca39b067c8e651278eb61f8283fd07f0d1900461078574800700440019126a03b19e480e528187264a3293cc4170f0a1bc293ac19b0e05488e33e8363244508be3ab86ef045e1c0a88fc5eb090d433e18a90ce9dd70bec1e848a387ee447a430c8610412228a743ce8704aa3b22679d27925224a4c1b28cf31dd53a26037806b1a0e3a2412a8eca99e719e4364883d0d2a33cc93a80d101820c3c94082fb11414a0600a8023043e01c4037806d1d9237cc74184fd10d20824469527581a20304038806f00d617b46838ee3061e117c76582fb113533ce94085e7002a008c10f80d101820c3c679824b049e3a7a679c0c101a20c3c03580150046087c93a8cf290f30bec43c527580d609246914eeba5220d94775867924f21b2434a929301a203040358015004649d42f685eb061e087c94c929f1a4b3aec124824b1a494a7e417929710854a768be929ba41e0caa94cc06f1dd14a5e038806d1c523e7c19d85971f0e1af47da52758cf21b2434a80d1018201c4037806d00d6009400a830f1a9e38a47748f9f1e8a093c41788350676116c7c38f930d7a3ed42cb927508554a561ce835e9dd749e47d8806d1dd638aa949c36725213d1e43f88e3045620f2775c0711dd613f47d04eeb80de3bac41c929125260d9c06880c1049e0c3c7a3529380d63542948d2790fb94a3e1248d26a2ff0e648bf528d82e2063a945c0d101820c3a944c3af250f0e3c1f7528580de01b41dd831f06bd4a0e037806b25064a14744825319e54a16037806b049a0964683528380de01ac6a98eed04963af293fc24f04963a6293cc51924f219e406880c100de01ac349836706ca20f493f830f1a0e3bb412d8ecaa4ff20f493f928191c608ac43f527f81a203040358015004649f410f830f24fe3af474f825b19e549fe126824b1aa549f6038806f24f715642dc52798d9219e43338071004a005480e92791ec649ec93e842b24ea20e421d8834a4fb01ac69780711ec63d7c22d8834a4f701ac69780d10182093c1258f231d560c3c185839505621aa293cc06f1dad49de00a8023043d49d62f38842a4e701bc03683b106a9478635291e08c23183c30885b2a4e301ac04080170396036a002c005046549be32f866303f549b61458285063e49ae1c88386a4d30fdc22b843ca4cf078c16c8232a4cb158430d526387fe1292930c6810d81497e28f817ca4bb07d411f4d1987261aa2672c089010e34641c08ce4a4b710343325259818202fc1ff805b0065495e1688236a4ab03ac040525380b21622928d07b0d19493e0ee8548a49b0e64925c191032a04140be524989a2182c20684a6a48f071c2a452458f661d628c0c38f2301490e036806b03b6055a920c7e10f5615ba91fc38f0d5148f633f86bea47719b434350078da6401a91cc415246f15442b751e58d020ec48f252358ba248d43d785710c921934344903f065d48d63af87e7065e192c34450738d4e1a7c83951a78352469a80bc55b21b6405c3095233893a12f2910c559244145ce2c2858300ba45ca918c55b04e61852917c62d0aa61802916c3990c4e029c160522b813a40ac35384baa453106c21180328163015c05850e98126024487452278f261f32912c8f70b96212a911c6d10d2d140e3cf8502a44317a42c1521f873a1b0290ec093011e14a290dc029047d4856049808d241611dc25c520b8126023401580172416434e049808d21a5482e21584b8a40b0ca433246998a2e1a628f7c1db07e5206e8f7881aa3e3024c04691f09037206440d51f18c3e12ea40cd1fb1031215631586c4903f14f4362480986ce) (ReplayFast.packedGroup 6 0x384403a82270e1e1bec8608096844f066c072803901f61ef43db8229044e10cc21b9052845b0394230803901f601bc03087e5045a3bb41bb8ebc8fcb03940378d671ac2092c3ab86ef040e415c3f287b72216363c21d8d8124ce1af46c9473b9b563a7a1bbc08506ed10d622a845b0aee118401c80fb00de01847348e511cfa10d46af808501be49dc727837783c60ddc3ab8433233d10d621a92771c9d10d60378e51007201840f192c3096a12c43ec8e771cba022c1fd919f1fa10dde0f1824b010a037c3ab86ef040e415c8e78127086a02e4119422d8d264b42091c51708aa116c2308151045a048c945803900de39747a48f351d9603940cd87f31d3e092c00341238aee01bc1b0812306ee3d2479a8ecb0fe6092c74f4577a59e32a21bbc4391b564b547ca4123878e00e441788390246424c63e8e7d1b563972116c46108b600e40a880fb08aa01bc03080e70aee01d41bb86ef0dea0f1c1b08729105e1fd441c8123086610dc0df86d50e0608b4728457785e601bc1278eed1d121fcc770437781ce118401c815106ee1cec73e437781ce00e403a86ef08b60544037806106ee49dc3fa88391dc239a421b82cb24e90dde073803900ea1bbc82b820701f611540378577259e0dda2bbc45b1dc239a475982cb1d6d0dde07d80e7007201d4377820720ae11540378025002a4b54215857706ee394439dc19b000d0dde07382cb22163e3c29f86a91d620ddc199873b2202393a758ce651d623ade3db81e3087608ca1bbc0d1019e009401083c50a661aec1bb8eab89ca19926ecc00101f6062c08a806f1d56117c22d8eb71bb23ba47c9924325163d140738fd1049e0b2c377820720ae49dc75d910103c608cc3f292971f613ade0c58eab08be4b02755c18b256613f4466818b256601ac00084fd07be04540688eab11b21b3c2a59243113a20e417d8feb1a453aae28792b287bf01ac1ef8d2e98df00fc04280fb0336367407086fd0df21c3436d8703045a04921efcc6f01ce3c8c63780df1af603947308ca301a20304187830b07ce0f7c8784c6f83161184038806f18de4a9476b8f710eae49dc7554c6f831611847b886f118de3adc00084550df600e40128015085212c404c8d7a9d6f00040c5806d1c2603ec0378ed70dde00e422a8f6b01160fec8e787f31d551f960d28501024d062e0388f63210a01c486c8f3925ce115495492cf210a00047d3803900e20304012801501ce4bac97692c7049e0b2c7e886f10e5e49dc75b81e322020ccc96184b5085615b4109828d0152062c35483e50fc94bb603892c4a5d7039c01c8071258e3f4437886fb01323612973c15121094aa67d38071210a054495452e385f20f42964cf8d08ce3e8a954cf9f08ca3e3286cc3e1251500360d1800ca10b421486c50ff8d921aa286cc0711cdd4216038806d210a43640cd8e22a1b33e9c00080e5007201c40378ee31e72093c00350859f4e0004038806f00da3d8c7718e2301f64a2c1e383d525924212808c6931b5538460cd80e521b10ace21c82b29bab01b403581548567034406082b29b97092c74e4db181a2030421c83069b5f00fc6cec0e1013133460358ce689f701c40358d45256a354a000c00100d613ec69745bb80da01ac66d44fb800213ec0a58cd0800f436403a4001800e000495485ba80030004637c071254908762ac8582830f1f9c3464007800201c4952818708aa13ec000845b08c2001c037814b18de36bc6e586931b5640446dd400780da38440a58d9c8003115401280150852001c27d814b25c6061c03680010a02367a000c18725c6131c0038455259e13ec037806d19a211846ed8d9f1b62069410e8d5b096212d46ea87d91b7e022c0308000843b11549678693043a36fc6d5d2ad0fb34a2c21cc3e321fd087606f803700de36c403080150046093c16584390fb236ac146857f04394b8e0388dcd000e4aa60a584fa9a93099c7e246e98dd21a32117c39302f1001e03584fb030e1154037806d00c235242638dc31a5e384c76b8461034a14047b887f3028a3aac730803b0496039403a86ef0f0e081c09587b7000e003c11784449f1f1b2c2a44d4980e23d8a3ffc66f0d1513ee0c387ff1a923e3c27d92a925654b863658542a5533e9c29684f925c623327d3c07100d6351227dc07100da4b8496392a91c463ce427d8fa6a5c7050c2a252e180de01b422f8ee91c5240447a25041a0821a22000c0e7049e0b2c38180bd0dde000403a50118a023e9e12788389a7711742318d3a8fff1ffc7c7c07119a2373422f8dd68fff1ffc6a483dd25151ffe3ff8d4980e235247b1845f1ed93766038806b19b240423ffc1870ffe0f8c9454c5d98ba3e3c2348f9098bb11942338fa68fff115403887ff259e376462e529388b6118422f8f989bb332b422d845f1f251ffe29686a90286151c3ff928a99b3117c6ec47ff88aa01ac1ea8cd90ffe4acc1b392ad25254a7e28088cc8fff131c037806d00c2117c73c8ee91c523e1c07285010ffe4a7a66cc45500e23364962836725593366038806d00d6351c66c84fb11994a4e22e845f1aa537662308fb2830f4b8c973845f1bb24a4c0c386cb25c1465e1689196a5d3483c2ba52e1a5c23db2973cdd92526061c365807125c23d8a3c7c2d10f1d4b960108015023d4b8e0c392931bb2352436592e18286))) (q (q (ReplayFast.packedGroup 6 0x143c5f252318a1e2fd28fac5c72475478620f9220835b06b40858178a39f07f42c451c7a24e1a32819c3af206547162e88642a3531f84344421d8bce08728cfc5511ac11f963ac832a8f871f0c3f2517ba41a45e68c183d0a16f176485b51718ca21aa28b4c20924692006400815ca26b008c068828aa2630c1416250338d9a40ca896c66722f1447621d8598a23707ac2c4511581a200ca887c67322f5442e20f8588a203108425f50f18ec20cb2872d2cd1f95438e21282170b11436621284be8e23019438848638002218a842c2dd061d41b60ac847902a920560008814a0d7174c91c505383e20b9414550338d8a1b0c33f8004a05319e4361502189ba44d280bc369194940562e0929c800f0394003501181c2443a0b1c1a102c5062e2e1818a80c303840304fd98d4647827e8c0f124e13ec6169912c9f4f06c488d4cd98cc23362282c66f0a09123e310848e9ddb118495a4c5da5263172774c6a7202d3b9e17091c48e3b040438e4ee1807e025a666c39322e109ae169826a8923130c24847c7806e1f1a0f9c1f3199915de0d88576856703bc1594ebd8c4248c23dec0650f793aee1c790149a9b1b346a64eb78c3a45a2399c1b10e653ace36492dc9d63012c92a4e8983624452306c60d20513a1e36490329cef0b947ec4e518952129c018840b22c60a22727c0d9094d384634f86bf0d8a196c1c085269beb05c42944def8d4e37660b88dcb8a4e198c1c54db189ae0ba406d4dab89a644da6cec65d07090a6e107829a9b23075c2a44d8383d208fa6b3c31f06ad358610491f49aa30ebc3604d4d8762498269cc5c5040a45f2672c2df0489336e0168019043d33661c3838d072240a2668c0ed20d933361a1824298fb07a41214c6f8cc216e25fdc55b0c3a16125fcc0bb08852e6e8d486149437191c8d6868c9433198c1ad4a11a09e01da47fc04f20d511061fb8440900343940af400589a20ba4307863c8007000c00247fd83ce495a3fdc6cb0d851fe602c811e8fef17442e38b9a8a0b142c26e85048fa3174c3e847f58ba617242ee8c508fe71a0c2ac85b28fb7171c2ef8a1a8f871f6c3e147ed81e60c3a3f2cd530fb7336496247d98fa22fec2ef8a188fa317842ee8a4a8f6f105450847838b82174c2e88bfe8eaf2fec2e38bf88db300dc36c473b8aea489c32147338222497a397c0eb22391c1633284030de7159401946f183e2408236cc0df0fb516ee743824f1b9514fe39983c489f7187c2b3849b0c2512be25784fb122e082449244fb8402081449e44af91fa243c10788fe891f09e415e4437839e0e5c219c6cd07d90f7e16f824085670a8402b80a8831719b42a792410d11048e28588cc80134aec3444001800200240c5806d0b76117c714400180da00240358cdb08aa062c0048123259e01b41ef800101a201bc0128015004600e42308e2d1bea1a4c0a88de901ca10ac3f9856d1bde092c0f187570dde1bc43c186fb0e5e36741098d5d051a36ac8ba8e091c4e0a3c26183fb091e471c6fe412380da16ec22d8e1c80c300fc8714009831600041ef8dd90012048c219806084531b94346406182a201bc03580610566341c673803f010a03ec0cd80e104523672159c455259e054407d806f00d635346838ce7199a130c1fd819b086e348c15981270e2e1e4422285932022354a159c06b0a02354494892cf0a7e4b5415986a8886f066c0358d4d011601bc68380fb00c203a416584368867048c22a8025002a10a422a8123259e0f7c25787d909f508a637e86fb0e1a08a409380bb086631ba27dc1230962002403584fb010a333227dcdd900120f7c0a8806b19ce048c258800900d613ec66645778a4205e227dc19b0012000407d818b00de01ac03080e11b5e1bec1148d070596348a21ac19b01d202f21bbc2190b1108b6333851a84531c3c11687048247062c004806b0452348c6ec83df000210d409182cb02a23344074819b01f60ddc841910a86ef01ac27d869302a233440cd92b501f601842bb836103760ddc0358d39010e200467287f90fee1f443fd4577833603ec03087fd06ee06ea21ac06b001208a40c58d231bb20f7c000815119a2048c16580e9033603ec0308435086f0ddc0de443585f61fd21bbc7270e461c34381822d886e049a114c0091bb20f7c0a8800108aa01ac66884fb03361a4c9568f5f25164abc14683c7055e333401f822781c244c2091c06f00d6341a004c18b08c2116c00080391bb20f7c0a8845500de15dc091843501ca089c0048eed1dc21a4c11480751b5649dc744422988b601bc77080fb08aa1bbc10387830f6e4b0c219843709621234773400981ca115422d857700c20024114822d0d261b641bb8dab1e691b663ab873a86ef0184004845508b615dc01c80fb0dde081c3db92c3086612d425887d91e823a7c04591ce845b0394230845b007203ec22a80611f2a4a0c75e807503c61bbc37892c3040e12c43db8fab0866022c36c422980c2002422a845b0aee118406082291f2a1fb47a482af1b6100260cd80e501f63f4412782cb0dde1bcc10390570f6e10ec21b80088453066c072845508b615dc07d80610d2649dc6d58f351fa2093c16586ef0de61fd43838207086e1eda113c45b08c208b41138d8324ee3642113c46108b601bc1138eed24ee3b82113c08501ca00e403080150046) (ReplayFast.packedGroup 6 0x4f762ef82fb14354f6e2ef89e6a7b3135c29e481f8d9a207a9ebc67f0d814f56315839d1d0d4f4e17c82f714094f4617b8642a79f177c17b8a1aa79b038437d8ee0a79705c49bb53c98a5a33ca9e3c2fb13914f169d093c380ae064a9e0d2290b054efe1b28696a77b0bec32153bb85f2190a9dcc2fb1e494ede016803109c94d5e211858698030ddc6008eb3203a1b249b18393180605c48a5c1512295300636493630bce3004608502187764d5a600d3630b7e0e4c601817126be2cf45128c0f18020c5411586750aa618b481047c98f4e1f229b6c03126d94ece17c82f7140d4ec61b2869a8dd31044374437786ee2bdc9d8839302e24ecc9bbc3af26ed4ece9d9837718254ed626784a6a7670ddc1c993b102e24d7c88a8a99175a300459e82f90a160c54981c68b24061fac08a87812606063a9d8c37718054ebe31586bea75b3efc9d5c20114794ea6176823ea74f079436d874521194de60f59378a74b15642c353a38a1630029d0c18f032603b4056539f803600c421451918cd215648c8539d800222ca8d8d1b10d114e663368553257647d286cc62301464362996c2f726594e5617b82968dd31ba427b5253862a19c419e470585ea0f2a35ac50f16691ab6758815486ef4d8c311839306ee05c438286b5070e0e243318661064e024429586ad014610949298192a34f125425b47058c46469c6fa4377a6c6188c3348377083a107c21293951fee4e6c963937f27064e6401692430e0a17da9cdc08d012612ea9cac377083e4b1c9ca839324124d8c3668377084a10749c1936d0d020da29ccc39326fe4e0c1c286af26d94e561bb841f2236146c7b6536d805a13949b6530fa6fe0e1213dc02303f609ec06d511ba61e446a93bc08f00524d021bbc62324ee0dda88dcbf70a1230aa1bbc37726c6188c1c984bf272a0234051865d0d5e446c1c253958c4612fc9ca808d01464db49c15397a06e162293bd277096d446e88d80d104f64e0a9cac3930cbe198c272858902da40621bbc031003a15741bb5393899e134497f53918aa618b43014ac58ce219bc562538f87264d040c781930036074c056538d8352063a9c5c5dd0bbe27629c4c5dd15dd4e1e1c3838901224dfa9c2c08f01220e227fac4d71fe94e0e1c9937f00664e060b69340a60b0eec3409375070a04dc982537f864a0c9c019537d839a06540758156a6f7157c0fd537787120e1c048865d26ed4b7696e9370a6f30b7414253778d9a0ebc816838923a70ba436051158cde19c45a246ad82e20e4c9b184990d5a1ad48e9911520594dd618f83bb0d024d0c1af53738d3e1b02306c3850c1a19929b8c6cd075e1b0a9b7c3ff094d4db633483250abe19929b5c1d307dd4cbe1d4932ea6d3080419553678b7216d49b2c4d50895478631191e0a6c719a43118d18a6c33ffc10c53578cfa0c7c1c99356a60f4c1c06d535f863e0eec1c35235863e0eec1c24011841e004427a9234a6bb080497d535b8c56190a9acc66d0ce22d829abc3850de24d3a382c67f0e094c6e1ff84aaa5ff1b2497f5033871e40cc366931aa6ab0be410790ce8eb73f5c3f0864d0eb5004610785d1236e00449a9c64b25354d461ce86e4a69f0d946b3534d841e08244e5534b955e4bf45aa53498aa631429a3c6830aca19929a2c20f0412274a9a1c6f107094cee32f865b26754d061c5838705ce0a1299fc31524054cf610789c8a67708ec2de4f8d873a0e2222ec46308ba3e3299cc66107094cde7ea8686a66b04549065313840228fa2b9d3130ae54cce10289dea237446c14253318cba16e2997c3611acd4cb610082968dcb1b94344532b863e0e328dad1b5246d4ca61799302a64f137461149c1841e08244e0511b8abe446a992c23f0b714c8e02e842aa64306e47e4531f862a1f5c8ae531d81da02a2728c507090d384632886530b6537be6f78e5109a2384298dc3af1b3905ce0b983bf0a4e196c36150d1862a43428a7c1b9229d4c66107906f8a9e19b48375317862a19d43715315845610ec76451618b1616142129160a627483c19851a7872612540b88dd90a4e197c3319019070e162417384b1050a06449838023234d4c46341835aa61f142c2878bdea61b148c332530b841e449e8938fcaa6131a2c3f087ab207a15cc27a8330a5f30e4c0b892f8a60f02740e68190a60b1bc46b3530383720f42980c5d724714bfe33c86be8b8719b42e152fd841e4bee18a832a9bb30e4c6ec525b8816496a612c50b18494be629392f78caa1aa297ac4d101b54bce1c7831f07520e1a978c2f305794bbe2858afea5db0e741e552eb89c605d429352e7841245f24ccc50b13314b7632e8eba8b87170c34452d587761a043615193863e464a968c405099a129a6cecd9d0d854b3e8078385035e05e2963c0011169449e18a9126a58b41d4196831516454b0e01784aca5830e5489652b58f821e4c91b52b38d9240a2956c001117d226e000889aa5534abc2c552a585ba0a2a94ec02d005e0a2c06c84aca483035406b9240a52f1da48a3c161228d49de0129276a527199c36786a8a5230bcc1e8528b8f661f22941c1c301b549de06984aca4eb1034256525f8776497a938c6cb2479499e36686be8013154c3368008a4bf1a0436352578cfe15642de525589a20ba4920524383f207ac2c25241851600c4256523b8a16)) (q (ReplayFast.packedGroup 6 0x44ae25d912b09263fea976c66f115d4ba6287850b151d4726287850b17b9427e13d83250d96141c9e55077a5d20caa6b3c2651acd37be0b8852a9acf122c3024bbf957e083c58c48e78d96150c2a58535038d1eb62a88600866b134484f427b977e1eb413d8325177e1b4c0eb83350726239c33186570d5218a49a08d6691cf239c6b3427b864a2efc1c9827b0cba075c19a86d3075e0fbc36082f30c564c243f386e723891eb619286d303ae0e4c1d4907684f70c945df91f70da6075c19a8393260a0ebc1c283ef07da099437882dd050a4c240fc81eb0fc21efca03862b0d821b1432885350d5209ec2a587ad0c51239e0b888e723912efe19a8bbf063e4bb46f78d66a5db2efc18f8313066a4bb498193530aa229b42e8867115fe13a48da53538ba24a6a981c551158e17443388fcb236a1f8427487d6a5db2efc6f7c66324ee0c926b3d30316112efe6f78335177e359c58480111559359e2e8855125da297434687e10f5648dc2748aff1ace29b2976c5510ba20be49a985d1064a1b2c57e866f0d0e1f9c3f586e70f02190c315862d25da2c1a6b3c6811acd4d4e1079114a5db19fc97686c0977f0cd42e88def15be2efc541820f1f194d2e33786e4a6171a0c2da53098ba21a3219ac33526124c2a9a0c39302e25004295530b863e198c192927718862c2c2a88c2309ba4c2a984d309064a19743319277089a4fc45848bbf155a2fbc10782f9082a174c98fd4130ae94c26192831f0626198c93b93f10aa24c7c5508a6d26122a4298fd31f0aa2083c28b9020a63f154457e8ac715da4c2626e8677209641aa93bc53322c54476316911ca3930c9436981d707264d041c5938f0322006c8e4938307e50ee633d9276876f0edc1dc856aa60f15441078315282149de3678513223f17ac34a502b8d9e144c2a5444d8d9e145c22648e7872605c41c383ab075a15ae1c99277064a05c49a0902b0046036c24a85311be90cd66f7833511ce302a19ad305064a1b2c1c992770ad60cd40eb83af07da0fbc1c282dd050a008c6c8854b0a6a036c3d6c09d0296065219acdef1782310c5578c230aa2137488f866b0d0219fc5aa8c4105f2170431686430f961f343e987d70f5a1e042cd83350795447e6f78c2309ba310c2a88d6726162c2a2b5cdef064a4e041c992770cce19e49f693090cca4c1c011802500d601c42b5911f27394c1e1c983250d96199c33c931f077a4c1c332530587260efc0b483869acf0c94365839326ea0eec9828d67027e152a985cb5528164d2a983c1690cce37bc1c99277064a4d4c98393f10ad6006c215930aa7e31b2c28993cb83a2152a9c1c14b0a954dae0e890aca60f0c940b483930aca4e0c051936b0a6a071c93a819500b64c1a9b5c6cb0d7e152431c81c6a6a7100c2069306a23f144c88f531f8c1a1b02985d307272612b2984c1690d960e4c32d84e5004a100c205930723a70ef48e98384a60f1b2c25c8181013a152429a80da9bdf0c94365839324ee05c42998387268205cc6fa92f9077a008c6f7902b27ee036a981cb5326162ab295ad3530ae11bce2b186f2a22b061c2b845038a061f7a2b9c3bb0d02359a1bbc74d0ef50c961bb83930ae60c949bb817118650c962b9837718660c942b98377161a2f0c558839302e24d7c612911516ae0c5417c9302864b15cc192837718914346a018fbe830f1ebc0c344d98c72136284ed2b5280d3e3684e868c95ff19c498f457387263e3457f90d126be05c49a68c370ae619bc60d50d1a1a22ad46148b5b041e142c89350d1a22a15442b9820f154629bc28584dd263d15ce98484ef09e215ca57fc39315fe4d7c0b88b0295ff2bfc26e8f8d0a1619bc588855114be2b247e587e121a21f5c9838af69f1b0c941c98c4f156e30ac589820f1f1a2d749af817118714c1e1898171260d4d0e1328296a4231a1c84ecfd523f940b69b580daa04348447594f8d862a154426e909c864b4ffc19283771865239e3338f8c864b503461b832507264f2a192d40d178e2ad41c982f9064a2c4410788e720422d6c18a90cf202a0e746258e870c7640b40b4940e864b0c9433383771f1b0e4c36493f0864b50345e3940d156a0e4c17c81711622083c810930716b60c947c690ce9acf0c7c9a18d66a8271ec43d587810f960f2c9ea8642a7030e4c0169380a13b19dc84e92faa8231b8c3d491fca81f1b2481493fb0a7950369ff8aa70aa24ffc81090d19606083c60d8b4d25f619dc868540b8cee0c5484e54098146065284fc093213d4ffe333837707261b2435493ff0c514cf6104933ca80f154430154058412483aa01d1fd0ea61ec2a00c4b303214ffe36486671a320e4c0b893f7260e198c192852b22c60e2404984b30a5a14ec1de819119e6073406d520fa5f6483c8fe53eb862a4a6e1079227a53647f21bed2270c8d0c96192837d27d54ff62a986750c5a08ac2cd53fb8d923a1c26b9028a7f304cc09b818ea60f4fdc1c9927726820e2c1c3802305ce0efc98353f78a72125429453f5899e14f29f9c4d124b612b2908c32b0b7e48429f8c6290d514fb69a0838b005a4fb29f7c40908a54fb601884e503ed4fae74382e905094fa6176925ca7cf160c02e8218980314649f2437786ee3004364936315ed4f962f68eb2a7c71b9c3bf46e9822a1ba29f0c52d25fd4f7e06c82e9103d) (ReplayFast.packedGroup 6 0x150497d887e89ff238c2e583370c5619b48fc87e70dce13fc9de88a089ff0cdc06980d10c7a238c33691f90fce1ee42e5862b0fc240f427f8f470b36153c470861d0cd21b344368595247e22422cac6691636402442944ff86c249ca19bd3e11ea6034c067806f0d0a177c8e788e30cda47e43f087e70fbe1ee43b18d4d0d9a21fc7a38c970c5a239419b833d06260c7444883af1d76207c76f86c50a423adc2f843378c5a23947a98d4d10fe1b341ce86c10ca2233487580d1018201c4037806d0616214c17b8ec91be6165427f83370fad325e6a68f4710fe1b3447180d301a2033c03780231de6166c64b85f10a9a19342a9833d11ca0e7475b861d0d82207c36286150cba148475d90090505495e8a6827926714536310914ca39f000445a806f00e216dc2f488e11ea64ae46a6854d10fe19c4a454f5380de01c47a9925711c216dc00088b50bd623a4091948d25a621fa7a9c8a10182034418788e31ea6473c474866d23f21f9c37394909ea73d4c9f0c8e9239f4f846794f5391c60304068830f00de228417d8ed10c5a23940388ec900da37cc7a984fd11993d4e45088e30cda47e43f386e70e82000445a80c101a20c3c17d85cb1ea601bca4788e10ab61874a488ecd04be11dc8e7549185f6172c0388f390b2e190a7a9c07100de3d4c79e85971d9d523e342807100d615b40c585f10822120aa46c8a105f60304068830f0ada177c342806f06665234472948f1e8e17c4767548f80e201bc2b092b8a91b19c42a8948ba16e21b2969c5df00e201bc036868325a616f4330835f073a1a343f58d4d0f0241e445052d38bbe18bc472855125a644527d8c1a11f61445e05391169b231b4c6c850e38c4e438a92ac60f24a9123e1c8848ea467187c9194ee181c23b82814c6c92051519e3129466a91319f436783650d311b7603286dca57f039495f52b780ca4adaa43c19b2895473604391cca2f345e483a5485860a0c0c06d547f8d9651fa9acc05b220545761d783ef060a4dda8a8c563089540a633c86bf05de40a25a9c67f0c761b025a0c6cb0a8d2cb602d842892af19bc8ae4885910a1b2c5a98548910f14dc2a448858d962d4c4428b650a2e150a442c95716a61fec0d486cb0d7e0bbca428b2d073a06e4443888503b2036c31c85430a0e2d025b0c6c105d2474c1c4810f02f12d4e2998b5296834d648a84a7383ba52024abc67916ca5214596867f16c219ac32881b90d96171c34487eb0f024b8c5398b410d520e644ab4b418c4e2d0283dd07b0d110f3e17c83cea90b075c4ab5483892a14928e0c2e3238152061da83b301b541ce36583b30d820b8c839547f8a661522a3ec2c505860c0c1455131813644c2a3dc6151cee16f2a3cd4510615351e04780930a5534fe62e8d3f1a8e355aa3bc12f06b551d632d865d022551ce07580aca8e3053c0ca546f8b1616142ae8428a8db198432c83588b5b16b4332546b872e075c0ca54698d0616e235ac6b516b9519e2af82150b09490e921828aa8cb05bc08d8192a8c70c8c0be510d806605b49c346d9a21a34c475686d904963b62a30d2950dc9517e75f8d5704963bc28f9c55323e551761338296a8b7142c2878ba2a48b4914301544184025102a2cc28f0795513e10c943a9aef023c048838a9adb1a840ca43878126513a0dbc1b7070d358e6b18eff1aee0a4c7504d639ac60a3c14a8d6c9ac7358c1488e96a8af02fc0658306a8ab03040688306a8a70b74143545185ba0b8c30a54338ab61614a1993e780ba160a89dc1eb051107b633081ed27cd3d360d7817c9ddf00b489d4d559aaa3bbc1278f4ca89f0ffc019544d8a1e2dd2a25c0fb024d5126173828a95b32b64532544788161292a22c357027e0d7aa21c2eb0481425e07e90ed212e3ec2a20c705230641c26a3c4591a8d50fe1b4815aa003138c0b79001276a14aa800c5250a4e129c0b79000a87b05ac293543b800249fc41a54398cb64d9aa1bc68328561992a0dc7b30c0549fea0d8cef24fe3a12a1ac20104bd2c6e100907095b32b641338b1aa867156c30c90550b0950ae1909432a83750aca0d5433864600caa18c001106950be1768240a85b3b64756824b1a6150ae12a824919fd50a60b581c3031d509e69994259e4e093c76d5423832a064c0e1817ca843029c25d46d99a621b646be541f8cc60d5a7e0cfc1179150760e88544a8373b1493f8d1ca8330ca4201541782d614aa083c10702121992a0ac5190d2950460888664a81f179c33d85b8a5070734941538fa71e3b141298d1ca81b06440a28192a817355c3e38d94a8030d941ab53ff81360642926c1c701b6026c92653ed873e433a9c7c25104b633fa9c1c3990ab6188413c8615270605c46e586bd07114e0e9c1938f18054e0e9c793830c420e649498c0aa71f4e3c2ad862104f2186404986150732029c871922d09360b0c1718215061e030407a803302da06429c1c6210ab609e430c861509a212941ff938f0d0a160c2df80251fce18ac1cc9383018a026c16082f30fda18bc2fb84810a0e46bc346539d8d7219929c1c55b0c4209e430a861909a2024c1cc863701b60efc9c1538f8cd243ae310900887570eac875538382d20e229c0c015004a01ac038842d09014dd68b18df526a71384253502f8da640ba9a0c2e30d814c2617c83d10372152a981c4d3090d)))) (q (q (q (ReplayFast.packedGroup 6 0xe22688c5bf203a3acc364867f002e0234015808f0b7e50540a58151085606347768816999747a44794cc5998a33ac14a8d1098bf19fc2b094c8908316fc4208ccb011e338c0488d1718be032c05f92df0cfe350c35886bd1a6a41841b686a7113248fc8aa88ab061a217417c8d20a70f0db469a52df811e024ca875061811e338c0488d17003e00ac00b8d35270e0db444c4d438122345c0498d431a9616cc2ff856111f5332e2df901d011a032c05f8017012200a42df90612446087c6788ccb232f0c3c15d4ccb811a332c0488d170526515c41582571a4141862c68809019600a411f8d03002e542c0488d17049a465c830878ea32f024468b81e7011e338c0468ccb01960324149919704d60dac96f4841aa1a17042e58840aa2323cc2e2884aaa1f14a446f550d908a032c00b80290482340c126950b843e33c28b0c62322c110be21784ba865300c40178328aa13188c2c154d58ab25352878d237236a1ec432590f0a26b0b0c16291350e11523601784e1266f14aca468524a6034cdc91b45d78bae4c02a62c5d9298940b61cc902caa0f12542988524aa0b156c0178279064e453486d900f09a205d425255038122024c86d550184f20e4424794ff858603bc05554fd892e184a58ac5d10b8e2c52a7dc13906b153e60738c9aa14b42942da412981f604a211ac1e3049608d2832c67120ca4bea9a6c9df161a081452f5313a69a4c4c55854f78c9a0caaa7ac6690cce17e2a79c669009e087c0f5821b0d4a1a8c7588fef058153c60b892f2a05b521481654ef83ae151a825d04b0add53b60f18233859608ca258c4b1085953ae37d8098a9d3068ca25507b8ce241eaa73c69d29cb07642a554e387e20e92a70c68306bd537e18b826706e9537631085610c29536e76d8e1706763d6a8d8c5530c5a171c8d852dd8f3a50d23d3c1ab034e4b722cdc3150cea08ac9b4859b0f4e1d62a6cc5610c5e1852978c26525e1500ea01945c89ff0bcc27f54d785f2504a868c26721a1535617285bca9a70bac92e54d18816147425654cf820e00caa66c3cb243f18ac90f54cb841e1d6aa63c6650b7a07d4a6354c98c5e16caa63c2eb069a08faa62c2090eb5530e3178d4ca98318942c251c189ae4702a5fc49d1be94a3e26b84cf224106de0d881b6a23b19fc31785b49d1f172488e4cf79d1e4a3c67b4e8f9d1e093c1258ea49d1f3a3c12a8ece9a1b095c1248d0ca97b1a9c0c85473806200a4011801b07264c3a025c04b28e552ee53d8a55041226fa980d3010a1e4cda986d30d071552e633891f88aef188413c8389070a198408785770c3152de311858aa96b14cc9b854b39eaa164c76954b18932103aa0fc65b283d52be0f48351234552b627e9486a4f300f41fc92792957037c03c54a98c7a135c36154a785d20a2aa52c6750456214aa51cfc5073e1bb2a50d4a11d5e3c9c1248edaa943528412b824d1d89528674c82511d09527e36694810d8536be5238daf1496170452753619496279410789d2962f08041028b1690db21b43234a478bbe17442e38a4694e34d84565820114e14d86104820514a5438602793609b5f17542e58c50838303846d790e10381486e90d80da80eb00ec03a549d872e0642a4dc1f70505178e0d7838122111436286866f0bc61a1c81f9368a933133c9315497833622d29dec57f277952560fb9022a9271a142fc4de3833a378a03ac25500e9000e1298593000552461fd84c3087d523e338866f16610dc618e8370a91b06c40bb5419806200bca0c50838336420c092475581120b241478754a917013c10f8219284b18942c1541d87321884949540f8d9e152a266c5590bce1612172c1f105ca08fa202c4cd080a114a3a1c4770e8540ce30e9032868301940338340a7df127429545278a66149a9f0c2ed04894ed629885428eb71d6c95ac64925691d6e3ad8688953f4ed454f85df1389431e18b90c6a77b017411053b5938a2a649de85bf276a44fa9dec5e115194ed633d85cb15394b4e11d8218881b197c293852b081a4ed294fc4cf094944ce30f912c8b3344cc2cc5273894614928e7c76120e146b61069070a2c71454a0e44ff8aa21ebc3dd84ff0ae1452602e8386a27f1b3c289869484ff01cc9c7942484e309fc13883248f33069c0bb470b87f6130c034808b033e1c2c3cc848ca1d7189c18450b783e6114c9f780310696090a834c4c307f610f20fcc287050607e430950338ab61852472c8e50ef53d5e76c833b1ead3d4e07380789e8f19bc96b4edf84124052508c0e50f7a00e45084eb98ac245326f8c16111c1325e32e865b02e2458c1c9913e91d3183c25348e58ed22382471c65b20661492470c31706e122d607281bb20d201da448c45b1f2921b68d68688907b0c5c3714123824620f2429c31d073e0cf227fd40703fa099415e433780e201bc036868328d219841af412389fe21b400088b510a623a42ef88e3024617a44708209066e23942a891fd216e1ec4338876110fe41c42a08890866f13fc317833691c719fc27f48cd87224522091c85311d2177c43684ff00e201bc2dc927d0a9a238410481232229214e00088b510da13fc038806d002a008c67985950bd6238410f85d5041237c494f8eb88b2b1564038806f281d13fe27f88e911c6000445a886d180223842a782091ac21ec43b090711122) (ReplayFast.packedGroup 6 0xe6481148a78bd2189495748a58732026c0ca48998e0a460c9b4480b8722202a44acc8d09e231aa449c3f72315222633490b290df066c27e812a8057022401544b180ae19a4258486b80b6047a258c3ff09612166333901690472164333882290b319a4333850b189221461048a449097142c518484589fa13e463c4841995e13c4638483b89aa114a415c50b17c1208e2858b129027475c8ea82c2887b199c1b48ca6801f02f495b800f087909361268eaf1db6092c699424d9026094c1268cee90273a1412c8cfe901f145c34a480ba01e06bc1c24807a71e509a0f6c1ed04351c660a9825c8df309341298cf88747043c0bb425d99ee1be412e83a319ee1be412e8cec8dfb275c4e08a088df333dc12b8259049a33f21d1c25119d10b4e33e93be8313040437e86f90dfe1c3438c872920b641440b340c981e6009e0288080803f024c0468027002e023c06481150312047ca5e880b03220e4c25d801f05a647ec41342d390ce203c00f41898192009c00b811f019205040a181450372045400f80930122023c0e881cf0312236c29588270cc60e2c43782d321a6230a169c08d0122208c1d182d322f235f469891ab1e050326409880b100e032446148278a162342403c1d1003e177c40348238bba007a064c093011a12ec353920923f6032405f881b03bd205e285886a9027007c2ef808d011e063440348119f9640c47e2480f911e3d1c460480b803e177c41d43a3803e174445242d3803e1744449401f803e0e8c47540cd811a024434f86a1058500ae16986dc803f0334015801f089616fc3d2c5191d650e8e00f80cd00560e8c22583b908a51d2e1c78d768bb71884874452f8c4e3f821d1d1fb11bd0e86049809124c90d1e32e86610b650c1ea2e826728361d2a0f2c2672945020e2df84612591007e0f28083003e09fe2df8292803f09fc00f8807060e16fc0a58eb2860f023404785bf031a0544759401f84fe206c2df825b04b23acc00f808d011e052c0a8818d1026204440793ed1015007e36485bf1d6619e413f801f0192033405f80cb2436206c0468091011e50540a58151031a0c1c8078841102d0c1e06580bf002e00a4183821904b909fe2df901c84bb094c12d82591d05020e413808323ee23aa041c5bf03ca212c041801f0192033405f80cb04fd020e45588271096097447d81e504b6094c03180cb017e024c0468083012200a4047834726562264297830710ba099c7618efd1df635ac77b824108c2130c1fd80df07460e842c6905e8a5f032c05f830f073214ba1a3c8271096097447d81e504b6094c0468091005209ac44c83470732477c15d82c124121894894452f811a0244160862519950d1e06580bf01220c1c42e82671d860d1477a427fa4360da4187827e851f19a4134c625200d0976a8185d511e5079612e828f04d2079491285bf0a5e488c06680cb2a0618f401480cb04820d1c42288a705f6348a1a3c5db068e343a385c31f1aed176e2c8858f1dc50d1e2c98d4a851f0974147826885230244047831f201d0a3e06580bf0b7e0c3c911922484bb09a40f280cb017e023c2df855928d2089414782f306160c3c312922325e64ac44258877113207f412e879d20e10a3e14885bf068e005c01485bf04324ac41478623153d0d1e04680910c4a0b041cc882705270d9480e4291817e005c2df80810a5e478446342699036477c0f285bf04d20a441498873068e032c0148247017e005c0408219075e3004425836929410a4e0f28269052221cc1498347811a024431288948527005c01485bf04320a3c42e885910561b2433c94150b9e2142148c1e5019600a42df823f0bb50a3e0468091198a0a44660828f198d0a46148829319d909a60f2950301260234048808f0b7e206c1a388ed111223ec4558c6f0f4a479c44c88bd073e338468a8cc91a6e347c66b826901c61c2a3d2d5030196024404783890f4a1a9c4114c6f9156222406580910052023c47b824718de22641c48393104d31be45e839f0b263402476c1e5019600a42df867911da156499248ed9d0e540c06680cb0c7922f6048808f1a2e4e1c67148239b064ac240bc8071046173c40b43478b7e0d1c40d88ab1096222433485bf078e23b444c839f117923b600f80c9019a02fc065921b0122023c1c68d4306d2198c32e90e1294122f61e3801f0192033405f80cb243616fc45e88f706d252ca45ec0bf003e032406680cb2436176e2ac867f0b7107962ed81e4912b0e4416048738196032443945db8bb6332a439c81b0789210632e8c6e8f4b16dc048808f071a336499845db8b7e0d1a297c67d017e005c040851927610d7613382f91d250d1e7598153203909ae048808f04d50796048808f0bb60794135c3bb265507962ed8d1110821e94a88858f0b260ccc065808d002e0244014808f0b7e4074120821f19d233ec66f8cc31a1e079414983471a023ec41ae826a868f0d1c35e8cd30a5e342a3d2c0cb002e0244014808f0b7e23b447b88952446229c1208845043e21cc104907119ba33ac674903d06da094486645db9a2221043d2859311da23dc2df8eb30b26146445e85db10891e960658029048e341a297c08f19be067c0498d0507f6130c280852f0f4a1e5424651e98d3e0b02830c091011e34d2688c8411a22332a6a1c091011e0e441c44d35871e)) (q (ReplayFast.packedGroup 6 0xc5c3bc89b50ba61054825854f136e0e644c9854d0aa226e43178ec08ef30e64a8e8985072a25d44c986a10ef215348ba89b90aa626dc48a948d0bc254848bb877eaa430f2c1ce8533209945d63539175093a12ea3bcc399133a0e544ba84dd12860e444b183170dc61de448a8eeb2a3f06e4a3f551d873226bc4d386a12a3714cc85355198412175483b551789a2498aa8ac6810a661feaa89c27703f5544620485bc879b05841e654a597f6107c2fb5039873e40e4a52550f813e54363538fe0a31b06c40bd5175a1c60e6415582b7231a45d487e550b8ce24102a77c62f224142c607890b0a9cf19b42e68688a9a317a49584ed99d5a3c941248ed898371a84317926118365372472c3990bbe24121e6c8e50799532620f8cd2a9670da40ac54ab83520afaa46c2fb122951f612091d705be0aeaa2bd4570b05518e0fe92b0a8730054010806b2871515e8ac82170b154f06a3393c09c831a141b44d119c820db477f42eb9a220bac50c5439823e056aa13c7571ee90dc61cf8370a84317443ad4e5d9cba18fc73f541b862e489aa0ac66106464f029fec6a70b12334c20653fb8b1211b42c253f585921cc2924d2490a494f8e32e86570cc632ba90dc561243534668d58d1891f7131c47d53df833604aa9dfc499291915de1c885769a1b09546865001805a4002898c39722614d6e32f935aa2bf188c8af509f8ada427a13dc56d04f54d5e06a9356a51b130c94653b18da653ba34dc3650d3544762b0911ca71f00dca5553878a2a539a513c6cb144d43e630e90f896c30ef45b0510d872644329bbc39528f9400600c9000a12f068484b535b89c250e29abc3b327bd4aee1c7937682e714ec0b9524f8da6493a68bc5211a2d0f6e18b92ba87a70f4c1ed86a8a68f14847fd489388b2224a50cc65b14314cee311841f096d4cc623d9298a6570bac1224d19864a189c68c515d8d9a0e3c8ae532583a60fca1f5c6cd07d543263a8829c96231224864848692832504588504f872e413a97ac23b03f54b7e0e88b098a2e503a4a0cb091281140e2818686a59f122c25b4b098a662c228d7d1af0d1125063658940a59307442a452b78c4e45524a0c54903a22502950c3c124c1499604f912a9f8714cc97f4247848e3f0c1c25015841e405225ec6230932107425e5255a44a036c29d949ea44b14e431a9266a43718bc890861b0c4239da8f3c05b085547762e593fc848f0bac12351c385f63c9a1f5c3eb0d8546f6373935aa357187c68c519d875e0fac9b84cd38c3a334a60dc39d1835466618e87d6a313083c3d5903d230753dc2b8516799ee197c9f75113a98a27ca674cce90b6943be0b094dea1c3148425d50cd833606f2849c19b212541de18b90768153156c67b862319a648cc0f58055054e02a2845c5a527c1289e33f85350c721afa3dbc41f296d0fae36683ed07d64704360444b8f6e289a204c4090895422617590ee800f066c00340ed805a00c49cf9161085502be07680aea0a31b4c91f504f86c2477266cc29f19b1413633f86c2857f0afc36140538322014c0c7503184ce4e42779c39104f254149c192ce8feb188496047578fea1d5a760c61f25411dd632887749d2300c4141828905d213ea6acc3810e65343e8ac85868df3188413c83910585096612c8ef31d82092c6ac42598df2343c12c8e90a02f2c144ee8a5d1a722c1a807c3af27f53a162ef91f905f6422a34dc5190cfa1a6a130c5df23f242241304d4b8ab217a49ab4c1b84ca0dba465c66f18362326742866f0ce2192c33586cb0d7e1b045a188c9119614d429b839d07820eec1d88b871766352c8078c1d05f60f2c3bd876906de09948198c2104ce2a849268994a01f19bc6a594c515f93a4e1cc818e9d0b19bc7428ec31d26306a802c62705760b141c8925509753f8625f84bb07fe12b277ec1d922253a4e749866f0ce22d0c5d983b106c2342c4ca422f845e0e121e7c2f9079e4f8c3214e938d9618e431d862b0cde3a4c29b88c91196036c77e8f038a0e539277ec68d1dc71f9c37386409d271b2c33587fb0a8615241ce85071d253b0e337866d183d3a4e0dc92509d0b177c6a5c66f1459350e049806f05da4bd269bc69f0d4e0faa68fc38f07d9345e0d893f49a2b0c7ca314d118cb6198c1ac4d0b8da60e5c8b34d078ac2156c2f748c180de2302682d06306553406312858899ff18ac8194cfb8c3a0a0491490f899f3188413c861899ef127487e40a98152031480f828499df187c313832499d7189ca104ce98cc219641ab43078c5a154c1834ce385de470a383c0e90e0d1e0e1cb83ee8eaf1e0c3ab4ce181de0a848de4cdf818a08fa03ac125209e01d2460c1e9118133760f4919c918f0b943e782c2846b08d401d88c683eb07d41204cd9809e4152383c2cf0e0d335e23a85a723121142669c55b0b1116ae08781110b5516c635b86648b5716ac2d88664825b04b4802906899970c8c0858351199516b62d485ac999749ac378838c99930c8499d9346998f0b8c06d830f09ae4792662c24f1ea5330e072807699831ccca634caf83ee0a2a63cc5610c1e16d2638c7170f22110a637c67f0b6528c6802812a91f7140422148ed836604c2475c1e9233523461a7866508060434272443f87f610fa463d04d00f1230e03580f301b523062019198917b133ca6848ab86f2) (ReplayFast.packedGroup 6 0x3c04b868308de062410c82a701f208f42c08ccb0666163422a8359029a3784092870f0e2e1c6c3c8823f292239bc01f8dcc847f39247c290ed1e1d06360c6815882eb11ec09a938f00d602f400f807f016e1a0c027846f0312106ca158175029a0d640c6c63919c505d60c6804f03d201ac23d80bd003e02dc09a868308de06249c7841b043208f42c085a911123c4c026906d02ea1c7c160862f24d9063623d8135271e01ac0f48479017a007c03f80b70d06013c2378189083650ac10c841f0b5222243508399072a01340c6814d0a96262a0ddc50b145d025e05b80971b3d06361ac81591ff2150c0d481de831307a43f9821e826b07a4a9581e9047e0bb4237847b0269058e23d800f28e902de23d80bd003e11bc0f4804f00d602dc11f8c7d05da42cc09ac57d18dd02de10f812f2451025e0f4847b022a003c04b80b7026a013ca988de51c1238646f08de91b6a03f41e480e900960a9c0dd8dfd0e4a1c6c8764135826a053470940b7a95e0d2a04bc47b022a003c05e801f08de11540f4804f00d603cc8ea87cf05be336485a82b111d2163410f87f3051a106c20f9229199603e40978e271bca388c6fe8d5d098610fc3c4871b0df643b47708e191bd206a4663403f80d6013c0f4846f001e54c403f858d08f211540dc8de1007e0ab40c68163012e1c7405b81bb1bb60624a4389091b023cb438782f527991c7607d845503d21f3c16f90b505620ccc10f828d08361fcc8928ccb1b0a54a46c54163801e06e423c846f009e01ac6da8de51c46357470c87cf19b203f403480e1263637f40b184c31c4d0ab6027800f037207a4a98804b0e5e0adc0c740978372378439380970e1a3d9ca2540b7816e03a479c84fd18e252b20c4c0fb009e11e4007807f007e06e46f0858d08de11541e48ddb1c7e3ce4716871d055a0e7c0968f40812f03ec39387250e1a1c6c3de94ad0666391c17290ed1e1100fe0dc8de11f0e38a472580fb007e36344748f45079203a40dd87270e4a1c3438d87bd21da0ccc1728f10807f07a4070803f0fda062404b83c9051a42d47a24ddb9ece13f41e48f389b6b07a46f28e091aba37a40cc87ed079238641a5c71f1c25003e22a80bd0696376c6cf846f1b9a11e46eb84fd1e96013c44481e900d63dac17287cf047e411c6da8dbf058e0bb46e280891bba068c264800f01d2369c0a68dc29ed7087c2be8f129e9707a463e9443285e0ccc6e28ddd0346163c21ac4c918e204aa1a5c1e900d602f400f804f043e48a408781110afa10d46ed847908de1154444834b029a3d2c1998f1323ae0904a1780d90866384c7b68f6309fa04a438b879120d23daa7b3ce1909fa3dfa7a5c1e9017a1f3c11f82ed1e2b3dcc31f8f22869707a40ac866506961f3c11f82ed1cb9283e4e982f9141d10d647f81b91bb602f400f8479009e01ac21a8e4f911207a410f81590afa1604a0a92290696504221acddb017a11e4237845503d20b943e7823f18fa0b1c176858d29ba38b431f8e2f1e2a3ed47d280fb011213f421a84c709863edc7d683ff268d38b67048f451e723d2ca5684fd1c9d1e2e7118dfd1c1238647178069231602240ce84c90f161c1a6edc0bd003e07a4027806b1ecd02f605e8ddb1c593d9e085952c9bb704ec7b848e9855e42d23f6c03f2182089a219c3ff083e40cc25342ad87fe013c03581e9070e024c44482ed1b0650ac474841f271d05d63e780f3216a0ab416f87ed06c241b4a578432817b54cc23c846f08aa07a405e8175047e411c63e82ed1bb639cc0a68f669bb716346ed8fb31f123ee427e94e91c9f13246384175aa6611e42378455009e22240f4806b0666376c7d98fa309fa04a410f87170836160420f879120d23eac0498387282a05d447487f32066393c120402b834600aa665c09309a21294a0a8cca9e27106c0479229022250da05ec19b2a6611e423781e91bb63ecc7d180fb09fa54d417287cf047e3c4c7a482c705da022407480bd09923ee2a9ac45508de3e8c23c8fb309fa54cc6ed94ad0e2e1e448348fab03720484027806b263707a41c3832307fe222410f81590afa107c1a5817511d2199481984e3263554ce0a38f70aa63107c10f552f851a23fa084c1092322087aa96d229043d54ae027821eaa5313f4096538f809e42ca0d5c54b0356150a8d8c66d236138d667c84d12299379e02a821e9bc7035c252426d83b203da0f3c1e705a209b22b4c6210ad209dc30a4de19bc2067c0cd81a31c6937866f081990342379a6f0cde31bc101e603c938f0072356a117c22f0719332e0378033048208fc271919091d31344a17926309c616b2308c5e90fe512ae26888e882eb024c17291d70d0650ac30890530956332c0ba952789c6044a6d8c0911b610dfe0d7837f074554961d794cf871e0e128a0d1f522824e426fbc50f1525019e03280671bed337e66f8080809b01ac02694ceaa47046c0c6552180a210b2a13c5f5284d543e7da863f1e8952362988528a383132445151778d82470436151758d3e4f2a4dcc6cd075e1e0a3cec79d04c5264e13c903292eb189c25f477993260e644ce87790ce626dc335951d130a0e544ba86a1122a52342f089a70a66548435f91bd0efd264e1cc89ae8ef30e644d783990ef2269a4b1c6a10c5e2d4ca8780da8ef30e64a8e8985133a13744a1839112c6))) (q (q (ReplayFast.packedGroup 6 0x38bca57813b1eb90ab6146804f001e020406291d103d2337c1998fef21623ac4a6e82ad05920b1c17f813b027a3dda164c2c905aa0b3c7298d6b1dfe44940a48db285930db41648f191ade39540a491251b6d0db67a88d791cbe05248928dc085ff003c7f782c705fd0ab6027800f010203148e8859f03d2337c341858d018e02fc7f7888900d60ab416382fd05ff38041648e0e85fb141c027800f010203148e8859f03d2337c34180c7018602fc858888900d652bc1a7821f047e179c175c1350a8a446a163c00f1fde0b6c16a82cf1bf252bc77b42ad817602e419984fd02561c5c3c8844507ea0feca15823f095a3eb416a8f0e84c3098479f82d51df5098616482cf1e1907ce0d28501146223ea0d1c19b034639920dfc1050a4205020b3c0930cca102c02640978cca00ae28e84cf288d003e0b1802b028e07a4027800f012e50bc7b941419a2a0496117817c810f184c156400f82c6013c0f49059009e07a40df812102c631f4a21802b028e51b40a083df024a335c12082eb01b20354065833323ae18ac007845511121a04363804d026a103c29081211bc23c8c7218065010e040482d870f0e2e1c3438d879102ce098426481f30e0e39e2130cf0906da3dfa0f9c065099213f487387071cd1058e0158147037e048400781e902c631f4a21843e825b177c8e14125829200aa089c4c9088503e67d284411f2d00ae0df8121001e07a41308c7d0482510c062802b220e054c21f402b83d2003c130942f00561bec2d5402b84c207a4a2183df01f23cb407c802b001e098463e81e9288606fc0908113087e335c7bf411381f200ac0f4826118fa510ca17804f04821a04363821f01b20354065888900d607cc09a82fd047e18fc2bc8f8281f300ac0f4826123ae31f4a21942f009e09040df81210d021b1c10f903301b20354065888900d60494096814d03e6044c17e8333026a08fc31f857922b23c2c7ce8e7301f21a6a096c02b03d209841ef91d718fa510ca1792610d3e013c12080c5037e048410c86a10582003c365857d01aa0ccc21f815919ae077c0c08e471b9a425c7844125824a07a413083df001e04b2089c8bd0cca15748ac9347022504b679a84f31b7d049601581e904c20f7c63e9443285e498434f804f048206fc10c821f058e032c199800f025a0bf479d8f810346049438a83f1074a0f247b2814d1ce10bf61308c7d009e07a412080c501b2510c0df8121001e22243b890b7087d04b603580f901f6515c66b8dce805707a413083df23ae31f4a21942f24c21a7c0278241018a06fc34082190d420b0400786cb0d8e15f410f80d901aa032c199806b086204d40ba802b025a416c17e81a3024a03e407d915900663694290840e85fb371c72287bd1cce06040ef412d801e06fc0f4826107be475c120944318fa0ccc027821f0afa50bc34086c701aa036409a802b0ada11543878785025a3df46e383f7008e105a096c7170f221c541f8870f0f2a003c0df81e904c20f7c8eb8241288631f4199804f0afa50bc34086c700d6032c06a80d9026a00ac0ba82c703460e941d3812d11260bf477f8d11092214847a142fd84c231f4340804f03d2087c1e48f6d009e22240a681f321ae3a02096cf3707923d840a68e6a8057132422a84fd005604b4873878d200613cc09581a31b7104b67958dbb1df2068c07d8129025a1c5479983f10a423ec471e402b89fa13243928dc91e0e3dec07d802b05fe0bf4501472589fa1154873878d200613cc09581a31b891c761c883848df73e5c2798ddc8d3703a4262802a8b5750bc7da457d83d20984a178d4d18f9130e17d82f911f90d4e1fb834a84c307a4027905902c506fe00781e9037e098405e81e9009e01ac63e8241025e087c0659159291509860df800f03d20d4c63e944304c2051c21f4261837e0d4c63e869b03d250bca2183df001e013c0fe822500e6087c87c843f029a0d840a984c304c216ac2be8d991b360f246cb45ab9bd6386c1e48e0c8afb003c0df835303d20f7c63e9443087e054ca1784c30c7e382c2798e0484c315f431f8e0504c236622bece1f1b4209861308bcd141613cc2ef8e3084c315f4130862d179d15f63168a0c84c319b413044c39c6638842798da2887f51b4a454353837e058a1a5c0690992417a0dfc1e90696090406c80d5019650bca218c7d009e2224035821f0af206fc1a9834f047e10ce3638135826a14f20dfc34b18fa07a412082c70666510c1ef84331c1210fc70c80e9037d10fe1e48e188867384c0a68de8837f06740df94e30e550d2e0278096855b414c16042a78d962d4a11fc66502eb138c0ba418d83a23a4a0bac4e10065058e00781e9017b013c10f8559291502de22385ab0065025e0f49058807f44946de400f88f602f400f804f03d201ac05b800f18fa510c34d8daf083648a4a15803f029a05040b18358807f07a4035847b017a007c0078c7d0d3650bc1ef8daf245203e40279443048203648eb8433066602dc23c846f08aa00fc6f08096826b1b2c36040979cba543c04b813507f654a43c541359f5a18fc7a040979e7218fc7d2403f820a393a007c1e900d611ec05e801f271e48a420f81750e5e046c027847900fe02dc09a846f0312003c38f818c801f07a4035847b017a007c9c79229026a013c20d942b083e05d4397811b016e) (ReplayFast.packedGroup 6 0x21f40ef88631f961fac3c0912707a207f417980d285ff0744a1c41df8a1e142c45740cf8fba14640679489258d034e037806b2875033e17f901d019e179c06880c1061e01bc03580150046087ca1d40cf8d9219e43ee80cf0d7e14b428b8cf2819f407417f85f301a2034c31e80c1061e1b2433c87dd019e008400a851719e614b415f81df023e01bc035801500460d1a0efc0cf018201bc036806b002a008c0aa81df068f4e0ca2742ff8a321f7217ec4dd25790aa6154883285d718b432042a991420bf444e82eb11520344060830f0552226c037806b0a1614546aa42fd85fa2282175c2a919e60344060830f05d60bf6299889e85d7226c679851327ca01bc03580150046087c4308ea319ea093c74642c980e201bc163c561055b18bc95c42a98a5a228444d86cb214d098612a8d0883e7153c2e0856e837b074c9ff41a580b64f0a0d1c62104f245b41c486570cc21aa4359914c833f44649979186833319941c1949a83130e3c1d793852339059ea4083ea82b3354c4488fa2826b19b433889f0825b198432e86630b724fa41a3412b883e542207cc111274103768ee87c90c8502f62af81e90b0902e62858aa2810f4c4c9a640859af6038c791406580ca17443ec40658fa21f642ea8a1e801f10ac21486232561002e02781e9001e020406280c723a2002c66b876f0179013622c8f9e8017003c0278081001603148e885a503d2337c149804f03d222240078cdf010203148e8800b1fde087c2d280bd0d06160410c806521623ac40fe8085009a440c1a1831f069a0fa45d0808715e204b44ec408786262f6c8e388e50582317c9f1404d810a01ac02781e91112003c66f8081017e03148e8800b0b523fbc10f85a5017a1a0c01f858104320a34032833321623ac420e942b009a08fc8bf80b902a6021c48285df130902e61ac81590d7a146c25d93f30c1e152435087ee810b0214035804f03d222240078cdf010202fc06291d1001616a42d280bd0d0600fc10c828d00ca0ccc8588eb1028e0d0c0a9910322fe021c2f085dd1229021e7188e811b2a44946ef408583d2003c758804f010203148e8800b0432169405e806b1112337c05f86830b5200fc8588085051a0ccc7308e13224a35ea042c06504c2370a032c00f009e020400580c523a216a42d281e919be1a0c05f90b1111201ac2838065047e0d0c7f9947f22350196035804f03d222240078cdf010202fc28380c523a21a0c00585a9018e169485880bd007e087c2c0821901863ac403284030cca01348b7815906ca446c2a28c5f225501962838343063e0c8c7f981590ff2493488d403f869e08fc468400b83d2013c0078cdf010203148e890b11d62222403581890b3e00fc475808705fa019405f86830b1a0ccc06e80c70186002c6f48e691abe39fc27e83f708ae021426481f30696473473d81a31c6e02e4a639489055a1cca005c0bf0d06163419980dd018e030c09580b929120ab409a84fd10de1c5c3c880f90992002c38840f99f2e115c07c41358b1a38bc6ae8e1d010a115c1a9819d033238646608de48257141c2a2812b09f2131c5ef88cf08ae1c4470e412b9c563edc6c784fd0992021438840b98a0e14f411f911b06861f72032c04f001e02047d290b11cde3fbc79c80c523a207a466f8189010e0bf471185070b3e1a0c19980dd018e030c03284cb098a3e847cd81671efe04d41e48521210604047234065809e003c04080c523a207a466f8189010e0bf471190b11cde066c7588d85010a019401f80dd0e061c8c0de40878172021c027800f03d2337c19990b11d6236147cf8e6f02923734a9791248173021c027800f1d6207a466f833321620aa405c81531cf236346eb8219051a449205cc00f1d6235ec027800f010203148e881e919be062444490b101ba0ccc341859f007e021c15480850256369c73f80fb09921b740cf81a5034638dc05c8e7a8257021400790b103d2013c66f83330102037475882c7099254bc09542c783361b7407d8dc28553051c130c1491ed902e6a638d590e660dec91a40878172054c0438e12817338a4043c13b027a3db201fc04f001e07a466f83331fde42c475880b911fe0a34043803f059252bc09e8f81059a3cea01fc03f059e36247d48e75224a05246e9403f9e76396c6ba8149007d021e0078fef017209840278081018a474403580bf03d2337c0c4859f11fe0aa41528683018e030c8588eb11112141c85985e7055a414c0438167058e50ac2518432859338941678e06858f141c11f82ea82cf07a4027800f19be020406291d10d0642c444494af0e3e0d340b38158855b141c06380c3017e0c7c11f911b0a8a0eec09a40b991fe013c0078081018a47440f48cdf03120ccc8588eb1051a0b1c15680b902573ed473f8d93029244946ee40b9817602e419984fd02561c5c3c8926923363e5a156c2c7009e003c04080c523a207a466f8189017216341998fef059e0ab427e843508ae337479a42ad858e013c00781e919be0a341998fef21623ac4164804f001e020405f81e900d603148e88cdf03120ab42cf86831112531c1a6823f05520a940638fef1d62087c2bf84bf288e0eec04342c9859e0b6c6b98e591e5e44940a48db8858f0b1c167800f1fde382416782db001e3fbca578f2c858f003c7f782c71c1e04ec79442c7859a)) (q (ReplayFast.packedGroup 6 0x188c20f91e10b12334c4218659108e4a148a08267106110d6038806b0902121c2df94cb07ee20fa207c36d06a60004038806b068e12041fb88030ce2103c3f0903d002a008c41f821f25fa20a407d9380868f0d1c1a9440f80e201ac344868b0b7e39421b6c00110910d4e000943083bf1b4c1cb905c80030db4956812306da077c01081db000222bc3ff87e1207a0d4c6ea92e5022a218c685907511160ea4196831510f90d4e3ff87e1207a000401086d306c2218c43e935d102a213c1cb921706a50db61b6812287eb092462c43db8c4218521b6c021067b1b4c0ed90ac85ff145c17f433b82c20dc219bc62d27750aa61c98f6e819f171c1b640c1908617a441a406f873e51647e24021819e00841b28337055215040378849105a20fc42188391062170c336854f09ba0f6a037c023002a033c01082a9043e0cdc1b280d1018201bc035830f0be20972154c0210d020aa4207833b207a1dec77581b9067a048c1dcc6cb0a950cf61a3833c86770cec19e83f5068e0ee21fac0cf00420d9443a83170a82225a1dcc2a9067a033c0108365067621d420780d101820c3c037806d00d60cac196936903fa045442d81570c4a06e4775877b0ed20ee41af839d0a82225c1b782652a3a0af21dcc66107ea162219dc40f067a0ee42df833700420aa4037806d00d610d443882fb067610fc3f087eb0f023bac1e581b9073a0d7c330903d065a110408a847702ad1106195936903fa340442b443f8d1219bc46a4435881e0aa433683b90b7e0bec436436d8cda0db2207c33d077216fc19b80cf00420d944248843081719b434487e10f36048c205807100d6145441c84dd081e13dc2088480881f01b40358115100607440ab440b8a1620e21dcc3b9067a01c403581230a2a12141fbc41f106d0ee61dc840b03fa0fda205c0cf00420d9419e87b711890fde067802106ca0ee419b88f510ea0054011821907ee153446c867309ba1504863889687ef189401083b9019e0d9419e858307eb107c46243b9804201bc03683b9073a0d7c189866107ea102c0fe832b0ec21faca7383f6881701bc035825d298251521fbc33701a20304037806b11aa19bc285868b0fc240f4195830f03fa09721fac33d004201bc03683b9073a0d7c189833710e221a42e684dd0012250487c841f10c90ee61548337077221c4a7387eb0f020f2c17d82a887730aa417d82a907961dec81e82a900420344060806f00d6177c1878d271d9e0cec125832a866f0cf40108683066e17a493e4337819e008419b836505520ee4478883f0bbe0bec372866f11a50ee615483b905f60ee40678021066e0d9415483f510ea08241e5877b0f5640f4a7b8d6087eb01bc03580d101820c3c0118015043e0ee412e85bf05520ee419b94c5269621a21dcc0cf004220b41b288490a820b244188847077219bc41c43b9862e174482084f523690cde0108683019e0d94038806f00da0e74a7083370cc216fc2de862b0772212441c866f07bf3b8c34443b985520bec03780210d0601c4036839d29c219842de862b066e16fc067836507be21d41dc886887bf01bc010868300e201b41ce94e10cc216f431580cf067a0cdc2f485bf06ca0b241ef88f9298a23ba1efc6430f961eac8cf88f111a60ee633791ae867b033c010836500020aa4038806f255a20d4431833d041222e41dc85bf07be1a0c2ac85bd05f618ac97691ae87bf033c0108365255a000441a8863067a17dc1dcc001041222e4100884f0c4a07f4154806f00da01ac68694c12562198432c88bb06be17343369350867b033c010886306ca4ab40008835067a0ee445d94e70fc240f4838854111150ee6000868324fa0d4ea6288b8867b16fc15480cf0042218c1b292ad000220d42fb82fb0d060cec19587610fd64bb4344433b80de01b4189864b28c10086010800106a622fc41a887d01a20304037806b06760cf4187825c867b000443e833b10c60c5441a8015004607f410f92fb0b2a1d6445d87630cea08ac19e839d0cf21b24959880f27910cee4318001106a0aa400a80230b7e22bc19d81fd043e4bec2ca875f11761d0417d8fbc8677033c3498001106a0aa406880c100e201bc036830f05f60cec10488b90b2a0f7c45d433b80de01b46f690cf06763a0a1b6c62d235d049e18a950a823f0c5481040fb8732029c31382c481670e64312929280430084067836927e2048a010c35306da0aa4036806b004200541dc88250a32047c0ab81b901660bec40140b3802a008408f80d101820c3c00082a900de02cc6d6822b22f620b2059c3f500de01b40358803045637cc67e8ecd01f600e428887a10f46081c37a8127016601da1fac07100de01b440183df845637cc76484fd1d990f2636593d6877320841dc85eb10490ee6038806b090e146428a89ae86db0db41b480ce86db21fc1dc888310be20bc15488790b96300444082090a9e504c2b843539c82033a17fc06d00d60bfa067c0cf068e0d2e036806b02ba50e40e8812285ff0bfc0ae43478a2a048a069cf571c29033e0698dd5022a033c956800101a201bc036806b004200540118863023e057428388b3115a22bc3378f472406222c1898315072605c443e940d0716286405393ef0509034e036806f01a60d541ce81b90552033c9568001115e077c8a940d38372033c95680010552) (q (ReplayFast.packedGroup 6 0x49521f5c00107d520960008cfa9043000468740ed800203b240ac001248d1bce00086f2900700048a447f98002331a3f9c00119c51fbe000902c8fdb0004a1b47e5800245623ecc001293d1f3e000930e8f930004a4247bd800252023d1c00114e51e86000910c8f370004941438780020e1a1d5c00107551e56000942a8f1b0004926478b80024dfa3c4c00122c11dc600092288e130004384476f800246ca393c0011dcd071e00081c68e4700047fc40db8002036a019c0010065193e3df87b48887110c5d481730046259436486670ad62e82221c44512fa11140b986c90cce008c4bb92b712f62474499853308860be495992d5073a433c4a4444582e6103c33380230d9234645ea41a58a6611120b9c17312fa05cc5ef817317aa2fcc88d802307262fa45fb81710cde17440d2909f17ea4c042089298834b407c9f781a509c210aa0b9c02302e6103c32789790e4e1c8c36584dd12f626144c185330a16154496a894915fe24ca395d51f25c51c9e1c8891d130a004449947238c3e1b2c354865512f61c6e29991648c9f25dc207c1730d96008c1c9840f0ad6195435186570ca235dc98291d30e1a141c327827b2592029c93b912a8e1b0004473464f80021b2c0e892c90a6a036c821809d032a12ec304c49b23cd15ae95b91ab213d103e011839317a614cc64b817124ee37d42078dca82e725fc365802307262f5c5f5853302e6325c0b89277297e372c35f86631fc60ba42b545e3a39e1ec22d4c5330a4e4d4c29443cf9ffa16f2011c5a900461c6c386897d00021c8c011871b0b560e5c2d4870d0bc619e41e78bf3116e2a4c5fa860907d61544133839d07622cd418e8bdf06de137433b864e8c130d8c304470da3f61c3238dc71b12fa1c6c5d3871b00461c8c36486670a5e2fcc3938a9305f21cac1ce8e870c564eec57791890f951cae1e5877b23122bba393c5d5142d1c6e011871b0b5118263048b348e4b44242944723804616a45ea871b8a2e10d2383c0010e0d008e2d480230e351c7e31390088e372fdc4c287118d9614cc96446dd8796139e13282f32459008e36e802315de531450b40238b52008c0c0c1db28fd008e2d4871b0b520f3c38886dd0046000436591fb0a6619ac336866f07c21fec1778be3144e491c4bc40238d9614cc2e886870fc2060427380230e3e19fc82682bf035251fa38fc6cb0a664b244c041818ba247ec29986810ff60e74a3f81b9030215e49288964830300048fd868107c214cc3fd82ef078651fc2e886870fc21eac365818108224c04955898117fa18d49234181a03e18f424a93f70972060488444e7a3f614cc4a48579166e153c27387d7062e2b0a388cbd50b521c4421a85070a6647948fd86dd079e2f6c2e88b2f12ee19c4011857917b11c6e28384348e232f542d491fb0a661b741e78bdb0ba225dc5d08ae90e222cbca658681151a10d43fd83990a0e0e74346907f24a21f8408a81b90ed237c40c747118ba21b2c338839f20f606e42a385790a0e008c5ec470f800219fc513949e8dbb2fcc2d485330d964b244bf43cf8dba22342d483cf16ea1c3600086790a664acc92783b5293e4e4ca468d9122110f3e5bb86dd0b522dbc5ba800116ce199c364888d0a663f0c81492b30c560e744ac852f14ea51fc92381b9144e0f3c2e08b788e0f035c92346dd96ee1b745bd47038412153c18a93170fc91beea268b7a8dbb444c568469b8516529c17386c08c831584a3d45ab872e44ca2d4c5ab0b5219e4305c44d17d118265778a1717ea1754a0245e38c4e4b022d5c5a917a62dcc2d58beb174a2bb4548820f05f2178c9f68b328bc752245f445c38c3e53ba2d5c6670d9214bc4bd45a997e22fac57694c51429167e02b8cd08b2b189c05382c289ff1b9c27f864289cf174427484e725563f548fa457d80020fac1da8167290a4c922bcc0010cfe1b2c9388a270ff60bbc923454598be44747f3921a8a83196ca23802b21f514762b0862f0c35144626e910e83470e440d144f984f24ce467c438189f20e049f744f98c3e127435e861689ef4594a5f865f0955132e7438607071112ae24e8cf70bc614a2248c5f70b09121e000817524e600ca22cc5330cbe1964292860b07c111166fa92f90c123762221c933041e25fa220c665087f000485f44358a664b82207c4e109560f82205c50b15d50fde3178eb887c314cc8ca43dd877a18dc360436d84ca33fa1a9c8e326e10d2e317923c868f127430f91650a523f7c271817685ff0ec421b42c98a662d02091c6210d51034633f904d0d7e0e74315836f0c9a180a060c5610c5e185434f923c80eb188c25f407181ce01d2036c0f52109008611d930a80030004010836702460bfc000406b8aa63a3a012c03b2125008e2a791f50fc21eac8cc84e92555005618a8115208100060008849068e0004416834b004a000441f8347002a0084036806b06c20f8441781570ce20c5408a8022804b0d1c00a802106960f8c1ee92171ebd008e2e89040802b0004416836d06a60004038806b004a0054011840f086a030424183f7043e10b407d8802818300041a9836d08aa16fc068840b01810346207800106a60db44178435002a008c10f800100420e5406880230be21a0c94282c905160af43138836886b0054011882f043220a421a8507106e10fc008883e887f) (ReplayFast.packedGroup 6 0x289c353805900aa0f0400f88d501622bc2000c0710d02071c334801f0b7e00043ed857b10421b2c3fd85330d8220c43129467105a2864a17812f06bd20c67779037043213947ff4821800229ca2e6c68104ad15ee3ed86810b7e007402e804f14e61fec86f8482868b1e344c4426d8f9207741ca83ee84af0d841ab4001803e000446a81c7000206d68f08154832f177c4ef41558bbe2892084c05500b20652058c79b032900060e3855900e21a04334801f0b7e02c42c0805d020208ec11e800b0002086408486cb144e258c3fd85330d82036c0ec81552036440c18f83430f1a23c20aaca271061042603880b100ba16fc0e38681020219a43428a310a36042488183431ed9042600f8071016201742df81c70d02040411d82190ab219a420e87ed0f2a00cc084811102aa029c87b41558bbe2cda058c1c70ab201c4340801f0b7e160c34f86a70c4a1b045a988931dde40dc184863926ce08ec005803300aa02c44b1826d01b502c650081c680e3071c2df80710fb61edc05885cd003e0f040a0c515111a14d497040b180e21f6c2df81c717f61a04334801f0162108c20d879502821a7c2bd88910d822d0433282e905da043493787708283007c0e380710fb602c4211841b0f2a16fc5fd85850fca04bc5a086cb14e502c62df8bfb0d02161c2c586610d3e2d0444886c110420bb456840718b7e071c5fd86810cd2007c2ac92b1274a5304353862300e2352c20d87ed0f2a02c41dd88f50ee205d408381408163071c3348559003e01c46a585bf274a106c3f687952562188c353869f29822fec34086c3016213947fb814182224f144c440b18d02007c2df823f0a3e4d7c47c4071838e16fc9d292b10c461564a608bfb0d0219a400f939f00e20f041e183bb050a270c0cb8a2701b60764080834d0162014488141018ab249ec1fe936681630d141a8834d26b20552038c1c70b7e4ac431193a5273e406c353869f0ab253045fd8681003e2d4c36186c1050a18e491a89c311260c240cb853300e2258c0a08eb11fa206442a58153166e3a5412b8ef480e3007c0e385bf25621a9c2ac94c117f6188c9d2939f0d3e2d4c14288930d021b0c91a89c3032e14cc18486c10c72406c08080db03b205042a585bf2562188c353855929824e943348333226e49ec07b80b111a2452c6f08dfb1d2a3bd471c80711a25065e3428a310a363c42080c3330d0a065c29b81b5036228c428d8dff1c76346c74b8eff00e3040403849e38bbe278a5a0c68111221b04176835e95df177c577497f8c4625fa45ac11b116928763698fdc93e705d429249c38bba177c4e18a1d04ce27ca59bc5dd12092bc62ee89769443142c510434f8bba0d3a410c01f0b7e01f40978820905f189441749e38b8e278a577c5c714152b462c386610cb251142444ac3818a44ba53ac24105be0af2539c5df0b8e29023edc5dd0fb528c62ef81ba945f08fc601416382c6161a500c5bf2a12287a1a7c5df1401056e1a1834f02b5287e2ee8bd49433007c2df87710fca160a501c01f0b7e160c244807d0fc9173651285cd181d2766237800b24f5260e2858bb49303041c0ad497f803e16fc2c5841d0f11258e34083c30a6e1b0a469c8d30551256600c80ac923b07141cb816b1213014c056949c91ff0e5c0ca48fda67a277247dc057032923e62b288f5847600847ed81fa91e321ac0aa416382c6120a477c15102720d6a475c3c101b523a627084e3094e1e6429448e7868a0d440ad48e58b6e16d4269915085830af46f382c091c7142c50948d98a1e2f4a0e3c5d1038d0d4e1a980da91ab289c153888c91a7453c94048cfa3ca135c6a642ff86c20bfa462c1d90fe520c641890c4911b145436581ab111922b61d48d1e838f071c45648bf8d060b841718ce8915f0c8ca3b41c78d0a36bc457801f0bbe289c15381c728fe28da45ec515205d22ee28a870c8a6314c46c848b987760aa245bc23b28d122d60b795269167135c3f748938762224a457c5df147d22b62ef890e91530e4492b48a18ec6494a44fc4a30c252276053819091371b4c0eb87828c671b4c8f746318c6218cc06d40078076001a1e7c3cf224107de0fb8288835b06b41af489784ce2502449c68106c20faa448d4a90d812236a7280da911719fc3798664910718ac1f0453f8d8a06a429f48818d421b0243fc67f0c5e1b1a43ec31725350f6636683d9106521e607b87bc90eb0ec443987bc807b066c01e88b490e314dc31e86c490d33d340be85370ff521963618ff50d81218e0be949c90c314d429b885f87661e3242dd2fb241a07f442bc115108d213e10790769093099c316939125164eea153c3c1054d170e24e85c2908f45fc99480fa9087057c0ad81c3026120fea1088399f1a25022cac399014e508a265c3990b290c3618682e105c61b1a222d0bb0579110e32f86632a21103e0d7938c82e718ac17d91ae8047008c222897c8047008c22183af02e64acc743900f0cf2199c830838f0d9a00fc29b840f16c2036c0ee83ef0f920c9c8ae84cb225920de1d786cd26e24f64360460d930a142c4bc435383ba152a193ce8902f20c9c306403f8a660d4a000c001007d20d60008db082cf00040b3423f800208fa05bc001016d05d60008174831300040c44833800245da418c00112c520be00093c0905b0004a0a48298002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3255dc1d10a2a52cc8c3818f0d42152a500c623255e52da0e6c9830ce212a434286870fc240f45008abb0a3607345428ae126ba281a0e6cbb50ce21a1c5d38bad0fbe1e7c3f387b90d0a0e640538339178a15648718acf22fe064c0e69187010250fa567c11521ca2b8255dca01095219c44c186870fbe2ed426e8bad23c22f142a9931715c12806254867113061a1c3f087bf0f562ed45e184dd0aa248dc8fe8bad233210440fe8b6d140209ea540d3351281005600a894094932b7454093eb176d13ce33886890fc240f490684f3236927fe18a8ace93fb4bec25489ff166a4d744fe49ff93a201bc4ff4a0394924d7455d49ef84124bea4eac9ef137a532c4ea49558d1a1fac3c087e70dce0bec0678643079625543158a02910719fc4414b358ce24bec372824924a52b5e5318d490d962b5c9b18af8965745fc591c0fb00da132a58ec5f71ee92bc616192a505892bbe32d87fa95a34a641c38cea94eb29d43ef4a8d951a2824543935d15c52a368fe89c193821bf41028a5694cf299c5958a8d16392b3e18e8ace951b099c8a04a7d9f961f7c3388a75862a1b8a19cc4dd0ce20ce22ced2110aa24c04282c1fd0822280219cc553001210ec2ce83390a0929ce5a394cb14d5296619b8a5889cf46c427380ce949b01ac52d4a31a3f6057245fc2df117d21d61d78874837b0e540de40ed805203b23c4c1970f110dfe32e837e8043159401044f9872213e2517c02f2001258e3658962832f15740cb480f8d9e203a514c0d516c1000e2308002904b024441240ed803603b211ac24b04691c6638c94a094431884a804a1f8c3a50ca50ccdf7156d1f3e9c287ce80d719cc0354a03873a0f22500c4cb1ace445a4fec39f14f927c6365876e93d3188c2c249e78cb6110a1bfc66306fe149a0b3c63902cd1b8e2a891b509d21b8a4f1c09d03291dbe3f587810fce1b9c17c94cd27750efe1df83bd0edd1ede365853328fe52ac3fd45b7875e22422b1c1d728d60414a4e40f98cca041c07c44ad89ba46643f044a98002171c2ef856313e200042b184ad0bbe1edc8f089e882c71564254816309a216da3dbc5630bbe174400089ee8ac71edc2ef85d1147e1edc2ef85d1095a145421a8a368833158c223841909c252c24bec6cb144e19fc29993750b5205ac15f491d8cfe08fa47ac0c312391ede2ef84ad0f6e23d48f08a2491eb1edc53948ed8cfe278a3dbc4ad0f6e47842ef8a2111ea12b428a85bf0f6e47842ef88ed03fa45d495848eda24e276a3dbc8f50bbe171c2568a290a2a16fc20f87b70c4601d40538eef1405057629985788207057408188ec92233a2433248f591ea177c2e3891091eb12b44be91e111e9278e31d85b493871b4c83e497d8bbe174448749758a1625324a4c66f0ce22d1a47cd0a9292123d62ef89068207057c081815c91e319c43368b5e91c741c497d8b2291b3142c5a2412d8cae04b2434c66d10d123462858b0090d319bc3388b48895b12b43ed4831949a27c44e789fd06a2282a1a2c6590689200e1008a1286ff14cc1bf468ba5ae1a2c08a87e1031e1da4877437f86fe1fea193c1b1064d020e0418eed1a8915ee69784611ec512b625685590af616fc9c585dd298207f400085df13ce238c89346fb8cd2188c862460d90d205ac29982be8af715ec25688030bba183400086fb1043141c21a91c88df71a1435a92311f822a4c19282f903ca1bea2bdd38b095a200c2ee860d0b7e15ec3389127267e1a2c0fe81150fc21fac9d292b10ed21e043538623278a2f4c5468ba102e201bc5b7460d8d0a00042df860d126625dc4a4862328c6449a401c4ad0d9a200c41083970a1e141c33486a90c462f5421a88d89043143c410480390621774256866910064e2450e862315d1200e41885dd095a19a400085bf0bbe234450e8623100607f48938b2e900719a450e86230cfe200ca5a8a1491a323440fe912716692346958862317a920c62ee8821803e25f44bd8533249e1c3a401c669274a50640078b2d00ae51aa2bdc00127b512b6342806486a3099c4084145828a052c1f6434f9ff61afa1a2c65f0a6649241f042b78732485a0f4c53501b5071e41d90df0d7d065e20e950882ab1af42a440b7a066436c31a84a480e3475c53a4001838e01c40cb80b70fb619a4340815503fa00041ce89e307622bbc0f48831036a1b2c90b8399131107a621a947f0a0e4c820dac6250cd2107c86282b712e902de0cb815500020eec1e183c100e21a040e38669003e16fc2ac8a2701b606d43129467016e07a48f0882d047e0d120f4c5bf0ab218942c19467003e036c3348101069a100c11f9103095a45aa0dac6810b7e40dc10c883103d214cc77e9366832f29cc0da8196816f16fc31285590b06519c1dd86810cd2007ca778c5f223a200c7fe80b706a20d3408391e12a4e15120dac1c70ab216fc0da94670c4a05543408669003e0d3c8f0882d145d0d3e0e385bf036a18942ac858328ce28c40aa800107620e7403881fd0d0219a400f8a1f02020d3c20e834d11823f243f6823f020e06e40888e93133d06d6539807102aa08640f4801f038e3bbc3f290370d0216fc0da936682ab00041d8839d00e207f42df801d00ba013c0aa87db13c62bbc24485071f9229cc0dc86cb0906437c2a4415580e200040e385bf00ba1564a84858302aa) (ReplayFast.packedGroup 6 0x14160048015135913b60048015136619c425486890fc240f44a089ef1225130e00a80091321124675882c4881700540048972802b002433884a9002a1a243f087eb207a1e04205885b1281102e004840b002a19c425486890fc240f4540818d0ed205841b88b8302e23022205c00918210056004867109522f1c0e8840b002a45fa205c00917610ce634487e10f7e1eac19c4345822a07f459543398aa246d428291fc80fb00dc113405f80fa017a16ac6cb0c1909ee2ac891c8427450c3d6913d05aa4e9a08bc39f20f1002613d8009022e0ce4977834504260d46287840a84274784109434583a2142c28786ad15d50ce608b80090a162bca0e6c4351311045e33884a90d121f8481e920d09e200260e684a9068a045c481827b06a200241a281170cd2084c49c86cb0cfe4adc3db42138ce212a434487df0f3e1f9c3dc8213126e24cc19c893e842719c425486890fc21efc99d848b245e24fa08bc34504f6002431183510ce2073425481170426124426185fd235e220c49044918ce21a243f0903d241a124483242138c4614548f0841f267612fc20286e10901045e33886890fc240f49069065008a07f43ef8763062a0d04311856d051a045c276849109d62bfc2aa855704262cd417d839d235e18ac1e44213900a084a248c1fd0d0a13ac57f854d092113b631186850a2a107c1b484ec8dab0e4437d434586a209ec33881cd09521a241a284e90daa1b5c365867f0ede21340ae8a5c8daf19c425486890fce1b9c3dc87e10ed22b5c19b8a4d14b10dfe1cc86fa868b0d4413d80090c4619c40e684a90d121fac3c087e1207a1a14832920d10b607f408a8abb09d62bfc2a68585067617f451893dd13910cee34285f6801300241a8827b039a12a419d85fd123d0cee4c48533068a1b2c25486690c4a4554853833b06fe289c4748f8e867719c434487df0f3e1f9c3dc8977131e0ce44c3400986a212a400484e915ea219c0ae833a8dab09ec524835089ff0e64862400986a219c40e684a90d121f8481e8315241a13fc2fe84eb00122a744be8a968bfb19c4344859d8fce1b9c7e344ff8d0a19c434487e1207a483408a8abb03a216721a8c351039a4f74486435189fe09ec0e684a90bfa1b5419283508dab188c34284e7161e478428d83691eea1b542bf92988dab3dd40538399051a03ec94c88c70db117f613d84ff0ce2073425486890fd61e043f0903d0d0a483442d83250bfa1b5428d836906123c9417d82f913951b5634291e1083e0da4184883109ea0bec78e44ff9316073434284ff0a361b541b483092772289236acaf7073209ec312868509fe146c33884a90d121f8481e9065241a07f408a8c03145e50a4098937d0daa4ac44538369004e210a36acc0f09e64bc48a044ff84f619c40e684a90d1213fc57b906503fa17f460794d10cfe1a7c3b78a988bfb19c434487e1207a48343ef855309d64c5a27fc27b15ee189433884a90d121f9c3dc906503fa534460791dd144913ce0678c0e86a32b4c1a88a5e89db16247b0854d09da2bfa109c6df04250cee33886890fbe1e7c3f387b915e62ba419c8af884f712a413d833b11a219c427791b489d30744356433b8ce21a243f0903d0d0a13cc9068c25022a0cec55d89988677143c415427b839a12a413d833b0bfa24f433886890fc21f9c2a89301126a13a449c91990d9614cc481892f0c4e0e448aa84ff0ca24eba2fec4a914fa19c434487e1207a483483283150bfa13ac49280090d961dbc33f86d68bfb19c42548a7d0d121f8481e920d20ca01143ef8763062a0d0414689a1022e13ac40e853315fe002436585550aae26c436a904d0e5a0e7459a821286770cec2fe827b03a251fc58245fd84f607442fe86ad8d9642b22fec6710bae008a2cec3990d5a063219dc27b0ce2073425486890fc240f4906811514fa07443f587810fce1b9c3a6833b10b613ac57f859d28fe2aa41a88b8c8b3b0e4c94081950bfa2aa219dc1d10ce2073425486890fc21da4602859d2502063419d8b808d5b06548c386ac8b3b0734602928117020d4454d427b84f624ec13d84a914fa26a213dc59d161a07342ce867109521a243f587810fc240f4606885b064a09ea2cec4a914fa19c425486890fc21efc3ef8af70b3a427c569831d0dc5240e33886890fce1b9c7e389168bfb02549dd82f90bfa0a6213dc27b14c20d4456a427b8ce21a243ef87630fc240f4832827b06a20e7c59a89cc84f752ec9ae89fa839b25bc4b881cd095219c434487e70f7209ec5728b3712d2246c4b2893112060c542864b378c4a19c434487e70f7209ec334896b0d9619fc8aa87b686ff19fc1bf866495cb47844b34a8d880a12024b7c1cd09522a344b74add8a6649c2546c6710d121f848da84f5151929d63388a750d112a36965893092e307344b6427b920647744b841cd8952073413d81d10ce22a34a2d86870fc22924a3f903d15be2a0c56dd35d14091ab61b486ac959f0e4c37d4a8d8ce21a1455d8689022a1f843f3903d0f72483456d91e113ae47745724a498cd227fe1cc8625218909ee25481cd03a209ec3428abb0ce2516c34387e10f5627fc8bf8a8c93ff2ebc91c8ba084f7045433884a90d121f8481e8acf241a2924571850b09ba154413d89ff0fad2b3e338903d0f7e48345718add15b6142c2ce4a8da07a)) (q (ReplayFast.packedGroup 6 0xf5e20e8a0082ff25d4366867f02fe18e41fd904d0fb20f5c4f143fb8a76147c16dc7e901b505fe36686bf0d8214e428f87e910e9056678b865b0d761adc2958f8b1f7605640bf818505b63a046ca80e10e01004e1fd80132519121e31084870d511ac631b863501b5121e24386b11105263e9e78a7a878b19fc317834b0d820f1486549878a6a196435d889b19c20c4400e8b9a92fb19fc317882b29de3f9c2de49779416062c50449758d9a0ecc5a9433f8ce20c7419f497385ee2a2a415c62f05ca5374415494da0663adc2f482e518f10f16317856107891b8e2f486d4878b1124267921b25710b9e365834b0a6e19fc31783e1079215844a6882b078a17e42de82e7088f111c3714971893a4fbc294865f0d623b024b7c4dd132919d6a528cd28ce719d45a5867316c519d633a8677186125a60dd8a4492cb17dc5fd474399a61d0c23d826091d314cc365947f02a2150a3cfc41b016e23a43cf496185ee46ba43cc6cd10f20fba4aac5bf21f212a2438c6cd01aa035c1da887092371b2c31794dd06960f24139891a929b19fc1e490890b69251e4d5862d135924de2018588926744143624931a6062c42406d0290c79119e233802283571a8428a880d035524be35393fd0b12023c3f2492d8c32184c31b91ba923b02dc1ff90da923714dc1e249199fb6088c36049178d421522481c6590d56184a303d29f0d7d10ce141902301aa036431b84328957181c25541af803a006c31b86350506129430c417b82f606bc0d886c291d3408c17383c50062378a468c8d91306528c42148c78a7650f2250c4a1114f18d4309440388063aaa3cfc4a529321e7a44fc6371d6d17f62688724890b12142fe802291071ab4048843f113e00ca0d5c1ab01b521ee337866d1859219e208901e909b2a3425b482b8ac218bc33f8e7701821854844937286e30dc44158fc49087142c5c444aba92a1b0222cc53308b21c6c2558aee903b19fc40e48318c3e4312415c26502c2459a40ec561234a39dc2da4385870a06bc1c5480d8a2a1a84a7248058ace3a44396445d809651c2026c04d08ba20147ca404d9f6601347c9480588ae3e8a400d4ff05791ee630f90fd0d6a184a3dbc41518291eb630f84be8f3f18d436247398f5a4d24300472d893643f2395cfe708fd1b8e22485611735183615d82c50c4232ba234d0bd0f85119e2f7857a88cb109c30641599f5e056478b446388ca119c23484631a7917f669f8c5d1a7617f2232c4671f2a11946a946df805e10aa233cf931a9e119c7d946d989aa499a2c9c2e5211640ca2c8c6d90b22164c7b446d99daa163c76e46d799a60e1c86d46d59ffa168c75b46b585d20a0a356c6150c2e024c21f460d8106008a130cd251d9a098474544ad895a27442a989ce895b274c4e389bf137a21a425686868bff16bc8df41598bfe3eea081c10302b20fa214fc29f26f1056684d88008107020c0ac45fd98ba1ce22bdc57b1ee1175e7b192a31a5d16a6a878fb28aaf43748df92fe8aab0b8c31e44ed97ea142461444e7a26e12e2261c50b176d102e4b1868106fe14cc1f0872509a2129c2d4802f02ed0dfe1dd951486731a041f0431b863e4efc3ca42d581f6132c16e8cae802b05bc019400980120054442801500122d6a00ac009002a251c26184a912ea25544804015802a130c00484a905aa0dfc0e886fb07260c6ca3f8b42863719bc28586890fc21fac3a68781063651fc5368ac7163e0be49718f4704ce1b9414c8061833a018218dc87b14ce057459342d5802a130c0048b251676292453482f9019e25f459f4015802a00242618b4f0e22254a024d4cb1231005600484a9009200543f087ab081647f2024c4e70986002425482d5009219bc4a64049801212a426184e705aa189c14685510d1246d47eb87e10fbe1044024903d0f7e13d420986e3125a203483a831b259e084a16ac1d10672029c8bf83990cd619bc0c8811b05aa05c45a144e7898600244a581d116722cec33785d7165e145416444c389da130c00486850aaa254435a8b2923c22d6427380cf05f229ba2aac4ed09860024254868d0fc240f44a88557064a155400484c309da12a42ab8ac914de08044f64557969a25441cc80a721a612f42ab8217042a5194019455792a203ec1798a1a8aab2b248388b208a0b41c458f44ed80122d5c56494c513d9130e0048b3c881729c44ea40158d1219bc5398ac48013130c2058015001219c425489410d121fac3c085550aae141427689288a0b12a42b6850503a22b3ca3f8b8e8aaf00244a08315095219c434487e1207a00545449369141915560048941062a12a43389041022a130c205856d176214144c881d118124a045c144ed8e562692261c4c3001200544a0867109521a243f0903d0fd61e043ef87630ed227f427645058ce21a243f0903d25f61fac3c0876900de1552276ca8926ba2832261c015064a002400a89410ce212a434487e1207a24a49ae89128817102c00a80091282130c4d984a9299624a2261c4c3095219c434487e1207a427c50144c38ce212a434487e1207a1da43ef87630fd61e044fe440b80122f2c0048015151212a4a658940802b130c00a828d001212a44a084ed0ada102c28285550daa25822aac6710d121fac3c087df0ec61f843b4903d20ca0c548208045073e3f141e58b3527e9) (ReplayFast.packedGroup 6 0x16ec4c88cf081f3106c334879501f21dc2134c2750f4209a42ae8d00815f033417f80ae81ab1b348f288cf01aa14f2057c0af13150d562c4847b0b090a2e6808477298102be19e80ae8507102c4c440af815e1a1488d80af0a0e270a057c0cd05fe02ba0d7cf4d033f256419d412183ae0e5c48440af815e06bc066819f0ab204843128395060a0c0c680912f058602449cf828b1a9a47943fc831f036d04864c5819f015e03348ec81af081647942968d4d076226c41b088930d4e4ac42d28355024225bc1e1419f815e06bc0668685050618941ca830307ce17dc16188132982490c330865907524bcc0cf835e850706bc05780cd214615546a641778d064e7c214840107fa464c82994a70b7902be05782ff019904e63ec8a24815f03340bb8559035e19a40578625072a0af41628d0100ae4e7c21489b30802464a057c0cd035e05dc22e868305061b341d88d4d12320fa469b80af256216941aa81391ac6247a143c32125e907de34186f1050e3f6c0fb80d908851176341831f0752460497986f1033e5382175cc1105d6303a1f3c5f72552015ca37417785061a140bb851b13622c7219dc1d70ac6218a0bbc0cd08ba05dc19d858a82ef03340bb839707cd05de066817708bb1a9c1f3c3610c6505de4c481af203619a43428fe5071e17dca37858522de00740bb43e583b60d841f443e3850209a20d7c1af072e187433483538d9a1aa20d7c98b0c3a19a480386d319a6540c5fd80cd07c60e3c1d88d4d119e258ca8a81af0c6e11dc1a943e38c3a19a47f242ad87621a041f5428386c20332078c4770a9503360668b3d019a03c459d42698846106c3d041ab8ab626fc15640cd8356033451241ab835603344d8867113b613c496d41ab835619a44ff80cd035609a4004828307c6075c1cb86710cd206644fa868b13890f8e13480cd14550a0e06689da84d306ac342861d17f6334c07889c70bee187433490c507261b2c50e950308ee1e7c44f870c81e31c440d540d387264312066c0cd035603c45248c02819b03c406686690c4a402400440cd81e226c433881ab0732485c34482830fd61e0406682690cd2034c1e992cd022a0f8c0dc8eeb13050f8e1cc8e931ada22940b7816b01421ac42b4848687a71894334900881a7334c0d580f117f6164c4d886710732485c34482830fc240f431282690cd21a141f391311fda0f9406993351d25034e8988fed13a2461c13083e307a6034a1f3cbfb0b2625942d843e587ce0f9493f4283949206aa078c0f104d219c48ff8a9681e309a433891ff153206ac07884ff0011066622e8a1c81e31a140d580f104d226c433886890fc240f49ae8a9881e3156c5fd859319a6540c30e8669143a0da41848283129a49fc28385f720364e7c0288eb1004e03c41c380330dae03142a58eb708021a842d08199032109a657b8269001206ac57a84ff83ae51fa22ec1d70da60e5c1d789b90a960514a358ce101de5494185865d20e509a61348af70c3a06ac33484ff0d0a06ac22e836917f6164c4a6835088bb187433484ff05070da45fd859319a62534184901b273e3b6493f80510292009c22e86d7018a0e4c14142698c3a06ac3348a1d15ed06ae4a5898b136219c434487e1207a24d418a81ab0cd2241c9b48269123d271e513862f0cfe53bc1f0926292fb17a49d248d18ce221b243fd0c90ebd20ae81f94e68fb33ab469882551e4906ae0048bfb0d0a334c0d58593083e16c63ec85f6821f12747608cf704ee00cc0ba852b22ca043c2d841ab8012334c43f89c70c3a540c4d886690d0a20ac4be94d10846262443486890fd61e044689033100218dc31a81ab12d2210c4c1811711b1234628380090d0a099413988d1218a1b2c9da81aa91a325a446882fb130525f641585070d0a25f421a911a92fb0024669887f138e25f2415c00919a621fc4e3868512ca20aa4e3ca2100ae1be24b2cbfb19a611dc4e3482b80122fec2ad89650daa20ac15649e385a21cc24eac33b17f525f65fd86850bee18742ad897c90ff002443f8bfb0b261f624e9c20120c921fe43f800919a626c44e9841f0d0a446c28386cb10d2516c34487eb0f024c2497449d390fe1a144ea89d3223527560048bfb0d0a0da42c9894d120d274e28381cc93a311dc28d487f8d0a21fc4e3c3691ed925963428965001121fe0048cd317f61a1423b85f6835f1874669855b273e406c43f8637035e0a0c36b4445a3ae08e422249bf8b463f9c75b41ad835a49aa4dec2fb019d26ce9bb8ac3051526c62df8bfb095125365fd8cd308f60c2493f487fa0663adc14180d924c5094e1298ecc8e87188c49b437386e62db2291d00d0136229435f8feb23d1140e2918cea878b2534507417397f616fc30e8309144a303c3a1866d23ae2eb40b9861487872654337850283f71f940fd823e85131f9411f40978ac2486c04b887e84fb10cc14440cb8122023405f80cb232d07e632f862f0a8a03042fc8e7708660f1495c827d0d3e3f9c0fc40d58d0203541e188908beb109c2fa804d00450306060802b0a3926963179032881b540c35842f187820bc20bbc40d266e05dc06b84a6933305342a549918b76340c1248d2092e715841e7494d85f625ca441c5bf223a291a3ecc55b0c3a19fc317894d079d0dde14b83770e091c0628d85f71e9d147e2fa911b28bd))) (q (q (ReplayFast.packedGroup 6 0x4e6366815b05c60c2c0778c03026b0e5c817814528d50336065805f049a033409a86bd1b2203e209ac6cd0c523f7440d8651072e0fac47480f8819b017c060824d019618ac342862f0c6e033409c813507bd04e62f8813907aa05ca066c62f27c21a1402f85f10c6e18d447a839701821b340ad91d90616230c07781d311fe51fc1f6814b144a2c4428f40cb8506300c342805f0182093414181990c5207e41d7887307660ed41cb833b143a012c3868d910a6a033407781df1446452c45d8f4d0bf200b48d180ca83f30e5c366815b0d82426c8518651218a207a0ccc68500be0934141819905fa1aec16183af076a1b3429e90a3099e07e41758a2483f307e415e42eb8d9a073c1cb83f30be24cac17542fd8d0a017c126828303320b0c366834b05f905ce99585f102e61d94a5042fda6561a1402f85f1144a017c060824d072e30340e78af704123abc1ea82eb84ba012c0a3819485870ebc43983b3076a0cec0258d91117617e42a290dd08c906661cb86cd02b61b04362909b2146194429e81990676261c862428380be093436682830c523f7432883e101f303e451242bda9de147435184aa82e717c40b9428380be093415e82c305062bdca628a2485070ebc1ce80c10506252434487e1207a1da49628115072e073c47f818f009605848c3815711c2141c4c789fa85871a1402f824d057a1b340ad86cd0d8219fc2f886590d8a073c21b82c3028e052c49890dd0be90b0e1cb88ff031e338468b861a857b1b348fb85330d8a0ecc298881481831b343428001095236bc441867f0c5e158417286c10182185435194d2854309b406d4289872a1b3436285350a6e1f24144428b84f215dc6ce424d849a24d2144c1db07dd09be5298a5514c6296c18e854f04dd0a0e53089e115960bdc468426f8a160bf2134c62f079109866318c9d04aa3232126c05f131a531448341fb86c222b20bbc177120d073632587cb207a4da20d7c2f7053905dea62893482e74cac1264139839e04e4a50825d0096051c47f415b839e1e0a09cc2e504864f84995801b005a1e0c34f86ac81f33034a628af6819b04841d581ae8197323c64a824b18c902be17783ee81430ca492d40978106054c7b8405f80be15640388d01015e1894a6880cd0cd21a14050809701960e6414140978c4a53442ac8d01273e406c33489c729de0ffc1c38b2d00a218bc341851b079e1a0c0ad88e7012d032e9cf868315e2015c0bb842910020af41fe809b061e42ac11e85bc8143017c2ac80711a021894a68901b019a1a0c334831f2206015c37c80a1063e1a0c2ac8669126d028645c828280e30284066805f0d06156403880cb02e625f46a594d10d3e1a9c09c8919050e03e48ed882682e7032c0aec6851042446a065c071019a017c05086830ab226c4065897d0bd2352ca68869f0d4e04e448c828701f2023c0469209297a50340a18f7482730c7c192870b23a622ea065c05f00e2033405780a10d0615644d880cb0b121a7c353868d02e607340ae8138839b1a343f0903d039905768ed815c82e70c7c45c80b923a64db414240cb80be02bc06680a10d0615644d8866920361a343f0903d019605cc0e6caf7144a4f745428b1b16d905ce34686830d9628c409ccbab0ede2a5a065c31f1172100a05cc393246902860388283019901c602f861d29a22fec06686830ab21b543178641063e0eec015919080db0e1c4f9405f839a02e41cc86250886028405780cd0272017c057807100da02844c181bb05f613cc60840718886108c20d80af0142073405c83990c4a0334a81855b0f2a01c4a898771025e22d4601406d839a02e41cc86250886028405780cd027201b402fc0711a02157c330865f0c4a0e6466980cb0d02017c3f28445056e046c09788af06be0f04a2486b3057a148c187406d8886108c20d80cd015e04e405c8625039a0e644d880a10d1a05cc06587950d0201c4036855f0fca04bc1af83c128920b0c15e809b061d01b60508c03019a1a0433484430846106c0578139017218940e6839913620284346817301961e541aa828b00e21fac3c087e10ed228bc14481fb04de09945128261285a0bcc187806d054222940c8813302c20d7c1ce83cb06e505ce211841b0d021f843b486250cd2540c2ad87950cca01c4a8981750ee2247457b8b8b025e099494a90d48273073405c83990886033414883bb246a09a4211805e817302bc05080b919a605cc20540b99362028409c82eb017205ce6088c0f144a0bdc0674139819a1a042218423083602840e686692a06156c3ca8665027205cc48e83e3276e10ca1f1d50307760f8a0b9c8b9017206ec4218af7181e20ac58d41398886156c057830917f611dc30e8355014205cc09c44458cd228bc6a382888887275405086851362446c175c68d0fce1b9c175440b9822303c51289bd15091006806883481e31b2c9e540a1839a13a40e686cb056e033407880af1362258c36581d128fe08bc050923b28b64ba417c80cf180d028634687e10f7e100202fc0a1023a017a038c44500e1100654b8c07181240c45be43e9823a23ea078ccd317f6073434281d10d9603c42fb43e78cde19b446b422f8d020c7c1dd92611682224409782e9045d0a0e141898a839b262c06681cd050500ae309802b0d8d07364c58cd317f6275423b81cc8787) (ReplayFast.packedGroup 6 0x1f1c634407d80fa3dd47318f5b1afe05240ce8227006e34ca03ec14702963a047c58d951aae067403e4261a34e036a124c3f302960982012cc7718c632340128c7e843f09740a98ebf1de209247a7411d823a5022109c49d0c3e027425d4211893a37ba0b5c49d02d614a20fcc03f0136075c0fc80a70c4e52746c881b1042244ac143833a83f300fc8fb86850ada084c84f8d910a6614d429b833b013a21d406d889b12ea0b8c2f8833d03f2008c2288eb1096a020a109d1f70da6187c7ef871b1b2214d429b8213013a410ca3584bb00b6126c19e842a842721d435881f88423075c053949d0c4e438204dc00703fa026c108875b25dd084634687e1207a001c0fe82110f56460a108caf7013700fc2b681f30136141c003839703ae042410f81eb0425026e10883030135084e0fe856d0d1a3e343f087ab04264a9c08a946b0aea0abc20a82110a2a008a109c94122fa1884a6c8af88423075c8fb93b111360b244dc8860833f1ac4454419983321e8201ecc811956319401e8c7a824304840cf817c83ff07ac34d41f38436001a0bbc61f0d6253f201fc5d102ee00fc00481ff04260a243388689299641943f081fd0f560844141861f093a407ca77841103e6249a144c213007e532c00485fb03fe05dc14482a112ba19c434487df0ec61f843b481e7873e214c7e2833f20f61b940f380e90e8e1ca486642a1807e25aa144c6710d121f843b4845912da0dc44af4213807e05dc00489390c3e1274a77893f10ce062a108c61f072209e437c80a5013e04c4046878b0f9e0e141df86b1092e185a0ffc94f007e05dc004845912a101260248ac483330a043e7403f8ba200fa05dc62f103901263378671057a29aa01fc2a3051200fc0248199051a0dac2a889510ce20c543448fd7236a1f843ef821103fe104c3df87d70ec6450c26f83410db6084c3a28797091a02ec262908d0c05012601f82a30092066649d803f85120e3c0bb86d3075e00fc9c282a1051200fc0cc82b285431dd49b88a290a6e14d415042b3851200fc49c428985460acc53a828912a10ace49d828985120a8c53a8945062e489c10489008093012418a929b12450a26369817710360a8c2a885fb05121a3449c87e10a661efc927870f10e21c9424584950c021ef442a42a385660a8c16194c512250b0e1758177133e189c24e82c329de10440c589aa85d705dc22c82d9a98a242a143c62723e2401c32b8653050d0a8e4a082a312750b0e36683950c4e12747f8923323c61944329809f0c3209cc41442a3854605da15ec20f25690ace159856d095e1d6a159c2bd12750776369838f1fe2194432b861f075e3aeca9291d326e21b047d3860f03ba12ec25b82b307dd0af60bb82bd2996248422c8928857b05dc4a082a388b224e2144c33d06a1022624e8cf909f2197c044428784f2233471a918f07550a0e0cc89388463039c03d82cb0461077e36581de84db1b2c0a080c503bf258c34086b10d7e498429a88ea837f0fdc48d41bd8ede29720ccd4cb124105ce365888682cf159414341638ace128209cc69f120504c62b3872c81c317a40b140cd872a15f205fc0bf04d902c690480b0819711ec4ec40c18762173204dd1f70e1902261c084f6808306c40df4031864220b2003c6cd000e0ec4827824c800f017c060824d019603340188685000e06641ea83050d7a1ae41cb921d02ce17c47b84031819a001c35c80cb049a0e5c3669213006218e43de857d03a6026c47f814710f100c606680070d7a017c12680cb0d0a05cc2f886bd076604e431e84d109aa149427081cf072e1b341f9828308ca120c1f4842c800f093406580cd075e00c400391b90d9a038402083b5247a04c404483af076a0e5c3de808f011a52f489a41318c42176c94787c881c3017c060824d019603341d78031000e0f541da86850be2329c601833b056a2872003c24d072e032c90980cd075e00c402087bd000e02265138c02800f0334995868500be17c4060824d019600c41cb9213075e01043de83b31806075c0ef8535276222ec09f871902a6109c2258eb51c3e35040038e6c80830e5c0e99131013652f40ca81051e9900c606683af07660ed4065805f018209341cb86cd0d0a04e4517813100620c148dc8041247a14e43de808f227101068dc83d5051a17c4995881b00ce398c6538eaf1db63de470b87c91fba0b640cd84c105460ad47828d7f0112010407087348063093406683af0766032c1cb86cd242600c433f923d0a721ef489881bd01361a8c399860c80630334995868500be17c412683970196484c1d984ff027200c43de853924ce196c29292d1093e28942f894a104ba0a0e0a9952108fe17d2018c3af072e1b3406381d3013622941f982bb2892052c0a3811d0062114c216848482731884898900923c6194441440cd8d0a017c060824d01961b340ad8303019a0a0c144813918050a263668289209a18e429d87ef101210da144c63d2952134426b915682731b340ad830323ee1c3428a8139004617e421387ef09aa025a141c6cd049a056c065830305120a0c60142898d9a1b0432d86c50a7614e46a387ee850747dc14440cd81960934366815b06060c14066881b0d6204e460188c70cb620a209cc5370e0d033631086cd0d8219447ee40cb849a032c066813903331af40b9cd911805)) (q (ReplayFast.packedGroup 6 0x85401940039eb234ac7aa8f1b1da63d6c263800287f71a7c25f417782ee1bf45718201150d0fde065922087db45f460b43eb98822d541158a3c868f13fc5aa433f81e6127488b833e834b1b2c0d241318c46442a044c3910cd202242ad899304f2438c09887cf0f1645b44058fcd27390b2e1cb86d322b5039e0b583468007039c165800287d34edc7ff42b185620c221bbc2f506ed0f8e317897287bf036485043d985ca339415d401980321b7a1ead25b094901a699593e11d0d018e03180691a590f3e06f94eb0e6d0c8686e91bf0d7d03de25d80f706410ee626b90ae8753179c34b43a385f60be44e64321a726036a155c02f014e12f42ca42398642085404f82ab01b608e49bd4387901a4bfa013c04d004e1f0a1bfd4670066085c3c4422f8d96258c1bf822e870b19a42ad90e3021d0e0633386c90a5d0dce24e8a1e86b34374202844f080e14921aac405208a12da1a2c61d14390d062a98598867f188c2ad8cd3093a24b219ac05526390ca61cb82ac85fb133c80542eb8c560b9e2ad8ec085931b9c9e8424197720be455341f584824edc0fa42c3883a10943ca42bda2361c02159cdaf0be23a92151c39126bd0a8618480650bf23a92144c5d512290a1e370884c8507104491942778c5e1902139c09f01ed09be1ca82ac84c315b4043424991fa4cf41028a5c844f4fbc8b2911903620e8c1ac40a38842028c919421f8c3e127405184ba8423126c88b41ffa6d6269a0fcc427010507be18f83a929f622b20c2c31f077623320bbc56d1381056631382b1049904760bb80da81e3351ca8380da81d30144215404981d200fc0e880490a0e0ee2076c0a32201012601280090c3e00fc024839901d203b442c90c481db00fc02480a7073203a401280090ada074428a8184809300fc07480f1007e0094004861f01d214542b680230d0a17e42e8815908220da410d80ed00921a1c3f081ef023a0e4c173411d83a204740c287f11d6215ea0f7c7ab255600941848f270ada090ca50897705f2273a0cdc2770995061630f84bb097e18240ca417f844207ac0f74159896e3ff404b40e98ba203a20a2c0a70732187c59184cb01f645fc0c8827304ee041418784bb24b212fa074c03f01d200940bf8159028a1a220bfc03f01d20094004817f093a33aa0bfc03f01d200945a68b03224e0d1487240e9804a002430f80e9093a53bc01286850ada086c1b485f1010e3aba0acc67111b105163f587810fc240f44c192ef10b62362081c151029645fa079c61f072603cc97b821081e705c44b840e9954e532c58140cd8b7a11c42da40258ba2009204dc539290500f6961817c804b00fc04d839703f21b3401286270e3e478c8b8865700fa00f40e780818c4e478c1cb86cd22e21c7c32b807d204a3f8c053917f293a04141438f4d1d821af48b2407d8d9a0e5c1d7930523a64dc445986c0807b0e5c366862722e2478c02283d90079011691681ff01f500f61cb86cd0c4e45c48f1871f014e1a142b6917f293a0454082822700fa3d3401e8ca7019a019c2f8403d87aa0a22012c03f039e0092016c4d309aa1b12012c03f013607e40a283b3076a0ebc439856d043603cc34283970d9a0fcc01686a9010240941e382a1230e1a343f087ab004a065404e887502ee00f2012c3f30296009201eccb50ada054c28d8455007a10444e88575190231ec63a8c65008a525a01ec455018e098425b803d09264d1c19a923d0be102061cb86cd07e6063c8a593f9022a089c012c3f3028e0f1c1248024805b00fc1cb86cd01e60fcc0a283af10e60ed40fc809b0c3e00b40ca949d0236051c0be82a104de21e4033c5390c7248f2016c145007e026c04e8875096612d430f83970d9a03cc1f983af10e607e40818185054200b429c826f02fe1492016c1f9028a0ebc04d82a1007e02741cb86cd01e60fcc08e861f096a21d40819187030a1a8c259828302ae020426082230ada086c1e38f4d005a468c0ac8e811e2e38c475f8f4f043e019c074819b0ea9056615086850ada17c423a8639257215340ac42a18ada2364977808720c905662b6868d0fc21eac0ac428382061a1428381530a360a0c241844904dd0a0e283868d0fc21eac342851b0ada17c4238867f0c72136439994c70a9a0566043857082071a1401f856d031e452c08a8147044e040c2d484d50909040e2fc85f108921202079c56d028a1b3401f809b072e1a141ea81590d52329c14180f30bf2410c23b810285070ecc1854159807e0e5c04d811d028a0ebc35191110fd20ed404e8195020a05f408a80f32146187c1ea82f310e60ecc36681f90206089c137868d0cfe1bcc3f386e7238a18ac91e83fb0a42139ca6341458d9a07e401f809b072e0fbc0a2809d02b20c2c4ba826f03765314977426f84de532c141883884df21a401f83250d0a12b4a62826e8507532c99941598d9a187c8129478828b00fc1cb809b0d0a1b342b681f904360fbc1798195293a04540a2811b05060c94a29909b02fa089c34687e70dce190c31586c50d82148433f85f102b23afa143d1710d8606c4870817c85071b3430f8ff122e2195c360909b09761274307952502f9089e0dd916925dd01f68bf80a7051a0f1c03e85f9266211541418227050e189c21c8289a45a03ec0f59128850f34c43e38d7c850711dc94c422798c6) (q (ReplayFast.packedGroup 6 0x2e7a01ec0c907fa2c8a00ac03d097a0052064c6690e3d02b64db8053989a032460b86cb00a62e7405681a5188103260298b9d0726305c3658fd324ee3102029c053179a2c64064816916c60e7c0cf89b6839f07f43c0885682d326dc0b4839d01922c640298bcd033f305c0c8c191022a41d43ac903d20ce1dec36e90d48323029c1cc917f032606e41e640c99632014c5e68abf019231445df9071207a1dec17c93ed07962d8c1ce816880831a0493086c70d3e1a846b6861700820642064cc1700a62f3455f82f901920e741cf8b6302d33134a8a8c4081932c640298bcd07961dec3b490d504ca099c62a855b19ee3102029c9b7039e014c064830311363132076c62701da2b42064c1cf01922e74029819f01ae05a49358d350cba09e431e90f2833f073c0648b9d00a623dc36687ef018e067c4488c971881073e06483af1739032602980c90c4a19a41ca8fe5189903266208b1900a607ec310839501922d8c47b89b70d9a40248b88655244a231c3e4829b241a1d7c3d78c5100a6073c0408a4f1b5e08241f6429b8d9a014c1ca88f7022a073c1f788a50f7907ee62880c918aa2c640fd86730aa220f43d4834683f7137461841afa6ba08043af8751035d014e4db8b19189a1b4c1cb8abf11ee305c15a8c5106de1d7c3ac875120ce014c157861f28d6409404a809d053607ec132840f0d624692029cc4d0da62afc62a80ad00a62e721b7c2b518a2032497e8b62868b19a41a240c981921b4c62640c9989a26dc1b081cf072e0fcc81788bd17fe364486e8a4f0bee178404b80c90af50d1e8cf8a4e856b2c6436983970cd23fc462a9363173a0c5c029876b0eba4da45274053862e099ca6f836f02c20e7402942af83ae020436981d7215a0e5c369915b18a22efc15788051fe22ffc8f3841504363222157c0f3188107ee58c889b05e6075c3698397032a45fc04a8abf22b631445df829d0e9e1d7497d9071068e07ec5ce40ada6c6427c62840539136075c1cb818f022a0644077809500a60bcc36982af157e02b48ad8c51041e21fc19842af9136075c1cb81910da60abc15a82b7149e31446d785f10412323c50e4485a1d218c2234c46908c5120e73e8e6f08c2339a240c21b191e117e22f936088ff042410c447b871e0c7c3a5889288cb338425d445f88be2c5c9a28a6488bf292c58b8abc87af1a141eb805e888b40cc75b8fe729a910a6322864719fe12a21d4c3970cd21b3486143298d9e1a620f7c67d0da20d8c0f7903a859319ec1d4418984560622137c3df0aa906269ae82f525b904b61b1832881672bac0598ba308522cc4340812d16e20d840c4412d81662e8c2148b3106c204b45f18a130b9602cc5d184291662353431588b104de2a3c58d82c90ebd10a62148445151d10a60598ba30d9a10a490c8be088a707f40034445825a2f8c50984438b960bdc11592dd26b91086133924520e90de617a84208167284c221837917ca04b45f180b3151e0be40678be70d9219e431685530b96166c598831f0776224422291d2888702cc547837908a502ce509837917ca04b45f182fb019e02cc5f3437988522f840968be306f2110c5f3866d0b8e1a243f087e7207a1b9c9dd8a8f0bee2fec0fe906520e22cc40c28b708887284c221826506f204b45f185cb01662a3c40193bb0f9640f49ae907116622dc405c897888bb19a48aa444388862a3c059c97908522f841c080b317a9110e1bc88031f7e1d4c3e98443277511663bd877f0e9a1b9c7df93bb03fa16fc5fd437988522f8430e8669025a2f8c315903304ca116454782f908ba2f9c3648e87073a0f2c3bd86a90ed20de486a8b7088bb0be433685c710d911662148be113262dc42148be1206609940968be3142611641ce8e8717ce17dca738bfb0fc207f490044598ece4352222c39312f1110e0968be30b96284a214c56d004504b601184290c5604b457584430b7e284c2f38be7039a2a3c22c87cb0f9a1efc3f191f90c9218bc5f2860304ca11145b883912469111622185bf0bce2f9c22c87cd0fc61a34214862b0cd2284c57581cd151e189422284f120e91166214862b088616fc32184290c562bac22185bf1426179c5f381cd151e0bec1e98ba2888b1d7c373864305f611120e6c961039a4f42221c44317a1114e5f28b711426113e17b8420888704b434185590cd222c40cb9509084a4d9c3f6823b02ea2f72007c6830ab2065ca84842526ce4b4c007412d88862a3c509844f08a62f9c22c8ba315d60804598935d0ebe1d449ca82650cf61b4434a82f70ab210a431c862f17ca10845b89525025a4d9489b90370b0d11665478a1305ee19ec598842915d6203c10093ed16e218bc192897888a7110c54784290c56523c50985df12c1113e2218a8f085218ac2df85e714262f9ca47896088872cc450984430bce2f9ca5c87e1207a113c0fe92fb15d5113e5098b310886179c5f394b90fd61e043f0903d0c4a19a402f8aeb12f2216c222d0091745110e50986251662156421494c10b06519c0fe8aeb08722f9c33d93a9020110e62ef9064886f12a4832443384124e543a7875d0f264da43268d60885b27a402f44298cfe2f7c1f08bdc87730ee44f34421840251748318b1a882748d41dd888087470e8c50482f7150d102e6768e9d08be3a82203ca2712c60a9c06d43fd842e) (ReplayFast.packedGroup 6 0x28040fb84250586059c11f4139956e297ca6289ca81db035c29d8386816b03b404c80b51532040453c8a8513960bec09c8a6f073e40e483c8ab30ef640f452f89ef25f62ac40fe8623099904e60768309150a02d452f89cb05f604e40fe826115622a6431184cd15660a4c2f68a9315460d6421d85091e3e05a63498f3a827319f417d80991532040453c90710ebe40f4373877b0d9241e41ce86c1021f18ac322410b82de138c9f7410181e60c92076c099070203b207ec67d280103b604c83990cce28943648123242e304460685510baa2eb417d94131ac22bda05ed40515ed02d604c8c0307022a9a054c1fd1361026649d890d013225444c5899f062a02a44d485d51dbe50144d585c3135902a604c8951121a267c4c586690c4602d435480a912da0e541c7892312be110c22789ab135a18bc17340a98cd2267c4c586230132254448680b50d520c5417d80a9135e19e405e895f0722248c0d78443113202544d5839d097a13342f38b530ab247846c19366817b262c311809912a24fb481c81fd099a26aa054c2fb078e02a205ac90d013225444c5899f0d9a1b244b689af05f602a633885df00120bac8d74099821626bc00080a9135619b434487e70dce1f8405e8099131624ec05a8923231226a486980fd055a25b205ac10b127626bc05a89a9298a243205ac10b135e02a44d5866d0002262c4cf86690e3e25b407680cf016a46ba054c0bd021626bc0008099133e262c080896d121a0bec09c80a91e4e26a46538309117e42e487590d30ab21aa4a3383fb21c60b0c13d4101821626bc4868101021e26a2080c0bd0132262c86982ac817b0d844b680ed017a02a64b6810b135e00044cf898b121a04e44d4866921a605b4340810123c202a420e84250afe0b0c11f87ed02ce07c44cb911b0cde08a48d7839d0c560ee436340a9821624ec340898b21a6188c33489af000202644cf80a90b1226b40b48923039a113c315895f063e4d7c488925e82d319a410a90e3063609ea080c9af1316267c4d585f7019e107c05489ac817b25b408589af0002267c4c58169135219a431190d30d0203b40b685852a121094161841f047e085405e810106120af20b6c55b0ab226b406789aa82d3243409cc10b135e043ea62893a821702644c58667021626a448685d5021e488c4b682fb0d921aa4313826104360c24752410f821626a448685d50cce02644c5810f0d220d8c7f8893b12da26b48cf82fb2825043e04c898b021e1f7490a82ad121a248c17b810b13520814184821b1d31043e33380991316189c87f410b8cce02644c5862321fd0296311867d0cce08748f08559084a0b0c332823f017a4d6a04cc93b027226ac04c85cb12190266052809901db0bec48640a5921a043c491809902d207f410489a902da1e041e5839d133e1a8434086c30a7614e4930862b13160e449df81391356434c32183850f9626b444885550f7e48bc17482ed0576122c05282390f2a00cc076810b06bd05b60b48209135204e44c5899f0fa6190c31582e7128d05a608789230722257c04c86a120e21d7c81e86e70ef61a040b683ca821f04e44d58099021e24320b2c20105ea0592087c20105ea172c08789a901fa05963e587d300c31d3481e8781053a0cc43828061210d043e2e582f51a725314a0989ae81fb262c4cf8337277602d617589ac813325b41b0896d1a9a18ac1d88681071e257c1ca8923021e04e44d586a11316267c04c89ad093a089c32f941f19ee07c43dc40998d020c5c19985fb04ce154c48c8f010842180c3b680fd0f821f140d081650eba1d4c3908713235a0fc437f83a5016a0b3404c8298827304e44b68395071e043c491895f298626b4227890c82731a9c4cf898b027205a44d6413982fa243435086a7133e04e4491893b0722257c18b898b277e1a0c352819b135247842ac82c9099a179c871936706860854869823e833708242ea922682fb2434350893b0d06262c4d794c5000226a48f0911b0d1a1f9c3f586e70f020bec83c816da43e190a0b4c49d29dd04e64868139051a0f1c1cd86830d4205a209cc6a1027105a649d89a9298a26bc0b485bf05a505a617a91890e7e1deca1a83cb044a0e749a74139851a1a0c4c591e1001e16fc2f3911b135e1dbc346410f872e24ea082c67b0d29022e12c826f04b9004e045801281db14ac9378174807b18b40b440158cd214bc00a917f0732227408280ed0996085c01e40ed81da00548bf8399113a0414087808f014e19a409c83fd083a12f488b925b070649048d04139802a45fc1cc889d020a023c06480fb027243643f28d01083a00cc13a816c827303ec16e8399002a22748bf810501da043c33481710a0632ba076c01522fe0e6444e8105011e19a432d865d0cb2438c07687891a021a3c20f813882db42040be40ed802a45fc1cc889d020a023c1fe81970d1e085432c90e30cba196c33480ed0273222c2fb403d842a2b4200ac015007a046c087c10f0ab6438ca8183fd033600ca087c41d042100f600a938305560e640538193034e0054a81855b21c619a47f89383021e508c8d081110cca1aac09c8ebd092e1e6a00ac0c9014e0e6431281c321b24a6425d939b083a00f40c98b23042a0ff40b6816f002a4a7406c8749245900f63129299083a4e6c08d803c82d300245e78b65073e))))) (q (q (q (ReplayFast.packedGroup 6 0x41bc587408f808a531458d8b9280fb0ea404c401380262c4c0098af701320e5c89686230b56023c00980451282277c03e8b0c811f004c0408099008a0a3457b810115a5004e0408099072e011414680130cd2023c05186d1225a430c30e832516fd028e022828d0132304c0808b98811f02640098669072e01141d486cd0d521874608844f1449004e0098c49013230342d58c470102011414681011726113c51f401381320e5c0408013225a01141468c1302022e640478c4f033621f2047c099010201141468397002644b4609849d0426087c0bf819b01320e5c022820f011e323c1a9408f813202041cb912d1826042c0478091016a3b0468380a3087d023e0858cf722ce197c33086530cb2341c04780a3088102d604c8081072e44b460980910d6214ec0b54013802602f405a85d5144902d6022820f01020a3404c81010c3e03e418b80fb04ce02d41ce9026816b0114133809901020a3408080c905e634dc05a875f0f76501c3158e8681f7175452140f98baa27e2064c317008a083c682945c817b066c009409ba8ba481c3a74013808a083c040828d0132004c60981010c3e2e64a0d8c4e8027004c04c85ab008a462451287cb00c70bdc3234013808a083c1468099064a004c608941b16fd004e04c8045051a0c94107801300c6026c8fe87b10ec202f497d89ec817b0114107940505ee500c590409b808a083c0238b5b189619ec521935d05ee1d7c83b87af0e821b9c20884150ae2098c12f93d117ea153403982250c5617ac066848880c7026481d9223242a04b2023c099008a0a341928b9680270264022828d064a083c2c6917d0a9e1ea43d887b30ec2086c04d80b501f6032405e903b24460cac198847108ee11f407f83191d523a9c031922f008e004a064c315262e13ac19740bd808a40c459040b5808a083c1b1907125fa2c8204dc04501360d8c97e8b5a81370264022820f203a1f7490a812d25f62d6a040c09b010228d204dc099072e026c8968c388137300c04c8191075230ca040cc03008a026430f862319de30dc6198b8b00fb0bdc10285d5280501160a280bd02da026405a807d008a189c040871f23c6074c0e286530d623b0203ec0b5017a05b406480f9187200946194045817a05b431380b501321c7c36691e30caa195c328809b118e01f43e4804482db03e405e80b501322adc0a2802507522ac20a2c0b502730bfc04c40fb8be6407207cc0f9017a02d4368866701320e5c8618ab11a3229e42d58ab51396175452f831704c2489a07cc099070202f605a8a9901f62cf404c839701f21b4490b8c0d0fea304451285d5017903ee04c839701f21b4490b8c0d0fea30440f7922316fe16fc57b8317244e082451240f9982603ec00081870fc240f407c8b7f15ee114c83840fb804a2cf4606805f03fa2bdc21c8a2481f3300c04c94f1004a2cf4606805f270607f421b8af6816b026407d8c03028a22e407d8b7f016a04e40b680fb030e03e43f0418798264e8c346417d832609948a340f9a07a304c57b907103fa017c07c414581f6300c5d680b5182604e40b6809900122cf42fd86710d121f843ef87690ec605140f38b7e828b05c40d140fb816a04e40d28145009202645e48b5d02fa2d745e48c39034a05b404c839901e605c46668b13189e227408a920f037248340fe903d01f61dec9484145816a04e40d2816d028a061c6278c39013222e45cc8b13062e214491341879872069404c80a702da03cc9198b990822061c3d485c3162630ac05683170a21061e61c92ab0b8602b20a2c0b50272067c0a28b6d1772069404c80a702da2b840c58bc7030e13d4277907e830f43c491b84f1030d062e91985c30822062c5e2419f834a026445c81919606531451a4145816a04e40d2814515a653144fc4145816a04e40d28099014e05b41cc814516061d6c0fe819e828b02d409c8681013206940b681c3032205140fe906f161e170c977883e828b026c46386270732132c07d82650e120514591846520860b544a0889d0932104434e909d268e4eba0c8c1af0eb607f42788190838702d409c81a5013205b40e194c512d206ba0e1c4db0132029c977868d0fc21fac3d58781038607f494c86e9108d070e2ba8283107d069604c801502da2f0c62481a5039e2e4c0e18b0c839f026400a88b91865070e04c8015184a06be18b868d20fe471c0e787ea834b026400a8c49178630cc0048b5701e62e4c0b78b0c83433094624416d813205b46098015189205b40cd419f899606441328115108e064c94b877a833717545224191a0ea1d6483383170732132c07d826505e60dd48bc8161037222720becb99162605be1cf819082db02640b68bad002a17445e1416d800202640b68c03002a0124619416d8952000404c816d167a05bc606805f27062bdc0fe8b7f25f64fb4512839f0eb20944450416f82da1764512416d8952026407980150002170c3fb8b15009206441cf8b56827302d404c8aa71532040455b81391562188c0b689b1095212742ad892c82db2a6405a8a8502722ac43118ab714be0264553810114f205b420f9221156619b434487e1207a41c40fe816e82db02d45538a990132040455b8a8502722ac452f8a79062e28648e381fd02da05be4e58ab3156e2a6433a82fb019e2ad20b6c6690cfe170c2ac800921a6) (ReplayFast.packedGroup 6 0x1f615f83c10d8501c629983e105de1fea031c2450cfe4972023c6cd1aa1011606282e3214901069778b12806f31d43544013813201141468047064a0104569804501320a340238325008200dc18a801326d227e2009c037008a004c04c828d008e0c940208b6d05f20ccc0048b990ebe40f4373877b07960e740878e868083004c02380710082018c0738a0680e3018c0228047006e0be41cf94a32882099c521406380fa00dc023804505f2225ca514047806e01c4022828d0132023c0808063008e02045694047808a0a34038861f0132023c080849d012a156c49682e700c6042c4bf862b006e020402389f880c701c404780450026170c01b806300fa110c503409580e2023c2e180370026011404a831d0102018c5e1901500f90256038808f0b8601141468099020200dc19980c9172617040248b9901a22b4a047c037002601145dc809517160e7c0478b02812b00dc19980710132025461c8049186602940519032814b004c022828d013200dc038809518720904338862b0c5e46bc2e38c3481470a0413893630ab6540c33483930c3e13ec309849721b21e2c0cc80330d5e0efc083809d0161025633386c91a31023ea208a3481030be41cf86ed06e100de01b8ac9006e02640388045051a2d340808b21062e023c4f6837904024da45ad875f093a1d442e193950102099480a90db16ad023e01b80131651020601b8b5880c7004c5e24053a06e3bbc272404785ea0594321404180262f1a01bc0370002010413f80ad0b962912020c041000216fc0388045051a02640238c390cce1b2468c8a3501762e2c0738c36808f16340208001003e16fc0388013008a170c02380a51792023c0514047808202d40208045041e0264038828d0202000400985d5008e2f240518c4f05f2026a023c6810026011414686c912320c2410d8a0713f20d745214041800209fc589403780e201141468099006e018c334804116261b2468c8b0300fa2b4c86982f900a62c3c42489410ab602f2020c0630cd201c40098045013201043648d1901022db45c589f902ca434c02993d1019218ac31682e7008d0206334809900e21b2468c8013008a0a3486980950ab602045038a3505f202f619f82e719ee0b0c31582651cee11641e5839d01f90206038804516361d7c37380bd01020b9a05ec013008a2ee4a2093d527a102560098045012a2ee461b8379146902563408045051a1b24334809900e2346448c80130612434c311805301da02f41008b1b0ebe1d043a886e701ce312c17b93d1286a098c14e862b044a165c039809505e2457c21780f709da3e7c0a88f1e81cf113c02240bd802601145038a411092290a029c5e7014901060388013008a02645e48c390146010402985c3011f313c1bc8a448083011402082011489010661c80a300262f24022809920e21d7c81e87510f761b9c3bd82f91f7e40c49dd92e307960a741328041189d018e0228063017a023c61c8c490146083c2f1917c811f199c04c80710d9234640688b93011e01140098bc305f2026483883070ebe40f462387510dce1dec7df829d27764b8c1e582650083025431581b9073a0102068c667013201c43648d1900260114107917d0f621d8483894d716d902f65898063008a01f4586808f13be02f48be406380c62c3c5898b0d00e2011414680990cce1b242b58b0300fa098456985c321a22502031c0630169032604c8071008a0a3461a8101172902f617a941280c701148c487cb008a018c3e58013008a3f1c50340b580e2004c022828d01322f0c6198c450202170c5c98c4706f228fa01bc037016a06ec34640b5806e004c50387e70dce3f1c0224037808a00dc03e859d25de1a3203ec01315c100de0388013008a0a3404c8201006e2ee40808b6d20e21d843f589830d1900de10082f500c21a24a73864b26d21d7c3a08751286a098c14b829d0ffa00dc1e7406185ea08043f080610fd501c60228a25016a304c57b820100fa2cf40008070816b011451280b504022bda05ac04500262eb4512828d013202d41928c1116fe0de457b40b595ee01140098bad144a300c04c807d167a02d45bf944120e20e743af8e870dce18ac31793d10b96303a05ac393063e05c4154838b073a09941bb407d808a004c5d68a2505ea300c04c935d27da433c3af8b7f073a1d441c9817126860e22038c013175a300c022828d01321a14a658187181a1f843f58071207a1e040fe833120e204544698b7e802701f40098045051a28942ef8139004a2cf4606807103fa419457b408f808a0a3404340818c564f4203ec07d01320204022828d0202004c1d480b509520bfc40d802517262d5c6238671063a099c8d486cd00ce25d43b487bf01a20dd429d816105b501f604c8081008a0a34080801300fa0ea436680b5011e196c33180bd004a0ec46a6825705da224205ec0451726311c13391b11889023e00984a901020114047802517262d5c4788c47063a1a2413387e10ed21efc1ba81610a56122c30285531889023e00984a91a9a27e4520862b011d02d6366861f093a084c07390251fbe184c30c94171069023e022866d0d121f843df91f3008a311c98c894080fb01f400986851b5e02640408045051a04040098045016a02f45ab94b90fc240f40478b0c817b3534315887b12c102d602294c5040a)) (q (ReplayFast.packedGroup 6 0x57e0098003014f141c009815f0952058446491c90d121f8481e816522ea458c89580a702d6142c60e416b883e4cec2678ffb24ea4e5a0b2cc0500be2bd40fe84f1066105860b0850b1841058600984a909de23248da415f8266142c4ca4157a766272a0a2c67b223d050e1cc81228273192c09bc0010d1102a63ae87e325f602a434440818b96020209ac75d0fc60cac32591f88267000c00940f3818a0f040ef8b4081c3478407040bb81e602ea073c74b01cd04b61fb94d0825331f41ec40bf8da602fa08dc565116d044e3408412821f19a43a1410b864e4632015c65b0055025e04b804c81c3404c07040f58da604d2078c1ab223902fe06180be817b0c7c05e8ef281bf241450b87111429029666d8178814752240094089802a0222042c3091e75020e2e380798d121f843f3874d0dce3efc1b693ba808f18bc33f8047014901d620d922080e3156c67b81eb06e64ef484a923280db065c1bf402f85ee08043ce9368800714cc3658003209a289c56e91fb118a51fa001d47f0006545419c85330d964b544b191fb03a217f4462400d81be423c03c4003800600340ec85332566060436586c50ff6196c29381a723f61ac400485251a86461c245862b0a8600bc01187570bde01b40a894da80db02b44428b4b00d6193c39c402f8d96546a006c1d9000647ec29986cb001a1fcc17784d50a86050428b88e9003b053c233400d8352000c00683bd07c2196c29385330a4a101497f80030d9607443cc801d0d96150c28a80230bde0064041400d8a660f8432d8525080a4bfc8fd86cb01b603c49da8515029e008c2f781f88007060429986cb000603d40369217072246e436282e301ea060429986cb03a2072c01784d1001901b687a8932805f14a429287250cb61b0c186837b242d000e33481810a661b2c00184350a5214940d3865b0cc6138436182bf038e46140b8837b21b61aa48ad80090a2e14540a8814f015a01c49cf8581048e028a001c18123f614cc365800325fe0f8436284050cb606a42939185206600240ec802f0a7e036c1bd93b511d2485c28a806c80e3175c4c2406d815a0f1412285f70b223c9a017c1d1001203641de8799005e129c37d8779073500760a7854280071344001800d8c7a07640e5840c8007060429986cb205218dc00480030ef2485a001c4d100e2196c29391870a6640a40c086370012196432e82ed05de00143658003094e4dbc017800d1b3a07443cc400d803a00bc81b892e800710140c085330df6188c0c1839b25d6003429986cb0a8623a40a78002801b0cd42cf8588800706048fd853300ea1094036937b0afe0f1400188071d8a380c68e80850019041e26986d8820b1b3494441018bce041207fc513002503f69f3858481f70c7c0d640f99242242c49c89d3129d028e48a80a3078503de152905481db0eb494340e78756533a06ec61d247d029636686690c5e25d41a5867f01490346342867500bd0326a64805e817b156c67c8215042e541425180328177188c334801502022874004831f076e0aa205ac61d138e43e2058c22b1dad02962ac861d134a19049478e77293646ec9fd89e68147267421d8984812b0e64053817d0995021e31088a6810318b417d80dc80b7021c051805b01020254a6580a510da19241be8570814b0be417b89d68147016c0408095010e1d6c052821b00b6020404a808701460c2452b82fb1d42142c52d40a5810e0254040805b0436141c88a8649236e028c184875b14ae0bec27a8e99029636a2051c75b1375021e04a8249010e1c44257409580b6020410d83090746025405185f9014a02c41b48333016a39340a18137029a36a46f68ced017619bc34487eb0f020f4426140bb8072115409490030dea472c03b40b580b6020404a80a5074605dc1e8877b0efa1f8c344864b0cde13c481e80b481630e8c18480b11cad02d61968b008163086c74c808703a212ba052c0a30bf211542f880950746020402d821b0612029405880bb06d23a7c05a8203139a08344f040b588aa02ec0dc858d0a0e02d40ab83491a46039411a8eca816b02d40728d22816b115405d81330b1a02d405e80c919aa34a469085a510de13f467e87150e2e078c824879117f208da064c58d198608d437782070192169479f886f1c1d03266f9886f1d9102f62c685a30b4e34a411a8ed0816b115405d8d23026611542c68cc3046a1bbc10380b5019202f42d38eca8193132443788a31c0902f666186ef040e381c28593de816b11542368f390f0e163405a40bb8b1a086c74c8d1d0076039466182350dde3b5c3c385a50b4e3ca478f80b58a16044a058c1b90a0e086c199867106d21a2474c815f0fce05dc08a86e7024e3f1c53040a587460c2479183090746051c6df84f10129028e1d1808106123d2204cc66d10d902561d1805b1436020602d806500020da418485d1074617442ef8a3f0a2a212c792405b86120f1410d845f05660a8474c836900b60204009408f851226d2040c01f11a9016e184821b078a117c15082b3002602041e283091d320da402d885d11a9016e1e283091d320da402d8ae723121f2c323405b811e14547508ea5190a21dc4a184f109de2c2c57d8da91d361cec20c805b023611b43158cc90065023e8c487cb1f8d02061e2821b08be0c241508e9900260da415988f311a9) (ReplayFast.packedGroup 6 0x82498f4145823e0bec0d6812881db047c076811f000a174c0098129282641ac4a0941d127104a61e381ab000a10542e99413049215d208fc177023e15b4094821b04920014364866708aa2b7c18481ab082a3a6c4b584270ad6051208fc11f0253281433c844d1469047e09480050ba6082420a85750f621d844f7811f164e52240b08145aa322daa08fc679089a0d9c1ca88db055a2d32076c2fb13b9026e43280ec812b1e9c0824007875e1b3415b81c4800b0014003809b012a004a067d2fb0a09025608f88c90d96033c04a82b701be06d40fe88c9028a044c2df85df0b8e02d451c41458952044e34480e58fc240f4838895c81bf1b2c33480c90346017c33086590aba4cec9f9834e812b2dcc06f83170bbe47e482087e1022a40f43b4832b03fa017c04a897a819f1b2c312845c81471b2c004868112c60eec18f82a324c203ec7e685ad045d026e00280070136047c0118013014613a416c40b9818a031c3c640a3817230145c68bbb183a142c05189a0817323743658391180a189c86286570ca2474c0a040a382de06bc0008b4e8137004c19e83d30045026632e952526ae19fc1d786cd0c7a1b140db881e80ef4014126400781462fc400986cb03fd001608f80a3000e026401c8bf1178201dc00280cf0336310c55780ad0136099405c40cf819e17a48198eb711be02b48eb81a70d020c7c1dd835f24be09b417e40cf8ab604ac60540058336001405cc0ad134e02e40d3409ba7221f143a993ac800b001499d8c0a80ef028c02d4039800e00e408f8099014606ac03b80df0bbe08040e6813520ca18ac3a78b33052e099408940778612016c03b85bf000212a44aa8a1f06d2107ca8b8f1480ef06ac03b805f206e232c02f81fd0d1246bc3f0862b0e9a0a5c13280b70226002203bd1e100ee07f410080c9036101de8f090651d861a248d780770fc218ac5028b270e9a044c03cc265265901de03c868900c206c201cc00701320dac08f8a911506026c55481450356272454b91e1155619b4a7380cf0dca1f843f387eb155a40f43a0878101923bac0fe819d20ca3a14198826305ae00e407283a70ee601da0a2c0010952171c4aa8aab083e19fc31784448137001c05181868133028c08f809900b6064c04d805f019206ac8f081b1028a2ab40678aaa828b08040a2819e836328ec0678a388137064c5578b9117820be49d5809b1886156c0988c0a832707f40c98aaf17222f0483882f90ebe026c3a886e718863efc1328a3d2066269431580ad0b964eea0c9c1fd032629dc83887610fd6272446591f8832707f40c98b6b033e27dc2ef80790cde2e1a0cfcb6b0952002434088cb002627c4344419383fa4f4c0a2d0710ebe1b9c3a8829704ca10a204cc0a3023e2fc40118a91174a2dcc17c809903fa4fb404d8b3317de000446580788133047c0518bf100460be418b89b101322fb406f8899039a0e740c94007823e028c003897b00460ea45e94007828a067c0d881bb0386073c00383a90371001e00381fd20ca2d320e7c8c90d1203e43f083a9207a001c0fe81c7a0e2419458f41c3833e06ec0d883af071e070c37d800703fa0714832894a838b0e3c1a2889b03ae0a7ca39847e83870ebc0cf81bb03621b340dc815b2136428c40f862b146a073455341bb8952177c2e38047147106e64858921040241944a841b188f63534315819f000206c44fb81cd14ed06c64678013119204dc3f0903d20e207f402f80c9034649d499d419f91be2abc51e81b11a9a18ac0cf8b911636113c3af8c430dce011c05685cb27a106c60d380ad033747846054145828a2abc51e8c3f05ee10cc2ea826523121cfca1a822503362d541f59405188618bc22382c6833710cc132918117220c5c2278edf1886530c0564145828a0924a104145946e2aa40a28201039a41943158d4d169d05162df84a90b8e30ec33f86cd0c5e447462f86c1088e0ebc73b411f95da004c365936b127103fe19e80128147028c07f811f025305dc56f411f93ba300458285d505f60f1c3d285eb02522bd41c0893881ff028c08f86c901fe1f749f2814506ca066c51b89eb14720c5480a89c9035b288c1c0890a83371b2407f81450fba4f941b2866705f6066c61d8b4f0102110c81c8c3d15522e341c88122833703fc17d86c9028a3acc2df94130026066c81581d11345047e0bb80a30d92281428c8c010fba05145dd8365177a08242a7811f164d028e05180df035a008c33c8b3303622fb42f3880f002506c657682fb207202042218b7317de2a449c1897a835b19e43058ba483574f4c9e38a828253405ca098ade816344fc00940ab81421292031c063049e096c778406384a63d3a01ec67f0cf202b42e586810cb2194432e865b06d202c499582e5025231f403193e104861c741ed80c5003602ac0d48f5b007a3de20d4c5f1026217da0d3cb55147a110c55741a58c5a29420d1c13100bd067e1c78892833717149734199863e48d405c838d0d423a2482641978ab219a434080d90c7608f447692b90bd210220c9c62b0792004a0c8c04701a10586364816083171a1402d41878ada016a0c1d099058906065088c7a82ff07143c140eda13603b20bec7c3208a118a0bbc01303b62c220b6c727106505ae34087fa82cb1c8c1f741618d020e449af83bb246a4b540d884010d81))) (q (q (ReplayFast.packedGroup 6 0x7c015805e803f1a0c0078021051a007c3348559063e19941dd8197033200cc1eb813326da1394142811100861a849af40438d060eec96c4021802a0084009804300062482021c683001e19a42ac831f0cca0e4c05d936d03a23f3c23f810e80430054010800f08f600c43f587810fc240f402f81fd14fe0cc408a891f11a62a5a015c6690ab21a0c18f866500560eec0cb9145033100ce81b8eef00c6451200ac00f0c4a19a400983912189003e00f8061241601843118559004200c43f0903d008641c40fe85890586012c00f8015002610941eb800f0cd21a0c01986e304ed00ce341866503ee059c11f8033022215e42038ffb2455010e030804b002a004c021800314ed010e02180210402000c4fb40438042012c03080310fc240f400982cb0085018e2ac866900e23aaa030c02100621f8481e805f03fa41c4009800316f9012e01080310fc240f4025805f03fa41c44ad404b8026206401887e10042004c03083170ed2012c0018a270df6101c1cd809f18365432025c6230ab2012c0fe8589084a19a401082c300621f843b4806700c62652033c6230ab2012c0fe85890586004c0108317084a007c33480310fc21da41478063124225ec286890a80c71a0c11f823b02ce099486a839d04ad0186099895c809704cc01080e50061007e02580610ab2068c00f85e923c200843418063063e46441b090371dde13940338069203205c44b340698cd2287c412930c80cf00842ac81a3003e4784030806306c20e4c4b3406380621f8481e81fd06c241c45b4404b804200c43f0903d0ab2068c0fe907123c2012c148888e809718942ac8075034608540258061003e478433487ed02ea0d845d54061804200c43f0903d0ab2068c0fe907123c219a4341832b06260184025821500c6540c05e823f16f9018e0108061002614543418625025a0a3401887e1207a15640d181fd0662045419583130bd21154000815f00c60234a0540638bd21a0c8c885590346085402591e10cd220bc11f8111031a2622030c061002647842f480b480c300840af83c70ab2068c77791eb0bd200c43f0903d03fa0cac18c831306621154334868300020ccc18480130a2a3d3c27a8f99019623046ab8ef100c608c2015c62f0c3a156418f83bb00564642010c01300060184010816b00ce188c9cd912b080e027449c406780062bd2010c3b1073a1b2c00180310fd61e040108939056e26ec83c8a5680c3289c00186690d0618744d2826900ce20c48f083e3047622ac49c40318062018451380010d1a057c31783a112c60a9c06d86cb1e05019e31786691d6e03c41a683d480c300c409b80010d1a057c336866f07ce077c062850f016622ec4cd4031826e19b43378c2700c200043468c2500021a340af862f0ac204dc33586850c3a269488d8611019247842f4812d03d600c2030c061026e000434692ef00062322030c0010d1a04dc325864900c213c419640618ebe1ebc277856e8097085c871805e8087004c838832b0c960cc408a81d12912000c5be89f716d62e448bf813700c229da01cc1fd00ce1d3c021804b0ab61874334828d0d023bbc01c857f03da04cc20140398ab618744d286850b0617dc22a81330071012e0fe828d04ca415484a81eb00ba012c6a6847b0d69019e3ae87e302720caa025c28d052e3efc0ab80030f5a2eaa021c001039a04d4315874f00f10086000868100261b2c00180210d1a1dbc56f40218026000c0538351102e09b200fc5590ada1a0c2c6833308aa47842f48085003e00040348021284a160c87c869f0d4e0b24058913b055a019c76b927b25a20f141588f1d1dea3c843fe83f90e6e1cf43c287770bca201c0258d710086105a033c5590bd200842c186a7010a007c1568069284a43e4058913b0d3e0b2400091e108aa15b411d800b206e0f1415882191e3a3bd468e805515b235c40768f2101c2019c25340eda4f22a7c60c844f170902c62ac85e90042160c35390f9284a15ca010c5e90d0602c420d8085003e108c3ca86830cd215642f48021023608fc000819a80431124042801f0bd21a0c334855908d601a4065841b08461e548c880ed0ee20084460835705de4c440d980db0d7a3bf40094069810a007c2f485590cd21a0c4be94d11a9653045fd841b0d4e1e543f6806908d611bc07687710476059c1ab8573044501a6042801f12fa106c33485591a961e542f4806900024784341811b047e302a076c10d130102162f48f70806319a4283815f09121874a818eb7084600c411f8fe680f301e4819407382ee17c2034c2c90d3e1332017c02f01da4b7c4d0402f82ee1b2433c800508aa145ca44880f0202155c0348145023e04a40d58161005e021451c402f800a4c545558b070b7e0c54100802f00e63cc42bf840a82c305dc09481ab29121b2428b8101000a2d44042c43b0a120212094c6792912203c2df86c90a2e0404194800502c22c9c4f58b5105f610ec284812882c3001428b94890d9204040348161140a2ef4115843b0a123b920b0c6c9056e522428b810100d200140d689a3087608ac17d8ec8823f001457e8a2d17662d0c60f811f05f608ac0408aa120723b347648c21170e115c247857f1d8d051636485170cf205dc1ef91df02da503a094c1691e79047e2e7818881db047c09480050ba610540768145035a) (ReplayFast.packedGroup 6 0x1a1c3f08055a07a033a029c50702ba152c20f813121221eb2025c04b005600cc016861f007a19fc029850702ba107c14387ac80a71a040098003007a001c015804b0cd6253c05491270f9a07f44d889211f8e25aa025c013005600cc01691f1007a1b2c001867f0cd6196415b808901a201340fe811280571944009802d007a1b2c0018681005614bc01f89a08057004c016803d00061a040248c1d007a1a04009802d000601245a7803d0a1619443408013006600b4335867f00061b2c024804b0ffe1fac3c087df0ec61f843b485fb224e00ac02991ab171a2044037839f10a60b4455c90350e61014e01e8013005a1a0400180491341012e0038003177500b601e80130006012c029803d0066004c36586810cd6194402a802d028600fc12681fd23da238a02ac053007a004c001868100aa015e602820f152d014e01e801300061a04029805f03fa01568938b3a80a700f400980030097143c002403d8cf2004c0018c0b007a00cc00986590df6012c20f81310f5a424484a89170d6e4692025c013007a1bec019861d2a061b2c33f86790cb219d42fb80fd01ee469435b86370a92072c0ec811c807b19e400980031816012c33c867f015a00f4011843b0eae3fa401980130c3e0d54029805500b60064009867f0066187c1aa86cb0ca20f1c50e923f03b621ac4028e731ba210ac0e080571b0d01560018f91082a30fa029c679002600cc3288779106100f600980030079012e33c801300064c9c33f80ad0d022d2c6178703146500f622a800480671a04023803d0026000c33c93270cfe19ac5858047000630fc02380ad0066000c2e0804b062a412c20a80048097000c5aa8047800e002201ec0130cf219fc0568681008e014c01e8055159a29943ba804b15cd015600986fb0cf2000c993867f015a1a045aa85530cd60c543eb87d50f6a1eec917848b26761de4552806b152900f636586810cf2221456082b70eea00f452840538cf2004c0018c0a808f004c0018679008e2c2a025c08113c9011e00980030cf21a045aa8013000619e461186790cfe02b422181a5062a19e433f80ad0026000c993866b000a310c2e4843b068100b632c865d005900ce2a7855318a500b646686b92299009ea9191a12821009631a81630c0e021a003c02507a604cc01280070752011c02584a9004e03e4019842c804f0094023855900a6233c1d88d4d004e00b2029c0250266001c1d48047095203e2016c0470059012e01280070c460184334813307d208642128055097d011e0128007075204cc3428047009600c46a687e10c6e19d481e81fd23a20304189832b1271012e0258007004a0ea40ee83af00c204cc366809b106d012e0128191004a156c029400780c2009433481330d9a017c003804b00c618742ad892d0a8202847ff827d016d018e0098133000e018c06380d702422622031c81b004a004c02f80610cd204cc03187a307d226241cb847e80a70184334813300a5018e0128013000e012c02f80610cd204cc36686c100c61564029404b804a004c09988cf07623534007804b00c7155444d89888097001c0998061004a19a402f83e904fa012a029ceef07d2014c90240078d9a0184012805f000e018c19283dd075e4dc4099815b201a0c2a031c02500c21b341d786c126e219a41c781330216037495d400780c21b341d786c126e20094334838f0266001c08592bb0c3a4142030c06700c2018a033c067004a018402f80130cfe19a40998397068a4314003810910e2492c1888d910d76226a033c01300c2075c031c1331311018601283a902661a0433f865901f201362df812b0fb5012e81b80b680871b0c26b86c0804b004c012839702661b348fb81d70086012c6c885350f92041442f83ee8097075c0b94043804a47dc09981f3009a010c1d983af0676364404e81e880871a1401281f3009a012c1cb81330d9a1b04362889b079219748b885350be236bc19e802308a2010c06282dd01ce0cec25a80968087226c021830a809b1b341da909b02fd012e36681d7072e01848fb8d910a6a1af406d8043813a03d2012c0ff004900b609980d4804f15541f2402582661a1436680232926012c0128395004e0ebc14580430cba3aec03187750132146c06b802d02f200640264063804e04cc0258025072a1b341d7828b0086197475d9525049a0a7c04a80a480871b3451485b6804f04cc0138d4d0085009e013804b0d0a1d5ca4980231ee205440a68468804f1b340998025072a018402580270c7a233c0214027804e009431a8063049a019c37587c880cf00941ca81330d9a0fbc1d8804280c718d40128621004e1b341ca806102664e6c3e480db07de09cc8c7809f07621ae4307807709724c8ca799418804f012ca4980230d0a030c8df81730a36009a030c2e3015d009602586850eae018401288f10d121f8481e8953124a24f49ae890e80c3524c00083611ee1012e099801300c2012c1d891e52986018c3538067080e07cc89580ef07c9019e03186a700c200a400b808d0126088425d824c80c7018402580130762018c8ec83e480c7224c02540618026289c4ba813300860e541d88963017e036c909815923c5012e0998043804a2682019c685001e06a2015c11921c90086312855b2a0a09e486d882f22e5007e0098003183d003e0078021051a)) (q (ReplayFast.packedGroup 6 0x94006801b0b1a003c00086690d4a1a8c011821b0582078463094f9192608cc82b86ef002e01ea012c00f004a00a2006c00119360034007802598c2093c649400d804a42540f5912300ba016401a866904360a3463086a3097e19a46338ca90896115400640258002326c011cc61001e324c00d8667001e008c645803b0b1a19a4a7690570dde331400bc7d1002d008e011802518ae093c641402584aa0fd2011c00118b632141258c90803719a4333801a801f19a4333800f003717c400ccdaf196d003e63080250062005c0118029001e00aa00bc6690cce115400d400f801e16940038018801f199c334805b078e086c2c68cb9195a322c16782550076005c37786f70f0e082ca48800f196612c4633402b806200942c68cb70b4a00ac6564031804a169c65b402398c232b401280230b4a32da011c0290b1a19a432986510cce16cc2fc8455004600ae00094f919724704654402380021a943518023058a12c46458cb3007623e400b40298002326a013c6690cce001c22f40258002326c630863f197216bc65684610029008e02e8888803b19a432986510cce16cc6d7401784aa3d4a000c017000219a43338065196d006e2fc8cb6802f53d4000c001002e0244014808d1fb24762000c031004e000433486530ca20b7c1718073019a270c00940118cd2199c0208969104608246128c2e8003009465b801b0cd2199c6d78e110c72194401180010056115434e87c90f7a1b0c29d800480031154352869d0d46009401c8333000200446538033003a054c0a8814b027e31946408181006d00ce32986a3006500e601286530d46004c19e80090067514418740318282004a00dc007004e1a7400d802b060600c406d8013039242b2018c651020d00b63348667011d00ae33486530ca2199c84d90a3061600640228dae803719a433380c3018e0c1400d845f1915009e0118025a70e004a011c3df2102194434e80db05c24d0200ec15f095232f200dc6690dd61f2410d40198cd2199c240401582660012008c361194d003e07182950601001e009801509d20054007839923b6001c008815f00021b2c15b86850056008c0e880190bf2006c2978427003a101c452814b028e118a00ec6cb056e008c190809680370e648ed81d10d960adc011802b197a040c0a58153084e22946328cab080e116c1908cb0800f001c00a800f00361b2c0238143037e0adc34284e90bde10f200dc6cb008e001c0df82b70d0a13a43ab401988aa3dc436582b70bf100460c28963000602e40ef400f802a000c003802b001e232400e86890fc240f4012801b0032004455492fb0092015a008c0070006232434486cb00221dbc5dd401b8d96000c00d40258d96000c593876f14d9006600180050a1e011c00c800711921a243f0903d038e15b43f587810fbe1d8c3b485fb024e04640128a771506045c03040258fc240f400186cb0ede2b6a00ec0030bba001200cc6690c3a034a007c02b001e1b2c1dd86c10c5600c43f386e70002000c00381ab0c85003e00c8025003a00c43f0903d0002000c003802720ea0c5c0168005155a143c2759399001e2aaa016c7e1207a1b2c001802b0ede2c6c50240278d96000c0158a770ede2daa012c01d003200c43f0903d002a000c010805f03fa00e48388a768043188c3348963000600ac2ad950303be075404e90430586009c201401d806200043658003000e00ac00dc1bd15bd0066003818a802b00543658003000e00ac46480050bba1a244b5876f1241005600189890032188401086cb00061a1401591f103be0314063809f097e12ec1ff801b0cd200542ad915b0cea0b0c0fa82a507fa1994819810d06be23140aa401b803247c4310802103be031404f84bb097e0ffc00381850d96000c015817b00621fac3c08001051a1a1400e839d0d8209a441d80250a9605042fb802308564c8c7b8801b006a0144a3e813f090637848088d651ad24afc6674025804200648f881d903bd00760ec854b12d60f2c179827308f203a200cc15f000600ac0108685003200544c4801d0bee519c31289630d964e6c0368323025e2d040799443006614d497088ef0a91007600181b501bd006600189890042000436586850c4e4e6c01280190282036428a85f1162226647ba40198042189c9cd802512c61b2c342802b0642008c00c80330a6a00b42a48151003900ce31386cb000618f406d92650d7d006601086272736009434285ef00461b2c01580070032000c4b1800100fa4a841e0912b0c560bb401694450cae0ae47b881530116242a016c5ef02fa152c0a69426804b289c3138003080e027c7f040198042258c00086cb0006001c01580a307220eec151826b0cd228a43608043295203ec0bc888d0b4a17fc00c809700450086010803f00062682010c003129e00840038047037e03440fe800320ca24e2010c0470c4200ac2ad80070d9606fc06895030cd2000c2df804d004200940558ee9024500ae009800300562bd40158013005a000c33c8b0a805b004c01580030d0200b40248b04805b19ac33c867f000e004c36580330056000c33a802d056e24e2016cadf03fa2c1c0418a5c805700cc00986cb00061a0433f86790cd61964328803d005a20c4015804b2356014c02a81fd0ce90186429806f13c6204202ac0610b8e007c02a895680c3) (q (ReplayFast.packedGroup 5 0x2e44006852f155e2c2c002867700162f041cb83a9106230fc62185d3260d002e17c839f03ca528c9f693550796310c13281fd187e1dfc819800b2379003e000800d0ad64d8c61f400d800e269c0178012801716fc4d88bfb18850026621844f1479000601180010a0e003c00686690ca6194434e8667194605340a3854b001211d42f885bd0022002c44a4009801a328c0a680010a0e1a742a586690cce32dc4b485d5034100063348667000217e40008009001a11f409d8ca48003003c00080170032005465f4019996e003c00684730039005e004800d027a19a43338065197900260048cb4802b327431f8cbc8013003c3348667001200547088018802b003423e94f48013005c007800d000219a432986510cae1a9433386a308e608b46d590dd1ffa005430984b702a60524319801b19ae0d6c004801e8037005c007800d0ca223940058eb10035007e3db8ca080371a8c00086a5058a00343348ca5190e053c0ca84ae802f00343348667003632d400b8025001e0034334866708e632c47088dae8037003c218801b1c22009c65f8c77197632f4280858f003d009e006815319450096006869d0cce146c0a78548803700343348667196a005e23e85f8801f00346518153196a328c0068153028e04ec00d8023001e11d4420814d0d3a151c0038667108a30aa007c00f001a328c35186a5028e054c34e803709e232f2007c5bf001a328c00b86690436051c0a6800b0046001c32986510cce003c6d785b909aa11bc013802522fe00b2013c01b00021a8c3348017001a086c352804f2246060c25b80270e5d006e0068ca30d461a9400b86690436013c89181470002060c09d80eb0dd6053400580230ca2195c391835f0035009e00b800d009e328c89181eb0d46053435286690436051c0c78001030603ac66d86eb0cae1954292802701b60bbc0924027801a328c35281470ca21a7420786c2804b328c0068017029a1a8c35286690436013c89181470002060c397818f0046002c32886530b7211bc32a815301d64b4468b872b287a121200bcca3001a054c00b8cb5022a328c006869d1332004444a4017994600940068153002d00962838ca3001a1a740a38c6b13320042011c00d00021a9435180250922008a012d4f30019008e0068eb1001a328c0a381530046001c3528195004a00a401384f1191900a60008c6b18da0a546ad40258cce24aa011cca3029a003200dc00d00fe328c09d815300021a9434e86672966206c0b24017828e31ca007c69d2159003600780010cd2199c00d858d001a009400b8c5b19323244a7c878f20ae1bbc03d84550fa217e464f40178cce) (ReplayFast.packedGroup 1 0x4c0018013005e001c605801300021b2c0078b91001a14bc557932718462c2c002800b16aa004461f80210011004620a85d3109d002e00086cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h42 h46 h56 h64 h76 h84 h90 h104 h106 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R Z5115 u84 84),Z875,Z875⟩,⟨(R u65 Z1694 65),(R (R (R Z5718 u38 38) u48 48) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7237,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z190 u84 84),Z4346,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1067,(R Z5238 u107 107),Z1067,Z1067⟩,⟨(R Z1866 u104 104),Z6342,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7484,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4906 u14 14) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R (R Z5384 u90 90) u107 107),Z1203,Z1203⟩,⟨Z2207,Z6809,Z2207,Z2207⟩,⟨Z3378,(R Z7643 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z680,(R Z4997 u14 14),Z680,Z680⟩,⟨Z1487,(R Z5536 u38 38),Z1487,Z1487⟩,⟨Z2605,(R (R Z7004 u40 40) u104 104),Z2605,Z2605⟩,⟨Z3619,Z7778,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4102 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5139 u38 38) u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1751,(R (R Z5792 u45 45) u107 107),Z1751,Z1751⟩,⟨(R u126 Z2807 126),Z7271,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,(R Z4442 u48 48),Z290,Z290⟩,⟨Z1105,(R (R Z5277 u45 45) u107 107),Z1105,Z1105⟩,⟨Z1909,(R Z6538 u28 28),Z1909,Z1909⟩,⟨(R u126 Z3203 126),Z7518,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,(R (R Z4929 u14 14) u45 45),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5424 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z6832,Z2336,Z2336⟩,⟨Z3447,(R Z7691 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5030 u14 14) u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,(R Z5587 u38 38),Z1555,Z1555⟩,⟨Z2644,Z7051,Z2644,Z2644⟩,⟨Z3725,(R (R Z7824 u40 40) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R (R Z5173 u48 48) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1789,(R Z5830 u45 45),Z1789,Z1789⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z7349,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4520 u38 38) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5308,Z1126,Z1126⟩,⟨Z1977,Z6717,Z1977,Z1977⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7566,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4948 u14 14) u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1365 u28 28),(R Z5460 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2487,Z6861,Z2487,Z2487⟩,⟨Z3512,(R (R Z7718 u40 40) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R Z5060 u84 84),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R u127 Z1597 127),(R Z5630 u45 45),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u56 Z2667 56),Z7127,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3805⟩⟩,⟨⟨⟨Z88,(R Z4262 u90 90),Z88,Z88⟩,⟨(R Z994 u28 28),(R Z5202 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1828,(R (R Z6010 u40 40) u104 104),Z1828,Z1828⟩,⟨(R u121 Z2962 121),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4650 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5345 u48 48) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6770,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R (R Z7607 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4975 u14 14),Z599,Z599⟩,⟨(R u76 Z1426 76),Z5499,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2544 121),(R (R Z6954 u40 40) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z7744 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z811,(R (R Z5082 u84 84) u90 90),Z811,Z811⟩,⟨Z1649,(R Z5674 u107 107),Z1649,Z1649⟩,⟨(R u56 Z2685 56),Z7173,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4056 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R Z5121 u84 84),Z879,Z879⟩,⟨(R u65 Z1701 65),(R (R Z5728 u38 38) u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2755,(R (R Z7243 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4364,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1074,Z5243,Z1074,Z1074⟩,⟨(R Z1870 u104 104),Z6370,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7496 u40 40) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5393 u45 45) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u42 Z2244 42),Z6814,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3386,(R (R Z7668 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z690,(R (R (R Z5004 u14 14) u38 38) u45 45),Z690,Z690⟩,⟨(R Z1497 u125 125),(R (R Z5552 u48 48) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2611,Z7021,Z2611,Z2611⟩,⟨Z3644,(R (R Z7789 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R (R Z5143 u38 38) u84 84),Z922,Z922⟩,⟨(R Z1760 u106 106),(R (R Z5798 u48 48) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2821 u120 120),(R (R Z7283 u40 40) u104 104),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z294,Z4462,Z294,Z294⟩,⟨Z1109,(R Z5286 u45 45),Z1109,Z1109⟩,⟨Z1921,(R (R Z6610 u40 40) u104 104),Z1921,Z1921⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7524 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4933 u14 14),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5436 u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6838,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,(R Z7696 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5036 u14 14) u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1580,Z5592,Z1580,Z1580⟩,⟨Z2652,Z7084,Z2652,Z2652⟩,⟨Z3775,Z7829,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R Z5179 u84 84),Z971,Z971⟩,⟨Z1797,(R Z5841 u48 48),Z1797,Z1797⟩,⟨(R u57 Z2939 57),(R (R Z7383 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4590 u45 45) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5320 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6722,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7581,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4954 u14 14),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1375,(R Z5476 u107 107),Z1375,Z1375⟩,⟨(R (R Z2504 u104 104) u110 110),Z6867,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3524,(R (R Z7725 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5065 u45 45) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1614,(R Z5636 u48 48),Z1614,Z1614⟩,⟨(R u56 Z2672 56),(R (R Z7147 u40 40) u104 104),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z5211 u38 38),Z1038,Z1038⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7463 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4666 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5352 u38 38) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6793,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3337,(R (R Z7623 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z628,(R (R Z4982 u14 14) u107 107),Z628,Z628⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5510 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6969,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5091 u38 38) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,(R (R Z5680 u45 45) u48 48),Z1653,Z1653⟩,⟨Z2695,(R (R Z7197 u40 40) u104 104),Z2695,Z2695⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R (R Z5127 u38 38) u84 84),Z884,Z884⟩,⟨Z1712,(R (R Z5734 u38 38) u48 48),Z1712,Z1712⟩,⟨Z2764,(R Z7249 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4394 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5250 u45 45),Z1079,Z1079⟩,⟨(R Z1897 u45 45),Z6406,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3115,Z7500,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4916 u14 14) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5399 u48 48) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6818,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3425,(R (R Z7678 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5008 u14 14) u38 38),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1535 126),(R Z5564 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,(R (R Z7029 u40 40) u104 104),Z2620,Z2620⟩,⟨Z3651,Z7801,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4134 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R (R Z5159 u84 84) u107 107),Z938,Z938⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨Z2863,Z7288,Z2863,Z2863⟩⟩,⟨⟨Z298,(R Z4480 u107 107),Z298,Z298⟩,⟨Z1115,(R Z5292 u48 48),Z1115,Z1115⟩,⟨Z1957,Z6646,Z1957,Z1957⟩,⟨(R u127 Z3245 127),(R (R Z7534 u40 40) u104 104),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4939 u14 14) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R Z6844 u28 28),Z2429,Z2429⟩,⟨Z3491,Z7705,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z5042 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),(R Z5604 u38 38),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2659,(R (R Z7102 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3783,(R (R Z7843 u40 40) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R Z5188 u84 84),Z977,Z977⟩,⟨(R Z1816 u107 107),Z5855,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2949 121),(R (R Z7418 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4596 u48 48) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5328 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z6743 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7587,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4959 u14 14) u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1384,(R Z5483 u45 45),Z1384,Z1384⟩,⟨(R u57 Z2512 57),(R (R Z6875 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7729,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z797 76),(R Z5069 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5654 u38 38) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2677 56),Z7156,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5216,Z1051,Z1051⟩,⟨Z1852,Z6142,Z1852,Z1852⟩,⟨(R u57 Z3022 57),Z7470,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4686,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,(R Z5361 u90 90),Z1177,Z1177⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6799,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3352,Z7628,Z3352,Z3352⟩⟩,⟨⟨Z635,(R Z4986 u14 14),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5523 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6982 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3608,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z849 65),(R Z5097 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,(R Z5685 u45 45),Z1657,Z1657⟩,⟨(R (R Z2714 u84 84) u120 120),Z7213,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4092 u14 14) u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5132 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1739,(R Z5748 u38 38),Z1739,Z1739⟩,⟨(R Z2770 u125 125),(R (R Z7260 u40 40) u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4416,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5261 u38 38) u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z6450,Z1902,Z1902⟩,⟨Z3120,(R Z7512 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u42 Z460 42),(R Z4922 u14 14),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1244 57),(R Z5410 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2288 76),(R (R Z6824 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3441,Z7684,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5023 u14 14) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R Z5570 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2634,Z7042,Z2634,Z2634⟩,⟨Z3670,Z7813,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4154 u84 84) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,(R (R Z5167 u45 45) u84 84),Z954,Z954⟩,⟨Z1771,(R (R Z5821 u45 45) u48 48),Z1771,Z1771⟩,⟨(R u127 Z2868 127),(R Z7333 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4490,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z5298,Z1121,Z1121⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6686 u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z3255 127),Z7550,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1355,(R (R Z5455 u38 38) u107 107),Z1355,Z1355⟩,⟨(R u127 Z2441 127),(R (R Z6851 u40 40) u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,(R (R Z7713 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z758,(R Z5052 u14 14),Z758,Z758⟩,⟨Z1591,(R (R Z5625 u45 45) u48 48),Z1591,Z1591⟩,⟨Z2663,Z7119,Z2663,Z2663⟩,⟨Z3789,(R (R Z7848 u40 40) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R Z5196 u90 90),Z986,Z986⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u121 Z2955 121),Z7435,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5338 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u104 104),Z6757,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z595 76),(R Z4967 u14 14),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1390,(R Z5489 u48 48),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z6883,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7738 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5076 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1640,(R Z5658 u38 38),Z1640,Z1640⟩,⟨Z2681,(R (R Z7164 u40 40) u104 104),Z2681,Z2681⟩,Z3839⟩⟩,⟨⟨⟨Z164,Z4318,Z164,Z164⟩,⟨Z1058,(R Z5228 u48 48),Z1058,Z1058⟩,⟨Z1859,Z6222,Z1859,Z1859⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7479 u40 40) u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z387,Z4714,Z387,Z387⟩,⟨(R u56 Z1197 56),(R (R Z5368 u38 38) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2194,Z6805,Z2194,Z2194⟩,⟨Z3372,Z7635,Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4993 u14 14) u107 107),Z647,Z647⟩,⟨Z1475,Z5527,Z1475,Z1475⟩,⟨Z2590,Z6991,Z2590,Z2590⟩,⟨Z3614,(R Z7768 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5108 u48 48) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5693,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7227,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4050 u14 14) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,(R (R Z5118 u84 84) u107 107),Z876,Z876⟩,⟨(R u65 Z1695 65),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7238 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨Z1070,(R Z5239 u45 45),Z1070,Z1070⟩,⟨(R Z1867 u104 104),Z6350,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z3059 121),Z7490,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4908 u14 14) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1210,Z1210⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3382,(R Z7648 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z681,(R Z4998 u14 14),Z681,Z681⟩,⟨Z1490,(R Z5538 u38 38),Z1490,Z1490⟩,⟨Z2607,(R (R Z7011 u40 40) u104 104),Z2607,Z2607⟩,⟨Z3620,Z7780,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4104 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5140 u38 38) u45 45) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1754,(R (R Z5794 u45 45) u107 107),Z1754,Z1754⟩,⟨(R u126 Z2815 126),(R (R Z7273 u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨Z1106,(R (R Z5278 u48 48) u107 107),Z1106,Z1106⟩,⟨Z1914,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1914,Z1914⟩,⟨(R u126 Z3204 126),Z7519,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,(R (R Z4930 u14 14) u48 48),Z512,Z512⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R (R Z6834 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3469,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5031 u14 14) u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z5589 u107 107),Z1556,Z1556⟩,⟨Z2645,Z7052,Z2645,Z2645⟩,⟨Z3729,(R (R Z7825 u40 40) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z5174 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1790,(R Z5833 u45 45),Z1790,Z1790⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R (R Z7357 u28 28) u40 40) u104 104),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4528 u38 38) u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R Z5315 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7567,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4950 u14 14) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1369,(R (R Z5473 u45 45) u107 107),Z1369,Z1369⟩,⟨(R (R Z2501 u104 104) u110 110),Z6863,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3519,Z7719,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z785 76),(R Z5061 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u127 Z1598 127),(R Z5632 u48 48),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2668,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u28 28),(R Z5203 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1832,Z6014,Z1832,Z1832⟩,⟨(R u121 Z2963 121),(R Z7451 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4654 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5346 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R (R Z7613 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z620 u14 14),(R Z4977 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1427,Z5501,Z1427,Z1427⟩,⟨(R u121 Z2547 121),Z6955,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5083 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R Z5675 u107 107),Z1650,Z1650⟩,⟨Z2686,Z7179,Z2686,Z2686⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4060 u14 14) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z880,(R Z5122 u84 84),Z880,Z880⟩,⟨(R u65 Z1703 65),(R (R Z5730 u38 38) u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z7244,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4374,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1075,Z5245,Z1075,Z1075⟩,⟨Z1871,(R (R Z6382 u40 40) u104 104),Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7497,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5395 u45 45) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u42 Z2245 42),Z6815,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3390,Z7671,Z3390,Z3390⟩⟩,⟨⟨Z692,(R (R (R Z5005 u14 14) u38 38) u48 48),Z692,Z692⟩,⟨(R Z1498 u125 125),(R (R Z5559 u45 45) u48 48),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2612,(R (R Z7022 u40 40) u104 104),Z2612,Z2612⟩,⟨Z3645,Z7792,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4124 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R Z5144 u38 38) u84 84),Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5800 u48 48) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2825,(R (R Z7284 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z295,Z4464,Z295,Z295⟩,⟨Z1110,(R Z5287 u45 45),Z1110,Z1110⟩,⟨Z1922,Z6622,Z1922,Z1922⟩,⟨(R u127 Z3242 127),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4935 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6839 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3473,Z7697,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5037 u14 14) u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1581,(R (R Z5600 u38 38) u45 45),Z1581,Z1581⟩,⟨Z2655,(R (R Z7090 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3776,(R (R Z7835 u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,(R Z5181 u84 84),Z973,Z973⟩,⟨(R Z1813 u107 107),(R Z5843 u48 48),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),(R (R Z7388 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4592 u45 45) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z5321 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7583 u40 40) u104 104),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4955 u14 14) u38 38),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1376,(R Z5479 u107 107),Z1376,Z1376⟩,⟨(R (R Z2506 u104 104) u110 110),Z6868,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3527,(R (R Z7726 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5066 u48 48) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5639,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2673 56),Z7150,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4280 u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5213 u107 107),Z1044,Z1044⟩,⟨Z1846,Z6114,Z1846,Z1846⟩,⟨Z3018,Z7464,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R Z4668 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6794,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3339,(R (R Z7624 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z629,(R (R Z4983 u14 14) u45 45),Z629,Z629⟩,⟨Z1447,(R Z5513 u45 45),Z1447,Z1447⟩,⟨Z2556,Z6971,Z2556,Z2556⟩,⟨Z3593,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5094 u45 45) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,(R Z5681 u45 45),Z1654,Z1654⟩,⟨Z2700,Z7200,Z2700,Z2700⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4072 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5129 u84 84) u107 107),Z887,Z887⟩,⟨(R u42 Z1720 42),(R (R Z5736 u38 38) u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2766 u125 125),(R (R (R Z7252 u28 28) u40 40) u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4400,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5251 u48 48),Z1082,Z1082⟩,⟨Z1898,(R (R Z6430 u40 40) u104 104),Z1898,Z1898⟩,⟨Z3117,Z7501,Z3117,Z3117⟩⟩,⟨⟨Z436,(R (R Z4917 u14 14) u84 84),Z436,Z436⟩,⟨Z1235,(R (R Z5401 u48 48) u90 90),Z1235,Z1235⟩,⟨Z2285,(R Z6819 u28 28),Z2285,Z2285⟩,⟨Z3427,(R (R Z7680 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5010 u14 14) u38 38),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5566 u48 48),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,(R (R Z7030 u40 40) u104 104),Z2623,Z2623⟩,⟨Z3661,(R (R Z7808 u40 40) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4138 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R (R Z5163 u84 84) u107 107),Z940,Z940⟩,⟨Z1767,(R (R Z5817 u45 45) u48 48),Z1767,Z1767⟩,⟨Z2864,Z7289,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z304 7),(R Z4482 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1116,(R Z5293 u48 48),Z1116,Z1116⟩,⟨Z1960,(R (R Z6654 u40 40) u104 104),Z1960,Z1960⟩,⟨(R u127 Z3246 127),(R (R Z7541 u40 40) u104 104),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4940 u14 14) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1341,(R Z5446 u45 45),Z1341,Z1341⟩,⟨(R u127 Z2430 127),(R Z6846 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3495,Z7706,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),(R (R Z5617 u45 45) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2660,Z7107,Z2660,Z2660⟩,⟨Z3784,(R (R Z7844 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4226 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5193 u90 90),Z980,Z980⟩,⟨(R Z1817 u107 107),Z5858,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2951 121),Z7423,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4598 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5333 u48 48) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6751,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R Z7588 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4960 u14 14),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1387,(R Z5484 u45 45),Z1387,Z1387⟩,⟨(R u57 Z2518 57),(R (R Z6876 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7732,Z3534,Z3534⟩⟩,⟨⟨Z798,(R Z5071 u84 84),Z798,Z798⟩,⟨Z1634,(R (R Z5655 u38 38) u45 45),Z1634,Z1634⟩,⟨(R u56 Z2678 56),Z7157,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4296 u90 90),Z141,Z141⟩,⟨Z1053,Z5218,Z1053,Z1053⟩,⟨Z1853,Z6154,Z1853,Z1853⟩,⟨(R u57 Z3032 57),Z7472,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1182,Z1182⟩,⟨(R u42 Z2151 42),(R (R Z6801 u40 40) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3353,Z7632,Z3353,Z3353⟩⟩,⟨⟨Z641,(R Z4987 u14 14),Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5524 u45 45),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6983,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3609,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R Z5103 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,(R Z5687 u48 48),Z1658,Z1658⟩,⟨(R (R Z2715 u84 84) u120 120),Z7216,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4096 u14 14) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5133 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1741,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1741,Z1741⟩,⟨(R Z2771 u125 125),Z7263,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5262 u38 38),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,(R (R Z6514 u40 40) u104 104),Z1903,Z1903⟩,⟨Z3121,Z7514,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z467 76),(R Z4924 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),(R Z5413 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6825,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5024 u14 14) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1547 u90 90),Z5572,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2635,Z7044,Z2635,Z2635⟩,⟨Z3708,(R (R Z7818 u40 40) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4160 u45 45) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5168 u45 45) u84 84),Z958,Z958⟩,⟨Z1773,(R Z5823 u45 45),Z1773,Z1773⟩,⟨(R u127 Z2869 127),Z7339,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5299,Z1123,Z1123⟩,⟨(R (R Z1974 u104 104) u110 110),Z6690,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7557 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1358,(R (R Z5456 u38 38) u45 45),Z1358,Z1358⟩,⟨(R u127 Z2443 127),Z6856,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3505,Z7714,Z3505,Z3505⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5057 u84 84) u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u127 Z1592 127),(R Z5626 u45 45),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2664,Z7120,Z2664,Z2664⟩,⟨Z3800,Z7851,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R (R Z5199 u90 90) u107 107),Z989,Z989⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z7437,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4624 u45 45) u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5341 u38 38) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R (R Z6759 u40 40) u104 104),Z2083,Z2083⟩,⟨Z3321,(R Z7595 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4968 u14 14) u38 38),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,(R Z5490 u48 48),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R (R Z6896 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z7739 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1641,(R Z5661 u38 38),Z1641,Z1641⟩,⟨Z2682,(R (R Z7165 u40 40) u104 104),Z2682,Z2682⟩,Z3841⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4320,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1060,Z5229,Z1060,Z1060⟩,⟨Z1860,Z6226,Z1860,Z1860⟩,⟨(R u121 Z3046 121),(R (R Z7480 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4716,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1200 56),(R (R Z5371 u38 38) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2196,Z6806,Z2196,Z2196⟩,⟨Z3373,Z7636,Z3373,Z3373⟩⟩,⟨⟨Z649,(R (R Z4994 u14 14) u45 45),Z649,Z649⟩,⟨Z1476,Z5530,Z1476,Z1476⟩,⟨Z2592,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2592,Z2592⟩,⟨Z3615,(R (R Z7771 u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z859,(R Z5109 u84 84),Z859,Z859⟩,⟨(R u1 Z1672 1),Z5696,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,(R Z7228 u28 28),Z2719,Z2719⟩,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4051 u14 14) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5119 u45 45) u84 84),Z877,Z877⟩,⟨(R u65 Z1698 65),(R (R Z5726 u38 38) u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4354,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1072,(R Z5240 u48 48),Z1072,Z1072⟩,⟨Z1868,Z6358,Z1868,Z1868⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4909 u14 14) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R Z5391 u45 45) u90 90),Z1222,Z1222⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,⟨Z3384,(R Z7650 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z5000 u14 14),Z683,Z683⟩,⟨(R Z1495 u125 125),(R Z5540 u38 38),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2608,(R (R Z7017 u40 40) u104 104),Z2608,Z2608⟩,⟨Z3633,(R (R Z7782 u40 40) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4114 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z5141 u38 38) u48 48) u84 84),Z917,Z917⟩,⟨Z1757,(R (R Z5796 u48 48) u107 107),Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z7277,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4448,Z292,Z292⟩,⟨Z1107,(R Z5283 u107 107),Z1107,Z1107⟩,⟨Z1919,(R Z6554 u28 28),Z1919,Z1919⟩,⟨(R u126 Z3206 126),Z7520,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4931 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5432 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6835,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,(R Z7693 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5032 u14 14) u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),(R Z5590 u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2646,Z7064,Z2646,Z2646⟩,⟨Z3752,(R (R Z7826 u40 40) u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4172 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R (R Z5176 u48 48) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,(R Z5838 u48 48),Z1791,Z1791⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7366,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4546 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R (R Z5318 u90 90) u107 107),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7578 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4952 u14 14),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1372,(R (R Z5474 u48 48) u107 107),Z1372,Z1372⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6864 u40 40) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3521,(R (R Z7723 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z787,(R (R Z5062 u38 38) u84 84),Z787,Z787⟩,⟨Z1600,(R Z5633 u48 48),Z1600,Z1600⟩,⟨Z2670,(R (R Z7140 u40 40) u104 104),Z2670,Z2670⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4270 u38 38) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5206 u90 90),Z1023,Z1023⟩,⟨Z1833,Z6022,Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7456 u40 40) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4658 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5347 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6774 u40 40) u104 104),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3333,Z7614,Z3333,Z3333⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4979 u14 14),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u76 Z1430 76),Z5504,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),Z6957,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7750 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5086 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R Z5676 u107 107),Z1651,Z1651⟩,⟨Z2690,(R (R Z7183 u40 40) u104 104),Z2690,Z2690⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4061 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R Z5123 u84 84),Z881,Z881⟩,⟨(R u65 Z1704 65),(R (R Z5732 u38 38) u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z7246,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4376,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5247 u38 38),Z1076,Z1076⟩,⟨(R (R Z1893 u38 38) u45 45),Z6386,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7498,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R (R Z5397 u48 48) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2250,Z6816,Z2250,Z2250⟩,⟨Z3422,Z7672,Z3422,Z3422⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5006 u14 14) u38 38),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1499 u125 125),(R Z5560 u45 45),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,(R (R Z7027 u40 40) u104 104),Z2613,Z2613⟩,⟨Z3647,(R (R Z7798 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R (R (R Z5157 u45 45) u84 84) u107 107),Z928,Z928⟩,⟨(R Z1763 u106 106),(R Z5802 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2826 56),(R (R Z7285 u40 40) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z296,(R Z4470 u38 38),Z296,Z296⟩,⟨Z1113,(R Z5288 u45 45),Z1113,Z1113⟩,⟨Z1923,(R (R Z6634 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u127 Z3243 127),(R Z7527 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z519,(R (R Z4937 u14 14) u90 90),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5439,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6841 u28 28),Z2401,Z2401⟩,⟨Z3488,(R (R Z7700 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5038 u14 14) u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,(R (R Z5601 u38 38) u48 48),Z1582,Z1582⟩,⟨Z2657,Z7096,Z2657,Z2657⟩,⟨Z3778,(R (R Z7836 u40 40) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4192 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,(R Z5183 u84 84),Z974,Z974⟩,⟨Z1814,(R Z5845 u48 48),Z1814,Z1814⟩,⟨(R u57 Z2946 57),Z7400,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4594 u48 48) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5325 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R (R Z6726 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7584,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4957 u14 14) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1378,(R (R Z5481 u45 45) u48 48),Z1378,Z1378⟩,⟨Z2507,(R (R Z6869 u40 40) u104 104),Z2507,Z2507⟩,⟨Z3528,Z7727,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z795 76),(R Z5067 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2675,(R (R Z7153 u40 40) u104 104),Z2675,Z2675⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4286 u48 48) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5214 u45 45),Z1046,Z1046⟩,⟨Z1847,Z6126,Z1847,Z1847⟩,⟨(R u57 Z3020 57),Z7466,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4676,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5355 u45 45) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2145 42),Z6795,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3341,(R (R Z7625 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z631,(R (R Z4984 u14 14) u48 48),Z631,Z631⟩,⟨Z1461,(R Z5514 u48 48),Z1461,Z1461⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,⟨Z3594,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5095 u48 48) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,(R Z5682 u45 45),Z1655,Z1655⟩,⟨Z2706,Z7204,Z2706,Z2706⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4074 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R Z5130 u45 45) u84 84),Z897,Z897⟩,⟨(R u42 Z1726 42),(R Z5741 u38 38),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2767 u125 125),(R Z7253 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z247,Z4404,Z247,Z247⟩,⟨Z1088,Z5256,Z1088,Z1088⟩,⟨Z1899,Z6442,Z1899,Z1899⟩,⟨Z3118,(R Z7502 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z440,(R (R Z4919 u14 14) u84 84),Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z5403 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2286 76),Z6820,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3428,(R (R Z7681 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5021 u14 14) u45 45) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5567 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,Z7032,Z2625,Z2625⟩,⟨Z3663,(R (R Z7810 u40 40) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4142 u84 84),Z35,Z35⟩,⟨Z941,(R (R (R Z5165 u45 45) u48 48) u84 84),Z941,Z941⟩,⟨Z1768,(R (R Z5818 u45 45) u48 48),Z1768,Z1768⟩,⟨(R u127 Z2865 127),Z7298,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4486 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R Z5294 u48 48),Z1118,Z1118⟩,⟨Z1969,(R (R Z6674 u40 40) u104 104),Z1969,Z1969⟩,⟨(R u127 Z3247 127),Z7544,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1352,(R Z5447 u48 48),Z1352,Z1352⟩,⟨(R u127 Z2435 127),Z6849,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,(R (R Z7707 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z5045 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),(R (R Z5618 u48 48) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2661,(R (R Z7113 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3786,(R (R Z7845 u40 40) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5194 u90 90),Z982,Z982⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨(R u121 Z2952 121),Z7433,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4602 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5334 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),(R Z4961 u14 14),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5486 u45 45),Z1388,Z1388⟩,⟨(R u57 Z2524 57),Z6878,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z799,(R (R Z5073 u84 84) u90 90),Z799,Z799⟩,⟨Z1637,(R (R Z5656 u38 38) u48 48),Z1637,Z1637⟩,⟨(R u56 Z2679 56),(R (R Z7158 u40 40) u104 104),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4306 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,Z5223,Z1054,Z1054⟩,⟨Z1854,Z6162,Z1854,Z1854⟩,⟨(R u57 Z3033 57),Z7473,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4702,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1193,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1193,Z1193⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6803,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3355,(R Z7633 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z644,(R Z4989 u14 14),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5525 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6985,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3611,(R Z7764 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5104 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5689 u48 48),Z1659,Z1659⟩,⟨(R Z2716 u84 84),(R (R Z7222 u40 40) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5134 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,(R (R Z5790 u45 45) u107 107),Z1744,Z1744⟩,⟨(R u126 Z2803 126),(R (R Z7267 u40 40) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z288,(R Z4434 u107 107),Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5263 u38 38),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,Z6518,Z1905,Z1905⟩,⟨(R u126 Z3200 126),Z7515,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4925 u14 14),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),Z5418,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6829 u28 28),Z2332,Z2332⟩,⟨Z3445,(R Z7689 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5027 u14 14) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨Z2637,Z7045,Z2637,Z2637⟩,⟨Z3713,Z7821,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4162 u48 48) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R Z5170 u45 45) u84 84),Z961,Z961⟩,⟨Z1787,(R Z5824 u45 45),Z1787,Z1787⟩,⟨(R Z2874 u120 120),Z7345,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4496,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z5301,Z1124,Z1124⟩,⟨(R Z1975 u110 110),Z6694,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7559 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4946 u14 14) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1363 u28 28),(R (R Z5457 u38 38) u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),(R (R Z6858 u40 40) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3506,Z7716,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R Z5058 u84 84),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u127 Z1594 127),(R Z5627 u45 45),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z991 u28 28),(R (R Z5200 u45 45) u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1826,Z5998,Z1826,Z1826⟩,⟨(R u121 Z2957 121),(R (R Z7439 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4628 u45 45),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6765,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3324,(R Z7596 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4971 u14 14) u45 45),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1392,(R Z5492 u48 48),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R (R Z6912 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7740 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z804,(R (R (R Z5080 u45 45) u84 84) u90 90),Z804,Z804⟩,⟨Z1643,(R (R Z5672 u45 45) u107 107),Z1643,Z1643⟩,⟨(R u56 Z2683 56),(R (R Z7166 u40 40) u104 104),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4322,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1062,Z5231,Z1062,Z1062⟩,⟨Z1864,(R (R Z6330 u40 40) u104 104),Z1864,Z1864⟩,⟨(R u121 Z3048 121),(R (R Z7481 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4904 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1201 56),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2198,Z6807,Z2198,Z2198⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨Z651,(R (R Z4995 u14 14) u48 48),Z651,Z651⟩,⟨Z1484,(R (R Z5534 u38 38) u45 45),Z1484,Z1484⟩,⟨Z2596,(R Z6997 u28 28),Z2596,Z2596⟩,⟨Z3616,Z7772,Z3616,Z3616⟩⟩,⟨⟨Z864,(R Z5110 u84 84),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5698,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2732,(R (R Z7233 u40 40) u104 104),Z2732,Z2732⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4052 u14 14) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z878,(R (R Z5120 u48 48) u84 84),Z878,Z878⟩,⟨(R u65 Z1700 65),(R (R Z5727 u38 38) u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2749,Z7241,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4356,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1073,Z5241,Z1073,Z1073⟩,⟨(R Z1869 u104 104),(R Z6362 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7494,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5392 u45 45) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2242,(R (R Z6813 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3385,(R (R Z7662 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z684,(R (R (R Z5003 u14 14) u38 38) u107 107),Z684,Z684⟩,⟨(R Z1496 u125 125),(R (R Z5551 u45 45) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2610,Z7020,Z2610,Z2610⟩,⟨Z3642,(R (R Z7787 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4116 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R (R Z5142 u38 38) u84 84),Z919,Z919⟩,⟨(R Z1759 u106 106),(R (R Z5797 u48 48) u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2818 126),(R (R Z7278 u40 40) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4452,Z293,Z293⟩,⟨Z1108,(R (R Z5285 u45 45) u48 48),Z1108,Z1108⟩,⟨Z1920,(R Z6562 u28 28),Z1920,Z1920⟩,⟨(R u126 Z3208 126),(R Z7523 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4932 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5435 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6837,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,(R Z7695 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5034 u14 14) u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),(R Z5591 u48 48),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2649,(R (R Z7077 u40 40) u104 104),Z2649,Z2649⟩,⟨Z3756,Z7828,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4174 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5178 u84 84),Z969,Z969⟩,⟨Z1794,(R Z5839 u48 48),Z1794,Z1794⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R Z7378 u40 40) u104 104),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4548 u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5319 u45 45) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7580,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4953 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1373,(R Z5475 u107 107),Z1373,Z1373⟩,⟨(R Z2503 u110 110),Z6865,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3522,(R (R Z7724 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R Z5064 u84 84) u107 107),Z788,Z788⟩,⟨Z1606,(R Z5634 u48 48),Z1606,Z1606⟩,⟨(R u56 Z2671 56),Z7141,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4272 u38 38) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5209,Z1032,Z1032⟩,⟨Z1834,(R (R Z6082 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7457,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4660 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5350 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z6788 u40 40) u104 104),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3335,(R (R Z7618 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4980 u14 14) u38 38),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u76 Z1439 76),Z5509,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2550 121),(R (R Z6966 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7752 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z5090 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R Z5678 u107 107),Z1652,Z1652⟩,⟨Z2694,Z7193,Z2694,Z2694⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5125 u84 84),Z882,Z882⟩,⟨Z1706,(R (R Z5733 u38 38) u48 48),Z1706,Z1706⟩,⟨Z2761,Z7247,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5249 u107 107),Z1077,Z1077⟩,⟨(R Z1894 u38 38),Z6394,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3102,Z7499,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4915 u14 14) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5398 u48 48) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u42 Z2256 42),Z6817,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3424,(R (R Z7673 u40 40) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5007 u14 14) u38 38),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5562 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,(R (R Z7028 u40 40) u104 104),Z2619,Z2619⟩,⟨Z3649,Z7799,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4130 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5158 u48 48) u84 84) u107 107),Z935,Z935⟩,⟨(R Z1764 u106 106),(R Z5805 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u127 Z2862 127),(R (R Z7286 u40 40) u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z297,(R Z4478 u107 107),Z297,Z297⟩,⟨Z1114,(R Z5290 u45 45),Z1114,Z1114⟩,⟨Z1956,Z6638,Z1956,Z1956⟩,⟨(R u127 Z3244 127),(R Z7529 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4938 u14 14) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5443 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R (R Z6843 u28 28) u40 40) u104 104),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3489,Z7701,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5040 u14 14) u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1583 127),(R Z5602 u38 38),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2658,Z7099,Z2658,Z2658⟩,⟨Z3780,Z7838,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5185 u84 84),Z976,Z976⟩,⟨(R Z1815 u107 107),(R Z5848 u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7406 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4595 u48 48) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5327 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6729,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z7586,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4958 u14 14) u45 45),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1381,(R Z5482 u45 45),Z1381,Z1381⟩,⟨(R u57 Z2509 57),(R (R Z6874 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7728,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z796 76),(R Z5068 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5648,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2676,Z7154,Z2676,Z2676⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4288 u48 48) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R Z5215 u48 48),Z1050,Z1050⟩,⟨Z1848,Z6138,Z1848,Z1848⟩,⟨(R u57 Z3021 57),(R (R Z7469 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4678,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5356 u48 48) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6796 u28 28),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩⟩,⟨⟨Z632,(R Z4985 u14 14),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5521 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6981,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3596,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,(R Z5683 u45 45),Z1656,Z1656⟩,⟨(R Z2713 u120 120),(R (R Z7210 u40 40) u104 104),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4076 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z5131 u48 48) u84 84),Z909,Z909⟩,⟨(R Z1735 u38 38),(R Z5745 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2769 u125 125),(R Z7255 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z4414,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5260 u38 38) u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1900,Z6446,Z1900,Z1900⟩,⟨Z3119,Z7508,Z3119,Z3119⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4921 u14 14) u90 90),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1242 57),(R Z5406 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2287 76),Z6822,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3430,Z7683,Z3430,Z3430⟩⟩,⟨⟨Z705,(R (R (R Z5022 u14 14) u48 48) u107 107),Z705,Z705⟩,⟨(R u126 Z1542 126),(R Z5568 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,Z7038,Z2632,Z2632⟩,⟨Z3665,(R (R Z7811 u40 40) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4146 u38 38) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5166 u45 45) u84 84),Z943,Z943⟩,⟨Z1770,(R (R Z5819 u45 45) u48 48),Z1770,Z1770⟩,⟨(R u127 Z2866 127),(R (R Z7302 u40 40) u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4488 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,(R Z5296 u48 48),Z1119,Z1119⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6682 u40 40) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7547 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨(R u127 Z2437 127),Z6850,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,Z7708,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z5049 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,(R Z5619 u107 107),Z1590,Z1590⟩,⟨Z2662,Z7117,Z2662,Z2662⟩,⟨Z3787,(R (R Z7847 u40 40) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5195 u90 90),Z983,Z983⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨(R u121 Z2953 121),(R Z7434 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4604 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5335 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z6755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z594 76),(R Z4962 u14 14),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5488 u48 48),Z1389,Z1389⟩,⟨(R u57 Z2525 57),Z6879,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3550,(R Z7737 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z800,(R (R Z5075 u84 84) u90 90),Z800,Z800⟩,⟨Z1638,(R Z5657 u38 38),Z1638,Z1638⟩,⟨Z2680,(R (R Z7163 u40 40) u104 104),Z2680,Z2680⟩,Z3835⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4308 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,(R Z5227 u45 45),Z1056,Z1056⟩,⟨Z1858,Z6218,Z1858,Z1858⟩,⟨(R u57 Z3034 57),(R (R Z7474 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4704,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u56 Z1195 56),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6804,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨Z646,(R (R Z4991 u14 14) u38 38),Z646,Z646⟩,⟨Z1474,Z5526,Z1474,Z1474⟩,⟨Z2589,Z6988,Z2589,Z2589⟩,⟨Z3613,(R Z7765 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5107 u45 45) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5691 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7225,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4100 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5136 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1750,(R (R Z5791 u45 45) u107 107),Z1750,Z1750⟩,⟨(R u126 Z2806 126),Z7270,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R Z4438 u45 45),Z289,Z289⟩,⟨Z1103,(R Z5266 u38 38),Z1103,Z1103⟩,⟨Z1908,Z6526,Z1908,Z1908⟩,⟨(R u126 Z3201 126),(R (R Z7517 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4926 u14 14) u38 38),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1274 121),(R Z5423 u45 45),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,Z6830,Z2334,Z2334⟩,⟨Z3446,(R Z7690 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5582,Z1554,Z1554⟩,⟨Z2643,(R (R Z7048 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3716,(R (R Z7823 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z5172 u48 48) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,(R Z5826 u45 45),Z1788,Z1788⟩,⟨(R u56 Z2885 56),(R (R Z7348 u40 40) u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z5305,Z1125,Z1125⟩,⟨(R (R Z1976 u104 104) u110 110),Z6698,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7562,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4947 u14 14) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1364 u28 28),(R Z5459 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2486,Z6859,Z2486,Z2486⟩,⟨Z3509,Z7717,Z3509,Z3509⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5059 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u127 Z1595 127),(R Z5628 u45 45),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2666,(R (R Z7123 u40 40) u104 104),Z2666,Z2666⟩,Z3803⟩⟩,⟨⟨⟨Z87,(R Z4254 u90 90),Z87,Z87⟩,⟨(R Z992 u28 28),(R (R Z5201 u48 48) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1827,Z6002,Z1827,Z1827⟩,⟨(R u121 Z2961 121),Z7443,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4644 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5344 u45 45) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6766,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3325,Z7603,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4972 u14 14) u48 48),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R (R Z6941 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z808,(R (R (R Z5081 u48 48) u84 84) u90 90),Z808,Z808⟩,⟨Z1646,(R (R Z5673 u48 48) u107 107),Z1646,Z1646⟩,⟨(R u56 Z2684 56),Z7168,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4342 u48 48),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1064,(R Z5236 u38 38),Z1064,Z1064⟩,⟨(R Z1865 u104 104),Z6334,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7482 u40 40) u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1202 56),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,⟨Z3376,Z7639,Z3376,Z3376⟩⟩,⟨⟨Z679,(R Z4996 u14 14),Z679,Z679⟩,⟨Z1485,(R (R Z5535 u38 38) u48 48),Z1485,Z1485⟩,⟨Z2602,(R Z6999 u28 28),Z2602,Z2602⟩,⟨Z3617,(R (R Z7777 u40 40) u104 104),Z3617,Z3617⟩⟩,⟨⟨Z873,(R Z5111 u84 84),Z873,Z873⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7234,Z2735,Z2735⟩,(R Z3939 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
