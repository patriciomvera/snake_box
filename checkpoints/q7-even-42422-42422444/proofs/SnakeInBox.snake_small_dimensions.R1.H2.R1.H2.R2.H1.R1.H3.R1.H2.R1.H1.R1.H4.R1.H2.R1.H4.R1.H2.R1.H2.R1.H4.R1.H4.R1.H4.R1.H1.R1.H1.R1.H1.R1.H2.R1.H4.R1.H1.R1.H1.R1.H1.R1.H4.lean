import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s19672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486403088396713525292) (lf 57349) (lf 57349)) (node (lf 96768634470540) (lf 112158239965260) (lf 96768634470540) (lf 96768634470540)) (lf 119311307448473) (lf 3506533)) (node (node (lf 9887797121270329483274) (lf 1032256) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819284126) (lf 909828289194442764) (lf 12819284126) (lf 12819284126)) (lf 57731273252903) (lf 109960491499578)) (node (node (lf 1302681) (lf 918834385984782390) (lf 1302681) (lf 1302681)) (node (lf 44535120453641) (lf 108863999836230) (lf 44535120453641) (lf 44535120453641)) (lf 958565) (lf 8486421091800106762264)) (node (node (lf 10625756950164884619280) (lf 112156629106752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1071978770998051014) (lf 3309861) (lf 109959216431144))) (node (node (node (lf 1597603) (lf 954857687458938924) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 119854821277786) (lf 12819243183) (lf 12819243183)) (lf 6510321755) (lf 3449251)) (node (node (lf 1433745) (lf 14227865684) (lf 1433745) (lf 1433745)) (node (lf 13624729795) (lf 101165808025632) (lf 13624729795) (lf 13624729795)) (lf 57731273269289) (lf 109957605818375)) (node (node (lf 14563942553) (lf 1035927978309894198) (lf 14563942553) (lf 14563942553)) (node (lf 119310502109321) (lf 972886377069412422) (lf 119310502109321) (lf 119310502109321)) (lf 1007723) (lf 94562295316520)) (node (node (lf 15235113123) (lf 8053850176) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3408193) (lf 8053850152))) (node (node (node (lf 13221601413) (lf 94566456573996) (lf 13221601413) (lf 13221601413)) (node (lf 97318457409680) (lf 126451891126374) (lf 97318457409680) (lf 97318457409680)) (lf 53332690051105) (lf 3441023)) (node (node (lf 5435957257) (lf 1032288) (lf 5435957257) (lf 5435957257)) (node (lf 125908377182403) (lf 855785095410728998) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 10200875032)) (node (node (lf 14698111123) (lf 954875276826345530) (lf 14698111123) (lf 14698111123)) (lf 981896882577490058) (lf 3383707) (lf 868392)) (node (node (lf 100067236438178) (lf 954873080219074632) (lf 100067236438178) (lf 100067236438178)) (lf 14967054547) (lf 3293515) (lf 119858310889516))) (node (node (node (lf 900803498022609028) (lf 14630469690) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 9076653869361651925158) (lf 792708308187611144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007363) (lf 524299)) (node (node (lf 1269907) (lf 1035927976698921014) (lf 1269907) (lf 1269907)) (node (lf 98531217785703672605851654) (lf 855785096081817648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974947) (lf 10201333784)) (node (node (lf 6375596059) (lf 8053850170) (lf 6375596059) (lf 6375596059)) (lf 1695823) (lf 3293455) (lf 125351036928040)) (node (node (lf 58827831894059) (lf 8486457149184428113996) (lf 58827831894059) (lf 58827831894059)) (lf 1777753) (lf 3277145) (lf 94564442914860)))) (node (node (node (node (lf 548875) (lf 8043699245025388494892) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 981901275455766612) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 3441003)) (node (node (lf 11610988677) (lf 125357748158536) (lf 11610988677) (lf 11610988677)) (node (lf 35738356162593) (lf 828753600833699860) (lf 35738356162593) (lf 35738356162593)) (lf 127008828350631) (lf 9328918586)) (node (node (lf 1499295) (lf 954863183003811894) (lf 1499295) (lf 1499295)) (node (lf 48933703852101) (lf 111063023091786) (lf 48933703852101) (lf 48933703852101)) (lf 8121147495) (lf 8486457120597125791768)) (node (node (lf 88521290481808) (lf 112158642372672) (lf 88521290481808) (lf 88521290481808)) (lf 12396644407632502292496) (lf 3309867) (lf 1035940071326973992))) (node (node (node (lf 2483101701) (lf 981879283881033772) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 119855224127578) (lf 16040452267) (lf 16040452267)) (lf 6510321741) (lf 3187075)) (node (node (lf 1695883) (lf 14228062292) (lf 1695883) (lf 1695883)) (node (lf 1613893) (lf 828753601907441700) (lf 1613893) (lf 1613893)) (lf 66527500509225) (lf 112159514951756)) (node (node (lf 119307817394325) (lf 119852807749690) (lf 119307817394325) (lf 119307817394325)) (node (lf 118760746303624) (lf 118754235842640) (lf 118760746303624) (lf 118760746303624)) (lf 1711434936395595868) (lf 1035922479140667432)) (node (node (lf 125905692565667) (lf 125352782102592) (lf 125905692565667) (lf 125905692565667)) (lf 48933972254741) (lf 3178821) (lf 125352782102568))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 6125057697579801018376) (lf 12282388643) (lf 12282388643)) (lf 53332555800657) (lf 900803497686532120)) (node (node (lf 9731940489) (lf 15301853284) (lf 9731940489) (lf 9731940489)) (node (lf 117111478853765) (lf 101166210482214) (lf 117111478853765) (lf 117111478853765)) (lf 61030076833871) (lf 1026904284635398168)) (node (node (lf 10403094669) (lf 1035940071326974010) (lf 10403094669) (lf 10403094669)) (lf 59928820162635) (lf 3260681) (lf 100059853537320)) (node (node (lf 26940786663461) (lf 1035937872303882312) (lf 26940786663461) (lf 26940786663461)) (lf 16577716441) (lf 3178833) (lf 11543593004))) (node (node (node (lf 106507) (lf 868410) (lf 106507) (lf 106507)) (node (lf 1515672) (lf 972878683709308936) (lf 1515672) (lf 1515672)) (lf 57731139018789) (lf 14630871130)) (node (node (lf 14161240211) (lf 954863182198341686) (lf 14161240211) (lf 14161240211)) (node (lf 127007486189767) (lf 8781623053369664536624) (lf 127007486189767) (lf 127007486189767)) (lf 1007699) (lf 10201530392)) (node (node (lf 12819112095) (lf 126451891093562) (lf 12819112095) (lf 12819112095)) (lf 7449747535) (lf 3227925) (lf 8456192040)) (node (node (lf 95668988559498) (lf 981896875395989580) (lf 95668988559498) (lf 95668988559498)) (lf 66526426865737) (lf 3440987) (lf 900814488306450476)))) (node (node (node (node (lf 1204357) (lf 918828889097732140) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 8486529211176512684116) (lf 3154468903) (lf 3154468903)) (lf 122610245066955) (lf 3342703)) (node (node (lf 7527046280383705464964) (lf 116561923440716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1597507) (lf 855785094605422618) (lf 1597507) (lf 1597507)) (lf 1071983720075411622) (lf 9329000506)) (node (node (lf 48930482233365) (lf 954863185017077814) (lf 48930482233365) (lf 48930482233365)) (node (lf 57730333810761) (lf 12348883024) (lf 57730333810761) (lf 57730333810761)) (lf 2023655) (lf 1026904284635856920)) (node (node (lf 11208532131) (lf 116556286296128) (lf 11208532131) (lf 11208532131)) (lf 1745107) (lf 3244337) (lf 1035944469373550632))) (node (node (node (lf 4630618117) (lf 94566053838892) (lf 4630618117) (lf 4630618117)) (node (lf 26941189365801) (lf 125352782102624) (lf 26941189365801) (lf 26941189365801)) (lf 69825498701903) (lf 3416479)) (node (node (lf 927837191354318986) (lf 126458467762266) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 55531042086981) (lf 792723701350400036) (lf 55531042086981) (lf 55531042086981)) (lf 109412288176133265261609002) (lf 116557561462868)) (node (node (lf 119309428072601) (lf 7114063930) (lf 119309428072601) (lf 119309428072601)) (lf 99739700883462732043010058) (lf 14093884496544902398014) (lf 524328)) (node (node (lf 125355399856260) (lf 8053932096) (lf 125355399856260) (lf 125355399856260)) (lf 119311307530437) (lf 3342661) (lf 8053932072))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503578662) (lf 8781388844198808289288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12986944728738600517664) (lf 112159514787880)) (node (node (lf 11879456905) (lf 983146) (lf 11879456905) (lf 11879456905)) (node (lf 125907840311429) (lf 1071957877524906022) (lf 125907840311429) (lf 125907840311429)) (lf 16040911055) (lf 7379472332187444281368)) (node (node (lf 10738679948) (lf 116556286296122) (lf 10738679948) (lf 10738679948)) (lf 100344827939109294114947140) (lf 3244301) (lf 1035927976698888232)) (node (node (lf 57727649128487) (lf 1026930674257133640) (lf 57727649128487) (lf 57727649128487)) (lf 14967005383) (lf 3293521) (lf 819749694476828716))) (node (node (node (lf 1155211) (lf 13690830912) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957843482) (lf 891787499989942280) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 125909316706469) (lf 15436177510)) (node (node (lf 117108257235091) (lf 1035927976698970166) (lf 117108257235091) (lf 117108257235091)) (node (lf 1035941177416278210) (lf 104465953325118) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2023651) (lf 83569326686232)) (node (node (lf 14966579355) (lf 981894675969933376) (lf 14966579355) (lf 14966579355)) (lf 6375989319) (lf 3195163) (lf 125351036977192)) (node (node (lf 24741897609229) (lf 1026932871938179148) (lf 24741897609229) (lf 24741897609229)) (lf 53332287234073) (lf 3318163) (lf 94564442964012)))) (node (node (node (node (lf 1335435) (lf 954857685445673004) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 1035944470984310868) (lf 7449468967) (lf 7449468967)) (lf 122060489244874) (lf 3252619)) (node (node (lf 647199) (lf 13691076684) (lf 647199) (lf 647199)) (node (lf 13356277955) (lf 828753601639006240) (lf 13356277955) (lf 13356277955)) (lf 57731273498697) (lf 116557561364544)) (node (node (lf 10805780629) (lf 100063611977782) (lf 10805780629) (lf 10805780629)) (node (lf 99135754527527676485861384) (lf 1071975470918910040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1693419988264583272) (lf 8486529178191163850776)) (node (node (lf 11476983971) (lf 119854821228608) (lf 11476983971) (lf 11476983971)) (lf 1794259) (lf 3391803) (lf 119854821228584))) (node (node (node (lf 11074084997) (lf 1035922479409578028) (lf 11074084997) (lf 11074084997)) (node (lf 35737416572945) (lf 8456700000) (lf 35737416572945) (lf 35737416572945)) (lf 14967070879) (lf 3539325)) (node (node (lf 3288473613) (lf 15301640288) (lf 3288473613) (lf 3288473613)) (node (lf 117111478853827) (lf 828755801064947750) (lf 117111478853827) (lf 117111478853827)) (lf 7315742821) (lf 125352782102539)) (node (node (lf 10404224882845061103626) (lf 1035937872303685690) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 120410282221763) (lf 3318163) (lf 14630469672)) (node (node (lf 88858040197222780681601030) (lf 954873078608461896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118761551708356) (lf 3260743) (lf 11543248940))) (node (node (node (lf 79791760605869320014209030) (lf 524346) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819292339) (lf 747672311913824264) (lf 12819292339) (lf 12819292339)) (lf 7181492323) (lf 918828891312324652)) (node (node (lf 1220755) (lf 954863182198292534) (lf 1220755) (lf 1220755)) (node (lf 8412670170696942895236) (lf 855785095679164458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1949872) (lf 10201071640)) (node (node (lf 2214846491) (lf 119854821228602) (lf 2214846491) (lf 2214846491)) (lf 112713499443340) (lf 3162383) (lf 4295442472)) (node (node (lf 57727112224777) (lf 109959619477576) (lf 57727112224777) (lf 57727112224777)) (lf 1827015) (lf 3473749) (lf 819749698637578284))) (node (node (node (lf 1155085) (lf 15301640256) (lf 1155085) (lf 1155085)) (node (lf 69823350956091) (lf 1071931485487693832) (lf 69823350956091) (lf 69823350956091)) (lf 15369535652) (lf 1138808)) (node (node (lf 14295408773) (lf 900819987475267638) (lf 14295408773) (lf 14295408773)) (node (lf 57729259987013) (lf 1071961177267748926) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 900803495471939608)) (node (node (lf 1318945) (lf 109959216431168) (lf 1318945) (lf 1318945)) (lf 16040714443) (lf 3211553) (lf 954873077803057192)) (node (node (lf 97318390292645) (lf 112158642536524) (lf 97318390292645) (lf 97318390292645)) (lf 12691900403601361141784) (lf 3514795) (lf 94566456229932))))) (node (node (node (node (node (lf 90117) (lf 900814491527741484) (lf 90117) (lf 90117)) (node (lf 95119165653132) (lf 112158642618444) (lf 95119165653132) (lf 95119165653132)) (lf 119311240331416) (lf 3539301)) (node (node (lf 11611021453) (lf 116561655005256) (lf 11611021453) (lf 11611021453)) (node (lf 12819218590) (lf 101164465651724) (lf 12819218590) (lf 12819218590)) (lf 61029808136231) (lf 112159514787898)) (node (node (lf 1499289) (lf 8486421108292781178934) (lf 1499289) (lf 1499289)) (node (lf 57730333745223) (lf 972886383511928902) (lf 57730333745223) (lf 57730333745223)) (lf 958549) (lf 918817893981454360)) (node (node (lf 10625756967207516225552) (lf 1026932871938015296) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 53331750395977) (lf 3162407) (lf 109959619084328))) (node (node (node (lf 873787397950750852) (lf 981879283209945132) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040468655) (lf 119855223930970) (lf 16040468655) (lf 16040468655)) (lf 6241869909) (lf 3473785)) (node (node (lf 1695889) (lf 125358553464916) (lf 1695889) (lf 1695889)) (node (lf 14161633475) (lf 1071957877122252832) (lf 14161633475) (lf 14161633475)) (lf 66527500738633) (lf 109960491696200)) (node (node (lf 12416393353) (lf 100064014827574) (lf 12416393353) (lf 12416393353)) (node (lf 118760746303684) (lf 108858631127110) (lf 118760746303684) (lf 118760746303684)) (lf 1007707) (lf 900814488306286632)) (node (node (lf 1351717) (lf 8456503360) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3440961) (lf 8456503336))) (node (node (node (lf 11074183301) (lf 94566456688684) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 126452293894246) (lf 1466419) (lf 1466419)) (lf 53332690018385) (lf 3506559)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (node (lf 117111747322053) (lf 882806693175001126) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 83566776352792)) (node (node (lf 981871590588432522) (lf 981896874993221690) (lf 981871590588432522) (lf 981871590588432522)) (lf 981897982089117834) (lf 3178761) (lf 983080)) (node (node (lf 126455515504802) (lf 954873080621727816) (lf 126455515504802) (lf 126455515504802)) (lf 14564352199) (lf 3342667) (lf 11543511084))) (node (node (node (lf 109960827576452) (lf 786490) (lf 109960827576452) (lf 109960827576452)) (node (lf 1515702) (lf 855785093397463048) (lf 1515702) (lf 1515702)) (lf 15504007331) (lf 13422911560)) (node (node (lf 1466515) (lf 100062672142390) (lf 1466515) (lf 1466515)) (node (lf 12027736546106405347334) (lf 972878686393663536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 974931) (lf 125354526933016)) (node (node (lf 6375858207) (lf 8456503354) (lf 6375858207) (lf 6375858207)) (lf 5436465227) (lf 3326223) (lf 126450682773544)) (node (node (lf 90068884478223274941366282) (lf 954875278302806092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332287332425) (lf 3342681) (lf 1035922479140782124)))) (node (node (node (node (lf 548883) (lf 918828888426643500) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1035944469373648980) (lf 3288719399) (lf 3288719399)) (lf 104576584825608357357961290) (lf 3457387)) (node (node (lf 13758472325) (lf 13422641224) (lf 13758472325) (lf 13758472325)) (node (lf 175926223028272) (lf 972878684514615316) (lf 175926223028272) (lf 175926223028272)) (lf 135805726941351) (lf 125351036928011)) (node (node (lf 100066162573458) (lf 8412670160794827784246) (lf 100066162573458) (lf 100066162573458)) (node (lf 44535120437257) (lf 972888582535184458) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 954846691000483864)) (node (node (lf 1335331) (lf 116554675683392) (lf 1335331) (lf 1335331)) (lf 12396644407632502259728) (lf 3326251) (lf 112158239719464))) (node (node (node (lf 4630585349) (lf 981879284820557868) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 1035953265466703968) (lf 16040452263) (lf 16040452263)) (lf 6241820749) (lf 3219847)) (node (node (lf 1433759) (lf 14228111444) (lf 1433759) (lf 1433759)) (node (lf 46734412161093) (lf 747687705076613156) (lf 46734412161093) (lf 46734412161093)) (lf 61030211084331) (lf 112159515033676)) (node (node (lf 119307280490633) (lf 6442975290) (lf 119307280490633) (lf 119307280490633)) (node (lf 118760746287240) (lf 999917871512141912) (lf 118760746287240) (lf 118760746287240)) (lf 69826438225983) (lf 94566053412904)) (node (node (lf 125905692565637) (lf 126450951569472) (lf 125905692565637) (lf 125905692565637)) (lf 102762974726248130400632900) (lf 3195205) (lf 126450951569448))) (node (node (node (lf 319495) (lf 112162400469046) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 6493992579054663139336) (lf 12282388627) (lf 12282388627)) (lf 53332555800609) (lf 83569326358535)) (node (node (lf 10805715085) (lf 15435907174) (lf 10805715085) (lf 10805715085)) (node (lf 125907571875973) (lf 972878685722574886) (lf 125907571875973) (lf 125907571875973)) (lf 69826438324303) (lf 1035911484024356888)) (node (node (lf 10805747853) (lf 112157300195386) (lf 10805747853) (lf 10805747853)) (lf 44535388921869) (lf 3293449) (lf 954863182198259752)) (node (node (lf 22542605918217) (lf 109959216627784) (lf 22542605918217) (lf 22542605918217)) (lf 1827033) (lf 3211601) (lf 11543707692))) (node (node (node (lf 221195) (lf 983098) (lf 221195) (lf 221195)) (node (lf 34638576050203) (lf 101164197412872) (lf 34638576050203) (lf 34638576050203)) (lf 107598678076773038304280644) (lf 1138784)) (node (node (lf 1220629) (lf 981884780365217846) (lf 1220629) (lf 1220629)) (node (lf 15503794375) (lf 882809992917844030) (lf 15503794375) (lf 15503794375)) (lf 811091) (lf 10201579544)) (node (node (lf 14966595743) (lf 126452293746746) (lf 14966595743) (lf 14966595743)) (lf 5302214727) (lf 3326229) (lf 109955995140136)) (node (node (lf 1417261) (lf 981896876067078220) (lf 1417261) (lf 1417261)) (lf 48933972287513) (lf 3162463) (lf 918828887084367916)))) (node (node (node (node (lf 1335429) (lf 918828890037256236) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 1026937270387376212) (lf 4228243499) (lf 4228243499)) (lf 122610245066907) (lf 3482023)) (node (node (lf 253969) (lf 119860458373196) (lf 253969) (lf 253969)) (node (lf 4765294659) (lf 101165405372442) (lf 4765294659) (lf 4765294659)) (lf 1108012517094375590) (lf 9329164346)) (node (node (lf 48929945329673) (lf 981884782378696758) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933703852041) (lf 130854232637520) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 1035911484024815640)) (node (node (lf 11476967587) (lf 116556688949312) (lf 11476967587) (lf 11476967587)) (lf 14698586323) (lf 3359031) (lf 116556286296104))) (node (node (node (lf 4630683653) (lf 94566456492076) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 126452293746784) (lf 35737416622125) (lf 35737416622125)) (lf 12913153249393756454942) (lf 3441021)) (node (node (lf 1187857) (lf 14630600794) (lf 1187857) (lf 1187857)) (node (lf 97926090784102505085681668) (lf 855785095276511268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 109412288176133265261412394) (lf 116557561544788)) (node (node (lf 7969822190145161560200) (lf 8053588026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99740291179273090748661770) (lf 14093884496544365527102) (lf 13422362664)) (node (node (lf 1026915284114751620) (lf 8456585280) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119311307530389) (lf 3162439) (lf 8456585256))) (node (node (node (lf 79790579942186610048679940) (lf 12214681654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1396180759832092722) (lf 6494001586253917896712) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 1859683) (lf 6442778631)) (node (node (lf 11879587985) (lf 1032298) (lf 11879587985) (lf 11879587985)) (node (lf 125908377182341) (lf 7453340380972290916390) (lf 125908377182341) (lf 125908377182341)) (lf 16040911023) (lf 7822194189957278826520)) (node (node (lf 10335977612) (lf 116556688949306) (lf 10335977612) (lf 10335977612)) (lf 100344827939107644646129676) (lf 3260685) (lf 100062672109608)) (node (node (lf 57727112241161) (lf 1035937873511891016) (lf 57727112241161) (lf 57727112241161)) (lf 1827027) (lf 3342673) (lf 7527091331768779194412))) (node (node (node (lf 1269899) (lf 14227767360) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 972852292208951304) (lf 1564735) (lf 1564735)) (lf 15369781444) (lf 868359)) (node (node (lf 14295408787) (lf 100062672191542) (lf 14295408787) (lf 14295408787)) (node (lf 1646665) (lf 972881985465417790) (lf 1646665) (lf 1646665)) (lf 2023635) (lf 1026904284635594776)) (node (node (lf 1564831) (lf 109957605818432) (lf 1564831) (lf 1564831)) (lf 7449731143) (lf 3277083) (lf 126450682822696)) (node (node (lf 26941055082509) (lf 1035940071327137868) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769369) (lf 3342687) (lf 1026915279751872556)))) (node (node (node (node (lf 1597579) (lf 8412670155297269645356) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 116556286476372) (lf 7449600047) (lf 7449600047)) (lf 122060489244826) (lf 3375481)) (node (node (lf 81605370723245044590002182) (lf 13691191372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 13624713411) (lf 891813892027105312) (lf 13624713411) (lf 13624713411)) (lf 57731273498665) (lf 6442975239)) (node (node (lf 10268876937) (lf 100064014630966) (lf 10268876937) (lf 10268876937)) (node (lf 119310502125765) (lf 122058139566174) (lf 119310502125765) (lf 119310502125765)) (lf 1693419988264583256) (lf 1035911485635477528)) (node (node (lf 12013854883) (lf 125351037239360) (lf 12013854883) (lf 12013854883)) (lf 1728707) (lf 3522875) (lf 119855223881768))) (node (node (node (lf 13221568645) (lf 1035922480349102124) (lf 13221568645) (lf 13221568645)) (node (lf 11215841098488869093392) (lf 1035953266674679908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610177917086) (lf 3359103)) (node (node (lf 5435957261) (lf 15435874400) (lf 5435957261) (lf 5435957261)) (node (lf 125907571876035) (lf 828759099599880230) (lf 125907571876035) (lf 125907571876035)) (lf 7315742797) (lf 126453166358630)) (node (node (lf 10404368998033136959498) (lf 109958276907066) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 8043708269824413548682) (lf 3449251) (lf 786472)) (node (node (lf 88859811084653856798556166) (lf 8412670170690432434248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118761551708308) (lf 3342663) (lf 109962706092076))) (node (node (node (lf 110510650499205) (lf 13422362682) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282388647) (lf 8781397851398063046664) (lf 12282388647) (lf 12282388647)) (lf 15504023779) (lf 94567328989228)) (node (node (lf 10403094675) (lf 981884780365168694) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172895966150788) (lf 972878685991010346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974965) (lf 109961363914776)) (node (node (lf 4228128799) (lf 125351037239354) (lf 4228128799) (lf 4228128799)) (lf 13758972044) (lf 3211535) (lf 109955995090984)) (node (node (lf 57727649128457) (lf 8043735291414593568844) (lf 57727649128457) (lf 57727649128457)) (lf 2023647) (lf 3490133) (lf 94562295431212))) (node (node (node (lf 9887652990688889487364) (lf 15435874368) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823350956087) (lf 828753600296828940) (lf 69823350956087) (lf 69823350956087)) (lf 1892455) (lf 1032199)) (node (node (lf 954846693886673028) (lf 900819989085880374) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 40136939708425) (lf 909834889216999492) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 900803496411463704)) (node (node (lf 53330676293663) (lf 109959619084352) (lf 53330676293663) (lf 53330676293663)) (lf 14966972615) (lf 3244321) (lf 109957605818408)) (node (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (lf 14564368585) (lf 3391845) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 286725) (lf 900814491930394668) (lf 286725) (lf 286725)) (node (lf 96768634421388) (lf 112158642733132) (lf 96768634421388) (lf 96768634421388)) (lf 1794139) (lf 3359083)) (node (node (lf 13758505101) (lf 119860189937736) (lf 13758505101) (lf 13758505101)) (node (lf 105015575691422) (lf 972878683977744396) (lf 105015575691422) (lf 105015575691422)) (lf 131407143526599) (lf 116557561364538)) (node (node (lf 1302675) (lf 918834386655871030) (lf 1302675) (lf 1302675)) (node (lf 48933166964745) (lf 108864000032838) (lf 48933166964745) (lf 48933166964745)) (lf 2023543) (lf 918817894920978456)) (node (node (lf 87046201075363972919787536) (lf 112157300195392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 101553310987325458780586000) (lf 3309863) (lf 954875276826345512))) (node (node (node (lf 872488965) (lf 8412697176895033917484) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 1035947769519194202) (lf 11745452199) (lf 11745452199)) (lf 6241869901) (lf 3506553)) (node (node (lf 1302667) (lf 126458065109076) (lf 1302667) (lf 1302667)) (node (lf 15235375299) (lf 8781623044573571514400) (lf 15235375299) (lf 15235375299)) (lf 66527500738601) (lf 109959619084299)) (node (node (lf 14563877001) (lf 109955995140154) (lf 14563877001) (lf 14563877001)) (node (lf 972888033719779464) (lf 972886378143219782) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007675) (lf 918828887084204072)) (node (node (lf 55528357437477) (lf 1035953265466703936) (lf 55528357437477) (lf 55528357437477)) (lf 51132995625029) (lf 3522881) (lf 1035953265466703912))) (node (node (node (lf 13221666949) (lf 12214288438) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 8456700010) (lf 3959873587) (lf 3959873587)) (lf 53332690018337) (lf 3539327)) (node (node (lf 5436088337) (lf 15301689444) (lf 5436088337) (lf 5436088337)) (node (lf 125907840344261) (lf 891813892429758502) (lf 125907840344261) (lf 125907840344261)) (lf 1957999) (lf 954846689523728408)) (node (node (lf 10805797013) (lf 112156629106746) (lf 10805797013) (lf 10805797013)) (lf 1679437) (lf 3211529) (lf 1032232)) (node (node (lf 126456052375714) (lf 981894677043822664) (lf 126456052375714) (lf 126456052375714)) (lf 1777875) (lf 3391821) (lf 125355869110316))) (node (node (node (lf 109961364447364) (lf 15301640250) (lf 109961364447364) (lf 109961364447364)) (node (lf 12416630936) (lf 891813890416492552) (lf 12416630936) (lf 12416630936)) (lf 1035953273856082082) (lf 13691347020)) (node (node (lf 1728659) (lf 100063611666486) (lf 1728659) (lf 1728659)) (node (lf 12027736546106338197510) (lf 101166881767472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974899) (lf 126454038577176)) (node (node (lf 10805829787) (lf 1035953265466703930) (lf 10805829787) (lf 10805829787)) (lf 5436465223) (lf 3178773) (lf 7114014760)) (node (node (lf 783720904639398026) (lf 954875279242330188) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769429) (lf 3359067) (lf 94565114003500)))) (node (node (node (node (lf 548899) (lf 8412634126500250615852) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 116556286394452) (lf 4228259887) (lf 4228259887)) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 112711552835717) (lf 13422755912) (lf 112711552835717) (lf 112711552835717)) (node (lf 175926223028256) (lf 101165002719252) (lf 175926223028256) (lf 175926223028256)) (lf 1108016365720846534) (lf 126453166161978)) (node (node (lf 1253401) (lf 8486457137089800208438) (lf 1253401) (lf 1253401)) (node (lf 48933166948361) (lf 111063023288394) (lf 48933166948361) (lf 48933166948361)) (lf 8523800679) (lf 954846691940007960)) (node (node (lf 2617548835) (lf 1026937269984591936) (lf 2617548835) (lf 2617548835)) (lf 1728595) (lf 3391789) (lf 116554675683368))) (node (node (node (lf 1409392645) (lf 1026915279752134700) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 125351439925344) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3375485)) (node (node (lf 1695903) (lf 14630518874) (lf 1695903) (lf 1695903)) (node (lf 55530505183301) (lf 8781397866791225835556) (lf 55530505183301) (lf 55530505183301)) (lf 61030076604459) (lf 112159515148364)) (node (node (lf 119309428007061) (lf 125351036977210) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663051) (lf 1071975465952804952) (lf 1663051) (lf 1663051)) (lf 14093884496544902529118) (lf 94566456066088)) (node (node (lf 94569074278532) (lf 126451891093568) (lf 94569074278532) (lf 94569074278532)) (lf 102762974726248130400632852) (lf 3227973) (lf 126451891093544))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (node (lf 100067571941522) (lf 828752500516749320) (lf 100067571941522) (lf 100067571941522)) (lf 53332287299617) (lf 1138728)) (node (node (lf 11879456909) (lf 15436021862) (lf 11879456909) (lf 11879456909)) (node (lf 125908377247941) (lf 999900283486847014) (lf 125908377247941) (lf 125908377247941)) (lf 69826438291503) (lf 94568200896536)) (node (node (lf 87971266199692) (lf 112158239719482) (lf 87971266199692) (lf 87971266199692)) (lf 42336231399437) (lf 3326217) (lf 981884780365135912)) (node (node (lf 57727112241189) (lf 109959619280968) (lf 57727112241189) (lf 57727112241189)) (lf 1777863) (lf 3244369) (lf 11543756844))) (node (node (node (lf 352267) (lf 1032250) (lf 352267) (lf 352267)) (node (lf 11585104751532957909034) (lf 891787498379329544) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678076773038304280612) (lf 15301959780)) (node (node (lf 10182981044251920580612) (lf 100062001102902) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15503777987) (lf 891817192172601406) (lf 15503777987) (lf 15503777987)) (lf 679987) (lf 900803493190172696)) (node (node (lf 1302683) (lf 8456699962) (lf 1302683) (lf 1302683)) (lf 6375989323) (lf 3490073) (lf 119852807749672)) (node (node (lf 26941055131685) (lf 981896877006602316) (lf 26941055131685) (lf 26941055131685)) (lf 66526426865689) (lf 3244383) (lf 954857684640202796)))) (node (node (node (node (lf 1597573) (lf 918828890439909420) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 1026937271326900308) (lf 7449468971) (lf 7449468971)) (lf 122610245001371) (lf 3359091)) (node (node (lf 647185) (lf 13690994764) (lf 647185) (lf 647185)) (node (lf 5033730115) (lf 7453340374375221149722) (lf 5033730115) (lf 5033730115)) (lf 1108016365720617126) (lf 109960491499584)) (node (node (lf 48930482233353) (lf 1026920777310273590) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729796874249) (lf 999917876880851032) (lf 57729796874249) (lf 57729796874249)) (lf 2023607) (lf 83570937561112)) (node (node (lf 12013838499) (lf 119853210615872) (lf 12013838499) (lf 12013838499)) (lf 14295916739) (lf 3522871) (lf 116556688949288))) (node (node (node (lf 9463472261) (lf 1026915280154820652) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 8053932128) (lf 35737416605737) (lf 35737416605737)) (lf 12913288357932668928030) (lf 3473789)) (node (node (lf 1140957193) (lf 14630715482) (lf 1140957193) (lf 1140957193)) (node (lf 97926681079912863791333380) (lf 101166076461092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 109412288167125515646877738) (lf 116556688949259)) (node (node (lf 1269787) (lf 8456241210) (lf 1269787) (lf 1269787)) (lf 99740291233317385788735498) (lf 3187075) (lf 13690830888)) (node (node (lf 125355869642884) (lf 8456699968) (lf 125355869642884) (lf 125355869642884)) (lf 117112149942421) (lf 3211591) (lf 8456699944))) (node (node (node (lf 79791760533807327459983364) (lf 12214796342) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416639143) (lf 828753600028393480) (lf 12416639143) (lf 12416639143)) (lf 6913040483) (lf 9329000488)) (node (node (lf 1204243) (lf 1032312) (lf 1204243) (lf 1204243)) (node (lf 7822338331541218279556) (lf 972868785957175334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407076245678) (lf 100065759117336)) (node (node (lf 10738630796) (lf 119853210615866) (lf 10738630796) (lf 10738630796)) (lf 112713566560397) (lf 3293453) (lf 100063611633704)) (node (node (lf 26940786647049) (lf 1035937873914544200) (lf 26940786647049) (lf 26940786647049)) (lf 1728711) (lf 3391829) (lf 8412535047308448284716))) (node (node (node (lf 1400971) (lf 14630469696) (lf 1400971) (lf 1400971)) (node (lf 35738356244535) (lf 74773770665992) (lf 35738356244535) (lf 35738356244535)) (lf 15369781412) (lf 1138794)) (node (node (lf 14295441557) (lf 100063611715638) (lf 14295441557) (lf 14295441557)) (node (lf 44535120453701) (lf 999903583229689918) (lf 44535120453701) (lf 44535120453701)) (lf 2023603) (lf 7822320290746845429784)) (node (node (lf 1826975) (lf 1026930672914726976) (lf 1826975) (lf 1826975)) (lf 13893198023) (lf 3326235) (lf 7114063912)) (node (node (lf 11068532859376786292772) (lf 112157300359244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 66526426767385) (lf 3408225) (lf 1035922479140831276)))) (node (node (node (node (lf 1335443) (lf 954857686116761644) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 116556689129556) (lf 11879702699) (lf 11879702699)) (lf 122060489179290) (lf 3408249)) (node (node (lf 1187979) (lf 13691240524) (lf 1187979) (lf 1187979)) (node (lf 14161584323) (lf 101165807829024) (lf 14161584323) (lf 14161584323)) (lf 66527500755017) (lf 9328918592)) (node (node (lf 14563877013) (lf 1026920777712959542) (lf 14563877013) (lf 14563877013)) (node (lf 110514274869385) (lf 130854232637544) (lf 110514274869385) (lf 110514274869385)) (lf 1693419988130267224) (lf 11543085096)) (node (node (lf 15235080355) (lf 126450683084864) (lf 15235080355) (lf 15235080355)) (lf 1728659) (lf 3350935) (lf 125351037239336))) (node (node (node (lf 10000375941) (lf 1035922480751755308) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 1035953267077333092) (lf 11879702701) (lf 11879702701)) (lf 53332690051161) (lf 3383707)) (node (node (lf 2214731785) (lf 868448) (lf 2214731785) (lf 2214731785)) (node (lf 117111747289283) (lf 8191147093527231856678) (lf 117111747289283) (lf 117111747289283)) (lf 7315742765) (lf 9329115242)) (node (node (lf 10671579283) (lf 109959216431162) (lf 10671579283) (lf 10671579283)) (lf 927853687049044106) (lf 3514795) (lf 15301640232)) (node (node (lf 127005875298467) (lf 8486457146985404858440) (lf 127005875298467) (lf 127005875298467)) (lf 972894631594852500) (lf 3457353) (lf 112161729380396))) (node (node (node (lf 110511187435657) (lf 13690830906) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292327) (lf 828759097586614280) (lf 12819292327) (lf 12819292327)) (lf 15369789635) (lf 94567329103916)) (node (node (lf 12013707411) (lf 100062001053750) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 101166479114282) (lf 1630279) (lf 1630279)) (lf 958547) (lf 112160387203096)) (node (node (lf 6375612447) (lf 126450683084858) (lf 6375612447) (lf 6375612447)) (lf 112713499443340) (lf 3244303) (lf 119852807700520)) (node (node (lf 1400875) (lf 954875277631717452) (lf 1400875) (lf 1400875)) (lf 2023623) (lf 3178841) (lf 900814488306401324))) (node (node (node (lf 9887797105876965343236) (lf 868416) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 69823216705591) (lf 855785093665898508) (lf 69823216705591) (lf 69823216705591)) (lf 61029942616135) (lf 1032203)) (node (node (lf 12282175635) (lf 900819989488533558) (lf 12282175635) (lf 12282175635)) (node (lf 48933703852103) (lf 107764488208452) (lf 48933703852103) (lf 48933703852103)) (lf 135255098540210) (lf 900803496814116888)) (node (node (lf 53330676293657) (lf 954875276826345536) (lf 53330676293657) (lf 53330676293657)) (lf 16040714439) (lf 3277089) (lf 1026930672914726952)) (node (node (lf 97318390243469) (lf 1026932873683042380) (lf 97318390243469) (lf 97318390243469)) (lf 14564368537) (lf 3424613) (lf 7822320301741961707564))))) (node (node (node (node (node (lf 548869) (lf 7822338316140471222316) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 981901273442500692) (lf 1433647) (lf 1433647)) (lf 52233044189259) (lf 3391851)) (node (node (lf 112711552868493) (lf 13422559304) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015575691422) (lf 101164465848332) (lf 105015575691422) (lf 105015575691422)) (lf 131407143526567) (lf 119856096297018)) (node (node (lf 1499283) (lf 918834387595395126) (lf 1499283) (lf 1499283)) (node (lf 57729259986953) (lf 1071965575314260038) (lf 57729259986953) (lf 57729259986953)) (lf 8523817079) (lf 954846690329395224)) (node (node (lf 10805780625) (lf 112158239719488) (lf 10805780625) (lf 10805780625)) (lf 12396576851988690042896) (lf 3195179) (lf 112156629106728))) (node (node (node (lf 1409359877) (lf 8486484153190006341676) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 119855224012890) (lf 12819226795) (lf 12819226795)) (lf 6510321749) (lf 3539321)) (node (node (lf 1433739) (lf 14227947604) (lf 1433739) (lf 1433739)) (node (lf 8338874188302428700867) (lf 6494001601647080685604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731139051561) (lf 954875280517398604)) (node (node (lf 88520954912905) (lf 116553870213178) (lf 88520954912905) (lf 88520954912905)) (node (lf 110514207752328) (lf 972888577166475338) (lf 110514207752328) (lf 110514207752328)) (lf 893021) (lf 94564442800168)) (node (node (lf 88255274378863047984037892) (lf 125351439925312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 51133264076869) (lf 3547567) (lf 125352379449384))) (node (node (node (lf 13221798021) (lf 12214337590) (lf 13221798021) (lf 13221798021)) (node (lf 3959840803) (lf 828750301493461000) (lf 3959840803) (lf 3959840803)) (lf 53332689952801) (lf 10201686040)) (node (node (lf 5436219409) (lf 15301804132) (lf 5436219409) (lf 5436219409)) (node (lf 125908377215173) (lf 909828290939273254) (lf 125908377215173) (lf 125908377215173)) (lf 69826438324327) (lf 83569326489624)) (node (node (lf 10805797005) (lf 1026932871938015290) (lf 10805797005) (lf 10805797005)) (lf 44535388921925) (lf 3227913) (lf 100059450884136)) (node (node (lf 126456052433063) (lf 1026930672914923592) (lf 126456052433063) (lf 126456052433063)) (lf 14967054535) (lf 3457357) (lf 126455380754476))) (node (node (node (lf 109961364504713) (lf 15435874362) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416630936) (lf 101164197216264) (lf 12416630936) (lf 12416630936)) (lf 1876069) (lf 14630469639)) (node (node (lf 12013756563) (lf 900819985864589366) (lf 12013756563) (lf 12013756563)) (node (lf 13490512067) (lf 972874283515314224) (lf 13490512067) (lf 13490512067)) (lf 1007715) (lf 10201415704)) (node (node (lf 1319071) (lf 125352782102586) (lf 1319071) (lf 1319071)) (lf 6376005711) (lf 3195157) (lf 8053538856)) (node (node (lf 94569476931722) (lf 954875279644983372) (lf 94569476931722) (lf 94569476931722)) (lf 53332287332377) (lf 3391835) (lf 94566456180780)))) (node (node (node (node (lf 1138821) (lf 8486421102795223040044) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 116556689047636) (lf 7449485359) (lf 7449485359)) (lf 104576584816600607743361050) (lf 3309935)) (node (node (lf 13758734477) (lf 13422805064) (lf 13758734477) (lf 13758734477)) (node (lf 175926222913568) (lf 828753601236353050) (lf 175926222913568) (lf 175926222913568)) (lf 1108016365720846502) (lf 7114014731)) (node (node (lf 18143619751945) (lf 954863184614424630) (lf 18143619751945) (lf 18143619751945)) (node (lf 57729259970569) (lf 122058139484240) (lf 57729259970569) (lf 57729259970569)) (lf 8523800631) (lf 954846692342661144)) (node (node (lf 2886000675) (lf 116555346772032) (lf 2886000675) (lf 2886000675)) (lf 6107603027) (lf 3178801) (lf 1026937269984591912))) (node (node (node (lf 2483134469) (lf 94565114314796) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 125352379449440) (lf 1450033) (lf 1450033)) (lf 69825498701915) (lf 3391869)) (node (node (lf 1695919) (lf 125358956118106) (lf 1695919) (lf 1695919)) (node (lf 55531042054213) (lf 828759099465662500) (lf 55531042054213) (lf 55531042054213)) (lf 109412288176133265261609034) (lf 112158642372619)) (node (node (lf 119307817394313) (lf 126450682822714) (lf 119307817394313) (lf 119307817394313)) (lf 58829979623499) (lf 14093884496544902529086) (lf 475176)) (node (node (lf 125355869642914) (lf 126452293746752) (lf 125355869642914) (lf 125355869642914)) (lf 102762974726248130400518164) (lf 3260741) (lf 126452293746728))) (node (node (node (lf 1122313) (lf 12214599734) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 738665112659066888) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 109960491499560)) (node (node (lf 10805715081) (lf 15436071014) (lf 10805715081) (lf 10805715081)) (node (lf 117111747289221) (lf 101166210678822) (lf 117111747289221) (lf 117111747289221)) (lf 13503516619794991923246) (lf 774702703086764056)) (node (node (lf 10738679956) (lf 116554675683386) (lf 10738679956) (lf 10738679956)) (lf 44535388872717) (lf 3195149) (lf 100062001020968)) (node (node (lf 26940786663433) (lf 8486529204579442917448) (lf 26940786663433) (lf 26940786663433)) (lf 2023641) (lf 3260753) (lf 819749694074175532))) (node (node (node (lf 614411) (lf 13422362688) (lf 614411) (lf 614411)) (node (lf 11585104751532957909018) (lf 7969885227341442498568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 107598678076771388835266596) (lf 15435874315)) (node (node (lf 10268876947) (lf 1026920777310011446) (lf 10268876947) (lf 10268876947)) (node (lf 15503843527) (lf 909831590682116158) (lf 15503843527) (lf 15503843527)) (lf 111830139851395718072385586) (lf 954846689523925016)) (node (node (lf 12819095707) (lf 954873077803057216) (lf 12819095707) (lf 12819095707)) (lf 7449731147) (lf 3162395) (lf 6442975272)) (node (node (lf 26941055131661) (lf 981896877409255500) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769417) (lf 3277151) (lf 981879282807078956)))) (node (node (node (node (lf 1204363) (lf 8043735273822407524396) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 1026937271729553492) (lf 4228243495) (lf 4228243495)) (lf 120410684874907) (lf 3424627)) (node (node (lf 385055) (lf 125358016593996) (lf 385055) (lf 385055)) (node (lf 5033746499) (lf 972862188887408666) (lf 5033746499) (lf 5033746499)) (lf 66527500755045) (lf 112159514787904)) (node (node (lf 10330573015638421438472) (lf 1035927976699232310) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 57730333745161) (lf 118759604682840) (lf 57730333745161) (lf 57730333745161)) (lf 13872496543863466164312) (lf 83571340214296)) (node (node (lf 15235063971) (lf 1026940568519524416) (lf 15235063971) (lf 15235063971)) (lf 14295916691) (lf 3359035) (lf 1035947767908483112))) (node (node (node (lf 10000343173) (lf 1026915281496997932) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605713) (lf 8456585312) (lf 35737416605713) (lf 35737416605713)) (lf 14967070927) (lf 3506557)) (node (node (lf 2214731789) (lf 14630764634) (lf 2214731789) (lf 2214731789)) (node (lf 97926681115943860034904068) (lf 1071946878650482724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 109412288176132714901618730) (lf 9329000544)) (node (node (lf 50031738740763) (lf 109957605818426) (lf 50031738740763) (lf 50031738740763)) (lf 120410416455883) (lf 3252619) (lf 14227767336)) (node (node (lf 56628540153895) (lf 8043735289215570313288) (lf 56628540153895) (lf 56628540153895)) (lf 119311307415701) (lf 3227975) (lf 11543199788))) (node (node (node (lf 79791760605864921497911300) (lf 12214845494) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 8191102041038283653128) (lf 135802102669479) (lf 135802102669479)) (lf 7181475939) (lf 9329164328)) (node (node (lf 1812111379) (lf 900819985864540214) (lf 1812111379) (lf 1812111379)) (node (lf 8412634141899923931268) (lf 1071947978162110502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1958065) (lf 10201022488)) (node (node (lf 1302559) (lf 1026940568519524410) (lf 1302559) (lf 1302559)) (lf 13758972100) (lf 3326221) (lf 100064014286888)) (node (node (lf 57727649128485) (lf 109959216709704) (lf 57727649128485) (lf 57727649128485)) (lf 16577716423) (lf 3424597) (lf 819749697295401004))) (node (node (node (lf 1663115) (lf 786496) (lf 1663115) (lf 1663115)) (node (lf 35738356244511) (lf 972852293282758664) (lf 35738356244511) (lf 35738356244511)) (lf 125909249589412) (lf 983051)) (node (node (lf 117108257235077) (lf 8043681236124437119030) (lf 117108257235077) (lf 117108257235077)) (node (lf 48933166964805) (lf 104465953521726) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 900803494800850968)) (node (node (lf 14966841503) (lf 1035937872303685696) (lf 14966841503) (lf 14966841503)) (lf 14966972619) (lf 3178785) (lf 8456241192)) (node (node (lf 11068532859376786243596) (lf 112158239883340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12691792317210304249880) (lf 3490145) (lf 94565114052652)))) (node (node (node (node (lf 1597587) (lf 954857687056285740) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 116556689244244) (lf 11879702695) (lf 11879702695)) (lf 120410617757850) (lf 3424633)) (node (node (lf 1302673) (lf 119860995244116) (lf 1302673) (lf 1302673)) (node (lf 15235326147) (lf 972878685319921696) (lf 15235326147) (lf 15235326147)) (lf 66527500754985) (lf 126453166161984)) (node (node (lf 10805780617) (lf 1026920779055136822) (lf 10805780617) (lf 10805780617)) (node (lf 119310502125705) (lf 972881980096708670) (lf 119310502125705) (lf 119310502125705)) (lf 1040507) (lf 819749693805658152)) (node (node (lf 12013887651) (lf 7114326080) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3375425) (lf 126450683084840))) (node (node (node (lf 11074117765) (lf 94566053920812) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 125352782151780) (lf 11879686289) (lf 11879686289)) (lf 53332690051153) (lf 3408255)) (node (node (lf 3288473609) (lf 983136) (lf 3288473609) (lf 3288473609)) (node (lf 125907840311491) (lf 792724800862027814) (lf 125907840311491) (lf 125907840311491)) (lf 7315693645) (lf 8456585227)) (node (node (lf 14698143899) (lf 109959619084346) (lf 14698143899) (lf 14698143899)) (lf 981897982156300426) (lf 3547567) (lf 15435874344)) (node (node (lf 127005875364007) (lf 954873079279550536) (lf 127005875364007) (lf 127005875364007)) (lf 117112082825364) (lf 3195211) (lf 116559775957036))) (node (node (node (lf 83572548509828) (lf 14227767354) (lf 83572548509828) (lf 83572548509828)) (node (lf 16577454263) (lf 8191147077034557440008) (lf 16577454263) (lf 16577454263)) (lf 15369789603) (lf 94566456066059)) (node (node (lf 14161191059) (lf 1026920777309962294) (lf 14161191059) (lf 14161191059)) (node (lf 12027628456416746422278) (lf 909820590197129258) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1007735) (lf 116558433779736)) (node (node (lf 4228112411) (lf 7114326074) (lf 4228112411) (lf 4228112411)) (lf 13758922892) (lf 3260687) (lf 6442926120)) (node (node (lf 58827831877675) (lf 8412670172889455689804) (lf 58827831877675) (lf 58827831877675)) (lf 1108007568621060294) (lf 3227993) (lf 981879282807029804))) (node (node (node (lf 81000834017446539126980612) (lf 983104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819284142) (lf 882806691430170636) (lf 12819284142) (lf 12819284142)) (lf 61029942616103) (lf 1138814)) (node (node (lf 1253523) (lf 7822338321638029361206) (lf 1253523) (lf 1253523)) (node (lf 57729796874311) (lf 107764488405060) (lf 57729796874311) (lf 57729796874311)) (lf 991349) (lf 8412634115505134338072)) (node (node (lf 53330676293649) (lf 981896874993221696) (lf 53330676293649) (lf 53330676293649)) (lf 16040845519) (lf 3326241) (lf 1035937872303685672)) (node (node (lf 96768634470564) (lf 1035940072937799756) (lf 96768634470564) (lf 96768634470564)) (lf 14564270233) (lf 3457381) (lf 900814489917128748))))))
set_option maxRecDepth 524288 in
private def p19672 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49c5cc463d8c6a17dc22746398a9e01ea31bc51504c114c628f85308a6b01bc29a463184162f62317c0c117bd18ae1b38bd08c53147c5cb462180d22f12140c51f050118661b28bda8c2701a45ee46118a4a2e92307c51f1701183628f8b688bfb0c4c53840578092015a029c04900a50156024805480b3012402c44b78a4212da259c521096512d629084b48963148425844af8a4212ba205c523081511be280846e8373012c0dc407f80d201fa0f1c06d03c504ee035813a85c30134170407b80d201ea199c06f06650b7e02682de85cb013417242e3809a0b8a198c06f066101f6034807c810301a404043af8a060eba1d6c50307590cd603783348a3313fc28c452d8a3e14b2136c52504d9103e291840e881b148c20642718a4a09c2137c52504dd147627f851c8757140c1d5452f8a3e14ba299c51f0a6511ae280846a88db140423645d78c42175a2fcc6210bf9177e318862e8b8b18c42e2458d8c6216322d3c6190bbd15a630c8568837718a40dd45a58b4e16922cdc5a70b3517de2fc85f68bb717e42ed460b8c26182a2e3c6130b8d16f630985bc8bff184c2ff44ef8c7a13ba302c63d0c0916762ce86108be716742f945e38b3a178a2e9c59d0ba516c62ce85b08be317c430745818be216022f7c60d0bdd178630685e08afb18342be45ab8c5616aa294c6390a5118d631b85288c5f18bc29446338c6a14a230ac6330a5113be30a84ee97e7089c0f44b8b80962e2a19dc077067502460388090867b01dc19e434180ee0d020f4c07503d1079603a81e483cf01d40f34b4d80722d325f8c16702322d425f7c167023e042a5f6c43b17d70e6420f45c38b3a170a539c03914e52ee601b8bb88adf18a42b74be9806a2e8a5f3c1670161157e0c881b08137026c2af860d0bde10ca5ebc22909a92e7e01a8b9e8ab3026c5eb85588ab7026c19f855a971708445c54be5822a06022dfc5b5067f18ac2df41b580ee0cfa002c04901361564314854300ae00140da4be3847e02c25f0c0cd17c10d0e03b83429293131c4a44be1843e02c25efc30b070906165cd818497bb009403f4535817e0dac29a4bdb80920c041704bd9817e0dc424085348abb157404d4bd78c5217241c3455d8aba151c02b45638ac6026a5a5c44716952f562a385cc8a6b076c18380490a6906ee2ac809a836b06d40dd4bd384f21d1a2c8c5470b212f46223838a979f023c1014bcd84f2236a5c4c09b171206125c9c07517252f1e0c98bc68b5b18642d645bb8b3a16ea5e5c03f03f615c60c981ac827309ac04d857102712d2e04d838b169615625d9c07517652f265da828e978f01d40fc81e6978b012405a807b00aa2f0e2a38550978308841414bbf84f221a25b3c4ff16cd2ef613c828a977718fc2ccc6310b312ee608d805e8b13174c2ce85568aab16242f88554976f03340fe8240976b187c2d14bb3833208940f44bb1843e07025d7c519175b14a430e86310c5d2eae04f8b989753087c5c34b678a0e14622f3c6310bcd165e5b385968c3f188430f45d58c6217525b5c28b16d6165a5d3c49716812e96122827d04dd18ee31e863b16e1159e2b3862b0a892e8e067811f00bd2e861bf843a972306440d6458783c6026c5c88586973f032402f4b9b8af6151e30c854696af18f42cb458f806e2d5a2a7c62b0a9d15062c7823a8a6315042984b9789fe15045b845b780962e6a29bc55d013514d604d85590aba14d429b85430b6e2e5c02b4b9d8c3216da5cdc18f03752e6601b805e972f001c1704607898e1f1a2b9c60d0ae5160e3038582972b18a42c14b93832607a22d9c6290b6515c62b88b918c56156a5c7c57703012e265c48576971b027c1204b5181b2042a303c6290a8515e62bc85858c56159a2b0c07716a114e63188606836b161404d85390ac106be0d780130369050e03981429717063c0dc414381c2050a2c7c09b0b1e2e263148558850f027c0508286970f06440e04b858322070a5c1c03b00c52e06283852f16ff2ce428b4b7d802a2dee01081ac96f314345bbc52f0a8318ec2a0862d8c5a14a259dc07302850a062838b3a84ff0a04055827e96eb02b4141459585860ee229fc53f0b29066e0cd819d09f92dce154835e96e3141c5b04b5f96be165a29dc61f0a76168c1454b6f8492008a5b6c19700452dae2a0859e96d3143c2984b678a82167c14645938c7a164a5b2c44f0baa18c42fa4187830e03d40a74b6387220ff407a83ba96c3147c298461785da0a9a28dc4ff0a35175e30b84ee8adb18842eb453d8a7a15b22f2c63d0bc92d7e31e861a96bb004400f82d4969301d40c9822703c929ce068805e94df0a845a44a6d80ee0dd4150834286070c0c53982ff14dd0c0e5388a75060629b25adc23b0b0618a42c74a7186220bf45384b598a220bc25abc0cf024e01825aac0a900452d4e29485fd0c4218ca0cbc195032e13f25a8c37706852d3e1bf80b0825304a420145eb8c5217aa5a6c0d100c52d2e31485c8969301dc1ba833a968f14a4145862f0c6216825a2c50b07e6146a5a1c40b0a52179431e862c968313fc28c846d167f18742fdc6310bf52cf62918425065e103a206c42108192cee28c852f1673186c59bc63d0c752cd611581c0966713fc25483ef0a392cc627f850b0a350e5e1ca839700452cbe292824504ea09b228bc4ff0a2d) (ReplayFast.packedGroup 6 0x3492660c497198133860608ce0994f127c6534be5817a2f925a7c071169d33e60178cf8997312e465c4bdd81762f72602c0bb180918ae062862a8c430094310428189fe0a0268fc1711a3d11be25c846e8c2702d43094b4589fe2d12074c17101d1196e261865a8b1700d42c54d3187f63032697c37f045202c2696c51f0c6534ae30f85189a5332bc5f84d27843e071a591c1910389002600482de964313e42494a75961a2c742568adc8827144c22d848c8607104c18145fd882629d42fe8a7688272c8c5904053804a014a074c0e908252d3e0648b4e9a4b0c4c226838a9a470e4c20d4d2189fa0a7c5bfc463004518e62838b7f0a59014e05a863900a5347e1bb84150875347606981889a37005414d8cde9a3314442464d17843e070a68ac309069e00c405d836505260bdc2da8b9d0b56173415983e70709344e5ce82de9a2312fc2354cc18a12115466085189a1f108c1c783aa9a13108c1c78d089a1b14b459c851a9a1706b423b4d098baa0eaa0a6c0eb0299341e2bd81809a0b05740c04d0398a20b52680c279164933fe01680b700f933f627b83be99f70e441df4cf983e601fa67bc6230a3933d60ef8b2e96470c1459145b7842216da592c63b16cd0eb621183ac953b2a741808a9a96470c041838b2896432c84189831516492c865908317164533ce30e85d5075d298622b84b908d9296622d8474892b298452c4491892a13c42484cf18a0e14b2677c08f06bd156e2ad833099db09e45b84ceb884e1142674c2b50b561512673c4210a61306e2a185b305bd164660d807c8477164411d4ce584f6183414586458b4a1912530c1c914c1292e0e88a4a99c7073c0e58aae99c315242dc830105be001c02a42f785260bdc16f4cdf877203ea5cbc385172e173266ec035019201825edc03b17b5336e1be82f099b30d5466bc29b0675335606b813a8827104c59d4cd3833607022e0c333099e17c42e04cd187360a9427e4ccf882a29ba2cec337086d162e064806283c7078c2c5859d099d33360be8ccb98621472664c4fd198f0de4152833c998b18cc30584ae998704d41374cc18c3a17ec2354cbf872232f628a84fc996b12fc65a4cbb806e019265cc2af196f115c2354cb5855a128c2354cb38a0e145a658c45b08e5315623a8473008e3152657c51507bd102e210842f081532b6047820099570aec165802285f7295456182fb158932a655c8ac7095a2b42653c1b7159d329622d82eb0925328e56e8a8703de2b92650c4270a06091413e8bea993f01dc039841c993b176c1d546ab89861aaa32dc4bb0cb5326e038800f00ea00640d88202993303ac0a94c9789fe09f41404c9580ee01c41ad4c3988ae11b231ac42709fe0f9431a86150bb630e2355c4bd0d550eb61c783ac8967077c2594c9380ee01cc1c9841e992301c403a8202991f18cc2ff846a991b116c27e4c8b801e00640d84beb8a4a16fa29fc50b04a6146c29f86268d6f01dc0398bea8d53009402a8bc30c251a9e35483e50d4d1ace35983e50d6d32260388073190e2fc40a94c8780e201cc0a84121823a04840a64c5398a60eaa642c4ff0a2e18742fd85df09ce11b2641c2250332070a640c21f170931fe020809096f3147c25e84c716f116fe25e81df0c5a2d5c1364335833e068427e42e586d60a5c17285bf066931f60ed8ace98f714342974c7982d202c263bc0d302d602c263aca87005a2a3231dc63b0c3531ce59f851888df115c2374c71804a0d2c03e4c6f808603ea636c221048131ae5ea8386974b00cc5d2456980ea089c05840ed8ad203b22b3c30d075201542b380ec8c7318e42a24c69808e008a633c4610a2613f2632c37308fa0b8262dc37518b5318e13e8b3116722d82630c5f70c85317e23982a9075531761c983b898b70a841784c59811e081262bc04106aa315614d82d498a7176c31a4c5187260eea610c4b9184113ae2ea85fb08d613ac1d54c4f84f209c2626c2c718970e441de4c498c66182c25a429d89ee11d42398047053a0b52623c3910775311616684768beb17d42274c43858e11ca620c45f004530fe25e84b4987b141c28d4c3b844e0a0a61cc61f075a138c28d4c3781f20efa61ac45f08ba008a5b9c3e516e60eaa619c39908352f8e11e8be2881f108c2074c31976a0a32617c12d029d30b629484df0a3530ae5d68516985308a4613c19303c93086037806d184130965d6851a8bd317a4611c61f0a35308622b84b4881f0e3c2074c1f80e2032c0584c1d802206b260dc54f0b6910de21b8c1787321062099c10b182e04cc1e28418983313f40cb802308ba06ca60bc10b079604ca60ac0bb00620d3c03f4c1382ce0622608cb9f029904e603682130271303e14f82d4981b0e441dc4c0b863e0182604c3670375301e0b980b0980b0094185834f00aa300e5e1807c98030c4c02a854d0ba60e2a5ffc17502152ff6111824097f705dc5a7459587f60e442ca4bf9889a0e125fbc29305bd2fd623d82f097bf097c12c84fc969f08b45a7407b804a02d403d4bdd869e01f25edc32100c92f66226818097a3008416b4bc5800e0b7a5c7c0c5171d2e961d480ec971f11345c5c1bb171d160e2c18b8a972f151c02b4b8182e62d422aac2c508e50b6614c82d880f701ec2aa81e296d314a42d2828c853f0a7c14e84fc94e305840dd4127819e)) (q (ReplayFast.packedGroup 6 0x202228c42f08a1185e15e861696ff144427e835788c22dfa161c2c306ad1b1e1f686c69c1f12943d14e0d8ba615fa705cb63114d2d0622b84b9168118ee283863a987312e461c4e0987c2311a703c3fb188d2d062528b409c0b0bac1914e038a2a123a67bc58d0b4117fe2ff8cf69c0312943a54b3f967e14726ffc497094a1e7a40ec4c10972207261cc517167f2cfc61c4d8b9b16283a504c427084228226cbc4271b2d1fd626387f48963115c258489f884e108444f4dfd834a1b026fdc0cf02a935d65b186e6902335d44084df9807a03ea6fbc473008e06b26fac51b167214ba6f9c3f1138137c627f8d389bdf0e6c27e4407880e34aa2c2c5850b6917661f185d896cb0aac1c183e316ca343a6f6c04102a537ae655847296f7011c5bd82d4985f04c46174de98852109c4484de78a3e14845224de58bbe18fc2994de386ee0cf26f0c4291a85278e22d89e29bbf2cd468c4ddd85d60ca24f4c8091a71278e1758d1893b705f414745f593d2276a2ecc38f05560e0c2ec8d0f065e17546e485f4920b0e3c19783e30bb30aac1c183ab06a2171c2ec47d38fa6130c25d87d68fa7241425e87d29133226426184bb103922664f184bd100d20d641a88990f9110361c7840c9bb7053c0a980cb01213766402849d10792cf61c78b3c9baf0aac4ea49db9bae10a421089da9baf27742128a069a1334244044dd589c6314a6d9c32f0bd120266d984bb097a2022417c82f097612f4405482f93ea130c41749bd937a127424f87789ba710bc3f743e787ce1bea6e8c3e507d20fb437b49bd937a12a43c84d4588be06b21f5c04302a5022e0458d4487cf0f9c1f589ca9387283c1f789c28e1f283c1f9870e9443109c2118a208edf1dbc4c54dcf8a12233a69ac235051525be44688cd09421d0a441c883111a22fc1f188a8910725bc69a83ef110525be44383e911411dbe1f7896e8e1b23b43b78ca713391bee38a86fb07c61c326bbc8bd118222fc6bb86389aa3109c6a84dcd8a0e142c28489209b970fbc36d4dc991a610bc4594dc787ea221a0c3c0f5030e31fc0a94dc58a4614844594dc389fe2eb244cc4c31131370621484211125321e04e80a50312321a6dfc07300e2054a6dec14f02a6032c0c44c2d8c4e30b26ddc425101536e615380229b6f0b346dac29b0679280650084bb097a2052500c8410986280a37ec3f307de2d8c37e483f907e12ec25e8812907f20fc2618a009b6720a426189ea880f12745b38d430c362cdc2038d929b63065c0d64d918a4636426d7c29b068136b62848c2a9b57130466049ed93da109421089f693db288421489ec9b53244c4cc827b145127be289846309f922b644a84251159045e0288116932b2654210842913dd288e27f8c24932b27e42128a2292ff25fc4c08425132925fe210842912fd1dae251876a904b12f44124c2b89fe30aa6d3c2a918e5369659f85169b47069439a4d2b893a34ac4fd4da18a1228ca6cfc5070a1227fa6cec5111a411fce25c87f2974f02bc5d3464586f21362225c27b1b3a112c21e828d0c8a18326cec27b1662359430d8441166e18324feca31085227f26cdc04700860efa6ccc4d30381277e25d84b913bd365e40b8421103132e629d851898e712e46398cb6993b13042ef42af855e32e4300cc9d0c0136561f182af0755364e263850d0a5936461c78c529b1f0ac42754b41834a2d026c6c423084e22b24f4c4230856109c4f44d8b8846109c51147f3897a1fca6c4c4d90922118c5d84ba78146090426c445588aa14245d34d87897212f43e24d8587ca22ea620c47908ea0b446204d83898a18ca6c0c86f09521cc26bfc4f908e5323628a8c8c98a7140c6294d7d91aa131c4664d7b8a220bac1ef4d719ae222026bcc4a31971181e30387cc9aef230426388ba8c6708bc26c460b8c66182c4fd4ba994b2124426c8413175135d625c8d749a17008400a8d0a93f7116426384ae906b12f425d87bc902320d426084bf102120d641a84c313f535d625e84bb1019342e152829b1a1535ce11781fe9ae3131c43d49f1897612e44f84d6f854a11926abcd5711a51d06252874086eb0a841ba833c9adb1cfc3a28741098e31ea5a9c32300760ca2236cb5308d933162908457097233126b5c45b0a2213f23d2c4a9093a1e926b4c0f3004530de1678c369acf13fc28088c69a9b09d46a64d6584f6353264ccb3b193105be0b7828296e70f945b9851c9ac70b146774d6187be13dc68c4d5f894a1eca6aec50f04f614ba6aac2a506852dce30e85d516e53526152829b08e506860d0819308e917a628383e50bd23552320cd490c81356e27b84f107bd35661628cb09aaf09ec4294d438a3e350a695c5071a5618226aac38f081526ae1ce84fc8bfb0f7c07f840286070c0c2fe4775936226ac4798ca70ee9354e00a81b09aa30f941d74d4f8156062231dc63b0a3512de22c84c7096d308e61185a29a9b30c45984d4b858a0c9a6a4c61f16cd351e27f850311513516168835e9a87177c30e8b669a83147c2ef861d196534fe1f183e513a134f62838b409a77187428b4c498a0231224b1c95d098e258a624c5210972115c6244d398a3e34de2838c24975b2eb428e4d3587c60f944464d338a3e2e5e29088d28b8303045cb436f86de1702666c3f31999318e2878c628273057c09c4d258182) (ReplayFast.packedGroup 6 0x343c45b47498eb22f4c3a4470b8e1623943ff88f5134224cc65089b08e17220c587842d0a56305c3854b0f9c82391a385c70b1c45297652e8a4d19c62aa2504c393083126ae62984bd11a11ffe4c8827912a115c66e2883b0ffe29142b88a1e8fff13fc28e87ff0c3920ee5048d8a8fff17541d585df097a28723cdcd0f0f351ff6050809f05051f7613c8b788ae312f46294349940204ce27f851d0c3a34cc6bb89e70bbd03a6020834901d208bc066809104820d5416682bf015602bc10e8223043e088409945418a8212a42b8413385e2162c3fe81ad0fba0c0c71582630ffe04cc1e083c916262c3a1e4c2ff062a29921e0c3c10792065a3ffca75160a2b3c58e848310711f763f4880510021c8c40187dd0a1a127c13c8cb88ffb0bc4368c07108ea310427b84f101c22fb42fe46438a2a26aa074c34909b203a462b8355198e11d463f809f008206b400e8195197e2d8c0854571893a1ca22a0c83b09421caa099cdd9108503a61a484d9098a01042c5807115c6024416682bf01d2336c13186d1035a15c459181330a820f841f183030ffe0f943fe454184c61504310871c826700743218147029205c40998b3a8da3136466d863188ea310427b84f116de17f2074c4c500820aa43188475035a06540748c170a2a13f41c686d1165a1ed43e58507137a146c686861d0baa205c6878822965b2cb43e640e98c8603a428a81968c63010403884f709e2117422f8cdb004618c45b7c64306fe050471a47e58fca3432418c4ff1b9a30921c0c24907011fd60838b6f197d0f8e401883107c6207a3f2c7f51a021f8e3f184c70fc9365e1e783c509f91fd63fa87f68da3040c3684b2d8f96141c6868517050218742ea8817163f1f8413c87f0902f365c21783ab102d2b8e05080a309a91b4636883e6957b20c4217882a94bb38f452e4a5f965a2c7c2958b2a94af145416a82990c6338ac1ef43818496008a1a4c38103fa06a41a482c10c611e0e26a84d88a8329ac5828ae516362c4456785410602073c13987810c1e1e0a4d6c9ad157a076c52b49ad83a2074c52f4631808201c45128b6300820edc03884d900460384318475984f609f43ac4631829e36f44df863092d308ac0e1454194d62c3456e8ae515ee2b3c02480bf00de0db410481630a810d261c081fd03f606a4047829d06911bd64b486f507e626e24b4c3ed07ca1bda2e2c5071be90d2602082d505320aa42c584d9098a171418188830691190e1bf8bed0c6302ac26a43498b1601e44478349085a32bc13f8b2304c62b2c56d8a69162e2b8c5818af300da058c31843498a3e34341a983491395171602082d516ba38ac12683cf053d0d4e29685330a1a25a413c89ac869318fc32185c50bee226c2148349089e0d4c1c184bb13ad34362838d0c8693190c2fb8b370852113c1c183491382140c3164989931238844da4381811e0104038838118ae0a6c6db834106ee0e4c20d8141004638ee22f8474933f0e4c20f814918a10e064cf823d1c920b040208e3b010601c472783cb08ea117c01183cd0702041608280b09c9f11d46f9c45f1449267e71d84d88df724cc13e88f487cf0f9c37d8df3141926764cf84c7133939366b8864110fd26264da89351312268c4d984ff0a4a10a425d8c24977709e45b08bbb04e1392e25d89809c7f2d9c31c8b250c4a09e42fb894912c610a471f844e9c93010404782d508ba11d2723c639164a391413e8e429c8b23cc26388f09c8724c4263892e9ae335c443e4e4196ce2c9430d827904f62cdc4718d9311c1258e4b1895e9c7f147c2838b2504f230ac4a48383097624ea4a4c94912952c4e589852b15e1279e213842913cd241625d89049c7b07540e48a549c7706843afc4d703fd068611481a103d11b0e3b386c307e61d7a2a0c1cf0a8138e61318b169c6f29ac57281cf159d38ce6558cf38a2a0e7412584fc96671ddc4d784a112f5290e2978e330a5928961cb802301e60eea487c5f5121e26823daca250f6a27642508a42944b26f42ed8d0f0f36127c51245db8bb618944e6c8c1111e2ccc3a249c38a3633cc4de4987939a261c4e14e3582ea10ea4a6c94d12a138ce6ae827911ba10bc46d494d929a0aac49e4e31811e0d6a717c27910c538b65348053150938ae08184029c530f9446c476f8ede25e44c883e313411dbe3b783e907ca25ca4e6c9d9143e0f8c51c498787d20f944e6470b99661c2c307490f921e261a711ce23196618742ea8d0f11d6325c4944e2784f209b252ecabb19c62972712c04501f523a6493827d11d1239613d827911c9388e4748c97124d26664a88959129a25845b2893c922709e41368bbb0a65243e4cc842f134123ee4898907121e23ec5b289188e171c2c30e82790baa236468788da81bb037406f84fc937f028c05681888c4326fc55d81d314b90e6e5828a6b16222a1c1808620854f0e6c1534987930e26644c88b6512f121be43b886f10ea21c4439842f16c9388628489ae99e30e8420d49bf83a2076c52a46418c8233c2385c27b0c1d1b4e44583f51ae91b4636983e907da1b42369c7fd07ea1b4a37cc70b07d20fb437c470b937e0fd43854e1f8a22123a70ecbff07bd386e1948b5300bd38664378cb588ae32d270bc1dd065a12d270ac51f0a422872709c27b051533061548cc08a7714ec5984e118a9e))) (q (q (ReplayFast.packedGroup 6 0xa7449981790eea10642168d0d1c9a267467589bc8eeb1dd44c44933931205440aa80db16761064498c42d09e524a61c08918924705046784919873232f2318cb0f04c6349c5898631088e24ac4ce8c9711d918c63188a9b15462a6424189769227342c19e48eb815e23aa482c39908320dd40424809873212ba401c4ff130e23dc40188088c7332c45bd8a588b7f1d9c3ba8d470b7e09e447d8e3f0a5618e247dc83f12a225346c8895891ef26f41f283e91392127c3bd474d987a26f430e861b0baa2cdc6878d5d11ee12a43a648f581562e323fec7fd18d923ce5718bfc91d7028c12048e580622f720f3c19303cd18e631c8808832b13e40ca8df691c705b4070810a91b7007460e482b8536008a40fc637021520264178d428c7318e421788091a85176627f8d408b7f351c2df882f1a8222fa2dfcd470b7e20fc2ec480387ca22646a14531943e14c451c45d99152226c45a85d9111916fe592842f13d114c652289d9140a2414514450d907e200c21789990a62139428685bf1481200e409882b103e2af440146418fc61f7c21786408fff20bc69c47598baa1d64455888f0556227229ac2a3067501e603c84790ffe06a401f853500f201c446cc47309ee11746b483be8fff00fc3ff48d7921e17d46d4827b123210bc47d480396ca200a414c829098e209a458c22d09a9210e5b3861b0c4e2cdc2d2883b9a6a35b240bc37b05e1200609e86d182ce053a29ac6d1007e14d43ffc079035a117c23943e387c622fa3e9c96d04ea248a3b3c9870ecd1dd62fa886e8edb374c3f84767907637145008dc311a91cae13c828c881b09ec29588db11b2103446e46118f9634d43a144b38c4e16941458745046a1f32257cb67161e187421685990832106c1968135095e39143088e42895f2d9c30e853909661f6c497893108b212f425744b396ce187429c8c970fa623cc25987d08e4709ec13c87d311c6235c69588e08df726cc3fc89b5135e12f46d64631953a291a29ac63108be14d4044808f00e21bec385c58d00451bee04786310a6a117c0448079196201c436881fd0bfb1bec1a084f109ee008c2fe8b6f09b11bee66d84d88da301e423c463180f211ca2edcb150a562c622c6c3a1028215642b8cde3083d156620c841b067a05045aa453580f211742394503954a2ba41448280827f04fc20d44f39ae2343226ecd7d11a10f8e6e4842f098e22c21e1c5410e450ec624f8800810b38ac6574079808202140f5807914b2116c0d6801d032a0644020807102e314446ce83d5092504166e281eb140226542ef408580f229640208071020a05c404282cd058231fc04f80a3144a00740ca8db7133e2cec6ed83b51b390216082817100f2116c52c8041035a008416a8085078609041d843c394b2064422d84d31c3d0ec602081ad03220aa42c584d9098a0ec41c684f309260f441cc83c309ba1cac1f18abd135a2caa26ec8830a0e146c686861d0c36175459b8817163e14ba1e1c8431042261c41d85db07550ec602081ad032a00740388d9c82e301e452c804100e206a40b882c1144905c603c8a59011e06a422d804100e20b545ae829d053214446ce849304b60932082c07914b201040388171076204140d6801d032a3672082c171058201e452c804103fa041426c436f8a260e0427e424391ca1bea082ca590106134426981a900e20414011417180f2116c52c851102e207f4066824109a6087c247417180f2144422d8a59008201c40b881ad003a06540c88c190786124a0b8cc5700f22964288845b08060f8423d80410552162c038808f010606a416a8b5d053a0a642468493098a134c26881c10162295c0ab817102ee10b421c8d9d185e090c2fa836f13322354487891304f22b845778af714c62bb4104853486df34342ed875881d309e446b407981d207ac03c82cd18fe033457184d883ef12a424f89388123009c02a407981d207ac02082a918ae01e411780cd012209041a282bf015602bc103821d0446087c11082f10da206b41b782f118ae220c0fb82690783040c131436f803a0f8447a8e2b0782371459d826309ba1c2c1b785030ffe36a4510838f1355140e56c8a9115de2b045768af515f21024256847f05c90dbe28389bd0a36187431385d50b4a343c1b7870d0eea23ac650892886df0a2c7098bcc83ef2c6458b8adb16062c2c14b847d095a0dba03cc0e903d613640208c5715c6024415f89330c62220c0f58041035a06440d18ae301220afc66d8345098a315c154858b0ae20c0c03c89cb13ae27044bc89d3127a109c28187dc80f3147c2c5807909fe141c686851b085a187430d858d0baa2cdc29781630ab226f468781f70bbe0eac25e838d083227120fbc527084e07dc4b982350ef515665938a7716522b54573806f06c6012405f82170ab115c60f58041035a064462b84c50552162c47a85711c5609fc131870b0c421d9a385c2630e162bda2b8cc570552162c283851b0c3a186c2ea8b370a5e38ac2b88263148626f43108d0f0ed924ce0f5804118ae2b8c04882bf19b60aa42c58631035a137447a8303111d23d61e08c1689bb261c3da84dc8c63336c03886308ae30aa4715870a89bb261c41d857109ba138c47a8a1f071e28a247acdc50a3a309430e84bd0baa28746878a268ecf1e4c3d087550ece32843d847599156) (ReplayFast.packedGroup 6 0x64448c81871c820ec40fb86210d862eec0ef86d283ef08bc67283031091061e38683ef07e61bb2099c08507c2061c6068132830f021403c813305a60b041f0818700e637cc0fb418787c205440a98187076a26fc1788e351a5107de23a88db167602ac05688f50f0504ce3b785f510060f8a082c3911b390216042829d196207dc52c82d3059a236c0ca81ad00320b4446a8b97140204cc27f81050c3a273214ec1f7010a01e4203835f11aa280414e8393077e11cc23c80f91a8904ce27f8815026620cc2148bac880f07dc04288d5059a262450082d305820a74649839306a6107c0a0802308be11d40cb85050a3612cc28a8774853b13fc6e289951b9e30920fbc08503ee32c452c82cd05a6236c0ca81ad00320a74168c3931b390a7628f829d107e21fc45a89ed10d622fc13c83c3085e16842cf85df166e136c5b0429d8a3e13fc61e85070c4e169414e82d1080e09e469a88350e761ce42108c24880f13fc2038c25063225542128944880f130c25e894a86331084214894285a330f430d8b370f6e09e45b887c3085e1f0214ecc3d0c3a13fc28f897f0f7213742ef41f7810a01e40fb82cd06bd07de0fb887f10d609e41e1859f166e23344688d7d18f507de0428c3d0c362cdc0fb8407053a0c64504842d1a1a2dc413c84ff0a3e0b4218cc31912250a7614e808503ee0e4c1df80f901e6324c2798d0b1b02008c257845f0fe913ce4988a08880f0a7404281f707260efc07c80f319260ec43f2842d1412342c011845f125212bc391860683ef30f431385a50c362cdc20381f709fe25fc2864407876214ac3b687e4853b021414e887f07c60e4c4358279078616842cf8599166e0d4c504841f085a04d413784e516c10f8e41f851f13da21ac13c83c30b42167c2ef8b3709b614bc1f18b60878709e4308429d810a0aa428f84ff187a186c59b83c3053a28242168d0d16e213cc71f827907620b464a48963098610a469b429d987a189c2d2861b166e0a7429581f785a215040fb84ff0eca1d8c3ad875d097a101a168cc3d0c4e169430d8b371c7e0b442a0c27910750b4627f82d1105e257c4aa895d080e24da168c2d1085e250a295c4ff07621f9429582790b8a20a42178dbb0ffd0a7661e86230b7a13fc4bf829d0a1b34e426ec4c3097a261214ec3b105390f0e04283539b6e0c661bc8ba685a313fc2618de0853b1fac3f487210fe20e0c18c805116c61b3a042c08511aa0a740428de7078632c452c82a905a2236c0ca81ad00321f2c31a8352878702143e58d47115221fc45f842710d623343ee88d086a722a451089ab071e22d214ec08511aa02146f3883f1a8e0fac2ef863f0c720f0c14e850d083210b426e83528a1b0fac6a3890f11f622d445f82790a19140e13c8d3487d70fac506842913c90fae213842b13ed0f0e68583411226378c47585be82e3279c507842b13f104b603b882a810b04b403c80850c720f0c1ad41338e5a12a44024085810a01e43f1817106b61f8c14e8a010ece1064216813282e30cb404285a30a3902160428cb114b2116c31c82d111b606540d68019032205c21e1ca590c7232c416881ad0032065446d86350f91021609685410786305c09683c307d6316c6c08399010a140c61e861b166e17146ae86308b7f0a7420c864512250fae09683eb0a8310b46868503898a13621f5c3c3182e0f0c4918c9f025a01e46858c5b07d631040f38503073202141318ca28a070f0c4918c9f1a160fac6208195025a01e43dc835f08e21364262860f12321c8a1f5cd0b078604b428183488787141c09680790f920d6c09680790bea16fc1e180ab015a1e0a1e1c3c308f211cc46d845f16760fac0d643c385522d7464c89c2876315041d883c28f93342c32283428e4709ec13c87ce8c8309e4137452b8c821f82281cde306f21ff471f832d1012181c391852b1c56140a303c5c51086181c3e448098a3a189c2d28179137e0a3408187228ffb2414404477591021bee3ba886c8c6309e43fe4349867a117462a412d91d601e41a4812d1962296415f82d111b606540d680190df60d6a096c34900f20d6c09686310a36147428489d509521eba318c12d065a168e30e8539051f21b446788d30f9a11640ef8c3e825b168c1a4822f00f230f431385a5051e05e4318812c8ffb1d1c24f88e08c6326f461e86270b4a18742ea835f055205540758d511c5e0a2a096c079069223cc68588eb068608bc2d18c3d0c4e169414781790c62236c3fe812c9267098408182688c6301dc620814102a104b60aa815118de347c52f812d0c611dd613a88568b470d2403c85a306b6296465882d1035a00640ca88db057e23ac37dc3430c6b0e646ce45a38b46268c49a8b331326109c29286fa8b470d2403c835b11e61ff447a85a301a606246c0893114be04c4318cb1b163a14ac57b45a39a1623cc1a487fd18b601dc61e861d0baa01e40aa815106be03ac06d8d1f055231045a685a3137a354443b45a394be38ac318434991d623d411784ff00f218e44898775053a0d240bc863514020a3c2d185a50c3e30b428d89e71b4118d65e48c3c869305440aa80db01d62cec20c842d0c6a0d243f1c88f095212743d746358a3e30f42838e3f1a1a186c4de8b3716c209e44a487e312c6130c31a47758c7223ac48988f500f2262461e86250bee)) (q (ReplayFast.packedGroup 6 0xcbc25d82c30a4613fc316860513f6195a161c40500ee108c21086a30d620b0c3e447dd8d02356434646978d2e1a7c6ac86948cd31adc334466d8cf21f7433647e196622d7c59747dd894a1932351c4210d451f4e16683428d0f1a1c341832f0d211f3e29185250d0d1f2633484250cc91f1e1638d3086b301dc03882c506b11ed62808cc483b7074c0ed81d9154d1e0e2a88b9d0a191dd627a8b208edb292c52442298b7608a23b3c2cd19fa31123b2cda5089d0c961ec83248ebb231c3a181a50f951d6e39d88b9034a1f0a2f1c5e30afd16a62d985a88b2302ec286834b0b21101e060840686a7142c1a94759938e34fc4dd470994160fcc384474d87ca0fb4389472d84ea2cbc14581dd1ae51c962928b4689d713ac69d472180262f4237cc6f9188d0bbe17780228e1b0e6429a44958e1a1254527470d8e1a073c0e58ab08e1b2aac0ea8abe8e171f1c43381df1195060e22381828dfb35e41f48da48df301141dc40df84fa091413640db81b6037c20d46d395da120456046d1935e24bc13e88f08d9f00ac14a834d19d2158e05a80568453056c062856283d308a40f446c3965e09d45b541c98d862ad457281c9159d1b0e36181d7039a2aea361caaf03a22aa212bc0391b61071e0e381c304ae066a322c377082a335a170c29706d60b82321c02500a918e619684188c6300443184635848a09ba318c01f05ad188e2d885568c2300e423981b0844b03145ec4199833208940e0460781b22eac08545fd8da236f22f3ca2b14220f9451d45bf85fa2fe211dc29b1bc502fe05f823b00ad168e2d187248b7b0d8c1c345a39026127c25284a9101e20343fd849385d6144422d8cb114b20b2c5c884928b3f1184176849288db140464284e109be11b2296c509098e14b2152c4f70836107c1528de286770ddc19d4567872e0ee22aec0470259120e241847f16091506024855c8a63066c0e2452b86e20bda286c36b052e0b7a282c44502ba2f92279c0270acd136e1d482b2896709146614251848a09d412844b1858e32c2257c33503d1122e1b28ce086bb023c1ae4477897212c2227c4b9196d10360bb8b4e817302e467c42a38546346a203c30b005601521f5c03916d90f8e2808c9c8787113c6308b608783109430a43b1806e01821cdc04505a90d4e6188518869310bc306434380e201dc1ae42ef8702190a168c2ef057f134468c429d9b8222b2126c45d058211ca0fcc0a7004507c624584fc834318746848898828305dc14140858a26124a03cc1410401014e0428079034207c40d4805303ee06ac46c41a1810a014c0fb807905820594169802301e606820fbcdbf031f03d4643416588be06a423a407b976605042474053810a01e40298a5908b606a403d820102822ecc70f414189a607a203dc053196201ec15f8a59010a01e41ad814101de05940568d1c828329640d481ab00ee0ec203dc0531962021452c81ab05aa0a640d4807903ee080426b8ba880a7021403c805300f60a7407781a9137e05040b2c1a9035634740b58e3119de04b415f8923068501ee0298269010a01e414e81a901de26fc03d8141840207a40508d4e8243059459d407b810a06ac03281eb00f207e464084d7069201ea077c15502a2036c637407b880601ec1f386f911ee29d203dcadb16162b2c5428a69163208440c784ad00f5014e03c808500a60a740d481ab0242080403a81e9015e09341ae847308ba3554011814101de054a126c08500f204841008053053a06a403a81ab057e008c07781a181c2054a090c05300f2021414e8b4d024207ac7188c5b0341014e03c808500a60814100819303ed014e090808503d601e41268479035606a45a68c8108e61174086810306060fac0298530849b048404281eb00f20b440d58b4d05aa0a640d0c10d078225bc1cd405384c609fc46b805282df1f4c4da4121810a01e416881ab03520484100807502de11cc22e83b082df06841688085035201e4090820100ea06ac15f83b08243068403c835f00f202140d082d1035206ac15f82a919022d3411e810d03d60f04718807718b60e6c47b8353024204d40b7810300a609340a08022849b23dc6e6851b0c3a36042f387b50e9a09e420641f7978e07a411484d8834301e4042829d035206ac08681eb034211cc22e824d04022d3464083c1020609fc02981f706071adc38541f78bea07dc181886e849b01d45e380230b1a17f20d0c079010a0a740d481ab021a07ac5ae82d5053206841008b4d07820e6c47b8353020609341e78c0e83432f1c0d084d8876303fc0114353969a320458b8a691c5a074c565430384f609e4422405380a62bda168c08500f20a7671d810480a729f45608a6303a6014a0fbc9870eb2187428d851d1b3e14243da8dd7137907c6101820508ee08f422f81e8832b14546f741058406081411e81e8810b021465881f714b2011c46d81ad032a00640824133956a2a1c0f88adc810b04cc04283e1030e07de4418084830f0b346064133810a04cc4c388d50dfa2302099c08507c204cc0c38c5d1105061e099808507c2061c43f888319260e4c16082d3144a117c4358279078611d41a9859f032e282459b8505085a2d820c3c133010a220c649839305820b4c1a98a09083e10b440b8135030e0f846f9418787c2314407a806504d2141c23a8195035a) (q (ReplayFast.packedGroup 6 0xc5400247fd96622ce46ae46638cc6018a3d2c745034a1f323aac03b05b5120e58e8483159d1d3e03682090a6d1d2e3a7875507ca1d2a2cbc7fd02ca32aa138c1dd04e10fc613a85970f49045e1f88116900703a449f43ad87ca0eb2146c27905190f9e1f08c4707cd0a361468bb516cd1ff63fe84728ed71dac25284a912e91dae3b587708ffb30d40d584788fe305946f547a584ea18d23a0c94107ca251210bc965048e2692109c21704262ae2326c2790c7509ee13d864c8e1313d427d84ae81ef13e427a84fb066a01ea078c0f101ee008a275c15909d51b9e25f87fc848f05f4123430d80560c322f4c0c50bd116362138d94803b00742c641cf839e31f20ecc31503b11a0e1b286828ce7144438445538256154a32bc07117c1190e05a86428c0f046c3034563804a158a2cfc5110b3d19061fd8c4c828705b40a1458d80221632307c24913dd161e25187a48ac3010c5b644eb816e06020d9c043004631bc0d982c10acd10c6020829b06aa0b5a0ecc02903b2195a1a9c4150ac10d2607c80f306ad085621482b107ca13aa0bdc8bd10fa2344469817b042a35944298869048e040c37342478e562ed43ee4215917a234c404842f11660e644688813042a0f841f783e51116229c6bd88cb0f8e125c462421591a621f45df887d11a208540bd8cca842b23440bd887d117a0fcc373810310a6355c1a9417b91a2203c40188d311a2203c3a08cb30c3a16644098d33117a1fc445384270692231443e817b02fe19cc218842f11660e6420d83e310d204d413c8641189e183c12382150b0d1d061a4874111891fc643e88bd02fa35d21a4c80f1056232c414861b166e22f443e817d0dce2d8c453880d0fe217542cc88d310260e3408188531aae0d2440a88b2871b0e3427b8c5e905722f443e817d0dce2d8c453880d0fe217544078cb10a22204c02982a905d60ffc1d5838d07bd1fc640788d10c3a1fc2407c87d117a05f4373880f11a120a646885090a350b36166824d08e613dc22f83bf186e35a240ac41b096621a23a0c74111a1204e216880990121b9c4688803117a203e1f28e0a901b22f42138e0a900721f440188d2901321f445e88d311a20fcc401cbbf0c751ffe28882eb1ac11ff62158d8e8ff70bac288839107bd1fe627f8d428fe330f446947e9897213043fb458780da161a3f3c0d91c391f9613f8af28fc7142c3edc4ff175d188e01882b30c4601f2220c2791be230f431d862708821f6a3eec3f318791f6e2d2872a8fb303e41db8db886ff0dfc45845dd89f2092c1248dea81330b1423c409587ee17742d385b30af60b7c04c809503011f4613a827d12f50c36186850517361a122bcc111044a15e45d244e78c2a139c235477b86f233623b6c3e518551d3601c8064881712fc25c89ea8397102c56b8ab7039629e2205c40b14b60764556472385623442167c2cf077d1c2623082ed091909ae57b8add04d62a4a383c74d0e111bd61fe8c4681bf077c06f46338c660a2a368c2a919dd1ac67078a308d530af41df46a389f213c4130416386ce058c0dd422d845a31e22e1c321144915d61aa8dae8aa700dc605433186ce02ec1a58409027615d42b985c30aa60cc4003807c8d3f0314604469d808204b2331c0a1038116060c88662886b111c21a454b80560c2c32b41e3895a078a0d3c3010cad06360e5818d0052195c0d385810a951a6601d805e83e3121c0f846978ba6195234acbd50ca919d60ae86748d272e74348c5cd0c551a361c2834514de1a2620284328d0b02f408a80548d070bd45fb46818182150233fc0d317cd0bde1b285cd173a0bda33ac367169519b60ad820d037519a603682130a6d198e14f8c6882d305a468e46578182015a32ac0c707150dce1b982e283c708540f14651863a2e0a002c06f06c600121f3c3e70dea37441fa83ef0e0d193e368896b04ea2482326c91f135209d44b3427b84f623bc13e892c84f709ec13c88de88731b4413d827911c1090e12187d10fb609f43fc42438e461f6413a87e682df090c0b743c3887209e41e1827b1c5110e647483e511da09f4495413f887204fa310c443004e0d9c2f146058042067423a82da857f0ba415f45e986ca113417e838a8b7b0de419e433f816a1aa2199c3470b7a12b42e5833f066516f61a385bc8bcb1de41f2877a8bc70304600449d8afa341224ac589070d108e0e68ab5159e072c53541cd8846074c0e68a4c88472aa40ec8a54881f188471b440b839a074c52843c384f209ec46e42c384fa0f0a0edc43b0d6e02c20ebc49503ae076c3b640e984f603a211cc91112a609d44c941d7892a075c0ec81cd14a504de32686790cda108c33484a9026e1a44340868d0fba32c434182c70d260cbc34285e90d1104de33c84a90cda04dc33a84bb0cca0d6433141378cea029c05282830cfe321c334867909520b0c29184ff0c5a2d5c2f285df0c7e108c336810d0a0e103c09b8239071e127434b832f08161a7224ec6790cd212a4161852309fe177c31f807704f21c945b881d108122bbc5698255191108e629184ff0bbe18fc30e85a10c0a09e4392872b187a2dc411c844507ee178c0c0440f881e1274302c69f0d2a12c434c449d80ee01cc13c8c4f0a5e12b454a440f967a103c34b8279189e12b429744238cf2127c33686550cd2127432783590ca2) (ReplayFast.packedGroup 6 0x1e243cb879f1b661e4210fc1c3043e07fa008c01105a61b2c126813708e613dc278880281df03cc1df40858d46021409b86c701de0b1c621824d09ee13c43b783be81df021435180ef0646073408186c5026e041c2cb8d330e0e28046e78a22839b073433184270852127c3c241cd8b020734215849f13e51cfe519849f0f451c1e41a8df08d8f02143518107026e11e471d8caa8d8b1c1c24f86c70b020fcc36246c787ca1b1a38cc17b097622422c0ca0b093e1e321f5ca19093e1e52191c0850d4632c452c81370bba16020dfc51309a606fc2474257905e0f9444c41fd897605ea077c0ef058a026409b81fd06562e7c1af41fd8aaa117427884f7020e0f341f58d4a81df155427884f7058a02646ac81370bba0ffc195832300f203bc12b835f03fa13641be88b08d9704dc23c847505a630d2364ca691516043c54f40f188be03c20e3c21f038d1a8e02980848b03116c2898137191a33cc2c088288c1712ec197860a8cc7109c21489e08c9b1b8c1238864877b0ae45124085877a1cf4042849f11850ef604285e4842f198c32683bd0d46127c10b46a38ec2091c3b845e7877a141c351849f134a25942f38c2317791a8e28387610ee21e3c5de83e51845198e24b84a51bfe1d8c36582470ee5161e1f285870bcd195e24b84a51bfe0f943c84587893e1e3a243c4870b0d0ef61de879c8c9b1b2424f87188bcb125c252873e8b0f1ea424f8a3c890f125c25287ae877b127c51542739bfe22e209fc399027d07c62c386630b0e1e9c3be41cd884e10ac3c341bd820e008a0a0c3fb0ff504861c984fc810b02140a08120806f0b24195803707790506081839107f635ec0de84d3028106f61c883fb107e35ea0cac22f09110216081808481df048c13040898f2a129450b4085810a096c09082eb010a022428980ef091a0f4c0f840ef811203bc090408581120484175808501df0bac09b810707962d4c1ab4089824204dc0838195057e13444df84d908c60d5c475808901de04120cac1cd04b607340de812104e6121c0ca83c503e10656175813716a60652139c1cd037a06fc09082eb020e04dc3398023021202c402d84d9064e19fc32b8e2502a9073609082eb020e1dd40428d5b07c209a428981370922021413084c509a60d5c1398c070b8a016c1938047039a1d122edc777094a26a21ddc4f706920eea244c1ff101e0802090c5db07220484244825b03e112262ed8121098a12243bf810304d2171413983910a2604dc2cf82610d461dd41e6882a8243040c2ed8121079620fa090c5db0ce617940de8391026e041c0118c3701f20efc020812102aa28244df833c8bcb179408387588bb7176c21684890ed61dfc32687dc8bb7176c26284890efe1dac2e282790fb9176e71585da8c67361c0bd45db820612243b582690efe30f42ed86270b4a18ca2f2c3cd092112261f085e5091220fc2698103028320ec13481409077121c084825b12322e820a0c141107520fe41f81bd0ce60e4409b81070df31be4011483f87b21242244c5e507220f84289813707be041c17684890eb21214415c6f906dd1226289825b091213f23acc391026e387c37c83568bcb20ac3ac84a50bc920ee289826107b21dd2415c4a909460fa43c7482989ee0f5404248038ac20efa3eec85b09462192174c4d105d212423bfc88f094623223bcc2b90045149629283e28edf03cc2b04635837a0212177c0f305dd14fe26285c48967147c5bb43f18a3e148451f427d911a03a642480e9111e216c1f8897316c61bb41f987dd18c6186c217827d12e10fc65b186db048e221a074c8490a1603a4447885b0c6a0fc43b7897318c6146c216842f0c3a25c42cc84b318650fc63bf89b90a7e0fc459284a50ef10fc62168445085e0fc44db87ad826a30ca3bfc53f07ca221a31ac9bb0efe14fe122853e8c1b023c0a8427d84fa2cdc5ab860d085a1eb431a47d1885e339a3d6c1351a4503a607488e701d21f4449240e9900609d407488fc8f4f127c4e7434d82fa35320a9c153069a0d2c1a38a7e869b2bec1a78a8082a72a0c584834d15f9048609081528f030aa46254601967e05ea2fec8e30bf90ac621582b1042a138427186011a211b9e3738d3a8eff34fc4e34663894a125c3bf46118a4a148449d4121824205522afc523168514d615e83b8894f06f4701429385260aca250c36505bd0f0629183c0842b12fc10a449b876e389224cc0451bd9100620084991476129c4e944998942126c4e844018f021e9c24c87ac844f089c384422b8802313207ec45f032211d2072c34b0c2501e601c819101ca018c331874d013a02845c280790c220a6407e802280f300e40c880e500c602845c2822b169a06b42c58078845700e4072806301422e140c8822b0cc5104620883770a690e5e1b1834b070a162403f42ef872e0efa0cac19505dd039607281910c2206442af439f89fa0e841cf80228c2300e40d8845b0c21205670885ca8abf345c209c96909b108ae0c884130361039601c81910362157c0728039013a017c1158103170d039615d855f04562e1c0c88969090e00e465580e506dd157e01c8191102a157c0e180a7036211c4719481583222c8c18e8039036211c468c481386d20e2a2afc8130072157a409c413063a32c2407c03f0361203603a8d2e901301ac538400583a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1404273425186c60cca11fc01f054508f6213876c847300ec2e14219818619b210bc15d0d3d078e0ae84348027004c30241e186ca16fa0c1c15d0305074608984f2839b1f4c16641c18d9a33d436b4199979e385c1ae418b95fe2c1417a8b1082ff1bf427182ae82e300146e285f51b8505ae0f4849082af13fc22b8c73074a13ba09ec6b70d4504060f6847681d31d4459a89e281bf28744a9899319ea208206ac0df1325022642783e510990046175816508b6377c3a8400581d200140088089042e121a056c2c708f1022604280e904860016002808901d2358c080800501d202246b1808f068a021413f84a503d60bcc1318af114fa02ec04085570ba60e1c1b282eb15d9001604481eb01d20bcc042813704c600140b8859702ca007c0e2801d0682035405780ad06c20a1409e8157176e07345788aef14fa0d2c05d8815070d055e04280af015a0a14233847908720aa40428dcd0a3618742ea81570792078411c849f0f35055e1798af315e22b045598321031a298a09ec089000a05c407481370b2e007c00e808501aa02bc056828502ca37340e2826309b205fc262837d06461b4c26183c3057503560428089000a05c407481370b2e007c00e834102ca071406a826304fe062c11e8be309ae10e40ab813d04a206645db815102d607040e6c3c903c2127c3a241c195e22bbc57a8a91066229f20ccc089010a00146e6851b0c3a17540e6827f01d204dc0b88597003e00740b281c504c611e415483210636108c400832301d61b4c1d783c90471062e04480e9010a373409b859702ca071413184d9098a05fc21c84c282ff021413f849f03c22b040e88ae082e30014080c101045e121c2f285e68203136413984c504f6121a002c085011203a4002816502022ec43a8410181d202240b2808509b2134c1744005811203a409b800509a205c411f8be302fe0404383417f82e208bc00284c5094a1714314853b0bb505c600284d3098a022423d808504c607ac07483eb02e2129413f8ae1158217140e886290bb61ac42db817f0f6505c60cc81c1032207fa002c089010a098c07484d9047a0fac15f808909b211ec0748085026e2f8c0ab818b09220dd4252827f02e22bc45778ac115f20c7c10c8a63018200120c5c4d9011208f423d81eb010a06640e0802103160cf4252827f15e22bbc57c8ad906d2078a261c51b0c362cdc3638744887303fc36243eb87c2021426142e983821d4215fc2e90382118c15f427b84f617121e4c08503c2127c3a4425184fe2b2c5798b1908fe078621c864e82e3021425287e481df266c213898c811303a41e4801103c2161c50081711a66022404282bb1061004609b8c43058e004427b80ef186907860f0808904a107862c38089039a0782128c25107d6127c2d14251810a094424f874a8b0f0f24074843f8132022c6a285548793022424383c90112085e5b18216879302241e4848684f7021413d849708710f2628f808501123734139876104fe10fc1e44511810a247c24b892089bb148470a83e5146d12a650c83e514650fae6c288a484a3245c1f2890c83c302240428df109ba12a40f0849f04a2240a0f0c4ff03c21d243a98b790e3d0aee39f83e507d509ce32b858704e5022604280e90112090e5b180fd8a220bac1fd83910fce381a044c08901d232c415d8d59048604dc2fa801d01fa32aa224cde9114210ac44a40898112090c0d7808504c609fc2528af1156611243ad453f8a7e240421589088a7f10a421388fe8113090c04484a501d20214175853f0c7502263588427011118ee6c48d18887f02140d7826315e22acc3ad8427087e18ec0444629810a1c72249c91b07ca2442121c0e90926090a07ec0fd0ea1090e12188111a6603a4042872907c2130e7028ddd0eaa00843398d990b3d0f2651187630ead090e04280e91ab212941e484c30bb6090c35844c3810a03a46ac8d330c521d5c3ac876307ca1c9c25e84c114590f2627f83c90e7a1d1c5f584e50985090e04483e50485168e2d187368ec712a43b18df081bf037c3f644a99662189c2d287fd1b06384a121c50b1a66288c598861d0c362cdc121822f09b213146ae84a907c612e442042439662189c2d2861d1a66384c14584a907c6090a3b1c7630faa12e43eb4763897a130448e40df924e037c4c74629894a1d8c6f88629098a0f8421687fe8eaf1fa43f989a6894b021413d8761094a176c2db82750ead1da602180228ec713fc2838b770ec302143a484a504f516de3b484a512cd130e2db808507921cf426184bd0ec2288c252874a8e4f1c9c252882c8e8f02143a384a511bd1d8648f891507ca37c23acc81d103612f450947518a22329239ec0850faa129438f4729810a37c4511850b0e3b1d5c252891e8e0f0f841758e1a8b6f147c2908d5f07e1130e0428e0112150f26042891d094a1d4a128c4c3097620e20f0c7ab0ea21ca43b184a30ee505fe59886270b4a186c2c9850b04ea1f846a68251051607842db817f16b50c1e1e48a67060e2c02365c95b0852251a297c5070a5d0eae27483aa8d8f1d2429746a387322dfa074c05301d1168e0bd871d0e8a1cbc650873a895326a451f883712ce128e0ef87e081d3021407484a909461cf210fcc83043d137626e85a309761fda331ccab196118e64fd8581885a18e2191c7af0f56) (ReplayFast.packedGroup 6 0x33dc69a43318e420a7c23241a78052069a0b5cbb302d5005600a802100ee0e7c0da432f8d56196c32c43078a3e1372180c3ed0e2d0bbe1e383751411094e12987b084eb09d452a42cd8d02150405a8a82857f0afc23f8481160d0afe562847d15a10aee5888aff069e2a1a13acac506022b2205bc0b7171109ce1838a6b16220c0458242538f160cbc3cc423d986a1fd207ec39301fa0a6c20f421598ce0d5c1b740d58a12141c25440898a4e27ec2c08d92802305ec04480d500222d8c0c6c3871099055e15f844e8113022413a815681130bbc06a808901aa148400284ff0a3a18742ef84b910a1055e06a8011031a0354177821502ae12ec06a80050ff2124a10ac00501aa14846e184bb109506365b1853e82af23fc1f2890081d7146430e861f0bf609ca06ac17b057609d406a40df8b16295206ac0eb0c66004406a80eb16c6142c00285190c3a166429087e301be08f40ab895b19ea20b20abc50b000a094c10a40df80222d8c06a80eb0a16001428c861d0b320ebc22580de81d70aec06a80050022142c0478b6302ae142c28c861b166e228c45c886511920f9407587e1095635720abc4b90a32187429c85fb01df115c63982bf14c1035615d8275031a1d5c290850b002200145b1851906621f6c30e861b01de055c06a418d831a059c15d427584ea014a0c6c2bb002200142858b63059a146430e83611336265c4c6838f03190d862fd86d1089d0b3664d850b027e16745f18c590346146430e85fb14c221e215dc361074a142c008800516c60df428c861d0b320aec1d782cd074e202a1d7c81919ea253a15dc50b0a3218742cc83e50576201c1d3ccf50e810d860088b63074a00141d383af06c20b3444a43618a16001428c861f09fe277425d83c106c2281a1d7c00500220e945b183e511220aee29084bb05750e9e29083a713e20eba1d3c52107ca0f0a1bec3a500222d8c28580050a4214641be861d07ca392c1d343a5802200141e483a500a50f260088b63000a0f2416683eb0972225a1f5c521075d0b3629082cc879314841e1c9df075f11243f143a789fe177c11e842b13010e961ff8e3886fb14844c5897d097610a43ed4361803a1adc181c59700a50bbe5b1801084a7148425c825318e50ba664987c8859b12ec21587e2850b1efc21387c284eb155404c845f0116059c0d64253874e1f6a10ac50b000a146430e85390c36148422482cd0382091425181570f7d070642f842710c50636047828481fb0e4c2b88d22802305ec0c686d500220fb407e818d109903f6008818d07ea03f43e3884881fb00440c683f507e6245447c84b901fa34c46608916831b00440c681c103cf1b7c1f286e08383001428585190c3a17ec1f086e107de0e4436d83b9058e0aa422786e2831b00140c6801107da070442f850b0a32186c2c9824504ea094a0e0c01103820fcc1fa87c7110d0706008800507e6142c28c861d0bf60f841c883b90552113c45c418d802200140c681c10dde0f9437841c18a161bc41f786ed0f8e34c46d386f2831b00441f9887681d708f42748284802305ec00880eb0da9059e6b1805281d70044075884f10ae091c42240eb8022211a009c06719ba32ec6fd4011800a142c28b861d0b3203ac133801105d2063446d83af03820bbc637801308061d3436481670215004e0f3800515ba08546588d590ea2004c07442ef84ce014c0f3800509622b7410acb23194e1c2a0c6c0eb04ce0bbc0c68267000a08520c6ca59000a11d423c809909ee13c422f845d059614c4181818d097a05c21a6c0f901e630d2177c0eb015a014a174c011000a099c17481e710b21ee40ef8adc85d3004407582e900a611d423c809908be1174165837d060605c2174c01101d60ba43b38c4501f203cc3e98c3485d30014290837d1b860d844bf4011800a03ac1338c8705d20e941778215075e00445918ca710ce1b941a688ba875f1cbc360834d0e750e960758c8705d2001413382ef042a03ac133801116461cc4653887a864703642fe42ef80a629640f5818d02ca0712174c053015a165c163816503560bba0c6c46705e62c5c23c8ab5159e2f6c535818d162108562018b16822f33bc0968e3081d703ac10a88c90c9a22e2075c0050a16145c30e85fb14c212e410a852101d6045c6e18323084e1d6a08bc21501d6001428585170c3a14e416686270b4a17ec53081a30b321cb442f86e710b903ae002850b0a2e18742fd844f0552085429c83911a620efc17480eb059a0e941d781170dba32d436d41178c4a14f40be81171aca223a1d7c887196a22521d2c735196a1cca10ac00510f2142c28b861d0bf60e9429c84b908ae298422781a30552066422782a90a160ebc698887710e2085443943af9c3221c21d2c87914c21cc40d287b8870f109c427437d897a12ec3f54361803a0cce09f810a8663091442c40d58b320352191c0050a16145c30e85990f7e33d442f42e9800a142c28b861d0b320ba43e28cf510c90ba6002850b0a2e18742cc852109721f8c0e082e90f8633d443142e9800a333422586fa859b12e461c84570eca0afe0d182a903310aee21487e285630f9415841f183e21002063c0c71025078e1b381e28027064400941e1818a07820c1c0c503050abe23184a6803b007c00e42a3872a1aa2142c42716e509ee1d987d884e7)) (q (ReplayFast.packedGroup 6 0x2e467f8aa91512036c0c98768838303745638ac906ce076455d80d303810766150829d041e06f456885cd0b7a151c1a285630462184a0e0c0dd158e025c5648367053a02cc0e085430a9a17ac2e9868c83832a64012829d038103765648367053a0a2c2e685cb0a8e153c06e8abb019a034c0688a7b1532295401281c18d0a077a06ec29d15920834107820915822b4455c81d914f60d2c05c8aa903262394561804705ce295406780dd03822a6206ec0a3013a0a6418e802305e22d6424280dc85cf073c2b141d995722b240648a55159e076455481fb16910a2e14e8ac901660e141a58a7b019a195455d41c995922b341b3805b14f6032406581bd14aa2a64564829d0166072408a81df879a2b2a0e4c0490b9a17242a38217000601520dec29d159202cc1c5405b95922b341b3829d0166028c050809d00b62a64067867f14aa2aec01281bd0d2a015a0dec1df14a9026e52a802515762b241b3829d01420d2c18385c103d607bc52e805d984e2ae202dcacd02ba01a45648367053a02cc02d81bb013617242028385068a0d2c145405b853a02740248a5501a21a8418f805d00b62b2c32586530222072417383dd07aa2a240cb81bd0c0d0a76564829d15960bb61888ace853b0f34142428b94de2b1a142cac9158a0bfc567425b861e2b3a11ac3d9158907d66148ab883cf126c17d41df839e2aea0e0ccff1511069654c8a55021e2d44544418d8b92349209fc18d0382096c09f817b03be1b0c11a818d049e004423b418d831a112409f81eb03ea021421581e705da0a1423b81a503be11f20fac1f507d90a1621f805283eb107c5b3861b0c4e070412d8b370b4a09e42978d831779079e17682790801069609f852708020c9c0d281f4827f112420f8285053a023c0b382ef0022326c0f3828b034631641f1835b066e04fc5f141e78206079a145c5270c0109c65b3828d04f2187431381790b321694306827105150a760b3829d117109c6117813504e232b214ec42705390c9e50a8427145d0bbe002841e85db2544213896085cb3564029429d82ce228a130c5270c7214b212dc873084e21da120c3810c6d08e627187d083ef00440b741ed804e178a0eac415067506a61fa81e70b2a223a0c7c39f110505ae00287f881fb001469e40f79a920d046a480f70b7a136207bc0fd01ee347c6a480771246045c475833c822f06ac0d4802281fb11d46a4845f01ee105c68f805308f20b2c2ac40f7854a35242398077067a02bc051837701fa106c62a83a10fe20902073c4fd032e039c2ae40eb86ea0c9a05fc0d9053e158200ac0050022144c5b1801480cb011c0208104802b045c03280bf0552005470480eb080a004428e861d0bf6113c13484670722381c623860f05de042423d816b160a12241728d1d161a10c40aa40eb8a3a18742fd844f0c4a17dc14e80eb097e102c4c289f50e06280c0be8450817f005467d406588ce045c408801500ca02fc233817b0a4203dc214875a81ef03ac1d28dc2817f368c3de406588ce06bc1348ab4802b03d407980f9002200541da826900ca183c0968011017e03dc13040bf94ea05ea032c0f508ce004400a83b504d203e41db84d30c1e135c25781b100ca2ad456e8ae5162e29ac0f6820903aa00a405f83f50d81019607a80f900be019404e8238802b30340c783b30022005407c80f30c1e19cc01140158022045c26881f708c20bb4153801504b6167a0fbc3b301ea321c07c834906dd045e08b8393192630dc00881f706de0ce430b41f7822e324c0088393186e041c1ab4117822e13dc0fb83bb06920efc15483e10bfe113c0bd4117992a0e4461b84670022183c1e483e109fa092c08b851d0c3a17ec0bd863314c20ebc23684210eb5127e00285070fb50b161628052875710941d5449987a60f6c0cb449386c60d1c31741f5846a07d2248c049009a29921b8cac506e22b32140c08505010b0661d8bc1040109360838caa84570b1c1608472836711740de40ad815a0e4432083fb11b6065c0d940f1988608ac12680f0890f0b14163844888ff018c211447d9436109c51a44778f42109c3c9446d8e7206943e0444b9bfa1b3221cccd106810ef61fd82c9077910d607c8499077d0b2607c82c9077d10ae51c8427143d107e45f8427115110064c8842713410e7e1cf83f31b8d0fb6460842711550fae2d4829284c32fcc5d98260877b0ef42b343e39b1a227c450430186021c3a1e4c39514490f1e1e1856083cf079c1f683f311410f0e0108d5287831c84318869c81d713fc07584e109be323a1d7c5d90f4a11b20fec1fd112d0ac646088ab056222721cac3950a690eae290860a84f703cc13d43a7818a19d2128c29504a108e615c8238874b0f843c04397810a2d9c30e851f07c50df65a0817a845308a416f42ab9c1a18aa12bc42b07d20aac12b40d594b2014c06a8c910343165c083801081ab014c3e380d508f105c60838c3481ab014c16582a9000a11d471d84f909e206842fa80d502e1068600e86b706f905c628e81a102e10e1e6998dc2860f02ec1cb425789fe095c30e851709be375212bc5d5070d035606a8257060e1f6a1a6c0af16e90b0627b834d077d08f616982c104790e7e5b18dcb0dc10e1e1d585de86030f94180419d833a30d405381c286fb30d41cf43618032006c23241f583ea) (q (ReplayFast.packedGroup 6 0x8204bc0cf01a6000c5668145151e05842078009013e02840518c1f14f601a40678a55004a034c55d8ac900062b341b3829d059a08341048ac1044e2ae202dc4051592000c566805b0886036c565805d879a2b1202dc05d1532034c06780b714f6000c56680b9012e016c04d8ac50043008456340b981662b2414e8003159a0d9c21985ef0b9e0e2a02ecac900062b341b380090166027c22380b900ba2b0205cc003159a2b2422380b714f602e40c182891576034452a850515960f340d38ac48173000c5668ac9053a0aaa05bcac900062b341b380090166027c06680cb15762a64223815d00ba2b0414481830aee17ac219405d81c6057412c810b086604342f9857f0301000e564805d1586000c05b8a55080e150c2d98683046902de11a805d1586032453d803115920d3c34185b50a9e07d2001c10d00ba2b0c0048ac907b22b141b280e307962ffc56582591a2a2b040018a7a80bb2b2402e83650469017602e800904b20a1a02ec00909f213d427d829d1592028c050809d1582000c53d805d1532033c63b8a55157608341e58acb016e057c54783d9158a02e432185430b6612842868291158e07540738345010d02e60898145151102de52a8025157601a414e80b3039e150202ecac100ba295401d80b707962b2a05bc05d14aa034455d8289041a056c0018a7b00d2002414e8ac9013e027422680b7021a044454483d916a22b141c0804d052208a205bc0690d3602da02ec15b000629ec14e8ac9004a0f2c565844d00531a142a4857d17c9000e14e8ac90166032406680cb14aa2aec54c828902b60f2c565802900060632014c44d022a061434240099592002402e8a7b037a2b0c014836906ca0d8c5688ac5158e0f441eb8355199100a602e8a7b03822b2c05c8a5501962a6408a8ac9089a178c0de8ac301722954004809d004e00a45448aa907b60f4c05f418d809208640c641bd83822b2c05c8a5500ba29ec0658a99022a00241ec81bc80bb07045658009159207cc561805d1a2a08d202ec1e3013a028c00480a103922a6463b8abb0172295414e805c83e7078c04e80a3001202840e48a9918ee2aec05c8a55053a07cc02ec05d067d07ce0f1809d0146002405081c9153231dc05c8a5503822b2c5648113151203641ed83d907a60a7c2b080871589078e0048ac9068a078a0e4c0b914aa00940e08acb00120a74564844d0d0a04542a285490a9e15f42758a8f04622b0c0f9834506960722118c0b914aa07045658025053a1a142a281fb8a9e239456440b981722b141ec80088173032453d81c11596002456480b9158607ec1a2834b04762b1a0fdcac906ca033c54c81c115960a740f085cd0b962e742a78bc503eb032453d81f3816601f205cc0cf1532032453d8ac9069e0bdc0f0408795762aa40438bc30171078e1a58ac7069e08ec56141d9951e07263228ac683830f2c00441bd81922954562829d016600ac02a8543159216cc34140099592028c04f80a1159a0d9c00484471532033c60f80d314aa29ec55d81bd053a2b240598c6b05cd06f600480db158a027c05080a315922b342238a99183e29ec1a2834b06ea2b1a06dc09f0142028c5648acd088e2a6460f8a7b01b62b1c0e0809f0142028c56484471532307c53d80d31576017404f80a101462b242238a99183e29ec0678a5506ce0a7405984950c25036e56484471532034c55d809f0142028c60f8a7b019e295414e80db0f06039206dc0a100bb07ac0f981ef00ba2aa2004cacd01b62b140048a7b037a2a6406780d30042026c5634021819e295401280d3157600845648367053a02cc0e083850b82172c52e854f0c2607ac0f781f483832b240518345069e36d456141bd80d20134564829d074e00845648367053a069c52a80d11576082455c81bd0b9a172c5ce854f0382143456341c1959202cc05081c101722aa461381eb010107061a2834f0b7a0a6c56141a782ba2b241b3829d0166028c0d385cd0bda0e141a2834b069e2b1c561868919ad069e012829d15922e742a386430d0a04340878acb1512036434180dd89362b0a010cad100422aec0698a99009a0a7456480dd0c5617342e481a70bd613340f141a7853a2e741b940dd953201a4564829d074d0086034804d15920d9c14e80b30146027c117820f018e0e9c2e685cb0b922a642a3854f02c62024067808715822a3c52a809b004a190c56380e100fa04341a2834f02162b0c12f870d032e1572004c0db158a2b340048acd158e0a5c0658a9902ba033455d804d15920d9c14e80b300422ae4689874e80432b1c06680c915920284010808703f6309a043ca5514ba069c5544021852e2b241b3829d183500260668abb15920d9c14e80b30012150c2a685b30ba600841c280c705220d142de8ad080132b241b3829d016600241c54021853a2b241b382de8013032c54c804d15920d9c14e85cd0b922e740108009042d00860668abb0146083c1048ad11572021c19e802103d1021e0668abb04122ae41078ad1019229540438ac881b72b2456683670392037456382a101b629ec06480cd14aa2aec1078209037a2b4455c85cd0b7a151c043c08706aa30a45618a5d0a95036e5668ac906ce036c2ab85d30379036e56681c901ba2b1c150809d0382295406880cf15762a64107820915a22ae42de834514da) (ReplayFast.packedGroup 6 0xc6c1908ac514aa12445648acf0182190c1b285430b660b8c15f837907962b3402b8a9901722f9a03ec3cd159201f452a80b307fa2f6a03ec0bb013e2b140158a89005a000c24580550ae615142a783cb159a015c54c80b7151e058466a807d080a0d146d74057888e015a05bcac5013e02ec001802b151200b402a854302da0f2c566804d00d201dc00080b706f202c405cc22d040e058c56040b7958a0d94001802b151200b405d80550a8616cc17182bf159d02ce62b8a7b05362b140158a89000200ec03082d5068a0494565811f153233fc2c481e0813f2b1417e82751596026e0928bda807b0bcc0008b830079020608f869880ff14ac2c28ba480cf0d141a582d5008229ea02dc31f025e019a02cc40717aa124a02bc0b50006190c0408549093a2b3201ecac914aa0c4c0ef82748063190c05a8c02805700c4564803d1596015c56180450056113402c8a988057015c56180310056011402cc0d900b500ae0008bb914aa2b2454c8059159a015c561802b05e6020403f8a7a8103031400180250c8615142a4854f0afa01f463884eb068a076203fca5500b22b3401e8acb1592000c0a48a8f02b208942be83d909162b1202cc03d15962b2401580011772295403f8059153101fe01880d900ae2b0c022805b823203ea02cc2f30556141202bc03d1596000402c8acd00ae2a645dc830d14a9015e02b8ac880b30aa401e802b00022ee4192403d80560ffc01e4007959e0b7452a8003173a151c321805500b229ec003840f0846186415f8223176d00f6564800100b602dc001803d1586101c2a4857d153203146028a7b02922a3c0ac8181088e025a02dcac900ae00f4561405780ae049c52a40578006052c6028a7a8057016c0188403025629540948a9900ae2b0c12d802b017a000c02a854d0ba62b241e5862b1599016e01888831595015e02b811d00620364712405780ae2b140018acb00b62954182807f068a2b241b2808101822a6404d85bb013d026e1a28057158a00c4001850d05be2b1c0038c5700aa300c53d408186ca0c140f085cd173a151c16f80070d0901fe02b8ac5060a00c4001839b05362b1c04d850d14f616e40a581490afa2a64547815900c70894564405b808a000403140578062011416c8299058a0b52018c0b315962b2417680b315962b240188ac501020e8c00183d9159a110c37b83f70232169c3488a98806302040598acb15920e8c00182dd05fa0e4406c80b9089a110c54c8acd0b1e052c08c8bf107b6295453d86490062009404d8ac300b62b1c03f8056817302cc5658ac905fa02041d180030dee0fdc08d85e109162952018c68300620d3c1f5408181ea02cc2ca8d31058e2b3c5658ac9000602041948ddd01720dd4563834b14f6052c54c844d0e221c4c24b87148103020469840b98dfe1c1424b870081670fec05940b797322952059cac9016e0ff405940b787fa2b241db8ac3016e0e8c00180010762295401584070a8a16ac149805c816f000417a830b158a154c52a40b3876e2b0c001834f14f6337452a830b0db5027e2a68643029629ea04dc305052e0dac60d86428007000c54c810d0002304a04bc3cb1599021e562850d05c62b1c3bd82be8103000434c407f808a05a4120405b847e0a6456385911589015e03b8ac507be158404383450475013e64583c680930f3413a403d81b2126a017c0bb092a01f2010c34f0c45000e567810d000629540178021159100be0018a5500022b2c0888bb9151100861e68bdb07962b145618acd05f21a4c3414009973e29ea001c11515960f3408a8acb079600bc001817301562b340ae80bd009e2b04547837100920f141e784af0011000e0278179022a2b2c1e58371158a000c0878a8901b202f40868001034a14541e28d97004229ec038803d186a37e424d83fb15860bec0158bf70b76153402b83c708fd00861b88020805f045456583cb06e2043c544810d029229ec010cac501b2126c02d8ac317ee07ec2da4003822a2b2c1e5810f15120364086800314f600bc12c805b079a2b141b88acd02ba02f4010405b81b2126c02783cd05f500be0018a7b009e045456583cb159a05740878a8901b202f40868b81079a2b141b881e7004303745608069009200845fb4003809e05e408a8acb07962b340ae810f1512036405e8049000605cc0b68a8f079a0dc4562806b158200f40388009033e008c148827505be00865ce8537041a086c55d84d715a100265628ab9027219a40058b9d04ea0b7a001c03d00e20f2c06c810d034a09641248241079a2b040a480fb05222b141b88a8f076e01ac17d82df173a19a429b8ab9043607a45684001800229ec0668abb00062b340108a991592111c1b3829d00121a5c2bf4009800229ec0668abb0192000c5668021153205745648447001202cc04f818303020a240868ac104b20692000c003159a008454c815d1592111c1b3829d016601a40f183850b9617242e7854f0afa060c0c0807d021a00040178025042e2aa452a8a73157608cc04040218012028c04f80a1183e034c53d8abb004207ac0f78ab9033e0792010c0210aa2027c05080a3183e29ec0678a55004a016c56480b3182a039403f8ac3158e0d1466b4021812e2a2404f80a10146307c53d80cf14aa000c566829d173a151c321811315960f3456280db0a1a)))) (q (q (ReplayFast.packedGroup 6 0xa420981d6805300a400f809901aa2964466847509ee00040e3802b014e02a435e84d5098e072a015c475001211e416581708013007c23a845f08f20b2c52c8001038a108c6448009186900a604c80d511a9009e26b8bd703fd007e04c80d50e85001e1b78cd28003000423c847505962e8c0038c3501fe03640708c10800f000404c80d500ea005c03881370406001c32e81230265000603c8751003e000405380a909a9000600f80790ea22b8c0008039186a11cc18e80790ea2017c081826304fe0044005401f800201e43a88039003e30d43f88473063a13640688a7318da040c010c01104c6002a00fc039013a017c0818c88801723340b7800a8003000423880ff19e60c8a005c6d315ed000607f80790016041c00f875100722e7c02f80a306be0cf45cf8011119a00040a9878b036e241a005c107001303fc132400788f211d41658699013a30d2001cac9159e00ac544800114aa009c0058009158e000c1b180c1062a01542a685d307b20f341c58acd08862b2a000c00b005e00045658ac900122b1c0158a8900062b0c019829506120d1c1d482b30b5e1784567800507f1000600580071532000402d400b850a001c54c800b14f62b2401480c1004100a60048ac7158a14342dd854d000e2a640058a7b00562a24001809100432fa452a4007800600840ae8ac9018a111c0c0857b005a00845648029158600d4003842d02f20024563802b0532019c5048143029d00d60108ac9088e03140048ac706da057400183891c1a0602016c007001629ec5648ac5006a09d417e802d19b900d60048ac7052e2e742508ac88053001c0058a7b00422b242238009158e000c02c80de800f00845648447018a0024563836d00562a2400182f3000e2b140148ac300660a541a38059070a29542e6831f0b5a136c5654029800e2b1417980211592111c0ae802b15120c6c18e8acb00522952003c2f300422b240ae8009158e000c14b80351586001c56584a10b7215f4112403580122b1c14b80211592111c062836d068e0e142e68b9d0941001e17980211592111c062815d00060c840038d06805b04945654029804e00a2010c009158e00841b18ac880432b3401a8ad100020084560802d007a00ec1098175101900f6566804d046900ee0108ac1012e2b2c0ad8009158e01bc0dd85770006018a01ac0211582086c04b8acb159a0f64562804d1592056c0048ac700de000c5c7402d818a2b22010c097159600ac54480031592113401081ed14a9008604b8acb15920004566800b14f601c45fd8ad1005a03142268021158a00245638297159e31945ce85cd0bd10086000807117f62b440bb8009158e0dec01080b10ad2081c1108ab91576031c2e882510be22b0c2678299063a2fd2016cacb05fa08d2010c009000210340bb85691951002601083cb00122a6456480c500062b340ae8447030200b42bb4009959200f45618021000600b42a1840714aa04bc004402d807a2b0c01085b30d060172004c00b00110086015800b14f600b401a805700762b0c1aa831d004100ee016803b151e0124566816100562a2406b800b14f62b2c564857900f9015e0248acd15962b140158a8900762a3c06b800b14f6000c03f8069158500b6024802d159901260058a7b0092023c02b407d97d22a6202bc02b15122b2c0058a7b00920d5456183a900662b24184834500762a3c06b8003174a15ac2d882b708ce06bc015800b14f601241aa8ac3151200ec54780d7068a2b240018acb174a00cc18483a90ad616c415b8aa908d22b3a024c03d158610441bb802b151200ec54780d71596000c5d285650ade012454c81b5003a0a94202813b0126057c0e88ac114aa2f7c5f7404980562a24565803b151e035c0ac8579159100f6005806914f500ee0058a7b00762b340a38a99082a0ddc66c8ac315922b2c01e834506a60c240158a89075200cc14882a105662b142d685cd03c100f60058a7b15962b2401d8acd028e2a64226841506ee3364561830900562a241d480030676333c1488095158900ee564800b14f62b2c0018443028e2a640ae80c5030215fc2e9803b158600f4315403b818a110c001815d030215fc2e983090c5500be0008650805b29545658ac900562a24001862080430a6c6818a6e80172b2405d802b151200b40018049159600bc5618309075223940108551001603b2017c04915962b240158a89005a00ec563834b06c60bb4017403b80ae0a640248acb159200ac544802d000600f403e8acd08860d9c01785e3068a2954537803b063a340a03ec3d900af01245658ac900562a240168ac505fa0d94017834506962b1c14d80571532378c5648ac506ca2b2c0018001159a110c2f1808114a9015e1b2802b151200b417e802f06962b1c1a280bb000611342f485cf0afa0604275815d151e07545664049959200ac544802d00920f34562805701362b0a02bc365069e0bd40174049959200ac544802d000629546028ac3009200c41a58057158d01a61aa807d06ea01a203ec02b188e0004020835505360b6c03b8c7f00fa15d44918117186a11d203ec355047501a61aa806900a60f02034cac500820d540008c7f053600ac544800305e60c841fd8a5515922b3c16d802701820d940b280550d3a150c2d980870796248a02bc07700060004034807d05e6) (ReplayFast.packedGroup 6 0x2cdc30e85390982147c3ed802b004a108400a804110c2219c1c9808902f50106220843d19d900ae0088085027e130401287f911560f941c3402982f6040402b40238ff2008c45b85231b860f84606402398ba0f841c3401f801a2d8c2fe83910056007c5b18023086a00a400682670022223413f816f15e6298c18b8af68057003413f83b7003e2d8c0118391086a00a4006826700a609f40fb8aeb14c60c3c57b40298b1e01840648150804700345b188e2803f007c0068242803f34c41638d670b2a004c00f83fb18a22d8c00680f30665004e008800d8a2a00341c88197004e366c0d8400d96c6009c009851507220034011836109f9008e0148d3105720e441648e0701e61454011819b005234c41c882c90572381c07980230026145408483350a2a24cc5e081fe801b00a41c8860f001a009c64d402980520e441df80430026009c1c8802b040a01046338c5905ad00ae0158043004e0104009839118ce023c16b402b872214540158202808700a401380130a2a0e4402282a3197e010c232404580520e441df8027002614541988cbe8053324401380130a2a0e440838029008a0a7c16b802300870cd45e74029820e324401380130a2a0e441dc80f9079a0f2c014804f042a010c0a4826903e2062c5498b0d16361024442404f80261454027808f0871013e28a83910087080c102802b843a12ba014c0f9020e009c00985150722048409e84191a4635bc0a483350405009e3e380528027004c0138d7e8027009c69880270496092427c851507222d8c1df8013009e017c014808504d201d40c5821f08461cca014c05f00860e4401383bf01f2092c28a804f16c6092427c8269020a01d4466821f005200aa02fc391004e0f341dc4043804e092c124805f0686010c01182a106b9007e00f88cc80bf009c02f824b049213e41a1804300460a9c306833900c500a603885150722008c1538567077e0de40a483cb00cd009e03480650492092c0148071004608f41e182b90532040c66e82bd025a13e428a826900ea07c410f88cd161a108c0158253086e009a03ac07b0ebe1232034c0650492092c0148071004608f415c810319ba09a40348889053209ca034c02900ca09241258071004608f41e1808305720a640818cdd002a087c23f82730e6500a6124824b00ea00a403c823d1926040c03440798492041403281b080530e4401487d31916041203ac05f076e0552034c24b047a029413482c100b10196124806480870e4404682cf00860412033c391186606d413d83de80bf040c033814b0212017a033c10300ce04240a3805f83123474050805e80cf04246de40638496042459d405f8e12080202ec05d09761aca02ec6a70d59016e02387cf026e1f6c284867080b304dc03b807500e609ac3438b0c80031d4412a800080af05ec0028a6080ab021428c404d884210bc6f2404b8972127a024c4630c69011e174813e807b12e4077403b810a2d9a012c17b004a221c45f8005007a225425d803b04ae228201dc66b007600fc45c403b917e00ec00a88ba807b22fc002802502f600ec45d8887006a059c0c788b9002a04fc0bf88a0804b05ec01e88b90972115c01a803b1176230445f8507000a2d9c07e80250c3a068c15485fb0a72011c0cc8894808f1c8c00a88a0807b00ec45d80350cd605942cb810701d100ee45f8011117e230443b817b098e000c4314035917e1f0c01e88c1007622ec3358011010a1fe409f803f006a22e201fc22b00a500f625e817a807700ec39d87c311722304283837c807732c43e1803b090e014a01dc17b097a05ac4604039897205ea01ac75b08a900361c883bc800f1ba400680070dc900360bd86e900221b6437584c7001900ce256817a806312f40b5402f82f6131c46a401f9136235400f88b4805b1454499402b857e120a014c3950df100960bd800518e5007e1d5817a800f004400286d904d2001c52c8ab50dc6112c3758b670c4e169400684c5055e1b5c13c8bbd15ee08bc5f98488800f05ec0d180070dc612e422b80fd0dd5001e00886d90c8e1bac00384c5001b000c36b40079962011c22d81bf0a260abc246848f035a0a64003839d022d000e13c8280800300340428743001a007c0018751010a23342408029000200240e98a65004a09341e6832a804b14541ea8196801b009400f8003049e00041798a6b005a0034543802b15b9009600080090052041c28a803f186a1fc45be81ad0702065c6cb83d506510036016800114d6007c00480290006093c23382f303262f2c1268a8715fe00942b18bc70d9e150c2a28ae5161a2e542d5820b0372003415a834501d500b600f80090002103c5e381090206007c000840f14d6002401480030096041c28a82f315ba01b410885dd0b2e207c056822102d231bc5db8aa1151a2c445438c75021e0e9c0188b1b05761264126402b8b06158a014c077026e2c340388a8706b22c441a58664803f002400082f30322007c23d82eb01d21244014807300ea01c403b8137150e29ac56e8b0d160a2a4c05a82e106d62e7412e8af702be19a2014c01f08b600240c880e919e6198a00fc00916462e140538191049a11cc0048b23170a029c0c881b3020600fc02180ab014206240aa4009800211e423a8a590596007c00480290846041c0ce4029803e11d422f8a590002)) (q (ReplayFast.packedGroup 6 0xefc1548e070dea0f9c0038019186e0a8c15480010a2a006c00580150702005c0be872b0b4213f42fd845308d607c40838d20803334cc00084c11ace002c00c8429006234b431e85c7085a10bc0118350803b0034004400f801e2932009c01f005100460018009002e002c30185a50a060052007c0510025000e00a803302f600bc01680350042000c00e8d670016147c01b862d16ae177c31f800108ae005c13c8025073200ec00784e50a1e389c00881dd0c1e0654392400f802e002c13c80370a3e00746b385df0c7e18542b6800116c2175c1228011001a00ac007817d088a111c2c680070072004a01dc017001609e427184ed16c209bc21687ac804300dc005851f003a359c00b8279004a08e40104033804a00cc0018017003a359c005851f006e013413c8014806705ec00b801d1ace0004005851f006e005413c80350bbe18b43da84b30c7e2d5c1968032806b07ac01a813e806714cc272842d006609ba01cc3ff020635ec008842d0a1e0b0a00ec0390036007201cc02702ce00640018425002a002c28f80371a8e003c1c780170042009201bc17b097a12ec25c80090032059c0004035803e0022019c135083900c61c1801280030004463402f800200ba016c001119900a6000875c8037000433c40198002226a00bc00110fd0056000886a8023000442a400f800222a2005c00111a9002600087ca800b1d0c000c01500a6005c000800502ce009c38c4005887e0cbc01f88988003005402980170002001441a80290131001600a80170002068402940018746014c2938011000218742ea800500e60064007801b00e201dc05280a706b20174141832f071a00242ac8025190e000c02c83ad001604c40a640178022005402980170002187427f8d330bbd005e09f803f0b2a011a00ac0250022000430d8b370c3a00c400b8015000a00cc432801504e221e200bc01509fe00d400b80150a4e00b201ac01503f900ce00a88c88063005427f8031027e0044000861d0c66005a018c01100021874012861b166e00c42ca801307de18cc00a8035006621e201ac01510c900ce00a8441119100c600a83f109fe20442ef802d885227f43658041130500a62aa88db011630d200ac029003e0052014c011027e021401480390ff2021415840298022000430e85390bf6021400a817b00ae12e422b815680470cb420c8002802b005400880010c362cdc042802908ce1edc3dc87cd0c66008c0208034805318740008010804713fc2ef87f9172d000e45b88b5002222d4001801502f6000c25e88b5006222bc029813f007e12c40e6805a800705ec45a80330006008c4ab886302ce0c640164023800600cc0bd88b50002186c59b8085115e21d40b3828d19da224c012844509761102001c8b50006218443a82470049000e430817b097222d428380010c3a14e42fd8085006600f4014897f116a00a40bd80010c4e169430d8b37010a0a345de800319da01040ae820f0186132c333802280671f7c3f7817b116a000430d8b37010a0a340018ced098a131c4138823088a110401989e300a500ce293851f00962092016c0050ff212ec4a1402b84f22da2010c279085e14a42af87d1009a166c272803304d9004e00980531111004e44684ff0c220044000861f002600e430a4013911a00543dd813f0026223200bc3f10bbd002e5938b2b08122a5a004c175006e002422d82d1005610ea004c01708ea11740b28021002209fc004821f04c6205c005402182ca005c01b821f005a2f041bf84d8802f00dc0b281ab0042005c00d80710cf200ec160802d0021008601b8021003a10ea010c0af069a0dec5c2802d004100de01b809d014a029c05481da806f014c0718596803b059c00e40298002187404284ff0bbe1fe429188b6800300dc01480370086015428480850a3a2d9c0008a3307e60112000c0370002014a022c71b13aa1aec078403780860034042851d07c201542848b67008a0fbc0248037107a005451e404991120054402404594620054419403782820bac0248107021200dc0548c93087500de1c880370ef23812021c0850a3a2d9c08183008047008c5c5403b83f2070a015c3991ad500a617980528047008c33b800502f63084304861f0bf2147422783e105523034037806d027e3122011c6770cc20044011806b00da1afc01d861d0b32313c34740238cee004400280230c12187c01d80550a3a1ae4284866f00860f8433b8d59030e1a941f486b4804719dc3308011004619bc035806d0056010c35c803b00521872021c6770022116c52c81bf0cee0014037806d172603dc56f402b8cee0044011866f05ca1ae4015861d007500ae330806b00da00a62cc8c4f0d15008e037806d08b212dc25a86b9097a12ec32f81670d5d007600e8302802b00ac5b18045002202141a28043005613040f58025000e220433d867d0352333428e861d0c4e17ec29c85a513b608dc1198015119e36ac1548023084221b40bd828f005209dc26482950ab50116021802b08ce0114027805f13fe10a4030861d0a4a25aa030cb630e362d141f985110a39017e00a802a809f01140158043002a28ca022c043005622746d582ad055234c444740438056010c008803b0c3a186c29c8b37008a00942108875072605ec130801510f501161cb80108087001428385190c36) (q (ReplayFast.packedGroup 2 0x147c2ef85a1002a140c0024001803e009c0d78b630002099c01381f704fe004c5594001800e03e4003800105a633ea003c00100a6040c1c8800107f61904163810719bd000600680071a620aa40bd8001005211bc0088004800f2d8c00c800d04d2001c01481af1976003c0024019804a000400e84c10722) (ReplayFast.packedGroup 0 0x400b80030012002c6a38037027e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19672 : (runProg 6 (evenMask 217) (s19672,get4 s19672 0) p19672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s19672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5253,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5748 u117 117) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2283,Z3782⟩,⟨⟨(R Z271 u14 14),(R (R (R (R Z5351 u26 26) u90 90) u96 96) u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z6995 u28 28),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,Z2623,(R Z4376 u93 93)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5457 u112 112),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1825,(R (R Z7749 u28 28) u104 104),Z1825,Z1825⟩,(R u62 (R u57 Z2970 57) 62),Z4854⟩,⟨⟨(R Z780 u14 14),(R (R Z5601 u96 96) u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z2024 u104 104),Z3495,(R (R Z5136 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5276 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),(R (R Z5821 u112 112) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2351 62),Z3861⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5375 u26 26) u90 90) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1698 65),(R (R Z7451 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2676,(R Z4485 u112 112)⟩,⟨⟨(R u75 Z579 75),(R Z5502 u127 127),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1859,(R Z7823 u104 104),Z1859,Z1859⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3615,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5309 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5864 u117 117) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2458,Z3883⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5402 u26 26) u90 90) u112 112) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1746,(R Z7588 u28 28),Z1746,Z1746⟩,(R u62 Z2790 62),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩,⟨⟨(R u78 Z632 78),(R Z5532 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1922 u117 117),Z3341,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5670 u124 124),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u107 Z2216 107),Z3668,(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1389,(R Z6837 u116 116),Z1389,Z1389⟩,(R u121 Z2547 121),(R (R (R Z4263 u26 26) u90 90) u96 96)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5426 u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1788,(R Z7688 u28 28),Z1788,Z1788⟩,(R u57 Z2939 57),(R (R (R Z4792 u26 26) u90 90) u112 112)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1977,Z3388,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨Z1038,Z5712,Z1038,Z1038⟩,Z2242,Z3729,(R (R Z5228 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5260,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z5767 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z3805⟩,⟨⟨(R u78 Z290 78),(R (R Z5357 u26 26) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1614,(R Z7097 u28 28),Z1614,Z1614⟩,Z2655,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5466 u112 112),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1829,(R (R Z7754 u28 28) u104 104),Z1829,Z1829⟩,(R u57 Z3020 57),Z4863⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5607 u96 96) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R Z2054 u56 56),Z3524,(R Z5143 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5288 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),(R (R Z5837 u124 124) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2362 62),Z3866⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5380 u26 26) u90 90) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1712,(R Z7491 u28 28),Z1712,Z1712⟩,Z2686,(R Z4528 u112 112)⟩,⟨⟨Z585,(R (R Z5513 u93 93) u96 96),Z585,Z585⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7844 u104 104) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5068 u84 84)⟩,⟨⟨Z897,(R (R Z5642 u96 96) u127 127),Z897,Z897⟩,Z2151,Z3632,(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5315 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),Z6793,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2465,Z4004⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1753,(R (R Z7592 u28 28) u104 104),Z1753,Z1753⟩,Z2837,(R Z4762 u84 84)⟩,⟨⟨(R u78 Z683 78),(R Z5537 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1927,Z3355,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨Z971,(R Z5688 u112 112),Z971,Z971⟩,(R u107 Z2221 107),Z3689,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z6844 u28 28),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,Z2576,(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z5433 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1797,Z7729,Z1797,Z1797⟩,(R u57 Z2943 57),(R (R (R Z4797 u26 26) u90 90) u124 124)⟩,⟨⟨(R u71 Z739 71),(R (R Z5579 u93 93) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1987 7),Z3415,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5725 u112 112),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2256,Z3737,(R Z5235 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5264 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5774,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2332,Z3825⟩,⟨⟨Z296,(R (R Z5363 u26 26) u90 90),Z296,Z296⟩,⟨Z1659,(R Z7353 u28 28),Z1659,Z1659⟩,(R Z2662 u116 116),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z559,(R Z5472 u127 127),Z559,Z559⟩,⟨Z1835,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1835,Z1835⟩,(R u121 (R u107 Z3058 107) 121),(R Z4883 u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5615 u96 96) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 (R u107 Z2112 107) 121),Z3547,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5296 u112 112) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1183,(R (R Z5842 u112 112) u127 127),Z1183,Z1183⟩,Z2409,Z3875⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5392 u26 26) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1729,(R Z7520 u116 116),Z1729,Z1729⟩,Z2741,(R Z4564 u112 112)⟩,⟨⟨Z591,(R (R (R Z5517 u93 93) u96 96) u117 117),Z591,Z591⟩,Z1893,(R Z3234 u64 64),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5648 u96 96) u117 117) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2164,Z3641,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z5321 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1363 u28 28),Z6805,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2477 u64 64),(R Z4148 u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1757,(R Z7596 u28 28),Z1757,Z1757⟩,(R u120 Z2857 120),Z4772⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z5549 u93 93) u124 124),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,Z1945,Z3375,(R Z5097 u84 84)⟩,⟨⟨Z977,(R Z5696 u124 124),Z977,Z977⟩,(R u107 Z2226 107),Z3694,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5341 u26 26) u90 90) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1471 u30 30),(R Z6867 u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2596,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z470,(R Z5438 u96 96),Z470,Z470⟩,⟨(R Z1814 u67 67),(R (R Z7736 u28 28) u104 104),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2955 121),(R (R Z4831 u96 96) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z5590 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1995 7),Z3443,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z1082,(R Z5732 u112 112),Z1082,Z1082⟩,Z2260,Z3756,(R (R Z5240 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5270 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R Z5782 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2342 u110 110) u125 125),Z3854⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1689 65),(R Z7413 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2669,(R Z4432 u96 96)⟩,⟨⟨(R u75 Z573 75),(R (R Z5492 u112 112) u124 124),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1844,(R Z7765 u28 28),Z1844,Z1844⟩,(R (R Z3093 u28 28) u64 64),Z4889⟩,⟨⟨(R u65 Z849 65),(R (R Z5630 u96 96) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 (R u107 Z2121 107) 121),Z3591,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5303 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1199,Z1199⟩,(R u107 Z2440 107),Z3879⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5397 u26 26) u90 90) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1740,(R Z7568 u28 28),Z1740,Z1740⟩,(R u62 Z2777 62),(R Z4691 u127 127)⟩,⟨⟨(R Z620 u14 14),(R Z5527 u93 93),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1902,Z3326,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨Z938,(R Z5665 u112 112),Z938,Z938⟩,(R (R Z2183 u110 110) u122 122),Z3647,(R (R (R Z5195 u26 26) u90 90) u96 96)⟩⟩,⟨⟨⟨Z166,(R (R (R (R Z5327 u26 26) u90 90) u93 93) u96 96),Z166,Z166⟩,⟨(R u75 Z1379 75),(R Z6816 u116 116),(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R u57 Z2518 57),Z4212⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5421 u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1762,(R Z7643 u28 28),Z1762,Z1762⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R (R Z4786 u26 26) u90 90) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z5564 u93 93) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1973 u104 104) u118 118),Z3382,(R (R (R Z5102 u84 84) u93 93) u96 96)⟩,⟨⟨Z986,(R (R Z5707 u124 124) u127 127),Z986,Z986⟩,(R u107 (R u75 Z2233 75) 107),Z3712,(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5346 u26 26) u90 90) u96 96),Z247,Z247⟩,⟨Z1557,(R Z6883 u116 116),Z1557,Z1557⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z4308 u26 26) u90 90) u124 124)⟩,⟨⟨(R u78 Z484 78),(R Z5447 u112 112),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1821,(R Z7740 u28 28),Z1821,Z1821⟩,(R u121 Z2962 121),(R Z4845 u117 117)⟩,⟨⟨Z758,(R (R Z5596 u96 96) u124 124),Z758,Z758⟩,(R u71 Z2019 71),Z3470,(R Z5128 u84 84)⟩,⟨⟨Z1103,(R (R Z5737 u112 112) u127 127),Z1103,Z1103⟩,(R Z2266 u43 43),Z3763,(R (R Z5246 u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5256 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5749 u117 117) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2294 u112 112) u124 124),Z3783⟩,⟨⟨(R u78 Z287 78),(R (R Z5353 u26 26) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z6996 u28 28) u104 104),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2632,(R Z4380 u93 93)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5459,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1826,(R Z7750 u28 28),Z1826,Z1826⟩,(R u62 (R u57 Z2971 57) 62),(R Z4855 u117 117)⟩,⟨⟨(R Z782 u14 14),(R Z5602 u96 96),(R Z782 u14 14),(R Z782 u14 14)⟩,Z2041,Z3498,(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5285 u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1165 71),(R (R Z5822 u112 112) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2354 62),Z3862⟩,⟨⟨(R u71 Z322 71),(R (R Z5376 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1703 65),(R Z7452 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2680,(R Z4488 u112 112)⟩,⟨⟨(R u75 Z580 75),(R (R Z5508 u124 124) u127 127),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7825 u104 104) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5061 u84 84)⟩,⟨⟨Z864,(R (R (R Z5637 u96 96) u112 112) u127 127),Z864,Z864⟩,Z2136,Z3616,(R (R (R Z5177 u84 84) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5312 u124 124) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,(R (R Z5868 u124 124) u127 127),Z1235,Z1235⟩,Z2459,Z3885⟩,⟨⟨(R u7 Z342 7),(R (R Z5403 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1749,(R Z7589 u28 28),Z1749,Z1749⟩,(R u62 Z2792 62),(R (R Z4754 u84 84) u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5534 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,(R Z1923 u117 117),Z3351,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5671 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u107 Z2217 107),Z3670,(R (R (R Z5201 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R (R Z5333 u26 26) u90 90) u93 93) u112 112),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z6839 u28 28),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u121 Z2548 121),(R (R Z4268 u26 26) u90 90)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5427 u93 93) u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1790 u43 43),(R Z7693 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2940 57),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1981 7),Z3390,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z1046,(R Z5713 u117 117),Z1046,Z1046⟩,Z2253,Z3732,(R Z5230 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5261 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z5769 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2316,Z3806⟩,⟨⟨(R u78 Z291 78),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7133 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2657,(R Z4399 u93 93)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5467,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1831,(R Z7755 u28 28),Z1831,Z1831⟩,(R u57 Z3022 57),(R Z4864 u117 117)⟩,⟨⟨Z811,(R (R Z5610 u96 96) u112 112),Z811,Z811⟩,(R Z2055 u56 56),Z3525,(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5290 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R Z5838 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2365 62),Z3868⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1723,(R Z7499 u116 116),Z1723,Z1723⟩,Z2723,(R Z4540 u117 117)⟩,⟨⟨Z587,(R (R (R Z5514 u93 93) u96 96) u112 112),Z587,Z587⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7849 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3231,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z909,(R (R Z5643 u96 96) u117 117),Z909,Z909⟩,Z2157,Z3633,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5316 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z6795,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2467,(R Z4021 u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1754,(R Z7593 u28 28),Z1754,Z1754⟩,Z2839,(R Z4763 u84 84)⟩,⟨⟨(R u78 Z689 78),(R (R Z5538 u93 93) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1928,Z3357,(R Z5092 u84 84)⟩,⟨⟨Z973,(R (R Z5691 u112 112) u124 124),Z973,Z973⟩,(R u107 (R u75 Z2222 75) 107),Z3690,(R (R (R Z5206 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5338 u26 26) u90 90) u93 93) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1461,(R (R Z6846 u28 28) u116 116),Z1461,Z1461⟩,Z2581,(R (R (R Z4288 u26 26) u90 90) u112 112)⟩,⟨⟨Z440,(R Z5435 u96 96),Z440,Z440⟩,⟨(R u107 Z1799 107),(R Z7733 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u57 Z2945 57),(R (R (R Z4798 u26 26) u90 90) u127 127)⟩,⟨⟨(R u71 Z740 71),(R (R Z5580 u93 93) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1990 7),Z3420,(R (R Z5115 u84 84) u96 96)⟩,⟨⟨Z1076,(R Z5728 u117 117),Z1076,Z1076⟩,Z2257,Z3750,(R Z5236 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5266 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R Z5775 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2334,Z3830⟩,⟨⟨(R u7 Z304 7),(R (R Z5365 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1663 1),(R (R Z7360 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2663 u116 116),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z561,(R Z5486 u124 124),Z561,Z561⟩,⟨Z1836,(R (R Z7762 u28 28) u104 104),Z1836,Z1836⟩,(R u121 Z3059 121),(R Z4884 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5616 u96 96) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2115 121),Z3572,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5297 u112 112) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R (R Z5846 u112 112) u127 127),Z1184,Z1184⟩,(R Z2423 u43 43),Z3876⟩,⟨⟨Z334,(R (R (R Z5393 u26 26) u90 90) u117 117),Z334,Z334⟩,⟨Z1734,(R Z7522 u28 28),Z1734,Z1734⟩,Z2743,(R Z4576 u117 117)⟩,⟨⟨Z598,(R (R (R Z5519 u93 93) u96 96) u124 124),Z598,Z598⟩,Z1894,(R Z3235 u64 64),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5649 u96 96) u117 117) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2166,Z3642,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5323 u26 26) u90 90) u117 117),Z162,Z162⟩,⟨(R (R Z1364 u11 11) u28 28),Z6807,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z2507,(R (R Z4161 u84 84) u112 112)⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1758,Z7599,Z1758,Z1758⟩,(R u120 Z2858 120),Z4774⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5550 u93 93) u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,Z1949,Z3376,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨Z980,(R Z5700 u124 124),Z980,Z980⟩,(R u107 (R u75 Z2228 75) 107),Z3696,Z5211⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5342 u26 26) u90 90) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1553,(R Z6874 u104 104),Z1553,Z1553⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨(R u78 Z473 78),(R (R Z5439 u96 96) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1818,(R Z7737 u28 28),Z1818,Z1818⟩,(R u121 Z2956 121),(R Z4832 u96 96)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5591 u96 96) u112 112),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,(R u7 Z1996 7),Z3446,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z1088,(R Z5733 u112 112),Z1088,Z1088⟩,Z2261,Z3757,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5271,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R (R Z5784 u117 117) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2344 u110 110) u125 125),Z3858⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1692 65),(R Z7446 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2670,(R (R Z4441 u96 96) u112 112)⟩,⟨⟨(R u75 Z574 75),(R (R Z5493 u112 112) u127 127),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1846,(R (R Z7766 u28 28) u116 116),Z1846,Z1846⟩,(R (R Z3094 u28 28) u64 64),(R Z4897 u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5632 u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 (R u107 Z2123 107) 121),Z3596,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5305 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1205 u56 56),(R Z5855 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2451 u112 112) u127 127),Z3880⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5398 u26 26) u90 90) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1741,(R Z7578 u28 28),Z1741,Z1741⟩,(R u62 Z2780 62),(R Z4708 u127 127)⟩,⟨⟨(R Z621 u14 14),(R (R Z5528 u93 93) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,Z1919,Z3333,(R (R (R (R Z5081 u26 26) u84 84) u90 90) u112 112)⟩,⟨⟨Z940,Z5666,Z940,Z940⟩,(R (R Z2185 u110 110) u122 122),Z3651,(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨Z180,(R (R (R Z5328 u26 26) u90 90) u93 93),Z180,Z180⟩,⟨(R u75 Z1381 75),Z6817,(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R u121 Z2535 121),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z418 65),(R Z5423 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1763,(R Z7648 u28 28),Z1763,Z1763⟩,(R u57 Z2933 57),(R (R Z4787 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5566 u93 93) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3384,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨Z989,Z5709,Z989,Z989⟩,(R u107 (R u75 Z2234 75) 107),Z3713,(R (R Z5222 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z5347 u26 26) u90 90) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1560,(R Z6961 u28 28),Z1560,Z1560⟩,Z2613,(R (R (R Z4309 u26 26) u90 90) u127 127)⟩,⟨⟨(R Z490 u90 90),(R Z5452 u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1822,(R Z7742 u28 28),Z1822,Z1822⟩,(R u121 Z2963 121),(R Z4847 u124 124)⟩,⟨⟨Z768,(R (R Z5597 u96 96) u127 127),Z768,Z768⟩,(R u71 Z2021 71),Z3471,(R (R Z5131 u84 84) u112 112)⟩,⟨⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,(R u107 Z2270 107),Z3776,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5257 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5752 u124 124) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2295,Z3801⟩,⟨⟨(R u78 Z288 78),(R (R Z5355 u26 26) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6997 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2651,(R Z4384 u93 93)⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z5460 u117 117),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1827,(R (R Z7752 u28 28) u116 116),Z1827,Z1827⟩,Z3018,(R Z4857 u124 124)⟩,⟨⟨Z783,(R (R Z5604 u96 96) u117 117),Z783,Z783⟩,Z2052,Z3505,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5286,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R Z5831 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2356 62),Z3863⟩,⟨⟨(R u71 Z324 71),(R (R Z5377 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1704 65),Z7485,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2681,(R Z4511 u127 127)⟩,⟨⟨(R u75 Z581 75),(R (R Z5509 u93 93) u96 96),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R Z1866 u104 104),(R Z7828 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5062 u84 84)⟩,⟨⟨Z877,(R Z5638 u96 96),Z877,Z877⟩,Z2141,Z3619,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2461,Z3886⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1750,(R Z7590 u28 28),Z1750,Z1750⟩,Z2825,(R Z4758 u84 84)⟩,⟨⟨(R u78 Z679 78),(R (R Z5535 u93 93) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,Z1924,Z3352,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5683 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u107 (R u75 Z2219 75) 107),Z3672,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R (R Z5334 u26 26) u90 90) u93 93),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z6841 u28 28),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R Z2556 u117 117),(R (R Z4272 u26 26) u90 90)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5429 u93 93) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1791 u43 43),(R (R Z7695 u28 28) u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2941 57),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨(R u71 Z733 71),(R Z5572 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1984 7),Z3412,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5715 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2254,Z3733,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5262,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),(R (R Z5772 u112 112) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2318,Z3823⟩,⟨⟨Z292,(R (R (R Z5361 u26 26) u90 90) u124 124),Z292,Z292⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7135 u28 28) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2660 u116 116),(R Z4404 u93 93)⟩,⟨⟨Z546,Z5468,Z546,Z546⟩,⟨Z1833,(R (R Z7757 u28 28) u116 116),Z1833,Z1833⟩,(R u57 Z3029 57),(R Z4866 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5611 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2083,Z3528,(R (R Z5150 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5292 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),(R (R Z5839 u112 112) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3873⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5390 u26 26) u90 90) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1724,Z7500,Z1724,Z1724⟩,Z2735,(R Z4548 u124 124)⟩,⟨⟨Z588,(R (R Z5515 u93 93) u96 96),Z588,Z588⟩,⟨Z1871,(R Z7851 u116 116),Z1871,Z1871⟩,(R Z3232 u64 64),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5645 u96 96) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2159,Z3635,(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5317 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6796 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2472,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1755,(R Z7594 u28 28),Z1755,Z1755⟩,Z2843,(R (R Z4768 u26 26) u90 90)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5540 u93 93) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z1931,Z3359,(R Z5094 u84 84)⟩,⟨⟨Z974,(R (R Z5692 u112 112) u127 127),Z974,Z974⟩,(R u107 (R u75 Z2224 75) 107),Z3691,(R (R (R Z5207 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1469 u30 30),(R Z6864 u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2582,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R Z462 u14 14),(R (R Z5436 u96 96) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u107 Z1805 107),(R Z7734 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2947 57),(R Z4826 u96 96)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R u7 Z1992 7),Z3437,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z1077,(R Z5730 u124 124),Z1077,Z1077⟩,Z2258,Z3753,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5267 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R Z5777 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2336,Z3833⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5366 u26 26) u90 90) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1666 1),Z7364,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2664 u116 116),(R Z4424 u96 96)⟩,⟨⟨Z564,(R Z5488 u112 112),Z564,Z564⟩,⟨Z1837,(R Z7763 u28 28),Z1837,Z1837⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4887 u112 112) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5625 u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2117 121),Z3579,(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5299 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R (R (R Z5848 u112 112) u117 117) u124 124),Z1193,Z1193⟩,(R Z2426 u43 43),Z3877⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1735,(R (R Z7529 u28 28) u116 116),Z1735,Z1735⟩,Z2744,(R Z4587 u127 127)⟩,⟨⟨Z599,(R (R (R Z5520 u93 93) u96 96) u127 127),Z599,Z599⟩,Z1897,Z3318,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2171,Z3644,(R (R (R Z5192 u84 84) u124 124) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5325 u26 26) u90 90) u124 124),Z163,Z163⟩,⟨(R u75 Z1375 75),(R Z6808 u28 28),(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R u57 Z2509 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z387,(R (R (R (R Z5417 u26 26) u90 90) u124 124) u127 127),Z387,Z387⟩,⟨Z1760,(R Z7628 u116 116),Z1760,Z1760⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4784 u26 26) u90 90)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z5559 u93 93) u112 112),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,Z1957,Z3378,(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z982,(R Z5701 u127 127),Z982,Z982⟩,(R u107 (R u75 Z2230 75) 107),Z3708,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5344 u26 26) u90 90) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1554,(R (R Z6876 u104 104) u116 116),Z1554,Z1554⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u78 Z479 78),(R (R Z5441 u96 96) u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1819,(R Z7738 u28 28),Z1819,Z1819⟩,(R u121 Z2957 121),Z4839⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5592 u96 96),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,(R u71 Z2016 71),Z3449,(R (R (R Z5123 u84 84) u96 96) u117 117)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5734 u112 112) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2262,Z3759,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5273 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2345 u110 110) u125 125),Z3859⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1694 65),(R (R Z7448 u28 28) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2674,(R (R Z4444 u96 96) u112 112)⟩,⟨⟨(R u75 Z576 75),(R Z5495 u117 117),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1848,(R (R Z7768 u28 28) u116 116),Z1848,Z1848⟩,(R (R Z3097 u28 28) u64 64),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5633 u96 96) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3613,(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5306 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1212 120),(R Z5856 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2455,Z3881⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5399 u26 26) u90 90) u112 112) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1743,Z7585,Z1743,Z1743⟩,(R u62 Z2781 62),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u78 Z626 78),(R (R Z5530 u93 93) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,(R Z1920 u117 117),Z3337,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨Z958,Z5667,Z958,Z958⟩,(R Z2186 u122 122),Z3656,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5329 u26 26) u90 90) u93 93),Z185,Z185⟩,⟨(R u75 Z1384 75),(R Z6829 u28 28),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u121 Z2541 121),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z5424 u93 93) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,(R (R Z7650 u28 28) u116 116),Z1765,Z1765⟩,(R u57 Z2936 57),(R (R Z4788 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5567 u93 93) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1975 u110 110) u118 118),Z3385,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨Z1023,(R Z5710 u112 112),Z1023,Z1023⟩,(R u107 (R u75 Z2235 75) 107),Z3725,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1566,(R Z6992 u28 28),Z1566,Z1566⟩,Z2619,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨(R u75 Z522 75),(R Z5453 u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1823,(R (R Z7743 u28 28) u104 104),Z1823,Z1823⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4848 u127 127)⟩,⟨⟨Z777,(R Z5598 u96 96),Z777,Z777⟩,(R u71 Z2022 71),Z3472,(R Z5132 u84 84)⟩,⟨⟨Z1114,(R Z5742 u127 127),Z1114,Z1114⟩,(R u107 Z2272 107),Z3778,Z5248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5258,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R Z5761 u112 112),Z1129,Z1129⟩,Z2297,Z3803⟩,⟨⟨Z289,(R (R (R Z5356 u26 26) u90 90) u112 112),Z289,Z289⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6999 u28 28) u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2652,(R Z4392 u93 93)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5462 u124 124),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1828,(R Z7753 u28 28),Z1828,Z1828⟩,(R u57 Z3019 57),(R Z4861 u112 112)⟩,⟨⟨(R u78 Z795 78),(R (R Z5606 u96 96) u124 124),(R u78 Z795 78),(R u78 Z795 78)⟩,(R Z2053 u56 56),Z3519,(R (R Z5141 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5287,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R (R Z5834 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2360 62),Z3864⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1706,Z7490,Z1706,Z1706⟩,Z2682,Z4516⟩,⟨⟨Z583,(R (R Z5511 u93 93) u96 96),Z583,Z583⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7838 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u62 Z3191 62),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z887,(R (R Z5639 u96 96) u117 117),Z887,Z887⟩,Z2147,Z3620,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5314 u26 26) u90 90) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1253 57),(R Z6783 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2463,(R (R Z3988 u26 26) u90 90)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1752,(R Z7591 u28 28),Z1752,Z1752⟩,Z2836,(R (R Z4761 u84 84) u112 112)⟩,⟨⟨(R u78 Z680 78),(R Z5536 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1925,Z3353,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5687 u112 112),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u107 Z2220 107),Z3675,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z5335 u26 26) u90 90) u93 93),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z6843 u28 28) u104 104),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,Z2560,(R (R Z4281 u26 26) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z5431 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u107 Z1793 107),(R Z7728 u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z2942 57),(R (R (R Z4795 u26 26) u90 90) u117 117)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5576 u93 93) u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,(R u7 Z1986 7),Z3413,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5716 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2255,Z3735,(R (R Z5234 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5263,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),(R (R Z5773 u112 112) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2320,Z3824⟩,⟨⟨(R u78 Z293 78),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7322 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z557,(R Z5471 u124 124),Z557,Z557⟩,⟨Z1834,(R (R Z7760 u28 28) u104 104),Z1834,Z1834⟩,(R u57 Z3031 57),(R Z4867 u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5613 u96 96) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2089 57),Z3545,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5294 u112 112) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R (R Z5841 u112 112) u124 124),Z1182,Z1182⟩,Z2404,Z3874⟩,⟨⟨(R u71 Z332 71),(R (R Z5391 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1726,(R Z7512 u28 28),Z1726,Z1726⟩,Z2740,(R Z4551 u127 127)⟩,⟨⟨Z590,(R (R Z5516 u93 93) u96 96),Z590,Z590⟩,Z1879,(R Z3233 u64 64),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5646 u96 96) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2162,Z3637,(R (R Z5186 u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5320 u26 26) u90 90) u112 112),Z141,Z141⟩,⟨Z1341,(R Z6804 u116 116),Z1341,Z1341⟩,(R Z2475 u64 64),(R Z4144 u84 84)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1756,(R (R Z7595 u28 28) u116 116),Z1756,Z1756⟩,(R Z2848 u56 56),(R Z4771 u96 96)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z5544 u93 93) u112 112),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,Z1937,Z3373,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z976,Z5693,Z976,Z976⟩,(R u107 (R u75 Z2225 75) 107),Z3692,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5340 u26 26) u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1470 u30 30),Z6865,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2585,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u78 Z467 78),(R Z5437 u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u107 Z1808 107),(R Z7735 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2948 57),(R Z4828 u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5588 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1993 7),Z3441,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨⟨Z1079,(R Z5731 u127 127),Z1079,Z1079⟩,Z2259,Z3754,(R Z5239 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5269,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R Z5778 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2339,Z3837⟩,⟨⟨(R u7 Z314 7),(R (R Z5367 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1672 1),(R Z7393 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2668,(R Z4428 u96 96)⟩,⟨⟨(R Z572 u28 28),(R Z5489 u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1838,(R (R Z7764 u28 28) u116 116),Z1838,Z1838⟩,(R Z3092 u64 64),(R (R Z4888 u112 112) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z5626 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2119 121),Z3589,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5302 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1196,Z1196⟩,(R u107 Z2438 107),Z3878⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1738,(R Z7566 u116 116),Z1738,Z1738⟩,Z2745,(R (R Z4660 u112 112) u117 117)⟩,⟨⟨Z615,(R (R Z5525 u93 93) u112 112),Z615,Z615⟩,Z1899,Z3322,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨Z926,Z5664,Z926,Z926⟩,Z2177,Z3645,(R (R (R Z5194 u26 26) u90 90) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5326 u26 26) u90 90) u127 127),Z164,Z164⟩,⟨Z1376,Z6815,Z1376,Z1376⟩,(R u57 Z2512 57),(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R u1 Z392 1),(R Z5419 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1761,(R Z7632 u116 116),Z1761,Z1761⟩,(R u128 (R u120 Z2913 120) 128),(R (R (R Z4785 u26 26) u90 90) u93 93)⟩,⟨⟨Z705,(R Z5560 u93 93),Z705,Z705⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3380,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z983,(R (R Z5703 u117 117) u124 124),Z983,Z983⟩,(R u107 Z2232 107),Z3710,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5345 u26 26) u90 90) u96 96) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1556,(R Z6879 u116 116),Z1556,Z1556⟩,(R (R Z2611 u118 118) u122 122),(R (R (R Z4307 u26 26) u90 90) u124 124)⟩,⟨⟨Z481,Z5446,Z481,Z481⟩,⟨Z1820,(R (R Z7739 u28 28) u116 116),Z1820,Z1820⟩,(R u121 Z2961 121),(R Z4842 u112 112)⟩,⟨⟨(R u71 Z751 71),(R Z5593 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2018 71),Z3469,(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5736 u112 112) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2264 u43 43),Z3762,(R (R Z5243 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5275 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R (R Z5788 u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2346 u110 110) u125 125),Z3860⟩,⟨⟨(R u71 Z320 71),(R (R Z5374 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1695 65),(R Z7449 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2675,(R Z4452 u96 96)⟩,⟨⟨(R u75 Z577 75),(R Z5498 u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1853,(R Z7792 u116 116),Z1853,Z1853⟩,(R u62 (R u57 Z3125 57) 62),(R Z5058 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3614,(R (R Z5173 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5308 u117 117) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1224 120),(R (R Z5859 u117 117) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2456,Z3882⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5401 u26 26) u90 90) u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1744,(R Z7586 u116 116),Z1744,Z1744⟩,(R u62 Z2789 62),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u78 Z629 78),(R (R Z5531 u93 93) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,(R Z1921 u117 117),Z3339,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨Z961,(R Z5668 u117 117),Z961,Z961⟩,(R (R Z2187 u110 110) u122 122),Z3663,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R (R Z5330 u26 26) u90 90) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u75 Z1386 75),Z6836,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u121 Z2542 121),(R Z4251 u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z5425 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1787 u43 43),(R Z7676 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2938 57),(R (R Z4789 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5568 u93 93) u112 112) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3386,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨Z1032,Z5711,Z1032,Z1032⟩,(R u107 Z2236 107),Z3727,(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z270,(R (R (R (R Z5350 u26 26) u90 90) u96 96) u124 124),Z270,Z270⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6993 u28 28),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,Z2620,(R (R (R Z4312 u26 26) u90 90) u127 127)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5454,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1824,(R (R Z7746 u28 28) u116 116),Z1824,Z1824⟩,(R u62 (R u57 Z2966 57) 62),Z4853⟩,⟨⟨Z778,(R Z5600 u96 96),Z778,Z778⟩,(R u71 Z2023 71),Z3475,(R Z5133 u84 84)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z5746 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u107 Z2277 107),Z3780,(R Z5251 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19672 ok19672)
