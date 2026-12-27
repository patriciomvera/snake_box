import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31355 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8633850931400998748188) (lf 286725) (lf 286725)) (node (lf 132504104607889) (lf 131954281152576) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 1130531063375659082) (lf 119311307415701) (lf 119311307415701)) (lf 62129722695761)) (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 4362592311) (lf 8855446078252865290324) (lf 4362592311) (lf 4362592311)) (node (lf 51133398212635) (lf 7010555458514021908492) (lf 51133398212635) (lf 51133398212635)) (lf 2056411)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167501956) (lf 1130484879457419272) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101321433) (lf 855780690384781348) (lf 15101321433) (lf 15101321433)) (lf 3211559)) (node (node (lf 126455515504802) (lf 7822284278442500816950) (lf 126455515504802) (lf 126455515504802)) (node (lf 42336231399437) (lf 1130525562596212762) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 107764488208452) (lf 132506789404901) (lf 132506789404901)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 8412580074508629049372) (lf 1409392645) (lf 1409392645)) (node (lf 12349489300) (lf 8855464086054305038408) (lf 12349489300) (lf 12349489300)) (node (lf 119311441748119) (lf 675614715594063880) (lf 119311441748119) (lf 119311441748119)) (lf 974931)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 8855446079352376918102) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321755) (lf 855785094202769428) (lf 6510321755) (lf 6510321755)) (lf 3187075)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 1130534357481406472) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772442787) (lf 828755801064947750) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 137999849930790) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 1071978769453793374) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 13422895236) (lf 8043735265026314502172) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841255) (lf 8855392030659290234956) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 855758700689211400) (lf 66526963769431) (lf 66526963769431)) (lf 991349)) (node (node (lf 14295408773) (lf 116561923440716) (lf 14295408773) (lf 14295408773)) (node (lf 15235326147) (lf 8855473103149164445786) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 7969741119849947774998) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 15101075615) (lf 8855355984270085161004) (lf 15101075615) (lf 15101075615)) (node (lf 128106595131529) (lf 1130500273425743892) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029942616103) (lf 972868784883286054) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)) (node (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1130534359763107882) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315742821) (lf 1044942872669454404) (lf 7315742821) (lf 7315742821)) (lf 3424633))) (node (node (node (lf 774704907479523460) (lf 123155772080156) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228358171) (lf 128656551526476) (lf 4228358171) (lf 4228358171)) (node (lf 119311441764553) (lf 8781623031379431981064) (lf 119311441764553) (lf 119311441764553)) (lf 1117028512710705334)) (node (node (lf 5972860937) (lf 136353669906516) (lf 5972860937) (lf 5972860937)) (node (lf 125908377182403) (lf 128658162139236) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025162911) (lf 7969876227838769135638) (lf 123710025162911) (lf 123710025162911)) (lf 3490073)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1130514567211335702) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394278) (lf 972878686393663536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391829)) (node (node (lf 12819226791) (lf 8412670166292385923136) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1130514569895690302) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090855) (lf 8560289168072744091736) (lf 132507192090855) (lf 132507192090855)) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 7527091322972686172188) (lf 1204357) (lf 1204357)) (node (lf 1080969475564880016) (lf 112163608428616) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 972894631594852500) (lf 138004682096720) (lf 972894631594852500) (lf 972894631594852500)) (lf 13577312604388730732592)) (node (node (lf 5435957257) (lf 116560447045686) (lf 5435957257) (lf 5435957257)) (node (lf 864796144030826654) (lf 125358553464916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955625001034) (lf 855785093665898508) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1711431637323710524)) (node (node (lf 10478164998020038557708) (lf 131956697071716) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12027736546106405347394) (lf 1130494775062216712) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1859683) (lf 118759604551716) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 1400875) (lf 7896107283534492270646) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 138000118136868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 12348686406) (lf 132506789404873) (lf 132506789404873)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 7527172387765978988572) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680279) (lf 9150620998433449492552) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621101266) (lf 1044909887320260616) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 13651122103079349665842)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (node (lf 12953526449) (lf 9150621006130030886998) (lf 12953526449) (lf 12953526449)) (node (lf 6510321749) (lf 7969876226739257507860) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 1302683) (lf 100067101294636) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930430971973) (lf 855785095410728998) (lf 59930430971973) (lf 59930430971973)) (lf 3408193)) (node (node (lf 33538124898341) (lf 8486466144289054965814) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 1130525563401519142) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475786) (lf 104458973921342) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3309935))) (node (node (node (lf 42334217805837) (lf 8634031075386093895708) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 8412679180088710447180) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 8781505937789120135176) (lf 8120901719) (lf 8120901719)) (lf 8121147495)) (node (node (lf 10256777044239291965458) (lf 125358016593996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 8265136760400524181660) (lf 7969786155846221561878) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326221)) (node (node (lf 15101075601) (lf 8265096202707324796972) (lf 15101075601) (lf 15101075601)) (node (lf 127556839309448) (lf 1130514567077117972) (lf 127556839309448) (lf 127556839309448)) (node (lf 65428391780423) (lf 8191327237512327004198) (lf 65428391780423) (lf 65428391780423)) (lf 3195211)) (node (node (lf 4228243499) (lf 7822320312737077985344) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 138000521101360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 118753162035270) (lf 7584194637) (lf 7584194637)) (lf 3539321))) (node (node (node (lf 253969) (lf 131951865233436) (lf 253969) (lf 253969)) (node (lf 4228210715) (lf 8412679184486756958292) (lf 4228210715) (lf 4228210715)) (node (lf 136903762043081) (lf 828744804203675660) (lf 136903762043081) (lf 136903762043081)) (lf 1693419988264583256)) (node (node (lf 50029725442067) (lf 126458199326806) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377215173) (lf 8855491124144743727206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708973726) (lf 1044917583902015510) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293467)) (node (node (lf 1315075282931302404) (lf 8634103141776224976940) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129207314768067) (lf 1130534358420930582) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720846502) (lf 8191327243009885143088) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285)) (node (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 1130531062570352702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192058031) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 8264961085922410414108) (lf 1597587) (lf 1597587)) (node (lf 1499315) (lf 116561655005256) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 7969624018563054534664) (lf 52232775721031) (lf 52232775721031)) (lf 141303419314353)) (node (node (lf 11879456909) (lf 126456051843126) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 128657088397396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 7969876222341210996748) (lf 122610245066955) (lf 122610245066955)) (lf 17181917404)) (node (node (lf 10537312397) (lf 131956831289446) (lf 10537312397) (lf 10537312397)) (node (lf 1646665) (lf 1130507969201946632) (lf 1646665) (lf 1646665)) (node (lf 15504023779) (lf 118753161953316) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 129204361732267) (lf 7896125297933001785398) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 16844980260) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899593) (lf 130854232637510) (lf 136904835899593) (lf 136904835899593)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 7896125283639350624284) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091763) (lf 131954818023496) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108007568621101206) (lf 855785093397463048) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2023603)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (node (lf 1153027620231119024) (lf 131955757547606) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820701) (lf 8560262109091584475156) (lf 6241820701) (lf 6241820701)) (lf 3449251)) (node (node (lf 10671579287) (lf 7822320301741961707564) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 137998105100300) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474425541) (lf 101166210482214) (lf 128108474425541) (lf 128108474425541)) (lf 3547567)) (node (node (lf 97318390292621) (lf 8486484158687564480566) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1130507971483648042) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 1044939574134571070) (lf 131407411962027) (lf 131407411962027)) (lf 3482023))) (node (node (node (lf 9887797121271134814221) (lf 8265123215508996046876) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 9076626847213796245654) (lf 119860458373196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 8560172030501967134728) (lf 66526426865737) (lf 66526426865737)) (lf 7986798647)) (node (node (lf 100066162565266) (lf 1671244) (lf 100066162565266) (lf 100066162565266)) (node (lf 55531042086981) (lf 128657893703776) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034719) (lf 101165136740374) (lf 53332690034719) (lf 53332690034719)) (lf 3260687)) (node (node (lf 123158188507280) (lf 116559775957036) (lf 123158188507280) (lf 123158188507280)) (node (lf 50032947060803) (lf 137998775910422) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407277777123) (lf 7969786166841337839658) (lf 131407277777123) (lf 131407277777123)) (lf 3440973)) (node (node (lf 7449600047) (lf 7822338327135587500096) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 16845832262) (lf 5839167571) (lf 5839167571)) (node (lf 7315497005) (lf 999917870841004102) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (node (lf 1414163271698956314) (lf 117661971955796) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 136904298930377) (lf 972854491231846412) (lf 136904298930377) (lf 136904298930377)) (lf 141303956185273)) (node (node (lf 10404368998033204142098) (lf 1753174) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 117111747289221) (lf 131957099724906) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 855785094605422618) (lf 1843297) (lf 1843297)) (lf 3440925)) (node (node (lf 1324087980348203042) (lf 8634112148975479734316) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1053962173398221003) (lf 1130500273828397082) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 57731273498697) (lf 104465953243198) (lf 57731273498697) (lf 57731273498697)) (lf 3359067)) (node (node (lf 11216124835161333678096) (lf 8265123235300205346880) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974708232082422267924) (lf 1130525565414785092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1080995317913796782) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 7822284264148849655836) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 8559955857719852957704) (lf 65427317907527) (lf 65427317907527)) (lf 140753663541424)) (node (node (lf 1204243) (lf 1490998) (lf 1204243) (lf 1204243)) (node (lf 175926223028284) (lf 8634058128869695373398) (lf 175926223028284) (lf 175926223028284)) (node (lf 9224371956933029609626) (lf 8781623033578455236620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17248952545)) (node (node (lf 990878240020267148) (lf 1917034) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 137997836746760) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772475619) (lf 130849266335780) (lf 15772475619) (lf 15772475619)) (lf 3391803)) (node (node (lf 128654538801323) (lf 8486421108292781178934) (lf 128654538801323) (lf 128654538801323)) (node (lf 120960038027404) (lf 1130500274633703462) (lf 120960038027404) (lf 120960038027404)) (node (lf 1080992019110461640) (lf 130854232637520) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 8486421093999130017820) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015777091735) (lf 8265096220299510841420) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 972878683709308936) (lf 48934106603593) (lf 48934106603593)) (lf 1859795)) (node (node (lf 14295408787) (lf 128656283091016) (lf 14295408787) (lf 14295408787)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 792716001010810902) (lf 14832853197) (lf 14832853197)) (lf 3211529)) (node (node (lf 14966579351) (lf 8043699245025388494892) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 1130534357749841932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369781444) (lf 1071957877524906022) (lf 15369781444) (lf 15369781444)) (lf 3162439)) (node (node (lf 11611226252) (lf 123157516910646) (lf 11611226252) (lf 11611226252)) (node (lf 16040845519) (lf 138000118448170) (lf 16040845519) (lf 16040845519)) (node (lf 1126030764498763946) (lf 972885277557702724) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3506547))) (node (node (node (lf 95118293049477) (lf 9150566931048665137180) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 972852292208951304) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 963870386419851410) (lf 125358553464916) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111478853827) (lf 8855473108646722584676) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195735) (lf 7969849206241004863510) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 2885984291) (lf 8634058105779951190060) (lf 2885984291) (lf 2885984291)) (node (lf 12175328519692063694914) (lf 138001058545686) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 135805324288167) (lf 7453340383171314171946) (lf 135805324288167) (lf 135805324288167)) (lf 3211601)) (node (node (lf 16040468655) (lf 8412634137495366893632) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 138003608961118) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833871) (lf 8781695125257353756746) (lf 61030076833871) (lf 61030076833871)) (lf 3506557))) (node (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 4362575917) (lf 119860995244116) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454570696) (lf 8560036924712169029644) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1153058410315186360)) (node (node (lf 86871888846994) (lf 136354072559706) (lf 86871888846994) (lf 86871888846994)) (node (lf 7822338331541218279556) (lf 138000118751274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 972868784883023908) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 100617059360931) (lf 128654404042796) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 137999044624410) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 999903583229689918) (lf 66528037642341) (lf 66528037642341)) (lf 3211615)) (node (node (lf 132504104607919) (lf 123158187999296) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785941) (lf 138003608223814) (lf 121510330785941) (lf 121510330785941)) (lf 1974385) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 548869) (lf 8855211860285916020764) (lf 548869) (lf 548869)) (node (lf 864788446912544912) (lf 136352327729216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1130534361910591562) (lf 121510330671253) (lf 121510330671253)) (lf 62129454063665)) (node (node (lf 3288473613) (lf 1409068) (lf 3288473613) (lf 3288473613)) (node (lf 4362592287) (lf 9150593983432754987092) (lf 4362592287) (lf 4362592287)) (node (lf 52232909905947) (lf 792710505600253964) (lf 52232909905947) (lf 52232909905947)) (lf 893021)) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 1130485978969063432) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101305049) (lf 972874282441244708) (lf 15101305049) (lf 15101305049)) (lf 3227943)) (node (node (lf 126456052375714) (lf 7896071254737473241142) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 1130531060154433562) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 972885284000301124) (lf 136904835916005) (lf 136904835916005)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 8486367050803601473564) (lf 2483134469) (lf 2483134469)) (node (lf 1458324) (lf 9150611991234194735176) (lf 1458324) (lf 1458324)) (node (lf 135804653084887) (lf 675614716265152520) (lf 135804653084887) (lf 135804653084887)) (lf 974899)) (node (node (lf 12013707411) (lf 123158187999296) (lf 12013707411) (lf 12013707411)) (node (lf 12953575601) (lf 9150593984532266614870) (lf 12953575601) (lf 12953575601)) (node (lf 6241869909) (lf 972878684514615316) (lf 6241869909) (lf 6241869909)) (lf 3195139)) (node (node (lf 4228112407) (lf 7379517379178834346028) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 1130485979237498892) (lf 48933166964745) (lf 48933166964745)) (node (lf 8634112179769926238370) (lf 7453250308979743342630) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277119)) (node (node (lf 33538393350187) (lf 8043744286519220420662) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 1130514568285077542) (lf 5436465223) (lf 5436465223)) (node (lf 61030211084331) (lf 1071984267011932264) (lf 61030211084331) (lf 61030211084331)) (lf 3441003))) (node (node (node (lf 13422952585) (lf 8265096193911231774748) (lf 13422952585) (lf 13422952585)) (node (lf 105015642841239) (lf 9150539935839179931724) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 855758701360300040) (lf 6510288983) (lf 6510288983)) (lf 958565)) (node (node (lf 954848892909928580) (lf 117661435084876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 6494019608349008805910) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 12953297041) (lf 9150503889449974857772) (lf 12953297041) (lf 12953297041)) (node (lf 128107668906121) (lf 138001058529300) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731273252903) (lf 8560199068592405823526) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 1130507971886301232) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742797) (lf 8560262135479863541828) (lf 7315742797) (lf 7315742797)) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 8634112140179386712092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4093992987) (lf 131955086458956) (lf 4093992987) (lf 4093992987)) (node (lf 136903762043093) (lf 675616912335618060) (lf 136903762043093) (lf 136903762043093)) (lf 2039929)) (node (node (lf 153937533648916) (lf 1736788) (lf 153937533648916) (lf 153937533648916)) (node (lf 117111747322053) (lf 9150666049822886068324) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610245099727) (lf 82468741365782) (lf 122610245099727) (lf 122610245099727)) (lf 3522841)) (node (node (lf 12013887651) (lf 8855446056262632734764) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 137998776270870) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071984270166999206) (lf 7969876242132420296752) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424597)) (node (node (lf 16040452263) (lf 8486457142587358347328) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 138001460625470) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090831) (lf 8781650096957661364312) (lf 132507192090831) (lf 132507192090831)) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 7822239228152575868956) (lf 1335429) (lf 1335429)) (node (lf 1080969475564863632) (lf 7896161336625625464904) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990909030104334484) (lf 1130531064315183192) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303419363561)) (node (node (lf 5436219409) (lf 117659958689846) (lf 5436219409) (lf 5436219409)) (node (lf 105565935550638) (lf 9150621005030519259220) (lf 105565935550638) (lf 105565935550638)) (node (lf 12765570287955625000986) (lf 101164465651724) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2105595)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504451858498) (lf 1130496974085505032) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6913040483) (lf 972881979022753828) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 7181017131) (lf 8265042165009354391606) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114897932) (lf 138001460477988) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 118759604551750) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 7822320292945868685340) (lf 10000343173) (lf 10000343173)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176150) (lf 828753600028393480) (lf 999917878962176150) (lf 999917878962176150)) (lf 2056439)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (node (lf 141300197695665) (lf 126458199326806) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 972858889278636052) (lf 6510321741) (lf 6510321741)) (lf 3293443)) (node (node (lf 1302679) (lf 8486367059599694495788) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 1130496974353940492) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139018789) (lf 882806693175001126) (lf 57731139018789) (lf 57731139018789)) (lf 3440961)) (node (node (lf 24741897609229) (lf 8855401025763917086774) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 972881979022819390) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375473))) (node (node (node (lf 9887652997286160605188) (lf 9150539909450900865052) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 882780298453483528) (lf 53332287332425) (lf 53332287332425)) (lf 8121147479)) (node (node (lf 100615985488019) (lf 126457528238156) (lf 100615985488019) (lf 100615985488019)) (node (lf 46734412161093) (lf 136354072559706) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 105563720745104) (lf 8634031084182186917932) (lf 105563720745104) (lf 105563720745104)) (node (lf 127557845983368) (lf 137998642053140) (lf 127557845983368) (lf 127557845983368)) (node (lf 65428391780391) (lf 8560262118987189125158) (lf 65428391780391) (lf 65428391780391)) (lf 3244363)) (node (node (lf 7449468971) (lf 8265042170506912530496) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 1130525564072607792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194605) (lf 122052099571782) (lf 7584194605) (lf 7584194605)) (lf 3187075))) (node (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (node (lf 3422904347) (lf 8486466160781729382484) (lf 3422904347) (lf 3422904347)) (node (lf 123709622493385) (lf 8559964867118130970636) (lf 123709622493385) (lf 123709622493385)) (lf 1693419988130267224)) (node (node (lf 6107144219) (lf 128657222615126) (lf 6107144219) (lf 6107144219)) (node (lf 117111478853765) (lf 128658296356966) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926708908190) (lf 8560262110191096102934) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235)) (node (node (lf 10773348923200854310916) (lf 8855464070661142249516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478226456770) (lf 137999044345882) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908841) (lf 8560262124484747264048) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 11215908654132681342992) (lf 8265105220901695832128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1130534361105285182) (lf 1744981) (lf 1744981)) (lf 131407411994831) (lf 119857237147676)))) (node (node (node (node (lf 1597603) (lf 8412535038512355262492) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 8265105225299742343240) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 8559919828922833928200) (lf 52232775720983) (lf 52232775720983)) (lf 140753663541480)) (node (node (lf 1187977) (lf 128655075131446) (lf 1187977) (lf 1187977)) (node (lf 105015575691422) (lf 9150666041026793046100) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245001371) (lf 972854491232124940) (lf 122610245001371) (lf 122610245001371)) (lf 17249018097)) (node (node (lf 14832345237) (lf 136354877866086) (lf 14832345237) (lf 14832345237)) (node (lf 44535120453701) (lf 1130511267736879112) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772459235) (lf 130849266253860) (lf 15772459235) (lf 15772459235)) (lf 3326257)) (node (node (lf 129204227498147) (lf 8043699250522946633782) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 138003608223780) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 972888582535184458) (lf 136905372803273) (lf 136905372803273)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 8043699236229295472668) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 882806691161735176) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056419)) (node (node (lf 5704491029) (lf 119860189937736) (lf 5704491029) (lf 5704491029)) (node (lf 1597507) (lf 136353804124246) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 7010456384819777716246) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 12819095707) (lf 8265042159511796252716) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 1130514566540247052) (lf 57730333810761) (lf 57730333810761)) (node (lf 127558718603460) (lf 972878685722574886) (lf 127558718603460) (lf 127558718603460)) (lf 3178821)) (node (node (lf 96768634470540) (lf 119858981978166) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449862223) (lf 1130511270018580522) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 8560262132181328658494) (lf 131407411765419) (lf 131407411765419)) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 8412697168098940895260) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 74772159971336) (lf 5973385289) (lf 5973385289)) (lf 7986667575)) (node (node (lf 117658348609682) (lf 117661971955796) (lf 117658348609682) (lf 117658348609682)) (node (lf 97926090784102505085681668) (lf 9150666047623862812768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105784551419033653416149022) (lf 972878684648833046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293455)) (node (node (lf 123158188490896) (lf 8265105209906579554348) (lf 123158188490896) (lf 123158188490896)) (node (lf 58829979623499) (lf 1130494776001740822) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608643239) (lf 8560081977201117233194) (lf 128108608643239) (lf 128108608643239)) (lf 3457357)) (node (node (lf 11879702699) (lf 7896125303430559924288) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 138002266783818) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1044953867785797702) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (node (lf 532541) (lf 8265123246295321624660) (lf 532541) (lf 532541)) (node (lf 1008925627905638600) (lf 1044912086343516172) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141303956054201)) (node (node (lf 120407194837147) (lf 125358956118106) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311429) (lf 136355146301546) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690051153) (lf 972878684917268506) (lf 53332690051153) (lf 53332690051153)) (lf 3490077)) (node (node (lf 1324114368627269666) (lf 126455380754476) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1053962173263995074) (lf 138001058578458) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 66528037642343) (lf 909831590682116158) (lf 66528037642343) (lf 66528037642343)) (lf 3391835)) (node (node (lf 11216124835161333661712) (lf 119859653066816) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726246480931749908) (lf 1130534361507938372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1080995317913600174) (lf 136349911810076)))) (node (node (node (node (lf 1409359877) (lf 7896071240443822080028) (lf 1409359877) (lf 1409359877)) (node (lf 12416606357) (lf 9150593976835685220424) (lf 12416606357) (lf 12416606357)) (node (lf 52232641372183) (lf 828744803935240200) (lf 52232641372183) (lf 52232641372183)) (lf 140753663492272)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (node (lf 175926223011888) (lf 119861129461846) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224362949183415074970) (lf 828744804740546580) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17248952513)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1130522262853320712) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007363) (lf 1044953867785797668) (lf 15504007363) (lf 15504007363)) (lf 3440955)) (node (node (lf 128654404575394) (lf 112162400469046) (lf 128654404575394) (lf 128654404575394)) (node (lf 990904631520952460) (lf 138001058676774) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117020816129425608) (lf 1044953873154637912) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359079))) (node (node (node (lf 9664798852) (lf 8855355975473992138780) (lf 9664798852) (lf 9664798852)) (node (lf 101717107859607) (lf 8412670172889455689804) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 1044936277747367944) (lf 66526426882133) (lf 66526426882133)) (lf 1859763)) (node (node (lf 10537312389) (lf 131954818023496) (lf 10537312389) (lf 10537312389)) (node (lf 6644359235) (lf 9150612001129799385178) (lf 6644359235) (lf 6644359235)) (node (lf 14832853149) (lf 101165136379926) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 14966841503) (lf 8265060173910305767468) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485877828) (lf 1130485979774369812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15571132612) (lf 7969849215037097885734) (lf 15571132612) (lf 15571132612)) (lf 3211591)) (node (node (lf 11812577420) (lf 125356540198966) (lf 11812577420) (lf 11812577420)) (node (lf 130856783569098) (lf 1130522265135022122) (lf 130856783569098) (lf 130856783569098)) (node (lf 1126030764498567338) (lf 1044942872669372484) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 119857237147676) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688377) (lf 125358016593996) (lf 16711688377) (lf 16711688377)) (node (lf 8120967257) (lf 1044909887320621064) (lf 8120967257) (lf 8120967257)) (lf 16577781975)) (node (node (lf 1543675913) (lf 126458065109076) (lf 1543675913) (lf 1543675913)) (node (lf 125907571876035) (lf 9150621013826612281444) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195727) (lf 8191210135125922136086) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 2886000675) (lf 8855419034664868462636) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 1130507970141470742) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 8560262121186212380714) (lf 131407143526567) (lf 131407143526567)) (lf 3244369)) (node (node (lf 11745452199) (lf 8486421113790339317824) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 138004682702958) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143666798638) (lf 999917870841004112) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539325))) (node (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 4362575901) (lf 8412724220483030745172) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454554312) (lf 7010528436916257636364) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1153058410315055288)) (node (node (lf 119857371906203) (lf 1785946) (lf 119857371906203) (lf 119857371906203)) (node (lf 8412634141899923931268) (lf 138001460928574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 855777391849848868) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227941)) (node (node (lf 127005875298467) (lf 131952938975276) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162635) (lf 1130514567479771162) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129454227529) (lf 1044939579503476798) (lf 62129454227529) (lf 62129454227529)) (lf 3277151)) (node (node (lf 106114751766673) (lf 125357211287616) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 138004682096710) (lf 117112149942421) (lf 117112149942421)) (lf 62129856946257) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 548899) (lf 9150359765465805717532) (lf 548899) (lf 548899)) (node (lf 1080969475564880044) (lf 7822338331533634011208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573217476) (lf 138003608223824) (lf 990910679573217476) (lf 990910679573217476)) (lf 13577312605488510992464)) (node (node (lf 5435957261) (lf 109963377180726) (lf 5435957261) (lf 5435957261)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 7969786150348663422988) (lf 52232909840411) (lf 52232909840411)) (lf 892989)) (node (node (lf 33537051025421) (lf 1835104) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687948871) (lf 1130488177992351752) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248821465) (lf 1044931877552914468) (lf 17248821465) (lf 17248821465)) (lf 3309863)) (node (node (lf 126456052433063) (lf 8265006136212335362102) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939109294114947140) (lf 1130534358689366042) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608659657) (lf 1044942878038360132) (lf 128108608659657) (lf 128108608659657)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 8633941003393546321948) (lf 4630618117) (lf 4630618117)) (node (lf 1507476) (lf 125357748158536) (lf 1507476) (lf 1507476)) (node (lf 122610110881943) (lf 7969669054559328321544) (lf 122610110881943) (lf 122610110881943)) (lf 811091)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869901) (lf 7969849205141493235732) (lf 6241869901) (lf 6241869901)) (lf 3219847)) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1130488178260787212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 26941055131661) (lf 8265105215404137693238) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 137999850012710) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801067) (lf 882809985267433534) (lf 61030076801067) (lf 61030076801067)) (lf 3457387))) (node (node (node (lf 1155085) (lf 8412670146501176623132) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 116561923440716) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 7969849198544423469064) (lf 66526426882121) (lf 66526426882121)) (lf 958549)) (node (node (lf 1237015) (lf 119860458373196) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 8855491117547673960538) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 7453250300183650320406) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 15100780689) (lf 112161729380396) (lf 15100780689) (lf 15100780689)) (node (lf 127557845983428) (lf 1130507970007253012) (lf 127557845983428) (lf 127557845983428)) (node (lf 61029808365639) (lf 8781559997477323096102) (lf 61029808365639) (lf 61029808365639)) (lf 3457353)) (node (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487368) (lf 138000521019440) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7315742765) (lf 1044946171204288582) (lf 7315742765) (lf 7315742765)) (lf 3473785))) (node (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228276267) (lf 136353133035596) (lf 4228276267) (lf 4228276267)) (node (lf 123709622509769) (lf 6272568601973985820684) (lf 123709622509769) (lf 123709622509769)) (lf 13872496543863466164312)) (node (node (lf 153937533632520) (lf 119861129461846) (lf 153937533632520) (lf 153937533632520)) (node (lf 125907840344261) (lf 131956697071716) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099679) (lf 1044917583901933590) (lf 122610245099679) (lf 122610245099679)) (lf 3195163)) (node (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 1130525562327777302) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108013067185963174) (lf 972874282441424944) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3473749)) (node (node (lf 16040583343) (lf 8855392024062220468288) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1130522266477199422) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090799) (lf 8781695132953935151192) (lf 132507192090799) (lf 132507192090799)) (lf 112160655638556)))) (node (node (node (node (lf 1597573) (lf 7896026204447548293148) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 8265096218100487585864) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 1130531064717836382) (lf 990910679573102740) (lf 990910679573102740)) (lf 132507192074417)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550622) (lf 126458065109076) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287955624935450) (lf 972878683977744396) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 2056413)) (node (node (lf 10537361549) (lf 1867876) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504854519879) (lf 1130500272620437512) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7181475939) (lf 972885277557686308) (lf 7181475939) (lf 7181475939)) (lf 3211569)) (node (node (lf 10994736874783114616866) (lf 109963377180726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 121509793849541) (lf 16844898340) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803301) (lf 122058139484230) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578662) (lf 128656283091016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 7969741112153366380552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023651)) (node (node (lf 14161240211) (lf 112163608428616) (lf 14161240211) (lf 14161240211)) (node (lf 17248559289) (lf 128657222615126) (lf 17248559289) (lf 17248559289)) (node (lf 6510321693) (lf 1044916484390305812) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 1564831) (lf 9150449846254446313516) (lf 1564831) (lf 1564831)) (node (lf 57730333745221) (lf 1130500272888872972) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304280644) (lf 101166210400294) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729)) (node (node (lf 33538393350181) (lf 9150548930943806783542) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 1130500274902138922) (lf 7449731147) (lf 7449731147)) (node (lf 13355929156955920744490) (lf 1044939574134489150) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 116558702215196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653869361651925158) (lf 8412697194487219961932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 882780299124572168) (lf 66526963769429) (lf 66526963769429)) (lf 8121147447)) (node (node (lf 118209782145171) (lf 131955086458956) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 125359358771296) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 882806692101259286) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 123155906789520) (lf 8855392013067104190508) (lf 123155906789520) (lf 123155906789520)) (node (lf 1044953874296242312) (lf 1130534358286712852) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61029808136231) (lf 8781623047872106397734) (lf 61029808136231) (lf 61029808136231)) (lf 3342667)) (node (node (lf 4228243495) (lf 9150485886046581620800) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 1130534360165761072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693645) (lf 127550328799302) (lf 7315693645) (lf 7315693645)) (lf 3219847))) (node (node (node (lf 647199) (lf 109962706092076) (lf 647199) (lf 647199)) (node (lf 1414164371881738282) (lf 8855401042256591503444) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 136904298930389) (lf 7453178237092054122508) (lf 136904298930389) (lf 136904298930389)) (lf 136905775456473)) (node (node (lf 6107160603) (lf 131955757547606) (lf 6107160603) (lf 6107160603)) (node (lf 125907571875973) (lf 9150666050922397696102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926440472734) (lf 972862187813240858) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375389)) (node (node (lf 1315106069256880132) (lf 9150611975841031946284) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982156300482) (lf 1130494776270176282) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454243941) (lf 8781623053369664536624) (lf 62129454243941) (lf 62129454243941)) (lf 3424599)) (node (node (lf 11216124826914795126800) (lf 8412679173491640680512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632900) (lf 138001863278660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 131407411994799) (lf 123155772080156)))) (node (node (node (node (lf 106663500726404) (lf 100066027552796) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466515) (lf 9150548940839411433544) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 828743704423596040) (lf 48934106488855) (lf 48934106488855)) (lf 1153054011731804336)) (node (node (lf 11879456905) (lf 131953610063926) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675210) (lf 972854491232206860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018081)) (node (node (lf 14832345229) (lf 1884262) (lf 14832345229) (lf 14832345229)) (node (lf 48933166964805) (lf 137997836664840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789635) (lf 118753162035236) (lf 15369789635) (lf 15369789635)) (lf 3359031)) (node (node (lf 95669055742114) (lf 8265060179407863906358) (lf 95669055742114) (lf 95669055742114)) (node (lf 120960038027460) (lf 138004682096676) (lf 120960038027460) (lf 120960038027460)) (node (lf 9150666052579048063176) (lf 118759604551760) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424613))) (node (node (node (lf 1122313) (lf 8265060165114212745244) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 7896161338824648720460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 101164197134344) (lf 1777753) (lf 1777753)) (lf 2056403)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (node (lf 4765294659) (lf 8412724223781565628506) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 8191048005539336503318) (lf 15101305051) (lf 15101305051)) (lf 3514795)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 137998105182220) (lf 48933703852041) (lf 48933703852041)) (node (lf 15571132642) (lf 999900283486847014) (lf 15571132642) (lf 15571132642)) (lf 3195205)) (node (node (lf 11812577450) (lf 8412724203990356328502) (lf 11812577450) (lf 11812577450)) (node (lf 14966972619) (lf 138000118366250) (lf 14966972619) (lf 14966972619)) (node (lf 129207851638955) (lf 8781623061066245931070) (lf 129207851638955) (lf 129207851638955)) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 8634058096983858167836) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653868811560468630) (lf 8634103159368411021388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 972852292208869384) (lf 8120901717) (lf 8120901717)) (lf 16712130791)) (node (node (lf 117659959222418) (lf 119860995244116) (lf 117659959222418) (lf 117659959222418)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913153249393756454942) (lf 999900282413105174) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326223)) (node (node (lf 1335331) (lf 9150548925446248644652) (lf 1335331) (lf 1335331)) (node (lf 12175256455500821782594) (lf 1130496975025029142) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 135805726957799) (lf 855785095679164458) (lf 135805726957799) (lf 135805726957799)) (lf 3490125)) (node (node (lf 11879702695) (lf 8043699256020504772672) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 16845832272) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929895) (lf 1071978764487606342) (lf 62129856929895) (lf 62129856929895)) (lf 3441021))) (node (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 499757) (lf 8634058127770183745620) (lf 499757) (lf 499757)) (node (lf 1117015867454570708) (lf 828753600296828940) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136904835801273)) (node (node (lf 120407060603027) (lf 126458467762266) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 136355548954736) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 8191210137324945391642) (lf 53332690018385) (lf 53332690018385)) (lf 3522845)) (node (node (lf 1324114369164197927) (lf 8855491092258906521644) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1053962173398212802) (lf 1130507970409906202) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129454243913) (lf 104465953325118) (lf 62129454243913) (lf 62129454243913)) (lf 3440987)) (node (node (lf 106114751783085) (lf 8486511185782886891584) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 138002265882694) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1080995317645164718) (lf 1277980)))) (node (node (node (node (lf 2483101701) (lf 8043645193033766928412) (lf 2483101701) (lf 2483101701)) (node (lf 1507506) (lf 123158724870216) (lf 1507506) (lf 1507506)) (node (lf 103367511432038939215151126) (lf 7010438362724686807048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974965)) (node (node (lf 1812127763) (lf 112163071557696) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 8412724221582542372950) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956382669815962) (lf 7010438369321756573716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17248821441)) (node (node (lf 2080595991) (lf 1966192) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 1130525561388253192) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007331) (lf 1071975465952673828) (lf 15504007331) (lf 15504007331)) (lf 3506491)) (node (node (lf 128654538793122) (lf 7896161326730020814902) (lf 128654538793122) (lf 128654538793122)) (node (lf 120960037978252) (lf 1130507971215212582) (lf 120960037978252) (lf 120960037978252)) (node (lf 1117024664621465800) (lf 1071975470918910040) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457383))) (node (node (node (lf 109960827576452) (lf 9150503880653881835548) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669479) (lf 8486457149184428113996) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1071957875511640072) (lf 5973401685) (lf 5973401685)) (lf 1728691)) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 972859988789985302) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 12953313437) (lf 8412634126500250615852) (lf 12953313437) (lf 12953313437)) (node (lf 128107668906181) (lf 1130494775867523092) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 7969876236634862157862) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 1433647) (lf 8634112154473037873206) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1130525563669954602) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126029114627145898) (lf 909834882237677636) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3375481))) (node (node (node (lf 112711552835717) (lf 8412724189696705167388) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 126457528238156) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901705) (lf 8191327221019652587528) (lf 8120901705) (lf 8120901705)) (lf 16577781943)) (node (node (lf 5972877333) (lf 128657088397396) (lf 5972877333) (lf 5972877333)) (node (lf 117111747289283) (lf 8855491123045232099428) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195679) (lf 882787995034877974) (lf 123710025195679) (lf 123710025195679)) (lf 3293463)) (node (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 1130511268676403222) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 855785096081817648) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 12819226795) (lf 112163071557696) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130511271360757822) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143398363182) (lf 1044953867785797712) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3383707))) (node (node (node (lf 113261375897744) (lf 128654404042796) (lf 113261375897744) (lf 113261375897744)) (node (lf 4094009373) (lf 8486511196778003169364) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 7969759128750899150860) (lf 1794139) (lf 1794139)) (lf 1153058409375531192)) (node (node (lf 119857237680274) (lf 125359358771296) (lf 119857237680274) (lf 119857237680274)) (node (lf 8412670170696942895236) (lf 138002266234954) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401323098192) (lf 972870983906312228) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309861)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 137999044706330) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 1071961177267748926) (lf 66527500738633) (lf 66527500738633)) (lf 3293535)) (node (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510599237829) (lf 138002265931850) (lf 121510599237829) (lf 121510599237829)) (lf 62129856913489) (lf 8412490002516081475612))))) (node (node (node (node (node (lf 1161964990027153412) (lf 94568469331996) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1080961229026328720) (lf 8265060189303468556360) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573217428) (lf 138004279394384) (lf 990910679573217428) (lf 990910679573217428)) (lf 13577312605488510992432)) (node (node (lf 3288473609) (lf 112162400469046) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893667069982) (lf 9150611997831264501844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 50033349713947) (lf 8560081960708442816524) (lf 50033349713947) (lf 50033349713947)) (lf 761917)) (node (node (lf 10478164998020038606868) (lf 126459138850916) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12027664488512367419458) (lf 137997836386312) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1153045214564942040) (lf 104465953177636) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195179)) (node (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100344827939109294114947084) (lf 137999849668644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 1071964475802632260) (lf 136905372803303) (lf 136905372803303)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 8855473093253559795784) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 972852292208590856) (lf 135804250415255) (lf 135804250415255)) (lf 679987)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (node (lf 17248559295) (lf 125358687682646) (lf 17248559295) (lf 17248559295)) (node (lf 6241869853) (lf 8781505944386189901844) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 6375858207) (lf 9150404810258172526636) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 137998104821772) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162520133) (lf 7969786164642314584102) (lf 59930162520133) (lf 59930162520133)) (lf 3375425)) (node (node (lf 59926672416811) (lf 8412679167994082541622) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449747535) (lf 1130522264866586662) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 7969876249829001691198) (lf 61030076604459) (lf 61030076604459)) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 8486457122796149047324) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802505322647) (lf 8265105227498765598796) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 8560145008904202862600) (lf 5973401673) (lf 5973401673)) (lf 2023543)) (node (node (lf 5838921751) (lf 123158993305676) (lf 5838921751) (lf 5838921751)) (node (lf 1017928978064244931) (lf 128657491050586) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 14832738461) (lf 828759098526138390) (lf 14832738461) (lf 14832738461)) (lf 3260685)) (node (node (lf 15101075613) (lf 7896161321232462676012) (lf 15101075613) (lf 15101075613)) (node (lf 118760746287240) (lf 137998641971220) (lf 118760746287240) (lf 118760746287240)) (node (lf 61029808365607) (lf 972868784883367974) (lf 61029808365607) (lf 61029808365607)) (lf 3162443)) (node (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1130514568956166192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 1071967769371164742) (lf 7584194661) (lf 7584194661)) (lf 3506553))) (node (node (node (lf 918828892453707908) (lf 128653330300956) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228276251) (lf 8265105231896812109908) (lf 4228276251) (lf 4228276251)) (node (lf 136904298930391) (lf 6493929530858903093260) (lf 136904298930391) (lf 136904298930391)) (lf 1693419988264583272)) (node (node (lf 1269787) (lf 125358687682646) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 136354743648356) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926708973774) (lf 7969903249436533407766) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277083)) (node (node (lf 1017911383730471075) (lf 123156845821996) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 129207314800843) (lf 1130531059885998102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108016365787996326) (lf 972874282441506864) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490133)) (node (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130525565012131902) (lf 14698569875) (lf 14698569875)) (lf 132507192058063) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 8043600157037493141532) (lf 1335443) (lf 1335443)) (node (lf 450611) (lf 9150539933640156676168) (lf 450611) (lf 450611)) (node (lf 1761367) (lf 1130534363252768862) (lf 1761367) (lf 1761367)) (lf 141303419363505)) (node (node (lf 1187981) (lf 125356540198966) (lf 1187981) (lf 1187981)) (node (lf 105565935485086) (lf 8855491114249139077204) (lf 105565935485086) (lf 105565935485086)) (node (lf 12765561280206010400794) (lf 8560145011103226118156) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2105565)) (node (node (lf 86322065875085) (lf 128658296356966) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 138001058430984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181492323) (lf 5369282596) (lf 7181492323) (lf 7181492323)) (lf 3244337)) (node (node (lf 96218878664867) (lf 7822338321638029361206) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 138002265882660) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 127555697705030) (lf 132506789388489) (lf 132506789388489)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 7822338307344378200092) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578646) (lf 9150666034429723279432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270019068054) (lf 7969786148149640167432) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2023635)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559281) (lf 9150666042126304673878) (lf 17248559281) (lf 17248559281)) (node (lf 6241820749) (lf 1044916484390387732) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1826975) (lf 105564659515436) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 1130507969470382092) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304280612) (lf 909828290939273254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 138001058709546) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 972881979022901310) (lf 131407411962059) (lf 131407411962059)) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076653869361651925142) (lf 8855419052257054507084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 7969876220142187741192) (lf 6510288981) (lf 6510288981)) (lf 7986798679)) (node (node (lf 118209782210711) (lf 136353133035596) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042054213) (lf 126458870415456) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034767) (lf 101165136658454) (lf 53332690034767) (lf 53332690034767)) (lf 3244303)) (node (node (lf 123158188507292) (lf 9150539918246993887276) (lf 123158188507292) (lf 123158188507292)) (node (lf 1663051) (lf 1130488178931875862) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 7010555475006696325162) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)) (node (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 138001461477438) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 130849266335814) (lf 7315693613) (lf 7315693613)) (lf 3375485))) (node (node (node (lf 1216014783430770704) (lf 112161729380396) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1414164371881738266) (lf 9150548947436481200212) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 136903762026697) (lf 855760899175383052) (lf 136903762026697) (lf 136903762026697)) (lf 136905775456441)) (node (node (lf 6107127827) (lf 136353804124246) (lf 6107127827) (lf 6107127827)) (node (lf 125908377247941) (lf 136354877866086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1004422578034032798) (lf 828753601236353050) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391773)) (node (node (lf 56628540137507) (lf 125355869110316) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053955576194228418) (lf 1130496975293464602) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500755045) (lf 882809992917844030) (lf 66527500755045) (lf 66527500755045)) (lf 3490135)) (node (node (lf 91882494649641645491191824) (lf 117660629778496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400632852) (lf 1130522266879852612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1080995317913796814) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 7527136358968959959068) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 117661166649416) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 7010429355525432049672) (lf 52232641470535) (lf 52232641470535)) (lf 132507124957360)) (node (node (lf 1450129) (lf 136351656640566) (lf 1450129) (lf 1450129)) (node (lf 1441187619047702576) (lf 136353669906516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224371956933029675162) (lf 1044912086343876620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018049)) (node (node (lf 121506572181645) (lf 136355146301546) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369789603) (lf 127550328799268) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 1053937981860438178) (lf 8412634131997808754742) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 112713499443340) (lf 1130496976098770982) (lf 112713499443340) (lf 112713499443340)) (node (lf 1117024664621465828) (lf 127555697705040) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457381))) (node (node (node (lf 1188989885118226436) (lf 8412634117704157593628) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105015777091751) (lf 8043735291414593568844) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 101164197216264) (lf 53332287348821) (lf 53332287348821)) (lf 2056371)) (node (node (lf 117108525670547) (lf 126457259802696) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 765694402843934742) (lf 14832853205) (lf 14832853205)) (lf 3178761)) (node (node (lf 12819095703) (lf 7822338316140471222316) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 1130525561656688652) (lf 57729796874249) (lf 57729796874249)) (node (lf 127558718603460) (lf 1044936279760633894) (lf 127558718603460) (lf 127558718603460)) (lf 3227973)) (node (node (lf 96768634470540) (lf 8486511180285328752694) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714443) (lf 1130514568553513002) (lf 16040714443) (lf 16040714443)) (node (lf 1126030764498763978) (lf 107757508804676) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3473779))) (node (node (node (lf 112711552868493) (lf 8855419025868775440412) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953526455) (lf 8855464088253328293964) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 1044909887320539144) (lf 66526963769417) (lf 66526963769417)) (lf 16712130775)) (node (node (lf 117659959279767) (lf 123159530176596) (lf 117659959279767) (lf 117659959279767)) (node (lf 112713432342723) (lf 136354475212896) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913148743045081579550) (lf 1071957876451164182) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211543)) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 12175328513094859710530) (lf 1130500273559961622) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 131407277777063) (lf 972878685991010346) (lf 131407277777063) (lf 131407277777063)) (lf 3178833)) (node (node (lf 12819243183) (lf 8265060184905422045248) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 138003206307928) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929871) (lf 8191327257303536304202) (lf 62129856929871) (lf 62129856929871)) (lf 3473789))) (node (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 499741) (lf 8855419056655101018196) (lf 499741) (lf 499741)) (node (lf 1117012018962530504) (lf 7969741114352389636108) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 1153058410315186392)) (node (node (lf 120407194820755) (lf 131956025983066) (lf 120407194820755) (lf 120407194820755)) (node (lf 8412670172896167502018) (lf 137999045009434) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 101166210138148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 10847144912193109418018) (lf 9150638997438796218412) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1679437) (lf 1130511268944838682) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 972881985465417790) (lf 66527500755017) (lf 66527500755017)) (lf 3490139)) (node (node (lf 132503030849709) (lf 9150593972437638709312) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 16844980294) (lf 119311307530389) (lf 119311307530389)) (lf 1076488969238724782) (lf 7084324429206577840156)))) (node (node (node (node (lf 4630585349) (lf 8265006121918684200988) (lf 4630585349) (lf 4630585349)) (node (lf 12349489300) (lf 8486529204579442917448) (lf 12349489300) (lf 12349489300)) (node (lf 122610110882003) (lf 7231799291609604079624) (lf 122610110882003) (lf 122610110882003)) (lf 974947)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (node (lf 12953575609) (lf 8486511197877514797142) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 828753600833699860) (lf 1810525) (lf 1810525)) (lf 1157561459784024256)) (node (node (lf 4228112411) (lf 2031736) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1130531058946473992) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442819) (lf 1071984262045827108) (lf 15772442819) (lf 15772442819)) (lf 3522875)) (node (node (lf 1417261) (lf 8265096208204882935862) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130511269750145062) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449416) (lf 1044957171689521246) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359083))) (node (node (node (lf 109960827576452) (lf 112160655638556) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669463) (lf 8634031101774372962380) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 7231979435594699227144) (lf 53332287348809) (lf 53332287348809)) (lf 1126035161941164210)) (node (node (lf 14295474325) (lf 1638472) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 8634112174264247173210) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 828753600967917590) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 15100797085) (lf 8633995055385167888428) (lf 15100797085) (lf 15100797085)) (node (lf 119310502109321) (lf 1130496974890811412) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029942616135) (lf 909818389160575014) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)) (node (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 1130531061228175402) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194667) (lf 972885277557784644) (lf 7584194667) (lf 7584194667)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 9150593952646429409308) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228358187) (lf 8855491109851092566092) (lf 4228358187) (lf 4228358187)) (node (lf 123709622509781) (lf 8560262102494514708488) (lf 123709622509781) (lf 123709622509781)) (lf 16577650871)) (node (node (lf 5972877321) (lf 131955623329876) (lf 5972877321) (lf 5972877321)) (node (lf 125907840311491) (lf 9150639028225121796196) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 882787995705966614) (lf 123710025162959) (lf 123710025162959)) (lf 3424537)) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 137998776188950) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108016365787996386) (lf 101166881488944) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3375445)) (node (node (lf 16040452267) (lf 8265096213702441074752) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 138001460543550) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 1071975465952673872) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94568469331996))) (node (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 8634085149367948017748) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 8560054939110678544396) (lf 52233044189211) (lf 52233044189211)) (lf 2056427)) (node (node (lf 119857371898002) (lf 126458870415456) (lf 119857371898002) (lf 119857371898002)) (node (lf 8412670172895966150788) (lf 1130480481410842632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490649) (lf 1044928579017981988) (lf 141302345490649) (lf 141302345490649)) (lf 3162407)) (node (node (lf 100067236438178) (lf 7379562420672666271798) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132458688581) (lf 1130522264061280282) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 107764488126532) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 132503030833297) (lf 128655746220096) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 1130525565817438282) (lf 121510599237781) (lf 121510599237781)) (lf 62129856716849) (lf 8486276978811053899804))))))
set_option maxRecDepth 524288 in
private def p31355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c0cc800f00ee0a32743c1311d0d3ca634080a1021e03f2763c08f1d8d3c9e5b785a716f513a62748b049dbf0ee42754ec5977a2ed476f81251d893c9615c80069e470ebc5d04f21826e08e41494f1f811a3be2751c0a11d453c760388e7c9d2704dc7494f0d8cfe17c42fb85f9073e07ba5c4cb891e1a2caa75ec67f02b63af40c589189e37153448a4f1983ba19fc0cc819d033e055475e4f178f761c0a746c08701062bfa5c4c1af034a2e2235dc7bb0d752e9e7468ba69e2b169c5d14f11811a00ea5d3cec316a63b0c7888bdb038a04b4752829f00e601ec14582271e2e3c545d38ed7074e2e925d3c681023a04945b68ba91d52042c2758501167a03745d34ed780de3b5c0644f159e2a2e8278bc08701062c2474a8b289e23026404e8f109e2b1a04207841b09de2ea2789c08b00dd1c5e3ee87169e233a8c5b64edb80f20a4a383c7071db607b2787c10101e13c360d08b269e1700ac7164f098c6e18ac0968ea504a20a4a783cba30a9a2fd2782c7cd0d853a0e74181ec9e07089c7444f0196da15345bc4eff81162e92700c6290d1238043d94e9b8c523a6c3c84ed59daa1c0a71bcba3162e3bac0438e369dfb1b2c3e586c09df700c40324ef98052018277bc03d1deb1a34014802b02311a8600c86ad006e05cc35b80050d421ce41844ecf875a0ec45fa46af8e8601bc35786d48d5b1bfc38286a10d5a1adc3a08ece8d531aa4779c6cf00dd2b0676481c50d022dbc5da8bb916160ec42ff8ac101da3bc603786cb0d9e1a8435486b70e7a3b3e76780369ddf1eec39e4ae9838a1a0433f8eef074e17fc5748ac1031607b438586a10d961bfc0378eeb01da2db2777c681174a2fdc77583b10e0a1ab43a08309061a0ae42078bfd076a13ba776ce8d17b13bae0ad81729dd304440a54ee78572106c1874ee5801e0672771c1dd03390d662d382b9090a0d62770c3a717713b7e04c809d1d462dba769c08b074e3b4a0f7c1ef00dd3b7602581eb0d863b6e3e6870c9db300ac01d4ed78db23b563dd86ce9da701bc2ff81ef8da607bc388c6ad0e213b4608e812116c93b3e00183089d9b07147424ecb8b4e2d82764c08b010e2c62763c1111cf93b1620d80c88dcf1e9c3734ec38c6e3b0c11b821c9d87078409682929d8314f41874ebf853a08dc1454e9d844e0a5475b4bdb97b63ab45e64bdb9d3a079c0da81dd1d4a2f6a75ec1c100de3a1436782950d520a2c381822702e13a7e74f86fe9d7707841284eb9821a3aa275bc1eb1c6a05c275acead037538461bb8681071e2fec5f98c0907460ad41898eb1181e0ed427584ef09e2103c7084eb38f961ce2758c3a3024201bc36586cf0d421aa43ab873d078e133418346a58dca1a94757c6cd00dd3ab609681d71d570a8c1474e9d9d3a2f6a74bce970da53aa634080fa9d4f01c41014ea5825a0a7c1474ea382660a32750c09f01a13a7e3e586b69d3b3a8474f825711063a645e0828f00e2080c74e4ea191063a645e081d71d393a7e4418e9917820a2c14e8e9d979a06845ca4e9b8fba1eca74cc67f1d1d3a5e0b886ad0e093a56014803a8f431f4c3d04e9384720342748c70500de1ab43694e878d023a1a747c1dd03313a3611c829f05153a2e0358e8982b605c2743c0a701fd3a160f58e8380de3a0638587cb0d9539fe04581eb0e161a84365806f07462fea73ec02f00c139ee1d78bfa8f5f01cc14946b38d661eba146c68101fd0a2e1468077051539e633f81e50bee39de03c828e9ceb0b8c26184049ce7118c33d416182be058431f4e718b1619da334c3ef0ece19a435ac6b50f8d39be25684f880ab01541ce4e6d8c9215dc332410781d6041a72bce570e2d1ac63e086b10e560a5a735c211043d39a609d8e61051d399e32c82590cf539563498e549cc70f5c2318e629ccb0f5c2628e63817e101a393c7270e2b1f7438a4e6180f613b272fc13b0521397627b87610fa61e1272dc6410cd1396625c8690845f031c11747778de21d8e3e187628dc31ad4370471d8eee1e3438e47718fba1dc272bc7dd0f7939562c386769ca7025c1014e518b2619da3b5c7dd0ed5393e10081f900f9393600780110a45392e3298443018e1072724c1dd0329391e0ed81969c8b11b434a86769c8712e41b283949c831f043e187869c7f002400882f8992332440d78d629c7b025401d4e3b9c76316418e8c549c7738bc62d832118a538e634a86990b3d38de0f68e358dfe1f2c3854e3380ea38c603c814c9c5f0ccc18d8c569c5b024c01e4e2b8d121e543e187d49c5319fc58e8e27876a0dd2712c0930256052a711c3b900f9388605283e89c3f12fc1cc4e1d8d2e19f270dc0930256053270cc09300750cfe049833f0079054e25f839c829f054c038814e9c2f11c433e4e15868200fa709c09705520822708c3071c1f0f1c706c7391c171f2c3ab443183b217d2215c4310c5e10aa274cb17090a2c72273c4e900f2139a704c63d0439381e326845b0cd1381631a8e03898e1a42700c7dd0f9d37fe0ef81989bfb05740ca4dfb8f7e1e4e3e987929bf318d46fbc4bf0d2137d62528353091d37ce320864b089219a26f8c6390c5e15942af8def83c605fa540cdef150210ec5504def888211345364ded8c8219343344deb87b60f7400a4de9841e0a04139826c9bcf1284266848987aa1222332c6410cc9) (ReplayFast.packedGroup 6 0xc9437285f30bf204bc5de8c0503920f3403784f10daa3dec340830d0612103c15c84e717e11b96340867f0eb61d743dd87250e7a1b54184806f05660ae40e48375176d061e0c381ef02521b945ba8ebf16e51b960f78f970dca04b45f446e5830e01e433f80770be617e42fb853d02361a041928ee1025a2f8c0958b5b013a106c18687390e761f2c3e687570dca0f241e6837709e20dc45e78be105521214787814e9dc304bc0968be6830f061c770812d17853b86094818716e207bc7ad826917593b36009817e830f07bc03c80770d1619fc0c38fbd0be539ee1928ef0830f04a40f78f5b0d0219fc7618fbb030e3b840f78f5b1d863eec73d8fb5025207bc7ad812b1d9a2d541348b4e9d9b07bc7ad8ec31f76046c0378ee10d961f2c3858e7b1d9a06d40f58b8901b63b1c59f4ecd82363cf40c58ecc9cf707bc7ad811b178204bc6078e7b00de1b2c3e5870b172a06840f54ee183de3d6c7618fbb02523e2c7be812903de3b0c7ad8fbb1f16046c03c86810cfe3cf477085a71f6a01bc36787bb0e7a09a47c88b7b02560dd45a78b7905660af420d8f4b060d2fc603c86810cfe2ffc1ba8bf905660af45f84fb587663ed27e4c2df0a713b8608d8b6f1dc204ac097806f16aa2ef4367809d0f761b645da841b050203227dac3b1025e2fe27c5cf5b0d0219fc0c3c12f16ea2fac5d88be702562d6c04e8fb502363e2c03786cf0f761cf40c3822717be3f1e20d8ed69f8b07a44554fc39d9e2fec1d48c029f832f9c09c8b5a9f7f1b2c0374fbd9f2e186a7ddcf9f03862ec20f7c12b03dd3ee60ce81551d213ede5b78fad82b63a42740ce8103e13e9e7d381cf03a22e727d3cbab039a2faa7cec01d02d12fc67ce8bf09f1f1a045db848515853e362a68f9c96bb15345d241ef825e07bc08d807716a62d947d38f8d16ba2d547db8b69039e3eb4748808701023e3c5ab4fb783de04bc5b280790cfe01dc5a98f8d1f4e046c2fb853d1f6e3a440e68f0916b53a46748817296bb07bc0978b651f1a2d4c7d3811b00f201dc33f81c716ba2da42fb853d02e61c143bf86d300de3ede0448b6296bb07bc5a981c7025e2d947c68129169e1a0433f8b5d16c23ed624285a7158d2d767d38129169e046c03c86810cfe0dc41ba8b5f06ee004400682b3057a15345ae801f06320c2439c873b0e7a1f2c3e687bb0e661a8c36782d3000e01bc1f5809b01022cec591811101853e4e2fb8f930be53eb62a68b5e9f4f01dc33f815502b606745aa472182361c8236ec6dd02e91c8638187bb0e420a1a7c9c60d0ac91b7671a81f083df031409480771f2604bc0f78f0916e907be03b80c51f263e9c0f780790d1a1a0431b862b0cfe3eb412a86dd1f6a07040e38f89176206747bc8013165e0dd45f1839917c20df424288c49f6b3cd408d807900ee19fc5f18089074a01bc36787bb0e0605cc29e85f717d615345ef4fb3817e102a3dac7d30f6a18a236ecf35013a046c7d981710e0a1dfc36e80c908362f7a7d9c07900ee1a34340867f0382071c5e18bb1033a3de40098b2f06ea2f8c1cc8be11f630df44434fad818a01dc7844fa986fa23127d3cf0917cd3e4e0f780c50c6e18ac13f822b1f253e460978b8083df0314094807900ee1a0431b862b0cfe2db4784812f04aa2e745d481ef1e4612145d18375002606747d44f2385023e420f7c12f17523c8c03b80c51e122e740948b6d023601e4340867f1f4e2eac2f985f91f5a2e5c0ce81990026067c1ba8ba3090a3ebc0fe8b99010e070c0f74faf8d0227ca7d6c077018a3c245ce812904d22db27d5c2a917353e9e03b80c51e122e740948b6d1f4e3ea61348b969f4f04bc5d48077018a3c245ce81d11e4604a45b6811b00f21a0433f819d0332004c0cf8375174612144f98b9b05522e640438e849f4b1aec3874f3580ee19fc0aa815b1e693e8e20784f109cd3e8629e85f69f3f07240df8bc29d8307445e0418780f201dc340867f17c20dd45ef80130566106c76081869f3b0c641844f9b8a7a06027ccc2870bf20a541044f9780f201dc33f85570bed3e561d98e7a9f27095444c4ed59daa05d27c8c68113653e3e7bc8b229f1b0ebc5af4f8b874a0ebc5fb4f89978608ac5ab4f2d83ae3cb27c3c60d0be13e160ec85f69efb3df45c24f838e7a0c1a7c0c139084a034a7bfc0b104453df61348bc08e6f1eec39b4f7b8e4a1d0a7bcc67f0362066277ecefd00dd3dde0ec86129eeb2eb41348bc29ee71cac14d4f718c6e08725a1c0db16853dbe35d86c49edb12841ea84cd09153dae2668acc9ecb025c7b24f6982663d9e0eb828e9ecb04a4146800f1d0e18dc3158ead04aa07540c0807d04123d8e2f3868b0c253d8633f8f5f837606e47aec1d303393d6e33f8f4c8e331f4c38c4f598372080a7abc02b1c313d5612b824e9ea71d7439286c89ea300745b54f4f9d5a2dc2395c7c10e553d360ae81db03393d2e18c8b768d571dfc3554f4983aa05fa7a3c6671e8b1a243df87d30fa13d0e0388ed88cd319041e98455094619a235ac6b50ecd390672084f89e830a741454f3f8c6e088a5d3cba717311dce3e987729e7b19fc48c47c18f861f0279dc6d300dd3ce65ba8e8716b52d665ac8f379d0e2dca3b0c7d30ec13cd60ce8bb09e670a745b94f318bf217c2797cbe1075a2faa795c67f1e553cb609982929e57)) (q (ReplayFast.packedGroup 6 0x3bc13085df0a8e3e5409086810cfe099c354807b037a07740e9837517be2e745e182bd0a9a021c7e88bdc8d53099c07782610bbe151c0628e110d523e9c0e281cf051e2e6436cc29d17351aa6340867f033a004c1b983770332067c31586330ad23e54090806f0d961f2c3608fe31de20e3c7bc88648bbf2f6c5f5426784c203bc7ca812117822e5c5d881cf04ce384435485de84cf03bc5e08b97039e2ed42a386810cfe01ec1b8837506ee0acc13345df8db2031414982271d8a2d547908bae84c3151c340867f04c201ec0de837106ea0ddc15987b71eb6177a3dbc5470d0219fc130807b06ea004c0de87b703a6066c5e9808701122f225e9c0ef0c5619fc34085470c6615a41ba82bd06e23e54090806f0d961f2c35b8af910cb1a34345839d0c32017c075867f10c92be65fd8bf3003e0c6401b47b78a8e1a0433f826100f60dd4159837106ee06f42efcbb504cf3ac45dc42618a8e03bc7088bd31eb62ed47ad8be908fe120c24286810cfe2ee413080751fad09867ad8bb9063e3e540908be900de1b4c3bf87a90da21e9c39186cf0f761cf436587cb0eae2f0457c868b0cfe099c13082bb0a7a15142a486290f6e1ec43d285df0c322eb42ff8af10792170c2d645df8d0219fc0c28181044e004c1438373052a0ddc10485f907910aee2ef85dd0b7e0aea708c087010202245dc8bc91ef22cd25e9c0ef04fe3e9c33f86810a8e3e54090806f0d961f2c3608bd31c2206640ce801306e603ac7874fe38032013a787c377033e01bc36587cb0d8218ac31985690d1619fc0288ef11ef2017c30c886590d2219c2ea88649de32cd45948b31063e15347784e1181de3e54090827f1f4e01bc369877f0f521b3c3dd873d0c5619fc319856908fe120c5da8af9172e153457585dd04ce09842df8bb905770c7c7ed830d05763c3a5e9c0c50d0219fc5e08199033a067c0098373172a0ddc708801d009e2ce257ec40f01ad152e1548bd28a8f03bc242847f09063e540908bfd01123f8c2a38bb704d22f840f081d717463af45e345479f2a04845fe8089037a01bc369877f0f52300c57e81dd1eb6074c5f08ba3178e17fc2ed85dd1d06099c130854b0a8e17147004fe3890a2ff404480ef18063e540908fe3176e072c03786cf0f761c0c7f282691d862f827f2c1cb018a2e8c1348be11e073c0c1494fe38cfe3d6c0ce8ba302aa073c7f0cf071d213f7e1d180890cfe17cc2fb85f90a7a0f247068fda9cf7021c1d48e7a9c6b07c471a8e889fbb0e8415c8fdb863e0c227cdcf5b175207347cd8b929fb30ebc3548fd8965b021c0408b2c9fb31cf4381830906323bac5cf4fd786e20dd41bb82b31d613b06760806e9fa71d5c1e44fd186323bc27dec68b0c36155c7844f25860e3a9620780d281df03b40778fbd1d4a07947928be69d4b3c945f38ea517b13ef67de86810cfe3f4c1db837106ea0ddc1598fd1037a07945f18eb117bd3f4633f8fd11fa53f560d088829fa73ef42428be103ca3a945e94f258cfe09a45de8f5b03be3f340ce8ba917fe05540e68b93003a301404483a100de1b343e686a31e4a2fe27e8c681076e0dc43468375057a0e740628fce9d2f3a5c0374fcf811e01f27dec48504d23ef45da8bf51f9b19fc0ef819d00261a041db83749f7b09a407683af090a031434686810cfe3ed41db837106ea0ddc00982b3057a0e747de808f1d6201f47e5c1df17713ed65db8bfd1eb602247da4fc183be0672758c089063e3ac27dec67f037a070c03e819d01222eb27dac31f174607345c78f9b80de0074760c6cf03df1aec01b40c58252031404481ef16f91cfe607841b16d10a1631a862b08661a047cd41ef825a031404481ef1eb60a145dc40c58252031439f8b7897e33afc5d7473f818a07bc096873f17bd2a665b2848516c11cfe7ad826917691b965fd83a717ed1a9e1d08c0886b31eec353418797d20d62062c12903de3d6c08d81870dca03145c28b6f1d82072c03740c5818a2fc40c381ef1eb61a04315867f0c6a04b40978ee117622fac39f8b5b0866106c5f085a7090a2a621accbb103962faa062cbf10dca061c0f78f5b0236031409b8fc117622fac0e5806f0d9a1f343a4873f06b22f8239fc1ef1eb61b9408d8bf1030e2fac5d881cb00de01e403b86810cfe0dd439f82bd17b93e6e5aa8bbd1f2f106c54d4bf18dca061c0f78f5b02362fa403786cf0da21eec3d3873d0ef63b04097812b03de3d6c03c86810cfe09a45f88bb916aa2ef45db831f08360dd415983069d831b940c381ef025201e403b86810cfe3b041ba873f057a2dda7c8c40108f53e2e01880609ef70ddc1e34f4b857a0dd2787c4191c013b060f78f5b0252300679e8f2717092fc608d812b025e2d545de841b090a135a5f4c1c91d811cfe36787bb0e7a0acc00983191f360c22372c1870db70ec41d18c08830f07bc7ad8129030e0ebc1d18c0517722df409d828584d22f8a0c3c0790cfe01dc2f985f90bee14f40f78f971eb6046c3408187050a2efc60381c9063e01bc37286cf07921eec1bb873d06e20c2415c8c00850b061c03c867f00ee17dc29e812903de3d6c340832517d20a14186830908360acc15c837502562d82142c11b0e7a1cfc3dd87a70d9e1b6c03781c916de04ac5aa809d08360a140644be980f2046c0f78f5b00ee19fc2fb853d030e) (ReplayFast.packedGroup 6 0x1ba240c0c5178e3c1c574426b8d9e1eec39e86cb0f961d5c18f868105723f74183854d081e2e6427385ff15f905de07783b50db605dc133cead17c105de1cf86db01de0ee42ef80e9039603b403786cf0f761cf436587cb0eae098c1358177063e1a04243848105723f7418385450a92103c27384f10bf60f320bbc6db01de0ee42ef80e903960ed41cf807b018a03b403786cf0f761cf438186d902b615347ee817717a62f82074c6db0d5203bc1dc868b01d2186418f86db0bbe0ed41cf807b01ce18cc315867f0ad21b940cc819f01da2b041338bc70bfe3a0a560c1c5039e2e62372c035175a2e5c2a68ac081d31b6c0748f5b17e22ec2074c6db01de0e7c03d80c501da03ac5fa86e501d21bfc5d8828f053a2eba074c6db01de0ee42ef83b5073e2cac0748b2897eb1b6c07783b90bbe0ed41cf8bb7174603a60e780e88dcb006415c837d009a1b1436187bb0f9a1cf43ac86e48db71b6c0408089010e2f241348bea97df075403e4beb966a1bfc5dc4bbf97821bfc59c4b9f86460c645f74b8d86560f1a5c3c6810cfe0dd415e837103aa01f40488152964f0c7c5fe4afd89e20f3257cc1e30be617dc2ab861a8db709a436d46f787723022372c681063e0c1c7d183c68db7047c07786f715f22bf47e686db0dc92bf65da83a317712be634080c5076a13bc207867f06ea0af4159801304fe2c9c7ad8fcd033a3e9c0e9806f0d961b3c3e587bb0d6e1cf457c8b8715fa2e825c3c307061e0c642a68b9e964f1a0406283b509d613c433f8375057a0acc1b88377176a2ecc5c383190e721f2c3ab83c717711bde5df8ecf177e074408f80ef00de1b2c36786d10f961eec3d387570e7a1c8c37b8f5b176e2ed47ad868105722e1c5938bb9175a17fc18f83cd1f460c1a5c3c0c50d0213bc2078307063e2ee2593c1d505723d6c0e8868100ea2ee418f8fdd060e14f420784e709e206141e682271f311bde5df81d1023e03bc5f580e90dee047c5d081d100de2bf636787bb0e061b2c3e5870b03a2031433f8bc515fa067c0cd800f02aa05c4113822b01a22d7a57ec1d103da17fc5fb46f783a2047c03786cf0f761c0c39e80c504ce2e8c783817302ea0014113822b061e2bf45b0426780de1b3c3dd873d018a1a0415c82670dee01ec277840f060e0c7c5d246f78d961f2c37b867f033206740cf81551f3a2e1a133c2b900de1b3c3dd873d018a1a0433f854d061e103c277807b1f7103a6037867f03a61bfc0cc819d033e05540748bf50d9a1f3435186cb0f961b045c68b31003a099a074c06f0d9a1f3435186cb0f961b04593801d1c222e8c59482b901d12c9e36687cd0d461b2c3e586c1171e2c9c15c801901d303a40254beb83a2047c03786cf0f761cf45db8b97176a15347ee8bb8977f03bc5df8c030d4e2f047ad827f1f4e047c03786cb0f961adc5fd8beb063e30225f5c037003a2e525dfc11f018a1a0433f83b909d613c47588f5b03c617cc2fb8bb51da217e42ab8beb177e1ce419287cb0eae0f345dc4eb186a23b147588ed19da22fd41d08bf69da30ea41d18bfc9d8b070c0e68b989d630ee408f867f00de1b3c3dd873d0e062fac5da8eb103be3e82758c67f17422ed40ef819d02aa05ca5f5c681018a0ee4277840f0cfe3ed415c830f060e14f418f8fcb0bed0d461dc82bb8c6618ac33f81d91f2509861158ed681df03bc1308bf905762fac1348be706a23bb47684351981e0d440e583b102b638462a68e9097d7022460242bb81de09846078bf907622ef470882bb17ce047c5f54e1184c22ef40438e1103a62f2a5f5cbf91f360c7c60246ff83a63de21a8cec317510aee062867f1eb6077474c8ba9033a0a4c147819f039e0554113829502e21bfc3e5870b03d63ab45e542679fc6012c1a880e981d2001a130c26104ce09a415d80890a8f3b0c5f142bb84c203bc2a3826704d2177c0e58f95024201bc36586cf0da61f2c3dd877f0eae1cf43d482bb1d862f0c5ef8be30bb717fc57d85da857703bc7ca82610a8e099c13482bb0bbd2bee340867f063e2f542ea8afa97ab0c7c340867f17d50aee09081cb08fe120c135826305761ede5f18ebf17a90aee3db806f0d961f2c3ab86cf0f761cf4340867f063e0aec2a485450bf62bee1e683c9099a0ddc18382b306e517ee315868b0cfe17542fd8a2d1c0219043228afb15e62a4475f846f0cf50aee03786cf0f761cf4369877f0f520aec7568afa97d73f6c18682b3099a3dec1b94ba7803a00da432c0750411099e130826704d22194043808917c6075c5e4486581de151c130826704d2177c340867f00f60dd415e82b3037a3e54090806f0d9e1eec39e886503ae2fac7ec854d174d219607785df17be2e747c68bdc84cf099c4328bf3810e02245f18ead1791219613080ef04ce3e54090886517d63e5409085df039601bc36787bb0e062fcc2a68eea97e72e745d3cba717352fae5ef8ba11d7a2f12432c0ef1f2a048413082670bbe072c03786cf0f761c0c4328121039601bc23f848304d6098c5f586d897a32f7c147829d17a121964328bf697d72fac3db46d9818a2e7436c828e97d71b4c3bf87a90d9e1eec381873d039603140ad854d057605dc57d8bd3844e0a4a432c1cb018a2e945f1815b0a9a0a4c11381768f6f3ab45ef426784d2098613082670d533d6c7618bb084cf))) (q (q (ReplayFast.packedGroup 6 0x2dbc79385a50b460ed45fa8b8100de1b2c36786d10f961eec3d387570e7a1dec57d84d509ae097c13284f30832105c70046a181d22e140e8831f01120e7c79e86810c6618ac2b48b6d0a9a1a8479383b515822b0a350c0e90dfe1a845924ac181d22e145b6854d03a202241cf8bf507762e0403786cb0d9e1f2c3dd87570e7a2f52077cf2101de2b02594c1cd1f6d2b0615d80c51de103be56080e90d0218ac31a83b91dca03bc5be8b291d0e2e0c5b140ef81d20ee41db8ac10d0218ac31a80ef16f62ffc7438b61170710cc7cb40ef81de3d6c07483b917ea0e7c60681d9018a1a045c18e8701fe003c05081810a7a1abc0e48eb79c222d525c1c0ef1eb60c7c07483b917ea0e7c6068b6f039201bc36587cb0d6e3d4401b40ef81d20ee45fa83b7073e3034062868101de2e8c5bd8bff039a3ada077c0e907722fd41cf81d9018a1a0433f8b831d0e03fc007819d01de0724798c1cd172d03be15c831f181a076433f86af00de14f436785f10f76183439e80ef060d2e0e07483b917ea0e7c60681d90cfe2db40e686af0a7a150c2f8860d17052b065608f2181d23c5679c8b750d020314787c0ff0142036c5a24eed812e01f2560cc0d158203147768ef1812e2fba776cc0d15820aea606c0e9018a02040448b351d722df2560c0e907722fd41db839f158207240ec80c50d023b946068b7d1d0e03fc5b180a11697036c5a54ee581d203143408ed596f23a1c07f8b5f01422d1e06d8b46981b03a40628681181a2dec74380ff16c202845a4c0db16913b3e07483b917ea0edc1cf80c50d0230345bd8bff17463ade74380ff16c202641158fc695832b047ad80e916de3ac67438b550d02031407f80a11c23036c59f4e0d860e2fae75986b695830aec5f581d901d20edc1dc8eb11c1a38445fa81cd15812fae040808917d52b061cf81d901d201bc36787bb0e7a30345be8b2915823a1c7738b629c1b03a406286810cfe2de47068bb49d6303a406286810cfe2db47068b969c2303a406286810cfe2dec5db8e0d9dca03fa606cf3d06a62fca5fac123024e2d947438b8097e70c7c33f86af00de14f436585f10f9617e47e946af8d5e3f7255fcb9d0bbe1a04319862b0cfe15a45ef854d157d2fc67918fae97db3f347684bd39e2a2eaa5e8c06f0d961f2c385867f15fa3a4411381551e46066c0cf81ea974317fc5d04bcb9796106c5ab4ba18d022b225ccc07b0cfe06740cc8155033e3ada5c3c18b1e192d9e29e8f3096bb01bc3a186cc96530ee46024b27823e04845f34afd9daa01ba1b5c5df06d62e7257cc22b13652b0633f853d0a8617c43068c0686d71a04319862b06d51ede39d87438f9a1d22243c31f090d1c4e03786cb0f961adc01b80011d211b7633f81990db707fc03e46d9812e0532354c03100c503a607485fb8d0223ea2a3cb970dfe2ca2243c307061a0acc15c86e51e0e300a1b5c56906171534561426b965e1bfc5d840ef81de150c5d4841b16a503be606841b16cd03a636d8bf301d203bc5fb40e981d23b0c13540e981de1b6c07485df04d63ab434585fa81d303bc07482bb06162f140e08ba0861703a415d80ef04d6031433f81e5051e0a4c2f985f7052a089c2fc853d178a1b745d0426b81de1b6c5ef40ef8db609ac2a380ee82ef1a2c33f8af881df09ac0bb80e90db603bc18585df07621aa4560873d0f761b3c243430b84d605dc34080e90cfe1edc3a183a906160c645938375057a2fb2185c0e902ee09ac0778681018a13bc20786db06d61edc062867f0be617dc2fc853d17c62f2436c828f06160a5438947b7974a07045e4474384d605dc0778681018a03a4277840f0db619fc5f181e5051e17cc2fb82950bf214f436c8bc9061e1c4e3a181f10e4a1c4a36cc2b305721b945fe436b83ca2f8a135c1770d0203bc06280e909d613c4277840f0db60e8c18f826b1eb60dac2ef8ec317622f0c0e585ff079a1d7439286d5090d0dae0f186d884d70c7c1d181770d0203bc06280e909d613c4277840f0db61edc2ef8ac101da01bc135836a8f6f0c7c1d186d9037a07940ef8bb1173a056c133830705660ae43728be084cf19fc39c87410f961dfc3ab8705079a05cc2fc853d0bdd05de36d81770f6e05dc062868101de03a42758b870db6099c36d80e901de1a0406284ef081e13ac278817703aa0c7c36c85df07460ae418387390e7a1f2c3dd87570d9e0f1c1be84871eb6072c5958ae981222fba36cc3a30cfe17cc2fb85f90a7a1b620bbc6db02ee3ab45f146a987621a0406284ef081e1aa415982b90dca3c1c593830c8dcb1a0433f83748d530ec434080c509de103c5ae830e82ef03a40778681018a13bc20784eb09e21b6c15d85df063e1aa41b583b102ed1b661868e0d07990dae1d886810cfe1b2c36787cb0f761d5c39e83c7060e0c341bb82b306d63c1a354c31f0db603a415d85df07621a0407780c509de103c15c83070e7a1eec367817781da01bc0de81cf0db103a636d80ef0d160ee42ef80e917ee05dc2fdcbc50c3212062ff891c82ef031403d86db17a203a636d80ef0772177c319862b01d22f8c7618ba50ad23c6a074c6db01de0ee42ef83b50d1619fc07481770c3212047618be11786169c2ff8af0890303bc1dc868b02ee186436d85df01d2072c18f83b5073e039c319862b0ad21204135848781da) (ReplayFast.packedGroup 6 0x56c7ad8b490d02031407f80a11d0e2b0c12f815b1eb62d2434080c501fe02847438f3d1eb60a120adc15b04ca3a1c279812316bd13ce0ad82650d02031407f80a11d0e2b0c12f8fa701de056c13284f311660eb435348b39e561a0406280ff01422cb474385a30d422cec03786cf0f761c0c36587cb0e16067c79e81ed0baa3a440ba815704562d42350cb5701b62d02279cb65168d056e12f815b1eb62e0c5a4428589e638442d3828489e71a845b44417978e2eb42d38bcc82b7097c07488b31d0e056c5fa8b5300a22d320adc25f11661a0406280ff0142003c3158e870c6a2b0459e825f11663a1c34080c501fe028459d825f01de3e9c4598e870d02031407f80990c6e18ac12a8b2d1f86056c20b8f2b033e13cc742854d05022bf220bcf8916ae2f2c76b415b91663a1c5968fc315f6105c5a3815b1fc12b0633f807b033a2b02459c62b0c6615a40748b851e362db2243c0e90cfe01ec0ce81551d2205cc5fa86ad063e2d3212fcee504be03bc0bb825f090e3a1c5a980ef165a1a0406280ff014218dc31582551166077c57d8ac296a703a406286810c5618d45fa8b3d89de1cfc2754b2d818a3ae45964afb85720ea47628681018a03fc0508e8700de1b3436787cd0f761a8c3818eb115f62cee5a980db16792bee34080c501fe028404c8e8702b6001c00d8b3b04563a22459c681018a03fc0078ea91d0e19fc2fb807d033a14f403f88b3028a13aa459cec501d218ac31a8bf5086622cc5d18b6117fe2bde20d822b111522ce1d486af17723eb45d2448784be03bc0748b7b02ee0ae41d480ef01d22dc40e18087018a1a045b6848703be2dbc0ad88b309d62bdc2808b7e95ef1a0406284eb09e213bc20780e906460c1c1338b7c916703a45b6848703be2dbc0ad83a90386021c79e867f17ea01bc74886cb0a7a1f2c2f7870b0bf2062c0f64487857203a479e86810c6618ac33f85f70be615942c48b7d063e3f7c1a988b284bf03bc062868104be3a1c07f80a115f603bc03d867f0d02031412f80ff001e06745c380a11d0e03a41dc8bf5090e060429e855715ed2e1e7cf8fbb17592bde57b8c0717fa39ec5e444878d020314077825f01fe02847438b4b090e2b0a5a5cb4b16c5121e15c839f01de3b1407483b917ea303403d867f0d02031412f80ff001e067474380a11d6e01bc36787bb0e7a18dc31582551e7a0c7c57b8ecf060e14f47918b871795097e07483b917ea30341cf807500f6031433f8b7116f62df45bc81c317e61abc18f806f06ee0de41be853d0d962ddc59285f10f9600c403285f90eae067c1e68f0d09e20a540a840ef81d2031434080ef16ea3c3c79c40ef818a097c778825f01d20314340867f090e03bc1ba8b79002203fa077c48701de097c06282651dda074c5c1c681018a03fc0508e87168e2b0c5b2c681018a03fc0508e871e7a169c75b4b478d02031407f80a11d0e168a2d2c5d51239121e0778fa704be03a406286810cfe121c277840f0b4a0dd4009801105660a345c28b6d1e020ec418787410efe1c147ae80e91dd62dba2d2c25f0d02031424384ef081e13ac0778fa70c5618d42d28e870e7f140421745a59f8603a45c28b6d16f6153415c830f16d61d040ab877f0e0a05ca243c0ef1f4e097c07480c50d0219fc5fa848706ea004415982bd051a2ddc5c28f0106320ec4184873d0f761b3c606806e890f18ac07786330ad23e9c12f8f3d018a18dc31a8fc3090e2d947438eed04aa10cc0e9841709e6169c7838bff168e2d82279c681018a03fc04c8e8701d22fd45b4873f175608ac76b80810b49121e0778fc301d22fd47d3825f1e7a031434086370c5602245c18e8701fe3bb412a80a103a6105c279806f0d9e1eec39e84870b46106c7654b8381123f0c0748b8516da2dec2a686ae969303a4600425f81de03a412f8b4d17ea2d247ad8be917ee2d947438681018a03fc0078099169a0e7c7a48227181a30147e38b6296cb03a45be4b4984be2d345a48bf6969b01ec0748f3d018a1a0433f86f7076a2df45fe80ff0b4e003c0ce8bb8969318ac07786330ad2097c074863518122df45d28c050a9a3a1c5b18433168f106c55544178c5618cc2b48419082d097e12f8ee495f72d1c5af4ac19e7a3adc2d185a7158509960748b7884bf01ec0778f3d018a1a0433f825f1d0e03fc00780a1033a2fa402881810a7a09941da8ac115ef02241cf86af15872d245b042658c6e18ac077825f1d0e014434080c501fe003c03d8f49049e19fc0ce8be900220c7c044839f01d22fd41dd837306ee01bc36587cb0eae0f242fc8e1280a301ec33f8681018a03fc007819d01423a1c79e86370c56095402883b504ca2b060918b6916c21a862d38b5484cb2fa479e826508322f4c2a685a396d20a1606d8b4c84cb18ac319856901120e7c3578ba304c309945b040519d0e18dc31582550c6615a403d867f0d02031407f800f033a2fa404c80111d52040418f8089073e03a479e8bf507760dcc1bb84f304c20a1403786cb0f961b043ab83c9031601442d185d50b4b3ae459c45a38d022b0a279c62b0c6615a46078ba916ca1534132426197d20c7c0448f3d00de1b2c36787cb0f761d5c39e83c715f613345b48261175510665e0854d172d105e5cb8b5504cb08ac4e0425f81120e7c0748f3d15ee2e140e886a11eb6)) (q (ReplayFast.packedGroup 6 0x26c21e5c54d17ee3ec4598436b937a0d4c4cc435196d230245df8b9517f602741a8430b812a0a12146c62b0c6615a401a868116122c8458a84e9061503be028828d00ea19fc0e9819d006a03bc1428b10851b19fc0e986dd0be503be077867f00a2074c0cc819f0dfe3b4414682bb00ea19fc0e9828503390d666028bf917262cdc1a8c2b900460df4042804f000e0d64362430f8d1a0e643408a9916c63ea4591428d806a099458b4285801600ea132c03516122c645838aff039a008c1be825f810a056e77e804e80a301440778c01023e2f845d885df0b4e03b455f40ef81de2dd41a88bf481df0d4459340c581de052a028c051018a300431580350c6619fc2b4825f16222f845ce8bdf0bbe02540ad425f818a01441348c0080a3031431b862b00a209545d88b9716aa08ac319862b176a15a420c89c0818b18dc315805104aa03145ba8b6d169e08ac315863506a22de421982851701031602880c50c561a0431a8351086609a45f08bdf17ce2d6c20d848511c9031631b862b04aa2ec45db8b9716aa08ac5aa86810c5618d41a88bb508662ef420d84851345014602880c504be30020e3c1c71c49097e31586330ad201b404a867f04d22f845ce8bdf0bbe056e1b5854d0b4e03ac43180ef9dea00ea062c1d9012e01f404b80350c6e18ac31a83b9018a2c140ad842904be0aa412680ef01a103161dc8097006a18ac31a8265018a2c740ad842904be0aa45ec4265812e00d43158635162e056c214854b04bf054471284651ded03161cf8051090a03143e6877900da056c20784d309e2386c0e3cef51c31056e06980ef80123862062c485073e1d24036826917c62f7c15c835506fa01ac597406d806a09a45884069812a01f2028c069006a2c2c5db8bc1075a0144062806f00da2ee2074c6330c562ed42b484191f1d031601a8b0b17820eb404a86cf0f761cf45da82b908320c241878311081e00f400480d280d300d4585809503b201f45db8bb9074200d45858051077201a4037806d810a2cac035c0291e2101a65db8bb505722dbc5de8485074200d458586cd0f9a1d241aa837906fa2ecc595802d1e21014602881c9038e2e72028cf31176100d601a8ec300a100d602880c50d0219fc0ad80351d0e03fc008837500f63c2201ac15b01de00d4034806b00a203a406286810cfe2db45b8806d16de07741478293033a0a54113801317320dd2036c0ef01d22dc45b6815b16f200d4036806900d6014412f8bdb1e023bac356831f16f9097e01a806900d60144062867f03ca0edc14782930be60a5411385f91c69056e02880c50d0219fc0ad80ff001e3b8c0ad80c501de014479e825f17b6105c75c81bb11063ac42d381a51665097e0288e8703ca3c220adc0ef006a01a4035805101d2031433f8b6d16e2056c74c81dd033a067c147829302aa3a720adc0e916f600d4034806b00a2031433f8b4916de07941478293052a089c71a8e8b0bf21c142f8877f0a7a1d045be8fdd16f100d60288c0d1d8600d406286810cfe056c07f801106ea01ec132415b806a03bc02880e916da2de45b881c104be2f6c1d8854d1e323eda01ac051006a056c7518051018a078414982371686014406281e1052608dc0748b5882b7014401a80c503c20a4c11b80e916e500d602886370c5600d40ad8e87165a3da4796829d04a1056e043805101d23d3a01ac051006a06f40ad8e871e11056e02880c5037a0a3c0748b6d03823ccc5b8403580a20314340867f02b603fc0078ee3051a03bc0288f3d006a0f2c5ed841707620eb42ec85d7176a062c71b43cb851a0e7c0ad80511d0e03bc33f81e50bee3ef42f9428d9e7a03bc028815b04ca07740f2841717b63ac42d38ebd174509967438f0900a1056e07780e916e22dec5b6815b07422df20adc0e900a203140378f190d9e2d245b787bb03ca1c0c78140ef80a203a406286370c56075c1478293053a3cdc128405181d23c5407780e9018a1a0433f815b00a23d6c5c38265051a01a40368bf5076a13bc372837116a6103c15982bd06ee3a1c2128b7116f22e145cf830716fa1ce470584f2851b19fc34080e9018a18ac3458635051a2fec5e28b79010e3a1c07f801106ea0dcc1cf83b506ee01bc5fb861917f210cc36585ff17421f2c5588757099a0f2a146c67f0d020314243828d01fe2cb400880a106ea0dcc1cf83770d42168c03786cb0f961d5c5a584f3863e17fc1e4428d81d203143408b71169e2e1404383b100de1b2c36786d30f961eec3bf87570e7a1ea414686e505660af45bb8319060e103c20d84ef1701121e07480c51d0e2dc45c28087076201bc36586cf0da61f2c3dd877f0eae1cf43d4828d0dca004415982bd16ee0c64792428d81d22e141d88b71010e1a2c1da8b7d0c322e042ed8ba084cb0edc0bb40518d02056c07480c500a201a40368bf5076a13bc3728b53081e0acc15e8e87084a2ddc5bc8b9f003e383401b40518d0203a40628ed501de056c762825f0cfe1a0406286370c5618d41328e8701fe0954008837500a20ed45b18ba5180a10cc57b4285883626ba132cec504be03a45c28b7116da3c041d880871f6e099437282bd16ee0c64389426581d22e141d88f01090e2db212fc0e9018a0edc3728011057a0a345bb8b7116f2007c18c8087006e1adc3e586cb00de0e8c5be415b84be) (q (ReplayFast.packedGroup 6 0x2400b8029005a06840778b2516ee2d3c04183810246056a037c0c5007a3d6c6008035160a025403740c5818a00f40288bc3006a2c440498f5b17622f84346803b171606d401580291dea00b40d08b45165e03a45ee4051806a2c440498f5b00a103be095823b01a10316134803d1eb6031401a8b0b01262edc5d6868d007606d401580291dea00b459f8b2b17122ecc074c39b02060e043fc40c584d20312028c051012e075431b862b040e080c71e82a900163d240c0824f02562fbc02185891ec5031604b803d1eb600d45858e95007a3d6c04b81d51eb200f47ad82a9175d01be74a809703aa3d6c03782a91eb101be037809703aa3d6c31b862b0372081c71e800b1e9206041278f63013704ac03e406f83aa19fc2ab8f8680a33a540dc403d807a01445b88035160a071c5b58b6f036a3f5201ec0510d1600f45f08b9d178601bc2ef8f2f17c6186404585ff0136177c0768ba0813700d45888b8b03823a0c0d081c7176101be5ce8bc30d0201bc09783b917c613ac2808be517161a041dc84ef081e13ac278808b074207040ab8bdf05720c6c133830680df2f9c24280351622071c5e18b8b0d022ec40da81a110e901b60ef85f6807b014401a811f1d8a05d4036812f007a2c5c5e38c0317fa0e9c04585ff00de1b2c3e5870b0eae026c049814b02a23bd427880ee81372f1c14a81f0807b01440ba806d025e026c13080e904ca0eb4762811f006a03145848eff174a024c2ff814b02a23bd4278803d06220f343ae87250daa0a32062c11f00a23b140ba806d0d16186404d812f04c203a413280c5075a00d47648b1900de17fc36787bb0e7a09ac047803516320eb40978b1502a20ae42a683090a020c6c58d426b806a2c643468aff07320df453140e980a205d4036809b025e03a4062c093018909867be8035038e2c82077c03d06220f3204dcec5023e0a5404d83ad01de0994130806b012619fc1424261806a3b2458c806f0bfe3a02077c11f1d8a026c7ba80e9075a0a5408f806b17123b4c59a83cb1721026e14a8681025e00d45908bcd1812024c1d0808b172a105c7428b39033e068477c8bc1028e09ac275406d806a01b458b81c7061d01b6077817500a200d4143835900da026c58e81c7812619fc1b5803a81370eb4762811f0c6e18ac2428bf104aa04ac0e3803504c2023c0a58151020204442788b0109aa026c3c080f10e4a1baa130c2611d1a01cc03781510da213c43d3877b09a90d661328358850f3b1408f80350c6e18ac5908bab181e024c7ca848517e2089c12a8b95025638940ab8151020205c427887050efe1ba43be80f109a6026475240ef82ea0144762811f006a0a540778b17178e2ffc7ca8b8f079601ac59940ef8d160144158817500da106414a828700d6095c077812b0c6e034404f8222850f0eb41328ec5023e19fc130807300ee0a1c142c1bb050a066a143c03509d22c74746806f0da21e9c391877b050e135c113840f01ae03ba20cc265052a3b1408f80351642303c7ca841700d62ce220bcb950797020c0d78e8484cb00d433f8b0d012609941b5c00b00523d840cd4265806a00ec586406d80a20dac132806c86d700d41328b0a86b300d41328b0c84d719fc03d86f70332067c73f42618cfe06ec0cc417584c2014433f817503be06640ce81bb011e055476286370c561a2c03c812b0bee17cc12a853d06b204bc0958035161213a45818f2302e608ac390426180a219fc0ba81df033206740dd808f00163b1408f8bed00fa0ee41308f1103be19fc0cc819f006a2c242748ec917a22d9c7414261806a3c445864175861e19fc135807900ee17cc2fb807100a218dc315868b025604bc12a826102ea0d640364175825e04ac29e8ec5172e2ef45aa848504563c8c390817484c3014413043598c3600a41a8c589007d09ae135830f84d22eda185c6d100dd09ae02880e904ca01ac135428d87423c4a135c3b90d0213ac280826907721a04277840f1d8a047c5d68b2b17722eec04183a100de1b3c5da87bb05720c6c7c1426580d60986346839904d206dc3408bad16562ef45dc848506fa2e2449c40e9806a09a458540518cfe014403b811b01d22dd45bd8b6d039a09846008b850dfe06641d68b6b164a067c011826502b602145be426586fa2df2130cb6d039a2dec08d807900ee19fc2fb8b7d0a7a0e8413086ff033a2c940aa826484c32dec5be83a100ee01e433f85f70a7a2db401a8b0502362ca40428261164909960428e9084c300a471e40ef806a1a045848b0309d22be2074c05100f20aec7e180e917c22e742ef8bdf1e6a0ae42a6812b16b6027407785a704d62e2c01180070d461f3439d8ee71dc103be03c82bb157e12140978be681d318ac0288079057618cc2b4863701d22e8c6018f070256095413040e980a204bc31b862b01de09540288079057618cc2b480770d1a19fc13480e90dfe06640ce8399061e067c0aa809d06a20d641b5848507963eac5f840ef80a201e415d80770cfe04e41468269061603a60748bbc80a3014401a8417160901460288035082e2c42028c0ef00a219fc0e98199033e1bfc08f8417006a099458b441780a219fc0e9830b86160672132c03516420eb413243cb8d1a0e641158b6316462d7c1be854d14b90dae37f818906d60f2c2a38fb117490dae340867f06d6) (ReplayFast.packedGroup 6 0x1ada5aacb5507d92ee60ed815d03012ede198852b1169236646c88c1176b0b34457426d8b8a062c365871704d92ece0b181650c7d2ec66f38441099a2ebe3b9878509f12eb628084ec97570dbc1ba8ba989722dd25d2c15702d12e8e04b8ba1825a01f25cfc097173b04bc03e4b999b060cac6ca4b978afa15e45134a218ae615dc2b78a20972b37ec3334aff87460c7c57f830c972712141aa4b918d82012a5c7c35318d92e360eb820297171cd43674b898a36082e32e863e831b06fc0ac81a1031907c62ff81f081b304c405380d8840b082c0398204970f044c3484b8583ae0a4a5c1c50b0a5d2e061e8843707dd2dfe34b869096fb12f43484b7b897a2c3a5bcc4bd08092dde349867896eb0f7c24b4b73814203e25b8c2e308192dbe315869096db18e42994b6b87b239d25b4c3d908092d9e2368b4e96cb0ee42fa4b638e821e8a180c6930d210bde17b800d06012d8636186b30c112d7e018838f057a0be25adc6770c5a14d25acc58d16392d5e31d853896ab1c8c3674b538d2a1a425a8c4a109f12d3e25b83d9080d2d361b28a9896971d843c9852d0c4a0fb25a4c2c91c852d1e1ec840a968b163c2994b438cbe10ca5a0c65f049d2cfe1748b3d87ae102259dc3d7080d2ce61778538966f1a643484b358a2616da599c4b906ca1252379c6f30d9d2cc628b8014965f1c8c3e38e5a965b1d8c1f74b2b83ba0a3a3acc6d30eb12ca634d8690964f02f42054b258a2e145400a4b2387b2125236dc1f70db52c362518b0c8e571cac14c413f828a04fc03e4b21812e052a58fc0bf04452c76289853496373d143324b1988de1a8258bc7c10f452c567b6877516271f0472d4b118a1a16b2587c69d0d212c361e9848e961712e424d4b0986e20dd415e8152960f2c2408e8b0696132c24659812519e92c26091811f024e32d2583c121023e336a582cf050e752c0e0448081010e320a580c30915ff2fac01b4afd8a3216da57dc02900c52be627183df09292bde09880a701f12b0e04a8ac1805a385255fc13101a12a661ef84b509b212524dec0a10252042c07c49b1810a00941c1804e815b03e407d80ad092922ce0e6811f1d2d218e09582a302a11f7609d84ec861f148418747db8552025c088802f00c61e7c26187d28fb3131434847d7897e0e523eac75705f11f4e15786908fa304b477447cf85561a423e6ce9f02e11f2e108821c8f87184434847bb827203423dcc60f0d211ece28985328f63076410147a983b2183410347a780ee052a3d2c4c30d211e3609d878c8f3f030c051821c8f3b11841eb8e748f370ad418347978bc601f23cac75705f91e360f28e228f17144c2de4781870601323bfc07300e20a3a3bec01305f51dee39c8fd28ecf1d9c0684779856a0c22383c1bf0e0e06323b7c5c70d991db60f2828e8ecf02a410f475d8d121cbc14c475785820afc31f47558d2619f23a9c0d304a7197c126424b849618c412946af87521aba3a7c08917191d362b58e3a8e930cd471747478d0238a21f8c64507e10fd632283f487e719141f943ef8c8a0fba333c6410ccd19ae320866a87db19141f6452d8c8614b2297c6430a5d1d163e1876c8dbf1f0c36f47418f861e52366c7d30d991cf63e9874e8ddf1f4c37746fb8f761bea39cc7cb1f7d1cc63e587468e5f1cc4397471f8e621c7a37ac7310de91b8e39886e28e6b1e343c547258f1a1dba391c78d0ecd1c863c687548de71e3437947138f621e92385c7b10f391c163d887528e071ec43a246ff8f621e5a351c7dd0d451bf63ee879e8df31f743cd46f78e4a1d72374c77f0f511b763bf86fc8dab1e9c3bd40078f9a001a369c7cd0e691b463e686f88d131f6c34446cf8fb21a22366c7d10d111b2e3e786888d871f5c34446b78faa1a22314c7b90c511a8e3d98628800f1a8c00346ab898a398a353c6571ce51a863498e508b7319fc2dc44978d02125a2dec67f0b791266340849889371a0424d44958d0212522ddc67f0b7516de33f85b6893b1a0424e45df869e03ba2edc6551ca90cfe016833e8bb300d459045d7806a2c722d1c0351635152e01a8b188a8f00d458b44f3806a2c52274c0351625135e01a8b0c89ab00d45854487806a2c2220cc035160d105e01a8b02879700d457f4381806a2c121b5c03516210d6601a8b1e86a304ac750430f8a3e0052146c6990c350a1e09580d0850b1a746fb426b8a06099e282869084cb04bc280814c84c304bc27741c789d613b41ef849a830f1a3c15841758e4a1d32077cead007901be04181af0046012a028c0070d561c1201ec051007a00d4340812901fe002470c8b17162204a4754810b02023ae47438035161a2c0c7468aff1602070c091802100de012c36187cd0d9a0a3458c406f806a067c0d28f2b1615014603781d51eb600f474380350d0218dc31581291d72025c0288ea901fe3bb4085800f00120e7c7a48181049e0aa47b282030412155c0cf8351030e2c5c5818b1915fe2c04091808500420df40ad40e980220bfa037c681007a04a407f8009012e3a1c31b862b04aa00d4037803b162101be340812901fe0024754810b1d723cf4743863700de087a062c035161d01be04b82a900762fc401a868d16122c5c581822b06a60e644cd403d807a03145bd8b79075201bc5b88b7516e600d458280931eb62dbc0e4803b16d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c462e08b109f6b187c3324fb38cb610a27cec50f0c921ed47ce4fb18e461e627d7c3b703be3eaa7d6c1650a693eae0ce801306e93ea62b98c6e9f4b18e431684289f470b945f64fa188762c4a7cfc73509f93e763df86669f3715e47ccc6cd1f2f1efc3354f958b0614447c64f938a1615b42e38bc49f1f1e843d686049f1b19542af4f898882115c505474d87c618fa3a4c74d0e913e1e1f180cd16853e0e5a587be9efb022c3bd4b99973230e27bdc4fb0f071dc43c14f79816619a27bac07702a13da62ea8a8c9ecb11c42834f59860632aa746ce8d07d93d4617285389e9f0b9c1ce4f458e5637b279dc2f30a713ce60fe8efe9e6f0bcc1ce4f3596c614ba799c1d304113cc63df8664942b112c226843714293cbe0ef85f297ef12c45fb41ef811207ba5ffc4b317fd32d622d8cb49dbb020c76e4c818ade3202751c093008507c604581f095ff022457f46af81121aba083c277020d218e04b8862809f008c0274e8b864a3a2a19ccea3067130262e08c08980712e46014ba5803a2e925cbc56f172d1e0604287809747075c5d14bad825e2eb23e8c08f0fa12f6625e8bd88467057c1194e7b898e39ea796c12b01a52e062548b80957f029c55f474781023f8a01ac0350e8d385e34a8e1681f71a0407e80110cfe03ec03c8375026600f2703c6411c0d2f9634a8be49bfb076c6fe4f2b8a9a0002793c3b903be01f26f9c6b51be53c9623585069e4711842024f2183aa0612119c23303053c6e2e3852c9e3302040268f6f006d3bde31d85648d5b0aa477b400180021ab278ac3b9027613aa789c27304ee2062788c277109d20ce251883295bb3c4456e85c90b8e295256ecf1115ba173452f4f118b7e170c2e08a56951f252c2e58a8e906712c425788329e1f12f42034a238af6288a56dc57b0aea15fc56d4f0d863e0cc274fca2b0baa28b2748c8bd0ae622da3a6ce910e991d267488c5b0e92317a748ce9f1d212bee45a8a238afe242a456c2d1059e22b2510c56d0af615e45144a1f9446288450f417182ae07340b8408d811a2bea784c3d9092d3c1e09a8b7282b702141d3815a820f129c0834f038c7e1d5c780c51d00293bfe34d86189c8f05747234e238126388a77cc51f06c616da77bc0970296054410485f189822cda11ac09f046a034209bc137052117be2f7807b0be138560ea81808eb3055c0b8816d0da71b4438043c7864e0e0c012808507460ad43ac8e150e763bbc369875b05a6113c1e34759864e0e0c0128085087a110c1698759078d3bd621e844308922a0a778c14d161e052a776c5cd0a593206324850b1902199a37dc6c50df605aa775c25d1dd308441114ee78986102a772c4a307a60fb276ac7bf09460f4c76a4ee18d6219aa5c5cb8b09f93b563b083ec9da70fa431f4ed18c5e18f412a4dbb83d209e414d43319b760cac1988dcc9b7736dc19b8dba9d9f131417c4ecb8cbe0952764c63908153b162e28b1286530ca46294c238626308a745c31d1d153b0e70284c70815013e0d7804e9d7b14442994eb98802088a75bc18b1bd13ac635a866a9d5318f431884329d4b192c72d432186420cb462543399d4a36e419c8dba9d4b0cbc1988dd29d470c6419283231b853a7e191831f064a3772386c6d10e193a7662b831518a13a5e7ea84d49d2b177c2a34bcd89462f32748ce91066a0cdc6e94e919b920ce46e646a38cca1a8c3de4e8d8d6a1992745c31718993a2628685c10a5d3a1e31c862d085d3a062cf859d0a2214e22b3c3191b81158e2b3862d0ac5360618c8d809cff0d942db4e7b80be0e72739c4c51f65398e15c83549cab12dc3484b019ca230d2000c00500022c02728c31f065635fa582cb05009938ee1e883ec83db3e940f64e379b1a15346d04e3589761a42717c0bf044938a65ab821c9c4b14442b24e238686010a70dc5b30b6a157a356c6ad02e51c9e39382989c3318e431e81669c2b0ad418a830699b7055c0e7817283df0f1c0f7875a805300a466d474b86aa0b4c39b874a9c2701e403a81509c2317ac28c855e9c1701d403985f69bf70af41b64d83838a020c7794d5982c205fa064c11d013a0322691c2c50c7d34060878b7299eb12e41ae8af899b7023401f4cc585ea14e265ac72b0cd532ce1db85af058a0dba641c6c30e2616a2640c7bf0f2614b25fbc04904fa2fda637c6490cc931b61eb8c0f8cbe18fa602c5cd180930362378e7498130b3c603c50d0a593016166857d0a592ffe13e8bfe98070d941cd4bed8a222fb2600c3850e421e625ffc5d100920e2e361870507152ff632f842897f7085405c822297f30b6c176801497ef04243bb83f281d300240744bf58062019a5f9c65517e31a5c33c4bef8c82115c2568b12979712c40598bca97db16142994be397c614d25f5c3bf0c092eee2348bba97d3195433c4be78c7a087a5f2c46717752f8e31d821c8c5318a45f0c72307d92f7e263839897bb178430a4bdb8a2214d25ecc46b08092f5632d842e8dd312f422f8b3a8bbb17743748f3a96272c4c35b4bd397a606ac0d08c8097a731bc0d28d0097a314342974bcd87a60fba117c653045d2f2e1e8843d07dd2f260c583531ab233141158d228aa3154431f4bc78d861acc3024bc58d862f0e37f852c84db09d41364bc18c76088a5dfc3df09352ef635a83ee9777195c33d4b2d965a) (ReplayFast.packedGroup 6 0x42be09784eca15b04b4147439b898e0e6a748ce91117542ae25d8494a13f144c29a81b50c1a427a854c0a9085d429e1818dcaa13b0ef484e50a58c9623c2851c5c91635428632586491555427e0dc81b500a60764104509d8596112c6df509b80be06e284cc2bd0a71425e33f900589822c3a539d00514e5425622a88e286b70d6c70f5093952610f4557509187320d6e584835b1c4d24c622a845d1261423e22a8950a11b117422a8a10928f11542248946941f42345074cdf99be4236229843d142d337e508844714e1283e5378447141d33764a7843d12a9307e66f8c1f063e33723ddc42f0f7610a2845c34b1fa600ea844c50d1809421e26082e3081a04441ce50838312420a842cf57068d000618f8000a1070d3c2d650818a1a16a2576c57115d941fe2be857911753e6e3218f9aa0fb0b246404d0d895e2342648cc911a1941ee12e821c9ce319547384a0787aa281a738c69508e239c283cc07509dd068e2b685d503453f362628406953b112454e4fbba0a23eea780c65b0c7e2f4628d8f00962b0b8c1ca47ad90be005216ec2dd08151b562208b148d97118459d46b187aa1b520d4c57903d21ac20d1c5cf0c86068c36686cb1f9a1eb437e8607034216aa0d1c1a30f5a1e4c3d08bd1035216aa3d1c7a30b5541de04585ff038a3a0a83ac56f11fd1b5632980c70da941ce12e821e940f194c50346d5899a1b52503c0c70da91dd62378a1889a70b4426946d58eea122a269c2cf140d0c2e18586d509a5402e2e0857b059e114c805507184b20872837cab909462a12836c4a9094229e2835c463167541a626383009fe70b3c5224f358d26196412c8ff2975f12842218baf1bcd1a861de8a18835b195c23486a08347143430381a3035a3cd42d5506795923db455850658e9222fa2d5c50d0b55418e7158c06a0c31cb414b47758eea10727f3c353070925a67f38968a0bf0b44805505d877e0e1282dc1e31ab1282e22c84431415284e229843d1425416603a84ec8e5b1acc3964b158c962c5282bc0ab01a941561f082c6a0a70b942c8853aa0a30ed41b8504f87c218fa826cded13713dfe3b08f7f07dd412e12c8e6aa09302ec1114e5d85960ef42258e5d1dc9411e0188118a08b0f542668e4a92b70ef44ad504383d2181a3d5c2ed0a6d1be637c87aaa08321dc0f488a29f430ed41b74e8d8a223f5251fc64b1f41252e1e9835308960b2c1de83ed070a1c143b24937926e17442e1894a926f28fc2e28936951f002c00982f88417144410548af91b615dc457494d951e16fc2e2894c8c4f189c3118e8c9e6f131c02d8f369f132a1422b8a109d63116c5424a839d620fc250aca1513bd286e2e29000942b115c4e4444586ba0e5221fc3b509d910e621c8a151f1210fa21cc445143610e2222ca67150611145064a1b887611445094439943610e4551443f94de10fc507503f8c9a19244e048b3845622ca81ec0d3049540ee28785d50b5540e63208b12891b128427b8783091940de23c8404a06b02fc2629033881618f4111503188862552817c44908ba284a7ddc3711f7610ca816c119011e0542815c64b0c9a269252fca5f0b862b162e2894494bf25e42e88a6092eb25d42e285bf12f524fe49f85c30b8a16fc4a0495b88b22e2a4acc959158a17144ad49598b7e172c4ac497595e2172c4bc4971990225c249fc93f14be17444ba5029857a0dca49fc5c90b9624fa3bac7450ee9409e3248b1aa04b034421950238b9e320255bc4cd135d217e32e851d0c7d216642c8ab7094e217a42cc4a1095a216280cc6390c5e4062810c4c300b60bc41ce501fa03e12842558a50a03f294c2528ab8a03b0ef427b501b903a128440f501982f615a258dc6411635405e15e803305f540563248a5ca027196c31f5011a022275c259881ea02312ac2568816a01f403c52984b310c1403e25584ad107d29ce53c84a51489210e53984a1094e210a539ca73095a2102358c6b10ccd2e562e08b95180d40362e786cca017301c5f0cbe10f312146258885080ab131c02a500994aa0dc2803c5170a71214625184a910a140162519003895e2942800c3d316a93ffe1688b4a8cfb1a4c2c9867c9ffb24a406389569fa33ddc7e84ffb897e141a7fcc18916211c8e39187988e170c0c2bb84451cb61f14385854e97df17145f74b318a7614d41798b309eef3ddc30d4f859f0a186a7fbc3df17f93fd604b87a704052d563228b54821301140844ff38b0e19e27f8c5890c253fbe2e986129fdb11c43504fd98c923f62691c2c31a453fae349858d0c253f9e2e08fea94ab01ec03a8fe692d325a42e785cd127d25a64b485d114a93fae2e285c312793fa61e783ee9fcf080c7ed4fe5876e15a27f1c0490d9e1c841c44a438a7214d42c782f8906b20d4521882f0956210a521c4ad096628e241ac4af095212c441a484b909612cc5214fe183ce06d2391c72307e93f7e13f82969fbb14442c085349fb70edc30c4fd98ade199a7ebc5cd19013f5632d855e9fa70d14016834a9fa30edc2fb4f9d87a63e727e6c50d0b823f2e715852e990714342e08c829f8f19542b44fc38aee241a7dfc65b0ad13ef603c8290964f130c1788b268f471e8c3a08c068e3b1c741384fbb80f203427d5c07700f23eaa099c133051d3e6e2e38f9a9f730b9473d4fb787c200527b9cf731cb5)) (q (ReplayFast.packedGroup 6 0x126a767cfa108513b160f285f693ff0a044e34001800214e428b863b13fe39b68248ece9ba319047cc4d098a2614e25fec211181d1d4e3a9824a9793171448c46a18d4239b218bc31718a9282e25d83e701ea282c7d0849a941712ec24b80f5002927fe00085150a7103ce07984968c4f174446844f784f21744800438b8a2a14d2000cfdd0001043e5058ca480db271c5798a6517922b2a032c65d216e18fa000c0311daa01b40cf8031005201946e88b5f0002130434c8e470c3100060188d6916be00043c58ecb00da043c4f48a0313fa27e44ff86450952192413a8ec4821f00c46b48ecb005201b45af80010f162ff42d18d090a6215ac164810f05be429c11180b1016a005412e8167047a05841e7891f038f2a0c471410f9d9634245af819f00620b240228efb05f201c403a8e0b057e1864347810f15ae29947c4838a821f09e476580290b4609744fb80b1021e126c0e3906d0c4e13da5fec0311ad211ea50dc27904de0a040c589c2800300c46b48ecb16be14c42b5806d033e0b240148bb92196004c10982f9043a088c2638f910162043c72385a304ba2cd40cc807700f606f40e38499000241b473682790c4e2a5c5798a1b1595189e836906f079e18845fe8626a19b226414088aa92b712ac4ad50cb833642e459a502f88b640ba837c6410cd6432c3df506da0da41ba865c76107da1b342e28a90a19309446abc0ab0c7d34266b08d090342355a036c03100da3b520b1c31d066e30d2036c02900da00c40b18065812201941c78e95218f18447014f9d8cbe1d320b1c16300623b524b9c97d12f225444af89731252083c3208f9ca17316f42f281949dab14d431d85150a2e3b3e1118cf3816a00520b1c03102c635a45af416382c63b3c298856b00da00c46b48cf3098e0b7c72386190d161a6476a907b214f084c10a80149dab00c416482110f9627dc49880b1016a00540b3823d02c20f3c76a4cf380623bec039807100ea382c14786190d1e1a6486390a719e535a61708d6899e70be471f82bf215603fc12e847b126233ca853cefb00e601c4147803d13ee043c05f84992182197c85c90a6a18f00f40e3810f13ed43164b3897d125e297c1398f89217b190481f8b12a16f085c85b4e478c16378c3484427884e108431f4cf399e6355c1348d7682c73b3c298806d0062066403981df00ca2ce430c8699006206640398065098e077401e807b03be06f403b819b02c6391c2b582c90052087411180b1021e3e440e3849904ba24c40008ed5079e2ff485c4ed592fa2a0c4a84ecf8a6201b433f8b350b7a182c2f28e031d9d24c64988ed49d9f065400980311d9d42e64b3895f099a255a853c967126a255c4a28973077a429a85bc2190029427e2fb86169cf3078c0c04de39cf200f21c5caf314660e2c54b406d806201b45af82bd1ad11f0e3e185349bb712ac50a4dd7825e40b2036c06d1ba30b840188d69817e317250ac3bd09f901b6036803100be00a417c80130a2a14d450a8dd1036a35a40ce85f103ba00f26e8c6111d2a1a426b4c03100be0be400981b5033a01dc02981508c4f190472d86270f7e1d841fa8a79099a29c26a4c0f5093513de76584f698bb2fec1118213002900066f18d691bae37446a48c5d1bb60eb42a680008717170c3228273077a0e2a7c4c4a909562912000c0870001189e5688a85159e2ae456b86271f39252e2e1894a80db00c402f806d0a262cd42dc8b5f057a064c7a2cbfb0029036614082731e8901b606c806d036a183430785350c661454767cecf0d2101b60ef806d033a01e41db80131f5a2cac01e82f90c161f62775c65f07c6086431f40d981b22d64289853501b219fc305860d0d2228540dd4ecb9daa11547c44e5d9e2a13ac27381391d95285608b89f79dd608924f3ca3305962a5a350c9cf13ba0b2c4f444f789ee19ac5198acb152e299472e8ad689ef1efc3e387610e6a13dc7728a11148a407454244f79572294435084f6939b28544e689e7089627da50aca1508a211344e54ed594662a5c2258ad69cdb280c4fe89cf13d227cc76a8e6c9417282c66c40d9a13e0644289867f0a6a03642c185f52166384a505c0db18891abe2278a0a81b3427c2d986af0976432433f86af09761a4434f909f0322064c862817f0b66144c29a8b070a7242dc85e85850aaa02fc0198a9909760a2c29282f9057e1d5c24d90ab021e036427f821b19be32346bb8d331a12334c01181cd04561d62357d0c5213e06442d985130a6a2c1c29c867f0d5e431c2c2833d0bea0ee485c809f216210ac33050b9a18a42e2863ce3f098a0f7405b8691080e141434f50c5a13e16cc86284bb218e432607a83e70935431e84f85b30a2614d45838539032619fc85b90bd0b0a155405f90c18066430417c50c58d5e02d4861c2190445364e08a8690960f017c5ef46af8a2614e485e80330a6a427c0c88193216e15542c285570bd614f42d9867f002a0afc1708757218606ec561820900e22cac09f80ff09d6084410d80d108f62c1c21984391aee364c6ca8d8b1a6630e40e686aea187044485ed09f0326144c29c8535216e42f485c867f0aaa016400a90c184221d5a5a1c0cf168542fe1398270a17b06440dd90bb812e082285cc25d044942de5fc859ca16b196412650b389822d4a858c0a3014a18fa126c2190499) (ReplayFast.packedGroup 6 0xa9e15386909e5f16cc7974f098a2616e237cc4b71e11153e37c854ea1eb1cdc16a50f39996106c6b850f189561b32877cd7d0a9a35c2876c34f0b6d43ae2d9836e9edb03ac7b650e985d22d12715ce2b1dd9094631d862d04a130d6615854d18692ef65de8664845b083c140822ca1cf1a6c0fe8614a1a718fc1fb822297db0ba45f6460f8c1e06ea0b8cbb3033901460ab805102e13d9625f8f64976312845d841f1838a07c2851c6572145420625d90d28737017c1cd4b158b8242022d5c5c10b5521462618b14908721444214faf8b663eba603c5c1180d013e041804e8fa30a7c3e84e1f896a387a5b4c4b716d1439604f8f2ca01b190c80641f583f607d403e50e1894a1ada855c0331c7e030a851c4670ced427601982f8a123085410f472b8e56199a827c57321451dde25383d301660fbc3bb81069f0b07645cf4cd39f0a184a651cca31872036c6695001837606e40fa819c9f4f01dc03c85f29f3b16e46fe8568862f0ce4627831718bd3cfe066842e9a0703341284bdfa16e3e7257cc5e71fa91f0e28a82e10a65066625d81988abb128c800424f8c7618b4127438b8aba18fa12fc13b051d0666855849b15f204d403e406d8cba1592000c00100da06647ee81b903762ee40ff8d03209e0bcc01f81bb098e1f0c1bb81f70372067c5c48fad17be003c1c586110c1a01e41cf835d076a380c07f8b2b0bae10647d383cb0a960e04090802304bd340e0008199209e340c6b490909a0700040cc904f037601b4262909d0c1a14c479f8b89166a340c4fb50df825a2caa862c5170a693eb67d6819c940704a407f49ff93fe280a85fc371007942460dc904f212214d47d68513171142460dd85310c223cfc7b08690a0db145c79f504f837206ec29c81f70a2e144c0ce50318cbe413a723ce0b0c312e260dc81bb03ee06720cccfdd033113de1088b88833341b40cc843509ee000472390310d3217c433f86812122141a723c4f700da40c434c85f10cfe391a818cecb0331402622d8a389d3317944a586189c3f13645ba4a55a06225920cccfdd03321a6403680011d32054c70f82df14aa1b947014e99a17e066434c84f700da17c4723c6812012391a736c4d71d320f2a723c5f10c6614d434c8e471cda186285fc199213319fc2f84199833241b627b80bf1ad2102c31c85389ad30bd46b44f8985c20f6c2054f378bc216e2736c611152e00f434841998332247a3a6c65b0e99340e29c80331a0506660cc8d4e9aa3382c30b4d4f8a6a33ee31d85150a2e39b20ccc19909ee00041cc856b0cd6437c45f4c7b964a14e25e9cbd31a9e31ec0d78cfa94373e2454284af14a5066603685810ad619ac3e387350f7e1c6479b84f700020664106863b04260854108853908720bcc01990c51aa204640738a1b21c10666036856b1e6e13dc000904908f6088c10e80b1016a3c2c12e85a320da0e7416485310872071c1e7863f047a059c0cc8f7580e63dd2836cd030a2a145c1b990d300293cde289853500da13dc33f86910a2600042b5860b0cd616e459a87bf0f8e062439a87610e32144c29c82c9057a354479b8365214e41b411180b107ea238a6a8c2bd05f200cc8248119041a039c85f90e09a0742645214cfd8952238a63ec68121c931c66388d51190a06ac6814c7198e206840d78c7c98e331c40d28cfca1cb42dc6074e8f89ae00f47478418a1bf1f1c39a890521be2342871c4a909f943864fc89cf13ba437e7c48a14a13b42740068ed4a1ab025c0a8509d8a6a14ec31d904905f10e2e84e838b21aa435e28a82df0a6543561ba8b3121a702d407a811887170e2c1b7509d8c221a4434086e506e20b7c1ce4fdb8aee2452607c3df181d279e03d90d29297074c0ec85b88f87144c33f87c28d43074c0ca44f7898a130476586a100da130426384c50976127c34790d712962f7427b46a18d1e435c4f3806d0d1e127c25d84c5098e3f6c86b86410c3615ac3504fdb898e131425d868f00da4354289909d1fb614e25c6c02d0081279e2c0861a8d431a8452f8b8c89ef1a844f384f6a1bb09746bb50db8262034a86ccd5d191206bc6834bdd8b022f72753c0771d4d435e34784c1098a01b425d84c721aa3f743d886130ad63b2c7ee84bb0982131c262849f0d42297c4a58641171b09cc7cc4a978efe2e323d8ce0b0f6113de4be8a65152e13dc56550d58a2614e429a860d166a16e415e81d306da434e03a820280db051c000806d16261a6c26286910286010c8694e999d32220c0d284d48f0300943c050d38d0218cc33f84191672434401e82a312633a3c26b406d8d360004589806d0d2219fc0a1847b0086168c1e58419126206bc0d584d709aa07e40cc4439857a0052036c00116263f7434d849f0976131c089847b0446089431e86310c76084c10a821104660a7c15485390a6a0a1c2b5842f08723f6c84e90cb129619040364fdb857a3f6c1b650d186e6145484c509da13a2cd24a5ca9712962b5a84ec51321723cfe005801314852c4e0fe81ba8003000434d8b13098a02fc79f86909627000408a90d093cf279c5324973928a427449a494b95e628cc532894b159501b64b9806d12f925ce52f903f12e609d458950d18d3600a43488633018a14e45af8e97853e00f2747c67f1d1e3a5a867c6e5007941e6161836ca0df01c483c443f887e))) (q (q (ReplayFast.packedGroup 6 0x11e1de87830aee15fc2e18641008e1e241c340478b86011c5c5810509fa12343c284d1099e1e842d485ad039617723c1c5c30c821e241c387830c4219946facf9f0f8d1e0e2e18b8b020a13f43c18df48f131c143c484fc980315f4166850d1802351281bd03715db2d5c1114ae38d32328a56dc3c1034a292a483c9070ada15d445a4907916e15ec4834ad98ae2242250fca1f15b62b8c2be857715b12b8e56d8ae30a4a2b6c5764ef9802606540cd81df1df1473629086eaa39709dc81c51c9964a14da162c2c506e5418634c8df69deb0a043954e1ba28a386c79b4ca38cfe1a4264dc69b03fa186a3cbc5e50f2d321e853822297832f0429b4c7f85a23bb2178c2f11dcd1eae28885850f55306e347839c965b18842588b2c8dc319ac07186e10f8d181e8308606975f12c40598b2c94df3bd4537845508b6299a53ec45514f92e761da8b9c834b13345d741a1834a321c63981a118fd29be77a8aa31dea113c5374c159946305464d80e11835305606f80dd1829471e71984eca38b07f41584c55a33e0cac62a51378a32144c2ca503b966a44dc2db4d0f87ae343a81bc2e105ea100c62e4fe3842a02d41114dc584fa17447f14d538b7e40ea682c2e31b8933fe17484090c722d125d0c43b145d2e5e2629036945f0f4416884af07d9288613c900c8dd70d942de46e78182088a363c3a5024e1ce20bac1e5174103c61c7902880070e94042837d090a03c437586e702ea1b1c1aa8003009906960d28d53035634120d2c1af034a33fa50fca1f172e288451751c38bde17d41db85bca3830d7c57e51bf8a7a0c3236ec01f06563b020b5c157003a00dc0b586dd0d7916962d28918a37b05840c051bb805a00ea8dcc49301fd46be1db91ae8ef30e8c1898778a36f16cc7e051b58b5e40628d9c0a9044540661ba836f0972125a1c5c55b0715217e10b901910bd46c61d381d11de546be0ec80688f370c4c3cd51ad81123b028d5c31f006d0d5e1d082b706ad46a62ff8f7c9aaf02a46ab51a7877217ca8d2c07300ea17d201bc089006d468e0458603079945561da9154a343022c0e7831f1bb11cfe39f84328aa315542a8519fa33e313c18f8dbea33f0c4c18c8c58a33b173c2e6894494f7115422d8a7aa33727f414089c0997326ec14089fa98cf24bc140892898c737b44dd494f929e06ac0d08c66929f318c0d28cb8929325244a74b41a16e2d02216c65f085903ce25d80f29ea73d4c1e4519983921dea884c5e12211465e05987f4a32b268414089e8a32726bc14089eea323252c2f28614a31f0c7c1898c50947b12c42598a3ca31b0f5c809518b878213f28c4c3d108760fba8c3c3d3230b02cc1f74e579bda395c6f451838d322df25b6c2e916da2f628c0c2e91e4545fe2358f0ea2fb1a0425a86909907190c641517b8c6218ec2af517981b6328276ec0191db90cc62b58325066141c61089070a22b196488a4ef78c623bda8bbc3d708be10ba8bac40105f945ce1ef849c96e311bc5b851718c620872764c4c305de3b2459c512f8b8612cc366501b80220f94585912f092920664ef84ad10312ae642d84ad157127c680d84ad094e27c28b7c1b922db0244031516b84fa12b43664e9b9d3614b28b4c0570375459e75987329c1f383c87b4b05810a43dc1be8b04a2cb025c0dd50638b82418a395c64d0e5529f622d8a7ca2c71c3430951618cba09528afc5190b71457609486d89fc309cc1408de9052e06247f0515ba1521eea8acc03313ed057e0f0817f02be08728abc1e11ab14556161849106e93c1e5858f0709292d2e5a58f30848318fc2b4816104811df6005877c84830784120817ea2a700bc0334f859e923466109821c9a2702c44fb4d0f89860bbc2024bdf97be0052386c3b91f0907ae0da8e8e837f06fc68983a71a1d06fe1d183b11a31021e04381bf02b200740d081eb0e1a05a28a8c3d9224539563408e54a29f433c15e803ca29b1ba425e845f229700cc2024f378a323cda8a4c0a1014a125a8a3c4c508153c8e1eb8f22a28b178457e4f2b9ae2150c6944a8b955210f45454dd987623caa6e3c081006d3716261840c9a8b0b347764d438c8a12c43664d3f9a7e350c6e2854d1bb134fe6e38d3f0a7e35126e3c5430a82371a8a1d1431216246c2b68912a287450c4848573120d450e2b785791221450601181af0df6013a89fc1e50be508f60c28181047a0582614c019004630a289ec09d01e144ee5d98194995b32bc18f8caca2730ed46fd513785820bea89ac6630b3d44ce07d8380a25b00248965131841e09ba897c13501f144b600882faa257160c29a41db82ba076c0bf502d825640b286dc0a721b544a60498150a24f07644328430a24b0af47d0512386ca2c2a890c09f01a9447e0f18184a23b136c283511b88aa12c481c41ed810e07b401b5119899a2d4235ac6b51d49428e34a90a2a22f12f434c8f24a22b09645bb5113957e10ca888c68109760c02887c3b506d9337631e86310859253e4a7844f12c9252622d84551291251e4a38cdca21b19fc5bf510b89860e72884c5190ac1441e1f1842ea20b095c7355103894e440613b86cca1ff095c3e54e8581160e947424e598d02396287ec641096609ec7cc4f8f9f1e16a287dce27085122e645b88b90baa22ea87cc54d0a82363a755c12d1d5543de1d482b9060d) (ReplayFast.packedGroup 6 0x171c880437b8c86418a137c5c72095041e2f08ff081cb116c32080eb020e0e2437886ed0dea1f0436f87710e2e1e3c72d866b01ca39bc27e86210c46180419b808909a2133c247826f04e20dec8cc47418afa17343a051e38b0a2f6a8f0c861089a21327a5c3b71e9532761db836c982f305c06f8c9ca3bf17242e38a5a9d7706442dd4b4183123cda1d5d0b716810c2e24283ab06151e163c288269683197c75d8b40a3bb0f5c5bc51db85021d72057c0af17a144c61409130a3b321342568a848f0b0a0440a444b9a861e141de844b09f9206640c84b10952207a804c4552011232646491d78b8e23328eac5c114c12bc657885c115c907260e681c91a4108c6118828aa31f26f470f41718c6218dc31e8170892b125424d51878c9a26ba4e3c653138d410e2e590429fff17347ff511d8946461a56cc57515b1011e262804695f3162457c501b863a463a1b0c3612035421e25a911c9417003c5054e6388d6421a1d4c3a91cc50d5e1bc8356a3a71a6c72a479b87461e6a16ec4c305b939b60dd8e6c96e3130c5b8519f83fa06d26e3c0191b8d3cbe1db8f2e967f118459f4f658d2a3d92591c4b71645072e08881caa29b0f5c8a6504f8c92413a51fc645147d18a63228628a19308648644e5d8772397282fc5c120bd41de1d390768e17192c3854a0b8012282a607c681181d283e8468a0e8f4717043d14ffb897211127e1c57d1f8536e627a8d749b6f1a6c7bb4c55811e1aa2629c031057a0e3c17d42a5854a1a422eec1270bb93136629919f06460c6c18a8c4c98a731546db832f064e314a6dbcdb7066a312a62acc551b712c065808d889f6b02f405b8bd09c971a647fd4df38d2e392a602c3411cf507860f081849717142c2b7843b1be52d2e25582d1089a2d2a3a0c6410d6e2c6c3a0861f18091e1e22b8b8b0f0a1e1c3c987c11f6a30127c1cf830cd5462e255918a8dc3031c37051d18d3608042c7861aa39f19242b785cf163539067208ea4a38f13147914df39be638ea5f9c58b17e547162378b6aa2eb04bc8e3420d841a1ed2117c20f045d458e23680d3013e02ac787511f8b3e1d227ffc4af1ffd2ebe3228baea09b196c1eb8428a09709ec35b4df39f6214b26e4c4b1016637cc8c44bf785a20f440598bf698ab31546e4501d8d3647127f7cac901d621a21b3caef15ea175457941998ea60342079c19906ce01f427280f29f6f0d9478383e7018600cc0178c0298cb11545384a678b7a16dc509c1df0be928368b1861a8d5f1abc5098a0d088e299a4a7c03322e90116022894f18c93e7e28890129f3310bc04f87ba9ef7163429a4e4b84b62cee10e86310cf508d62858c7e82730f5c59d840500660bec00882c1057a10a421781391d26034411a803d18d9383610787b49b7b1a5c12d8bba99871bac31c9122997711047524cb7827213b2600ca33143a110450b4bbd861e16f25d8ccf71a0e08ac65d4b93842218fa5c5c4ab20392b6e34d8ca295630f443258bbc94cb05ec0b34a158c76086410b8bf90a6523662ab911e915b0b9429d47f784ea09cc3fb4789876a3d2a24ac0f901fa04d424a47518ea21e244644045808a253c65b81af19851eb6005800f01851e9e03987a68f23003c0098a8f16620bf23c4c8d90ea20b2c45a4783817602d45e8477580661e523a8c8ad11b11d162c78b1c8e27163c29a46fd8502273a379c1cd23591b0e1d58b928b5b46ac1d18e0c8b5302947db44fb8422123627b87ac871309dc37981068397023c082c02f00c5011e25b84c3008e04140e58389091a0d4c565846315351236261804703960e241fe83ff096e12f42468ab315ae118451983bd1c660dc46de82cd206e2b9a246c3ff097a053c12d8224871329942318a4a8397011c1ff84c3096e12f421a81cb14a2299452983d5099a412c4cd8e4b0e8a1e1c88c41cb897a12dc082804703960e241a9848d034a2b5a246c46f034a28721c4c77515950e1e26689048397041425b84bd086a24141de88fb06a613347bd8de6820b011c3fa84c3096e12f421a8ad114c22b1c579846f08c628b455683bd099a13ec3c287731ed9011e3fa84b707fe130c25e849f0c82011c5688a61158e04143c291030b9a40dc5704105886a285488c8a2d08c22ab2023c7f507fa0ffc261849f008e0e1c1c4864b149611845048105206e296c2e081ca871310d472d84b709860e1c1ff8a510c821efc81b8a5b0b82440a082c57d020a296a1c3c353096e23ea023c4bd096e130c3fa8047070e170c24f8435091a28742308389154912363fa8047097a12dc26183870b86127c3478435091a16b445f84611e2219043618b8b20723e643898adb0c3e15ac2d48fef156116b650c8461153512362e1849f0713192c8e5438794a2294c50484611762292a023c3ff0986011c1c385c1206e296a1c3c4c307fe127c21a903714b615f40e582771635072e21a864d1336374413d910513b904162b585770a66144452e4047896e0ffc24f8435020a0ef402381cb206e2af2082c5c3097a127c3478105077e2b5481b8acd0a1a15f41668d450f221e6437e87210b520e242e980490c32259c0fe90fd13f104162e181048397170c6004105897a127c0828385059a40dc56641058c821d4438287c10d8609ec4fc91052099011e1fe849f086a0ef43c1856b008e15f428485331219)) (q (ReplayFast.packedGroup 6 0x4d47538561015e02c4502884313c323ec3fa80e5120901a628c86630ad6156c30b81e7247e10d4320806915d21b6c2758349059245645e89081044602c4455924305363dcc39486210ec20fc446e8951109a2a2454285c122d517a601c90ad0bd21f74108865d196e09522f4c56b246249042b1806d1dee17a4099825f22c104ce2b580cd084a3f4c5e84039a15a490432e92310cc615ac01c84750266179c91b923f0abd04ce8568663007211d491892410cba15ac108813302f648fc4f0834b068a3f4c01d883d0efe02548a7838b0eae2d0e71089f693c319742b5855e8ac3002c5a14133a46242b433180390ac2490423a8211026615ac03641338bd215ac31c851b06960d147e9806b209600ec04a861b0d1e0e648da90db026645822b0c56b24621974884821100724294856866308ea29bc92085610c2e18e428e851b03ce032c8b0827f0efe075c0998a97203212745a1803b015e0d3405887830592210c3208e5b0f7e1f243b0872f07ea237478982970d9a17044f040cb8a3a08449258ea701962d0c5e8524b81a6027c4fb523f8ab60d2c7e98e3d0c2d2d0e111802f171100e691892410cba15ac91f8038848b0dcc173805d073900e601c865d048a42b45a18635029e2814111524984ea220a5a1c245086608ec10e42458c7a0914219438b82ee0e2a01cd23124823e1c331856b0ac601b42f4863917a22d0c03e803922b20d2291fcaf9246e48fc11d87caa15b48c4920924924961a642f385e90bc215ac28190ad0d221a048a7803d069201ac584524b8ad648f691e908aa49348c42b591f6a48f18e428d840724570304915524589da04d424d524384f61fda920c8bf0afa2432919c27b246548fe31c8432a297452c203523d8d32025c30d523b8d1e185291cc45d142d31962248c64a46f179c2b152358892116c552523381662cb2720c4a11c8148c6486922f8af22472550c45b08922a827fbc4d91fed48b616b8394a45702e400a4a05842215ac05d8783140a48a60bd806ca0270f9427d4a058b52404a415c3e11e0120a6414882b1409489e16490348f5f04b43d7814ca44712f491152258592477622f91dca447117c28352218d0212d458745278a4e383290fc27520193c3e05f90731e1d2c9e59382dd18b948768398406a4371a7c701521983b6158a2f6c5eb0bda01f237ed2190dfa25fa90cc28113190f560c583d48e3b190c5e2448f88b6472a1eac35307aa03ac38e848ea42f12b47a34e418882390236ac0eb0da948562e790388d6303ac358521387ae3c02757c6d11d5d484609580d6a41f01d403c814a890b13145a7840707ba280a1d4c4850751280e5018118a3e310d4393c4c523e108be1408727045d48365118d9aa41706d40dc920981220822816cabf205941ce05f863d20e5481e3d682229c831334720520584ea40e2414c4b1095e20a27ffc0ad09313bb62868e0c97c32d543109038969712bc1688b4b0c3e18845f08eec9e633ffc7984f9788aa3e5a901c64d207148061a791449f3b14647ce4baf88aa2eba8ffc64d1e8d47f62b788b695f70d4c57d4f979ffe3e5a7c9c2731f2547ee13a8f46a3f309dc8274fb18b3a14d263fc30f0c7d28be63f8fb1145d410e16889c88e5b36ec396904299e702ec6794f33812e3cca8fbc6990c2547d604f80d29aaf355c06951f384ee2eba169c2b505a5367625e84768dc311243704d8b9b1634cc2a68d9ca1c3173487051f1817e2c7c31e840681cb09dc07242a185421a428f5d1eb04451bd622a80b30de947be0618222a3db10f471d51eb8c7a3c3a8f4c4b515c52d1e25b8b469c8b3914236862f1e1d38062df8e00a277017c0dd4bc38eca171c2b68bc2969717345a546b588761ad4258913a9c5717342858e2aa26309cc8984bc38a162f0a5f3c0bf17ce451a8f3c6990c313c9625e8f24a3cb12f428351678b7e1754302513b887638ea83fc50b0ada14b2823c033208d3e4e3218f929b9b09d413b880498af22f448585711225159e62b8c5b0ace373282dc63b0c6218dc31e856520b645ea80dc5b70b7a077c89d4f0d80f60a4a62bcf0d2036315a29bc6770c5a14da83cc4c508192fae2e48bea96c70df43a34afb980e2d8c58a4a23944641fc57d89089447246c51188bc8ef32f6c17e44918706009418982b50ef2459c16a43b189220ed483c430d87620c322d3c5a706ad46a632f842f1d0e18d431e8bde950f190c3228a86a30f192c8c351998cc629ba8bcc46b097a10325efd03117bd28fe2088cce907b1a0431f83e587ce0f9400a44f7889a237a161c2c309ed02be31c80ae906310ac1ef84ea905f20bc41e8831106628fa0f4c91b110207a44544f43874e17fc1e64ad3813e3d0c0694aaf825e141a549c3fb1c412a061c986a8886f2a045698aaf086e2a4a875c521032616e2831d17918613d1e3208f469f530edc8754d53899a285a58bcfa9162e354a415c4b3095e20aa825c02d05fd3e2e50f85951b35212e42584b1095e20f2635c04918d525b61d391a889b712d426d84989287223444b87b7889a22221d4c3a90f6e43da3c7c699097e186c1cc80910dd91dc62c787178a7643145fc46f5895e0b443918c7e8de318c431d85608ddb0e647c583948dbf1b7c52c85d112d91b7e2e785cd128518061db8dfa89a3064c2908166889f113c3bb43898c86) (q (ReplayFast.packedGroup 6 0x481a465c83900ce15ac465828d0c9a08042b588932071232e41c864d007215ac81c84352332196c82d82231f321eb46f848af88ea0d32449c4352115211e34d861b1fe21e9426182e310a208042f386e5073a0034030483980722262414c80909562042099cb4f222e45fc37482610c5e18e4099480b85a227723f8c7f1131e12cc40547f1896212bc404457394fa12c42b9457f8cb638922bbcb0b23b1136e01c886a88970b8c1a2432d8072224a033c57f09b622fc2bf832d00ce198c625432d8072198c2b585e917c6326c12e40679d160cb42bb857f0ad6243c25e8699248228f4033844a8abb192c32689a888971a4443d87f111963a0c02483ca865b15dc2bf8e8b065a20a441c8846865b3a2c22585770afe1904457887b0fe2232c1968bef059617446e2855d16aa0d3c47a83d1153223a2225ce8b0aee15fc45788ff10f61fc44658bef0ba2112a745c90f0afe15ac65b490f8aee15fc4878bef90f6291e13e87f0921f291c326857f121d291e2bb857f1d150cce26c9222865b0ccc1968a46958b190472d8ac50f7d243e2bb88ff121e21ec5f787f09d1700e44484c4b800217a2527c2f505c2005242bc55b169d20ee527883b094a215a527c4b3094e293a270c2e1042648aa198c4e124450ca61988e8b0652312a0b1c163186e0c946c449938966129c4c94fc39f321ba27b9c853094a20da526c4a7149915fe45f8f730afe24727bcc4b10fe92f265e48882961712c4254886087ab083c1ea40f787ca03dc5854f739fba49027b1c27704ea1f7a7aac9fb15c225bc0c58e569def12f423c4e1b837206d404881048c4f2ee43134e11a162030a669c057073132ce00a8b252061080e1708202918b3b9447288c5095e47b253ec8c109661f9a2b9c4af0fc913de27b857314f913de27b89008ee31454737404780ee01c410340398072011c26f4627830207540da44df922a15cc48e44db89b6198c74844db8afe15dc488442d8c4e220a01cce150071080e28882f501d1011e01c86630ad6011c34c8e1b16da47dc101877119362ffc708842d21423f8c4fb8535163a02846598cd309b63bda216c69908ca0f8c3d980cd085a137c6694203807238442b5804723ee0a3434c8f7721fe080c58e8e0a9def1fd44718f7911f528f60048ef6905320a42bb8a3c958b1b348978ac49c2b15ac5ed4bff8d3247dc30d84bf1fba2ffc1db8ae319a52ffe0fe8de320c1291e320857710f61fc45ff88ca82ef05dc01e40b7816e451a3d9c67f0a263baa3b6c44d0876291a023c56b0072386c3b690e90a2e0ba431c87c32456102c3d9804708111db601c856b163a1db250ac7f504f622aa3b6c0390ad6386c29d82ed1daa3d548368e110eda3dcc5c4476d8072386c70890ff0eda42842b5853b05da3b547aa8eb114361fdc52f90388edb00e470d8e1121fe15ac29d82ed1daa3d547e1906d019a3dcc2b585350c5a28543b6807700f23eb40dc8f628bc7178c6fd476d8eda01ec0c0828f04a91db62b5876d0c2e1b6c70a476d9cf21db412a4fc38ad614ec8368bf89d6311547584e15952e385412a4f738d5202446a84f6380ee3a9c84f4f558ad622b279fc65f1e7d032e32f83d701953bde2b5853b0a6a0bd45924e1b9c22386a741cb8d0a752cc629d82df166139be28b922a9c9b15ac64d4e219ff613b211ec1d5047923fe2bb88fe9c373f6c45f4e119fba00e2534c44908aa29a2535c455089229aa41cc4af107132de34c91f71fa21e3a57cce4d1dd51dee22d8e5b0f921cbc3e38735095a09ec73784fd1ee60a641d2808b024e070c741877b0ba2472a574c5cd21e12b4e1f2849c8fef09dc3fb4a3b896628ea01cc03914f727844864a0587ae10ca1dac6f9076a156a4f0c56f122922d622d8904908329f42b78a7a8bd33f0c8fe8fc3116900e687f80388abf08447aa455b87b212dc24ac4950142126a271c4a510810dc603890588267179c2af40698bc2184a01cc039248248c403482c50ad6084406080b917a219740be84e306e204cc230834489c70dc4230918d15f2453c1a2437189ce09842f391f680d348c4920803900d20b1409980c10ad60dc420fc03b06910dc63bf80688267197410880c101722f440be856b05c60fec70d90290c7e1a2c3bf861b00763a52065c63f0d1a101a034c2110072490432e92310ad601a4065817d058a0fdc20083ff0c7e19fc7b1803d02660dc21ddc4c307170b8c81940cb8072146c28e922b058901a632e92310ad6386c9208039209a032c108865d246215ac16280c100d20fec6f5834d02f62b4c12a406982fa39d431f8069217d0b1633189f68197084401c92410cba48c4331856b0a32147491f924704aa1a3c065861a82fb1a041ec863e82ef3a547364133869201ac1ce40e99bd60192057c27b225d01a62f38069058a157a034c5e7077500e6920865d2462198c2b590ad007201a42f38f63246e0ed4708861710be157c8bd851b247e11d4271807513ce48c42b58561002a00ec1a480e9160e210c11180b113c101a601c90ad2482198c2b5806908ea13b4038908a80d3084492085e902f600e4856865d246215ac034855f0bc2303c78a84eb00e202bc753856117be00ec8a78348815f19742b5855f02f605dc1c58bdf083e3f4a034c56b246249042f4855b0c2e00e409985190c6605f4856806909ca) (ReplayFast.packedGroup 6 0x207c75b84490c9a01544f6820f0f69208602a82771037206c7fd8820903f3adc7588055165a3adc22d845d089241e4326805513d6207c4e5501185d2315a40fc79d2022275c2e1881f1e8d41e683c8055165941e63318eb7086a417c839c45513d1417e26280bf24393fee9128b948f6b199c3df86410a1a2e543da82c91ff52cde34084b5166d3ade48c8eb711313ee67dc8000a0b3429c10e4fd389c2087275bcfd31156015432686650f7e1c6475b88829fa722ac02a8fd2a09b11ec3dd504b9e1627da822c631206311ec3115025a2763ccc84d502197ce0b8415d4ffb879e2f627f8c5c522d624127f4c2e1214d3f6e2c780009fa719347db86649fa339ec21c8b069f87198c12e8e2e9f6f1efc3e487190e5e3f820b8c17103693e3e2568dd092770f0c49d4f778c62188a764c65b07ae117c7e14ceba42233aa59ccb390ee23b2262bcbfb18f614e431d86e68f871f0c862853b05ea3d12178c63d05e108be139822e969711345a545e98bd2315a7a1c08b1e85271e32589c68f0f15f43c34d699ad240d22bfc5850afd3dce33f82849eab171c83f4a93857e2a4a1b0c4b906c1282e0088a0a950f190454342dd87b60b72783c6430d6d1bce00e86f29deb12e47db4b2d84e63bd230ec61d165925b60e2896c9d0716fc7c740f387be03ca2d6c31f0b591e460058790800704840014a8b89723c1a535ca6b151537660e78dd899b312bc82f439ba136420c1cd4cc980661e7a660d12121220352400c27504ee200240fc277103d209613982771049309632d863b0ad12e9631e821b1d052dce7dd803c8da7336465e8cc9198230940e181570da62e921dac55b06de01e45b983b49e8329bc6cd42ff8eae00cc17f46d38da605ca78fc65b07ae11843dd4f0f8c7e1d5c1fd909c9df732e42e78c669bdb37b45ec4847a06a211c58f4e8d8d020f7c7804ab99572128425388609d171e242194853894212b44294e8385ba0bc6109922b05e2429a6a1ca911a86219a737cb1b0c4219344d08baf102938566e88f4708b640aa6f6c2eb05b248ac6f5917e967b461c7a344df8cb60f5c7cc8b3c80ab015426f8e151bd9393613a886a9c1b41143f54df18fce09f443848d58f7e1ef43b0876b118a235c46a904511a537be46288e28ffb09d413b87fc9bdb01549184dc59f4e469c8124db79fd218fa67fc3d11c1a1efa401c27704ea200a67ec6412466446a65bc4bd083d2a7622d8a9c91eb131447a4c4b8afe37bc7464bc9957e10aa5c7c2e920692db623581471e1d2d560098df0968b11ac5b48b6b210e215c16c836e958b3a946f6888a949b42a431f4a379ee612cc526499f90e236ec44f483788921154536483385921ad2417c82f106e267a417c44d08822672271c83309c612cc2538a3689c71a1c41984e3105d269e22489a6935711244d54a99a22645ca53ecccb01be30c2411c4611679112e83d863d0c623564378405580aa112c4114a3d8ade466a422cbcd23122a6a41bc43b1349208e2b58c9b14f600e4331856b04ba2f8a2aec7f511c63724478444b80aa00e4331856b20b6393483d4133809203ac5c740b7906e2112033c6490ab9015602a856b104629f40338823089602dc0998a5f1436015401c8eb1249242f205bd0e905d228f431c80b7164929f68fb828d028e1ec251dc63b04260854490cbf9168923d605f86ca9047019c411844b0ad62db402a8cb70ae61fd491e843511e923fe22a8a88908b28ec422482391fe019c2258921086a208a4a1c039137615bc4e048a7914a15bc45349218ad643a43e18e6f19fd23fe758882380aa019c2b58a7b0fea241425688ad11fd1ffe49087ff04f2208a490c27b04fa24aa47fc7f511eb23fc01c903f158a2462242c7e104fa21aa225c05514f509b6008800d23dd04ce02a80670ad622b453d405580ce04cc136856b00aa0514235908a80ab00e4033813304da1314331856b00aa10d422580bf090a101c0a190729197131420f4485a0f23bec24248b5817e2f9c10f884785d60b648534055807209b409984c500ce02fc365918717da01544b49249120a40e425588d0883f196c23083d71f321b2a02ac13304da019c1718055204215ac20f4839817e2d1a2f3c99b05022772136c26d0bce04ca414cd0d11c509b613687b799fa2412136c13304da179e34c856b23ee3ddc2f3813e8c4718f48ad44db8f6e26e215dc21d044a02ec853426d9d62136c15d8fdd12d2232c136864d249240e226dcfdd249204cc0a182bb12d2019c41c88f524050cb6139827512410aee92482bb00ce3e8c465826d115620a4482426d8c820cb426d826d04ea188c45a482991c611344a142bb8ad604cc03380390d3636dc7f8861b0bce380c7b88f41219e004c0bf82ba873b20a425684b3132904ce423849f00ce29f4099856b05c60e7478f834894fb211c4d4c7f5131f12c447141338266403a41bc4b1095e20da423cfdd108d250e32690391bda1efc7aa8a21121f17044bc45dd87661772465c0392199211e42387f7119504ce2b5846b02663d5c1a548cb80721904455888311961d7414088989197173c2e28ae0916b00e4331832d09b617144a19038908f1fd447f88cb00ce15ac423846b0292422a423c56b00ce232c42389691072193445a90389197232c47fc27d1105232e5e488ca91eb15ac44948e98426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c43d4c27984e345418f8d1098b3086c019826d05f9312e440887310d621c4320806719fe199261bc03305f91b8e43c887d0fbe1b8c4384c3391d2018c8cf8fc11e7130b662688be98130bdc6264bd788ee11cc281821d0c6e0c025e5ccf718ea06ac6904b7d985a350418f8d46967b35e466a822b1a692c860338b1a81c7038c6584b0184b63872575c8011ba1018e48c8ea300c5038e06d8cea80c7018c071866309db11dc832441f8022003406141718f3e089207ccc5f1b860cac6ee40ad8a7202b4587406381c6198c5078b0104ae44d423b85a300c60a142ce851111d203e449f91870ae6198c507805515d503e629c8c552001018e58080e3226a198c2ce806304ae11dc50785a300aa05c420f893f106a03e220fd13511d2066c02a86630cd61efc3b082c905e6107c06180b1014a0284276868307ea2532276c66b05921904276849f10861f3c24d8b1796be2b4e638888289db1efc3b087c107ea13b2530c0b1043636da276cdf10d6d05c63318e8081f33d8c73740638a22018c29c40ada00200c41c98a8122da1f54039817080c70b2412b80e30cc611dc50785a301f21f3c0dd81b500622d7c3318a0f00aa19ac3df87730ec2461c474819d00e601dc03d806309da265c05684990162210c1fa88d7109a29842df91ca81f323a4800803107262a045af8e3f099201c41b880f915a52c060718663044a1e7c0198e8095f701cc03b814c95d73d8c58d4a1d829a01dc10345679432354c50e43298652159a570c32b0632338a568c03304491ebe3d782b083e3316461781f118c12b0e19c8e9c956b111c4774aa3897a1a742cf82ef161e39548148e9694f323bc44b8a79018e339253cc8ef0606244a391c9550e46249a4c2c2e1130928b67858b8d206528962a584e9062613ca4f6c4bd05c20bd45878c5d0802168a0b1c163156923b65808a791b0230da416c459088e2a8a3f8cf0b171a088c31e84088abf28b447687f1142e23b412d89ed0d2e195451282b122ea025c0a6812b0252157c37c8a19105a28744c68ab90d6127b62f78a311d3e285c87f825b1982335c8ba8da113b3106c6c848ed84b611b45eb89d88fe337cc12d89ed0caa1a5c47682b1012e05347d3812b0fe2157c7c28fc691db096c47689ed8d2e096c51282b1012e010c0b189ed0b322ad661d8d97063e363a512d0ff0f5d23b644a80c521fe096c32a8a77227e1fc455a48138c760b1a3f8c63b0a361474915821e81c7337c56180e3123d1da606388ee8e47031c67388cf06a623e2071c25b1472038c50b869d04b6038c3b48583112a28441e8856b018a37dc5048cd91449038e12d8a3904b643fc07188e30ed2160c2b58cc10e462a9c371884e8e47225406285bf0d3a0f446fb8723018e1fc480591f310251da612d89eb0b311b8e25880b30dc51c8e17b87511999038e07188ec8dc70b3c3918c0881c721a487f8a95179602cc3b486e301c52256785822481c7038c063889495872b0c12d891e95872b0c5198ad1158611cc3578d9507862b5a568caf5158711cc34b8b3a956b38241204a799ca20c4c6194a7780f63b6a536c13b1e1a1f72530ca6d1eda29da51cd17117e128d66c88d390a86368a516c4351be527b67148401101927ae71489df999208924ecc69716f9275666b8cd10bfe331a4e7cf3d161d26d62328ff693571a645578b20934f1a0471a49a5964a42dc63649a3a41e0dd249cc84d094e29e240ec4bd210a10323fdc449154d1fe63fc84b3094a1fea3fcc7f9094e24e240bc81d13aa129c40b474b904e12c44f4435b86b6392a1d6c361216d0ade58885ab056e0eb43a5461d8c3a2c6a4c9c9d705a2277a407c45b08aa277a404c993101212944074625934212c440a452d8cce1f0478343f38f261d84296862507e5062e0c58451162d265e11189970c763f224cbc223190e18ec79d4811979a2044772420d8c8219943df850d041a3dfa4cac5851895262e1669042903b12cc252881c9313000434f44e38d06138a4c2c2f518b9217655a84a710b9260e51c8441146925fe039819c915b00a456181ba904338a410e82db05da429a408c2c901622bb2406d0370f6b315c1118f8905ea429a20fc2231d020b7c853439d9d0214ea1bdcfe3044618ec109827b97f214e2057c0af1d6e1154548827b1d6e116c22e80af15a228b48ee82c9097a1e7465b918114c22bac7eb8ae084f73adc2248aad015f1ed475b84551342208475b845b08ba11243da843500aa02bc1bd841f04f612f48c0898c84f7343c408898b073a265413d82e90b86137c7a38649136d107e22d845d089210d44068989134a09ec1748b6916f2268c31c84a721d226ac2df8b3c86f7260c4bf8985097a4602057c8211d6e116c22e84490f6a10d402a8987115a0dec4c691dd059219043ce8cb7207e199c5ca87bf102602bc4cb437b936a204420f85c104f6127c1bd8f470592192426f89b6915b11742248435101a262445684b3094e26445b589a2915b09ec4d385c11679208675b845510421ed44d0441f936a26944c585c1083e3c8c83e89b690433adc21a866320bd207e2c788ac90370b4457d47b580aa2cb43da90731d6d1ed602a8b2d1d6e11743da9011139d1ed675b845d117e015432690791d6e112440f881b0cce1efc3c98641104244bc3da91dd0f3a0b2460389d88f6b) (ReplayFast.packedGroup 6 0x38fc547843921fe03542988147060a168c16481130396042c3e981bb0936406c0cd8c71060a15ac2a0411780c61c9c50786fb022d1c8e6178d67063e359237dc0630b4615461568e0283e3008c0d786fb00dd045e156806304ae03e43938c2d141e168c80286910976045c111863103e20aa46c981ba83e338fc06a8a8f141e168c2ce856b059204f415481431b2607c4814819b18e215062a0866b0e4625da2a0c8d510d507c62f68f9c822f018c07c859f0e4e283c2d18c2d0d2212ec12b8e3f200a2a3c2ce85310ad60b2405d821b1526045c21c85510b6e400425d849f127e247c5628e1511aa39320b6c59f01f3018c07c81f102da096c71741f180c611dc23c8b1f0c6e460a07cc0f900c615040f84701898a131c17b45418d36096c70e867b0b1a18ac3189069043e02fc17b41f180c607c4393869b141e168c34841f181f2018c26284c700020bda07ccc2d00c603e412d8be702db051c23940f980c640d423b406380c603e412d816d0fe23bdc516416d8e0207c40b680f904b6095c0318bfb0ed212f42a084350802088c3da8ba5117e416c2f4869b097a328c06a87588fc32bec0bf476981f2096c23c85408eb329e4033882c8e0322fc0f883288a8307c483245158bc2486479b41f1917e03e412d853f03e2018c07c825702da1a6c12d854108f210041fe89ed0446328c5d2856b0a2a247a2a0c1f102da1a6c03185a30f4a1c042a0870f98aa2c4a380c69b0016004c62e855988061a422a0c1f100c62fec527816d0b462ca407c825b0b3605b4031869b0b461e940f88bf504ae100c11186310c7615643f0819b0a81157e2f08f9c8ab33d2446c8efe8a8315a43068ad283e307c421a8c4c83e328940b681f10026018c07c800b18ba31341ff825b08f2156434d8ca30426401c2cd851d04ae2fec06a856b21a6191c2af882d0da107c607c825b00c620140f8843516f20c120f8c0f904b607c423c8c4c83e303e412d806302da07c45fd82570ab2150406a855f0da31da444c4559944a41822a0c69b097a328c2b58515a30e20b20f8c5390c7614543ac416d917e05b403188590026002c62e854108021d220b6c06301f22164009800b18ba1504200840307f6096c2cf859d0a4a05cc182816c82e7096c587867f154505b629e821302aa003c00582950b46309c78185510f9e15645be81730e023c5c368870f02da00740f8417399b605cc0e08d6c916f031c478485990b222fa44ad05b0445216644a806301f2216445b8748912b018c07c8859116e096c44a8a2306b2249a44ac063112a2162493c0f904b6018c23c83fd161d22de12d859f112b0bd41708f4491172f0406091c890b3150445f41a18342220a416c6650f7e1e4c486891921122342402c63d07b61d6691582228a830ca407c825b1d0103e644a80f889c30cd418f8c9281f3138433f806321fe0874112863d0c6218ec2a0869b1946460c3ac83ff080637cc68487e10b3603e23f0c5e10ad115060318225043a43fc27085410dc62c7445f87e10802416c29f8f8a8fc313843698541844a018c2a0859f1fa634222a0c063044a19fc2a08df289c3018c270821d097a18dc58747599f0a455c15846f3989630aa2afcc1f15c2157a2b3c4ef0a0d1386031821d044a18dc270856708062ca22b3c56700c6089410e863708f215061ff8b7e89c3018c10e82250a8210042708df30d6b447c45f45e590b22574493896512aa1ac440245418a82159e6f983051731157e6118c20860b0c1460045578b3a41922a0c4790abe018a29fc45d156913b60b188be81f32c042f48b6901f230042b384e71bc103e607c8305a05e20b214ecd3301be32fa071d1ad1d8202046454087810e15042a18d90810f34b429f8d3880c73a8c03180870d36328c27690ff0dc62c7423b8a0f0aae0a7491d85e10bd2038c62c8554853b021c27685570dc6283c23b88e900c62c7487f869b04023d2414e861300d21e5c2f487490236317c68d8dd31bba352c6d988b1116e0c1437945578dc6283c23b89df0aab0c5c45f44ed80c6021c33f90ff11d213b42aa825b08ee283c77f85e50bc2166c33085131a1232c465b8195162e42e22aad0ff0d360874158863b0aa913b64748063010e07f4154860d17ae37cc35084ec8aab04b474c829289db3cdc784859a8293178477f408780c60a5487f814908ee283c2768b1d1446317c68d801d0aaa0a7c1548db31ad6070c0438d5b03b6352c2ab822b19d5155e3ac8885112e1f84444888b059e1ad22aac4ed0292283c23b8063163a4832276c149141e11dc87f80630cfe167c2ce91371a1214f44ef82ad053e0aa43488555044618f4318821501aa32dc80d8f9d16be155c79784ec996f265c62a81ba8aab19fc65890ab0aaa0e342db414991d243fc031867f04b637cc371821d13be19b4239863d0c7634242cc8149028217b4120c6971f8e09047a482b0989734b418f8d3081c7038c62f4c33a38616e25abc07514cd28e618785b88da70ca445f40639d46018a276cc711ffa1b4a031c06309da1b8e12d8a3880c730cc2b588e921fe018c34d819b196e37cc50785a3198e0aa43718fdd0d22312c6388ec7011e088c5408b568dc7283c2b588bf0dc631c4047806100623132663ccb71be6283c4ef8b99973222fa65bc06308ee096c5eb4cb180663842625cc4b10fa)) (q (ReplayFast.packedGroup 6 0xc9c61243058c6218f482640ada1fe02b407c814100a20c1410e863d0c621cfa056c051018a02b20b6c59f066502b60b680ad01f2014434b8e590d4e0ce6471890511f6113c3fa40ada1fe0144056833884031674100433981f2411410e43318b2a058a0b6d0ff02d905ce2f7817283f333446ba822b1a6105b6028816d01f2195c5f886970d4e07e44ef83311c521662198c21d0c7618f434b86a711d2195c12087af044a1a5c353879f005e087410a863d0cae07641938e331b8a07d488684c9037213947978a98864f195c5f880970f5108067488d9a82e722e46d1416d80a2089405681f902da167423d90ab02e505b607c865b015a07e4028847b1d9605b428890b11c121eea056c051044a080431880b903f203e4193859d01720f5c3dd8401111602b2193c63107ae1eec82d84011d010806028821c83f301443e5820100a203e432b8327043a18f471981f9073a393a100c331040238c4198833901f207e4100807d025611ec5cf842a867338cc028833904490e760958b9f08650ce6198805103f2080403e812b01f22e7c19c8cdd04390ce61ff8b28866343fc193c69b00a21eba182c3510ecd045e2708c9480a301440a38305022e014412d80f9064e0cc423d433394460d62198c0bf0c6a2c9a193ce651d96168a182c1170d0218ac33f863504ae03e41828e96822f045c2a8805082733e443a4411780a2401402881171ad2096c23d80f904b6014408b8001064e0cc412b8138866302d405f80bb04363e4484e8ecb1056167458e87490bde22e47488de4864f096c028811700022bb405a80bb1d0247220b6c59f02d9045e028825b04ae03e4193912d06620a1c45f811705ee117c05f83c286630144193870116510c9e0288c2d04b603e4190900508f50c861eb8e7280a30aa402843178f76004487d43059f7600441b942f3844618ec29a426d880242aa0d0c1d51ab105ce0b988be832f238405987f282e70c5c19c83211585052633f8519029105b617b855482931d344158014821737ec53340ad8b361b4a028c0f900a21a7408580ad1ee60a1459c8e590c6a18ac319863711d214e411182f30186027c745803d1dc607aa056c10b00a2096c07c8149163a05b43748223178223a431b86310c7602b40cd8bf5093606820b6c14900a205b407c845f21561b4a0b6c10b0292095c07c83511d0e14d20a4c10b00a2052434e80f902e6088c31b816c82e7117c34e90ab0a7218cc0b6c5030d21052608580510d3a096c12b80f90292167432d816d0c46088a0b6c05101f2095c34e810b029205b412d859d0a2242ac29c416d81f212f40b991dc8293065c29c8149215604e20a4c331101a460c750862b22ed042e028825b0216167c5118359050a03e4028814908be0bdc12d810b02d9052612d810b1446167c02880f902921ba4136414984b6042c511859f029209b617b88bf062e09b4197832718b509b662883351b81052610d825b0216167c511835900a203e45fd914d2426155a085c051021605248308637117e088c62c8a24829301440a482230c7a18c410a825701f20a1c39f414982160bdc369821b060a042c028825b01f2166c0a4829f0a02140c4de8b7504da0dcc01e8b0e860b042c17b8c2c8217014434e80f90666488c25e91dd19461e240858e9720c1042e028869d097a328c07c91dd04ae096c764877d0b3617a464d8bf503360682028c25b01f2042c0288b3908f63b2c47485a3073a1a6c182439d873a0b7c17990a7002a088c04f8e870e9a3ec2182ce5904b62ce423d825701f2065c29c82df05e6429c00a86190446027c2a0842a832f18e431d862d1f32088a028c25701f20144111863104b6042c5d2903080a3096c028869b032e3e4435a419780a2096c34d816c80a3014401981970186004417e419780a2042c14f8e33229e1e92028c25b00a211ec61640518436042c12b80f917f6030414f8afb1c660d440cb87a5137a0e0427490cf0832105c1b58487013a0acc013822b00a1042e12d825701f2042c11186370c620854182847b101a22fc156828707860ff45a386fa8787167c51183c318b632bc06d8ce88df718645028541825e3b7a1fec3fd0d21126e02a891e8787126c1de83c31199126e48083bf118d0c1607c8257021604e67bb82228217096c12b80f90436126c14f810b08f63e441ff80c118ae2fec09c86d2832f05fc0c28013219e484a09cc3d70b36196c9098e8d19462dca085c1cb04ae0d4457d829f04b60a540858ecb11d242ac3f08139037634240cb8c7110e225cc43b41398ea232446df8da719c2358c69e81cd024608ac7428885110e223444b8787111d042e24d8e33053e03e457d810b17f603045928539229e100c10d825b16520c12085c0c117f603e410d825b0272166c08584030aae328c84f410b84b6042c45f41398cb6484c34681388937086c12d80f90d161a6c1828f911d021b4a182c3051d9642ac7408554860b0f5c5fd80c11e02155a0b6c59f0da5042e18b845d08b2240a07cc0f900c6050c02140f980c603e4085825b043a18dc859410b80c603e412d810b1c5e11ca07cc063021611dc05f84c50f6a018c085847901f2167c51183592009042e6f9810b20c9045e39382f6821730b40318117021605b416f82ba821703e408b8063185a167c10e8631044a2b4439382f9057e) (ReplayFast.packedGroup 6 0x2f34801487791d2060243ac531196121ce3d688731eba386a439c7ad037606d4438c97f020921be2888cb10a7121562898cb11a111fbe3f78534826704cc52a48498b1e0a323efc8710fbe21cc6e48880888748d4477844312051fce3f988cf009222021a9ca5915760d4c56f47ef9ea216723f6c873231221c23f5c897119e242c47788e1122e083c1688a068ddf2a1c44b88cf11c223e448586ef12251fa6443888e8d47015491a86650f7e1dcc3f4887d10ee21bc43a83530d451fa680f92048fcf2db402845d58baa0d4c74146fb90e223043f488de8ddf142c1e98651041e1fb22dfc5bf11491a8e4398de710e916fe44e88a31696227a13bc8b311922422106c20f0d4504261e9820c81cb0394421866b1ba21efc13b87610fce20443f540e58b7e210c33587bf0ec20394424881110a9039607287610dde1a1405986fb02124002072ca7f14ea039405889968fdb0b4474d47e58fde1fb43f38b4b0fc923f61e0845b09f923ce13b87ec8f8740442ce87c29193172446447638c821adc58d87630c42192c32683ef133923ae47481948bcb29542f248e78a220cbc0be46538ca6245c489889711de238448d850f041e0f443228e00911b09744f548899a32060a443c889111a221c480889091cb173452048cd85a238aa459c5cd11911b5647987ef11ce1b5447e46538ca626b432789be8ca719443298aa890ff233c44088ef11c21fcc5fb890a808b2204368804490d7138c0db87f99ec63d1a3f4c275209d1cfe1978d088df725645e6894c8ba3173c2e88a48837f28b443f85d1119904ce22d844912a5020e04187f910e61f7c435887508921bea041c083089223943f488eb0266230a041cc7103b625ac4b28083035e1cfc67c8cbd19da06fc45949478da2233c4408c6b0fe50f566e683d51101235e3f7921f0fbd231e47e88c711ae41d47984921964a24821eac8f90fe6129c47c89170fe623bc44b83d5119d217625c8b2880cf138c0338055149e251c42e8766949f24fc51e485d8b9647ea429c85310b928f602a8f63164128b62e585c910dd267e4cf88de941f2fec78f4a078ca60f44286862893e7256c29c483b897a20ec8f242c7858e00524f6c6390a3e0bec205455b876a348c2ad49df832615024bbc0db242233824b9c5b5072d25be41d850692d735b46178d650e46349c5818dd892cb32646428c11192a324c8d08c76803b00748d5495d85c248aa4adc7571da5255628982bb043a0af415f8631203524f601780c29273190458d8649202a28ac4ad8ace892b029425a8494925b418446ac4751e810b1e1f282c6905746744154305860a48aa41dd06f087d205e1dc8a668f1324e42588788901344c446a8de88353205c3fc883b03522022493c64d1e6124062b78b4a83530a040d447698ed240e2351c64108aa0f4c35148ed84ee209a46cc5e10a323f5246ac18901ce330a445c6411e8e15bc3ae89fc90b3466c6338751239d20b670591e69057296c2e8896e902732b460c48038d3211ac3f8c4bd087d1f86171910a8f6b083c4c34669957a19a454447af8cce1efc7a3900d0b8e25ea27bce5b09ee199a3d4c05f05ae054a3c4c4a310b51e1e4ff844923251da65508a9d0af238523b3c83721251d66200874c8ea31e1425389f3050226ca311c2750c45045e08b8c10864f004c193474d883e30da39fcc451b6a34ec6ec8daa892b45247d08494887f2abc0a54319818210fa18ac73f062a0c6239fcda5187e0c8c6d3432f85ea3fa218ac32f062a310237dc0eb140d1ad606e8cca8d4f01ec7de462ba0ce2b52311c2731259187631e88128aaf27e414089b8864f147c19345558b66066a1b4ca951ed22a42163c369058d15466238db1063e36b22a0d16f036913862bc8b4a8937342421c901a889f29f46bb43fd93fe465422a87f70f0a319c65c89ff07fa46542e784b10166187221fcdeb1bd90ff665c8a3d13fd0f0e6d78c45063e36aa0fad0a71df207d21cec6431f950c9e85c85b68633311418c8daa860b0da42ad41f58c7607d48534293929209f48f042419ed62af2100c195186507d61b185bc83bb10fc24b41b7836e172c2e485c7127906de0db896b0ba2295a0dbc5cd0b9e25020d1cad71596133455941a1900e25ec1c4896e82eb200c3fe880103462fba07cc637015b3c2c11140519d4643fc056814700a23dc4056805101f206840db817520423f8c7048225043a18c4182904c836f1a6c34881fd203a04540db813d03ba0a4a0bac0ad01f2080435581a10d2e380c17b8051073a195c15d8013002200341f0859917a2090482a83b7027a050c0ba81f50561080645f859f00a2058a0d0c0ad00a203e40d08201000216341ce420180a2089410080ad060b1a5c5c34201815a01440d082bb1c120c9c0568051204203e4765847b060a1d241004327815a01440d082bb01f23824810859d060b004432d904c83430684056830520d2014405680f90d560bdc47688be860b014405681a101f20c1410f863d0c620854717904c860b0c1405641a180a2087410a86310c7a014407c832703420e7482641a1834202b402880f90b3e166434b82b10286057c53b817518490e7632b8bf08667418c6654327815a014471741a1815a014411281a1060b1a6c5c341a180a202b410e86310c7a089405a8e2f01f20c145f881a10b32))) (q (q (ReplayFast.packedGroup 6 0x51c0df4305879e071a0dfca1b07ea1bec46d41b7834e198c83d80af04ba18dc4aa41a7837e478c0d390ff036e06fc7ee8443034e43fc0df81b70422068433f8d0904160b241e7908d0fee19ac3df876111c60fb434183d4837f069c87f81bf060a06dc216889f08871fdc4ba83d4885b069c87f8305036e0b943fb842d07a906fe0db8663060a1d1428987ef037e069c87f87f707ab238c45587f508aa33f2182c1a721fe06dc0d083051a120f52182c1a1036e069c87f830507ab1fdc47188830fea22fc48c89150b8a12c422890268317238c44188bf123224540c5891c860b0b240d381b70342144c162c21111c61fd445f89150962114463787bf0ec23b9471d88fb181e23c2130d0ff058906de0d38211036e088c06080b918f506de0d382e9171a0b8459c866304c243fc10881b70cba14447ee88e7040a0dcc747829f9e1e27da0dbc1a705d22e341708261167243fc0d081b70cbe0f5c14f84351e7e0c1476782fe860b0bd417089a485ff00f454b8e8e853f0f5c0d382e9171a0bd41708b3904c2297c87f87f703420a7c22f8f3f0b46269214fd00f127109ee45587f5117e234422e90fc84c3069c59c867f0a26342417481a121fe084463681b78cc622ac3fa88bf11a210b429f90fc834f198c0d080451672069c0288fa3103e0b9481f87ef1a1218cc14286670f7e19047b189750aee1b320d3c1a10cc6011459c80af1a120b943fb88ab11061fd444c88e3117e12c4326828108a22c6c77081a71cad06a622a8f30826720544d086f508aa187c7984045808a04cc7b1882b121a1fd44688899096619347a3856b14f601542bc88d9123906862b58b1d00a904ce0228133016e014447489950ae63d8c471842d08aa42f2099c045016e01445fd888f167d02de0578b1d0ad6156a022c045123d020e2b585151445019e2f0858923ed01160998067008a020c0d080b718ca01448c385d111c6234434d85891e620f5402a40b7a30e1ff405b8a692071068602881b712d21a6c2c483d4810720ac2b9918714f61fe2022c0450266019c028863d042637b44158f63230e403c221903880cf04cc02282150c6202bc04182ff13ee157c0334083815e1fdc0999187008a084c3188637010627dc18291830abe1b548ce900f053e222a041c0af0fee04cc8c38045042627dc1828083035228da099c045026618ec10a821304f60142099c21501aa084c31d86310c6e18f4057825d1a122c7439f849b17f221d4016847718290116022891e80c73d1c42090bc808b018c02280090022088c83d813303421a6c130849f106a138c651849484c3461c4158f6304c1068602280090022018c111907b034204ce2f2805500a202c48c3813314861a6c2c791d10c661a4429d849f0592224c33287bf0ec20fd46f889370ec5179633f8d0910aa2c7485585850cc1018e5fd8045923e018c1118045018600ac019907b00a21eac0d0858906910f5628c8f37232223aa0d0c1b7230e15cc63286411cb61efc0d086cc85ff1fdc0db91870ae60986632903881071fdc0db82fe80c7247c0318261096e1a04594907a80c7011411182610106018c323907b0bca06dc80792350ed20f5472d45e58d3a39522e8c1b71ec61fd4468889911e21124259920280c73f742f2858500c60a2c12e82050ba207a44ff8d5c8bcb2c7475e82e1076917462b5858500c6156e4558b2d1131098648f8261230e20ac1fec7f511e20c6422491ca87ab1efc0d0c68704ea068218cc7f5094e23ea17fd1871e8e40e491787fa853f461c3a8878720710986022907b17da01420d5cf09166a06540bac07b1bf5011633080450d02088c058808302ea06ac474841f0a4618fc1e78261109623bc470843d0fd509862b98a8700aa461c63286650f7e1d841f78a8915223bb44d041ab8446198402280830d0205d417f80b10356030c015887f00a2461c13091e908ea0d342b58a6f0cca1efc3b088351ec6231c3f687e90fca3e3c37085d084c3461c028859722860d3421a86650f7e06dc2b991cb11ad06ae1118661008a020c0ba80678516454c06a87ad04ba019c4ff86d11995019e12e828b00ce341c64487df21b206ac3508d5482eb1984022822301061a0483d805111d221545fc889f026637344258652826724fc8c380550ae61fe2041c681018205f4187855a80cf32e48ca806705a2179a033ccb91df6466c8c991950ae62e2a022c22322a601140338133099205d406a847514de030c01585a31652020a0bac13300ce011414583fd08ea29bc86e413380ce01141118661018241ec099869b02ea25a41ea91870d4505d665183f901f904ce83d80510446030403380450cc2165c099867f061e03f48698a93068904ce0db900f228604cc0ba8e1507a904ce2f28133147903f633f8c7e808b088c058806720f60114061802b006601442718349068e15ac21a80fd0dbe1bba07ec56b230e19943df8761108a238a041c5972286251c8a1918710d5011683d821d01aa014418880670446454c07e8661097a11ac18c8f5702aa221c88b8ae3103a132c828829f055209841fd803d07722ecc0418044910f12f42cb914306b22c3a033c66120f6014444b888711d22fe4033889f8b1e14ea033c06707a9225e83d80510446223e06082e918f5221e33f851313e521f63e4872f0f7e1d84058899f14c2) (ReplayFast.packedGroup 6 0x1c1a24dc4570e81123e05883f288bb08447bb40f7801203da162c51d05890ff6340885c87e3162446c430b8cfe406a122c00d048908f6090830a840707442ee41a9847a0952099c5cd23ad011602280b7026615ac53d805524621784873413380a204cc42381a921fe02dc48688e308aa0fc446841338352014487f80b70c82403c10181330ac2199c3df83fd14c620fc8ef910087fb02dc0d48203026643fc02885610cce1f1c39a83fd0f7e403c32085cd0812116c8c5910110d11026880886087fb403c52d8ae511fa2b32101c1a9201e014487f8045233e2c4c216813323a60ff438781930406072c40285cd0812266c529883f14a210d423086b114950ff6589919f1e723f040e5800b0026321a101c0450266474c87f80511626467c3878193100a072c2b0840908c20ff2099c42d0352403c87f88d10b9a04cc7cb864d150a123c42641a991a202dc0228051040643fc33181a916da11747cb88e288bb011402880b7040606a433190ff16da26ec52d88ff1512193427b84af01622ac4334918f154d080e2b58203246106a634e805121fe011405b842d08ba126c0d48add168a156c2b0d03f141e461a2adc6410cce1efc2ad8b95059247741fe455b958e440c433449b808a10b422e90ff016e126c47145178c9a268224dc5730936266c531883f0c9a477c22a91ca893715cc2e682d1212a3e0a22ec0511626117423581cb23d511760fe849b08b913de11186372009138e00880b5190d126e84b867f00a206ec046826b18aa0d1a24ac597069111768cf81471e7223a47e0420383fa0a320d4c67f16f5011687f81a9008a15ac02a8203245e10b2101c69b00d1011633180450405110e49486e112ad080e101842d11c624145a588d0885b02dc48643f196963cc432689b88407198c10180b711c62434468889908aa249a1f6c2d117690b8643c856f10f506a60d48663008b0144423804484071f9c02241a9816e29ec81f80b7121a238c0d488d0833b144466282e107da19fc0ce820287db1a041ec806482ab055431343d597d641742e990ec876b0c0c64941bf805e06fa1bdc44924710db628985bd0bc63c221a0c07b1ced0c7e0bd8254860b3fbc31542ed90ae2d3c5b482bd07690b6e2628009017a280a162c21714c9066e0cd8dff10bd09ee868803c838f12ac5b041a7867a141a0d0cac91dca2a520c5c5f10c66062a04ac095037506760c990eb0f1617ac1b64179a3261bf4181919a82b735c46ba831f186103960e7815a816f03946b4909501ca33ec05b90ff0a7201441bd866323c640fc0c581471ad213dc3df876101620b9416488e314360fd205bc0e5016e35a484a4155977205e490540b782aa02dc10882230162039467d85390cc635a40d0819d19f6062c812419d84220b24471866b0f7e1d841fa8a8314e612bc1e88c0f14950396331819d042218ec29c832f01ca28ec028888c81b326bc06c89ee833b03940aa8223033a014458991d1103e04120cec155044603947ee819d0ac2069c47480c3171202940df81c70a7218cc830814e838f01ac1c78a8b06721a648308de31d2a18620dfc8710a81069e0d08b39202209ec46885c3123106760aa822301ca3f7433181a10a2634243a282c9033a0b1483d419d9a1200cc59c89df12b903960d38c5711c611540aa81a718ae342429c85110cc618cc31d862d0a2e088c0df90ff11c638a481f8873050a13dc3df8761034220440728e59055606740da40e581ca2b220cecafb033906fe3138223111a06fc12a809f018600bc7af41a7834e01448089095034e014417682db190e404405890ff23c640fc17282c9034219943df87610ae60fd45228a8d109a47e454a41a78cc605544fb8033034e18ec3168511164a144c28b809f015e189c12a81bf8efe3b8c0da81b783ae08220d3c66302aa27dc0198535034e161478581b71672257419782e107f615040c983b5015e40a4105803d1d2a1dfc0828e6c836f27dc785888d11d21974437867f1ec22d7c01e8ee31d2a06d20d3c5350cc627dc01980b1059206843f7859d0f860cf444688e90186027c8d490a10cce1efc3b08c6507e1062e389800082ab062c2888539034e35a40c581b702aa084411180b5211a31945fc817b0afd05560df82c9034e06dc1088223016a02c40c58fdd21fe08148248d69034214940e383cf04161a048f18f0b05fe135c20c90d101e210e41bb83cb02aa45020dfc2c9034e062c6b48b1d0b0a42340d381b70422088c0c5865d209202d407e83cf016235a40d081c6836f062c0db8d091d7a02bc2c28050836f062c0db91e300a1062e0d38cfb0a72069c6b4866307aa08448248223016a062c000881f20da24820c5c1a71ad242540d383d50422412411180b521fe2c941f6818b05ca06fc340853520520d0417f41bf83160b9416481a707aa084411180b11ad2068433587bf0ec202d482481bf07e226d4592866b0f7e1d840588def060a2ff20c5c3ed034e35a40c543ed83420f5487f8663034e1f2c33587bf0ec2084411180b1059235a428987ef07da303c1f8c8e307ea0fc425783d111850fb633f87c90e5e1efc3b082c9133e21f432f88c487ab069c6b481b700a20bb417282db214e088c05a8b251486069c6b49095034e06dc02882ed05b6429c1118d690342014481f86650f7e1d8405882e50592)) (q (ReplayFast.packedGroup 6 0x448c1b881351e4d0c661ec81dc862f1db44c140658cfe0192182c68120250bc602c82da858719fc161914485c301741738152856f02d47e8429980ee01e42fb427183121e8a0fac0e7015e020c33181f5160e0d8c12e82ba83eb198c073825d015e07d4041405b898e016c7a741f5a0f6089405d81f484c718e418780f52245091640b85b681cf014429280e700aa091428a8a7a848b48bc073420d8d360b8c76140e7808a0144041866301ce09c40a38245053229bc10642458cc6020c073814700a209c4131824514dd098e028820d048b050c12282af2275091602f84c71c06381472c8b6f1d6a00f41228317007605c41ac420d828e0144138805f033e131c14a810108ea083460285a30d220ab43e982a7191a30e46b082631aed0a660288293098e328c15682ba85270d8c16b851f20a909c626380bf07150836605820d1b35039e04181470106014442380e70f7e238c48288830952487a073c66b0cce1934073426383863b72106c4c70f9e44ea0b8c33d1cf5041e222807c81f715dc52e40e79372136c22b8441131a1e744d740838a4a020c91880830cc603ec033810701ce1a7c72c410781f628540418643056e226432686670f7e1c6408385c706321b32083cfef2261039e07d80af020e146404180670dd62d340c491870cce1efc38c889910121c6450a8a01104e1ed41c482710e96039c8a840d98b8e2472041c0d90cc603ec05785250ad6278404185190bc2185c4a5867f02e10366331806701f602bc33f80d920c2041c2f08f37031206440b888bf1156083422b8e571131083650a85570e5626e20b8c5890895041e07d8a1501f640fc33388ab11321f2439782810531036633180fb015e041c06c85e11e6e16240ed86f120f503660b8903f0cce1efc06c80fb1572098c455417181f6019c2f380ae820f036407d80af020e05c410685e31572199c3df82639442220a106c0fb0fee03ec4f8892f0bc60bc20b8c5190bc21a6474c8e530c31041e07d87f701b240fc33387bf020e2ae48068882820f1494331859b01b2019c07d91f7051a1e3c3fb88bf05163a9c8d787490aa210d442c40d981f602bc0338365228a40fc33387bf0ec2098c083820d1c860b24149817111c646645858e3b01b10a4e03380fb015e390c164903f0cce1efc38c88991012019c07d80af041a20641498c810ffe13da149c0fb0b9e24ba131c0fb015e019c1b2914504c605c481f86670f7e1c6407d80af00ce0a4c40482b781f622aa149c8bf135e270428580fb015e019c1b2870b0ba617142db426381f602bc033888306ca45142e7891516923202106cb6b08d617420b8c36509720f7c67a8bbf166604d41cc805700fa1e5c75d41098a161c2a083c6991cb103ee29280fb246203ec02a80671ee6014433f856f0ad6149434d83fd1936041c3d28843207e2104170857f242903de28c84b90bba0d941b08afd0dd6064c00a80f719a617b207dc06700a203ec310864d230e20543ce86251342042426d866b0f7e1d848c241098c9a461c3ce89a1244223ec22a877681f703ec033829300a2190c33387bf0f7a1e4c3d0876b04c617045ca8e89004e04243ce82b715723d1c55c84091e22440419c410980ce0a4c07d86670f7e1e8413181710b821984343850d0b82199c3df864302124404426820d10b505c61b084b90d0216844748f5f00ba05c464383e50f9e2a2c0da834f1ff1098e33387bd0ed61efc07d806700a2098c26182e30f3a40cc058830513861b84556430580ce130c028879d246a1dcc32185d115b62ae41828f9b0b8e3c4420483890673383440a42639232019c14980fb067201442ee83611dea321a07dc067097e273c2e0869d1bee03ec25f922100a2199c3df87a1172a0b242f28153072a1e24035834f1e8e0e041318b10852712142f1829300a2019c3218667172a1efc16487f50c3e130c3ce903301623fc4221461f8b823d8c33045e38c9a2262149c48500a2019c14985e31ec6187c2e889188c3f2ae43d745e38526121402880670f3a48d4261869b07fa1e9456d8ab90bc62baa149c62b1002019c33184850cce1efc3b0862b0d0e37c434282931f060b24721861f04fa1fd2315c4850c56194c330cf471616213490b8a848ca71a0c3d7462b8cce1efc3b084850cc6019c1fe884311c6403430fc949100e44744af448580a2019c34e8f730c3e1704323862b0c42193440a8485175e2682323c2e31e4a2f648bc91551d8e0e5a315cf630c5504264d089b308aa0422315c5c113523d1a30fc0671ee624622f3c4bf15c50bc62e78f46856f130c1f5805106220ddc23e868106c20adc1788189043a1f3c0da45e58d3a37e45ec45e38b823cf22eec05d05ce300a2e8c36507b21e741718b23224604d471045c586ca18e431d8a8b044515fe52382e08aef2b3c5a58a8c8a2b162428a4067816e24340338045142906fe0df8f5e8ac3084411180c117f60f5c32f80fc80cf23440338045029d156e22d8dd080cf156c2b080670b9a00e427b82c923ba15ce8528f468ac3019c01c85730b9a13dc16888e280cb1464032452d8b9a0b4427b406780ce09cc033804511d9019e468852d0af215f402280af016e22ac44c864d0fea2474033877b1209019e53d8067117d14b6296855b89661fd2296c5cd23fe226227bc6410a5a187c5e2416f82de) (q (ReplayFast.packedGroup 6 0x14425a84bf098216646268531241e042a118ce670caa19ec0568fb308560f8c143421b843622fc1188261049e1a6430d8593123d0986306834a84633a8c7ab824f044618c47f6891e84371a648f28e4b0622086c751823084370c4412786990a0e13048f28e4b1d461d242c68311189a05e4855822282f30c440288211051627fc1e1821b02f1093e34c85070982392c0334241853220b40a5423186223022115c493221d086e19a83231b51082612c80ac8403195479a85870d2602b433c41f18c7a18bc18f41a98c5a18ec0d4824e83c731a41158c7483b7034c63e80d0836f014412e40e9817e03a413081828357182c348418381ce02ba074c183058603a428c865d0cfe2e4a074c65d0bc20f642af85190cfe43ac17880e88307039c7e1417f896e06aa0bec241154d043e145803c818311ac68240bb80ee01c410440b3832206e2056c05104ba02b432a80b30c660a2c01e80bb0cea3e342b283b703c63b3437240bb80a202cc31b822305164484785841706d613cc2d18415232502ce028825d015a02cc05d80c11ad2160c0be40c180a2097405d80ad0182043c82d8b1e821f19d439340c1816602b4111905b0176014412e867101821c0434840c180a2097433a80b30446085406a8ea3021e08c418a8cb9232a076c1678c4f12ee32a205dc05104ba02b4060867520b602ea0bec655178238943c8817f03c63e520bccc410636310a087c28b0dfa043a060c0b3015a2254028814f1d4603020b5cf5f036a02440db40c180a2097405991eb0ce202b42c188bf0d2212fc60440bb844602ce028825d015a086c06080b30cea3c2c05d80bf0caa1e0c31f8b550ef21b4a059c0c1017e3c2c10d805104ba02b432a80b30cee1a545ed86af0eea05aa059c0c1017e02ca060c05104ba02b406086750ce605e43ac820082f307c475e40c1818202b4028825d0caa14fc33b40c180a20974056821b0ce202cc32a8bfb01822f4431f817d00a2053c1fc805112dd02ce028825d015a086c059411780f62192059c5830caa22fc3ba82f2815b01440598637015a0a2c1b5817909e502ce028825d01661a4c0c187d9022d0e2619b831d1881045e7518051022e053a0edc28b03b6111c8c9411780a209740598693030612f423688bf022e3134557843f0e9201d4337838916ce159a1c4c21b01821d5c83082fa8307045c059818300a2097483482f71d4622fc62686750711060e7518183045f01440a74183917e014412e80b3022e060c33a90610711060e11788bf0166045c028906105ee060a117c05104ba22fc08b874d1e1608bc45f81170e9a0bce7858c4c845f19d4194410f821e076e60b80e101ba3072059c0b3022e0bcc028825d045e076a197c4ef023108be2cc8b8d0e021d24339869083b7014411741b383b63c840d940b3822e22fc11982f3171a1664028832f08060a2c40980b30aa1100e2cc805104ba39140a7432f971a1664185c7590e910bce7518117117e1664194423395b2241c48842019e161b4a0bac4bf194505ae626828b0dfa36cc6d38d0b176e311208bc05104ba045c2c6869302d617c418084c508e62d6a0b5c05104ba045c349816b02ea07c42c682f282eb014412e81170b1a1a4c5ad411780a209740ba81170cea353a08bc17502d6014412e82010a2642cc08b8d4f204a19c44d38e1302150806100817500a2097408b8d4f044619c41098d931ebd045e100817502d601441028d4f0e4e2e34028825d0ce242cc11186af0466045a100c1750e4e05ac028825d00663b54019821b0cde19c470187d482eb05ac028825d02ea19d433982f303e310041368df708e505d60b5805104ba14dc28981750a6a19bc338869103e2203410081bb1e6606e2100ca8116be2d5a0f8c403196105d602885370a2605ac12e8b1d0cde19c419781f102ea053a059c785016646520bac513044618f4109830b040237dc8be8174865f0cbc1778f0f044514de028816b0a6e26145c685550516337c1e18785233646548c980b31eb1155614585ef11721bf46da8ca701c231220f8c03303e114de028816b04ba14dc29fc695029d14de019805104ba15645ad81f18cde14c470841838516060a0b5c16b15d9060e18a8785233646548c983030166114c655416b82d633ec29c416b80a209740b586750a7505ae028825d02d619c429d416b8a7e3424785852500a2097429b858d0bde313445c81f1033e315c80386af0306377c6308d1d02d635320f8c5370b1a15ac68481f08a7f014412e86950a6e16346848f0b0a7e1eb462685551bee06fa2aac56b03e301440f8453f96d220ea0f8c8b91176226c396886c822f04042928051045e364c5be8723184e045c0ab81f0845f221444d822f1161147e3478119025244a228ac515077a0efc4b14515927625021fbc3f715260d1a27bcd2d075e34d21dac8bd122623bc3f9853f076913be09490d48883197c22043ed897e11ac7928647155e0fb427744db9236172c44044b79bfe16c42aa90ca895324c420c44278422109c1a344858c862ba222ac6d90561112e25c8ffe888b01dc06944438d26164c33c44418432340a05ec4c5017a411c8a34409a16a40f20eed0db03b90fb603a835f0dd90e2e32184af11990e2617b832886e30f44327862886c30fb47f94319896e0c6219ccbb30a8104d65998e7f0dd6) (ReplayFast.packedGroup 6 0xd6188801d21ca327c63a8019025602a406b80051a5601fc0708d33067a34dc01c80251a5e011c043856315de385c4318408804b0df4012401d98ea04ac00e8ea1193e008455f8cef0206006406880a90012103c042807f1a5a00d46978b05062200fc379403582563a8464f8021157e33bc08180d1001e00d4694811f006f09a469081d3009500d615186a71745007600c8ead006e31d40028d2b0032007401a8101193e0084220840f0256066410b8d3700fe34b418e8b051a5e10e40168c2b15fe021c023c1d9076e026a01bcc75000a34ac00c801d006a040464f8021081e021403f8ac1185603846998421084a34b43798d3509ee2c1469780371d5a34a409381c90e722f2c5c84037820231d464f80210cbe2e6c0e98bb31d5634a4093804a806b04ac03f9105029500760028d2b00322e6c00e82bf05822ff200ec0331d5a00d200cc07f000a34ac8dd86f3003a040463a807f000a34ac8dd8c2b0032349401b86b91e0a01bc67b401d80fe001469591bb1856349463a80470c0634dc6968049067a013465f80db193e0074136404d867a01fc026404980fe46ec0278c2a808f01fc0028d2b237630ac0238d3700920cf4027cd33053a03840958c9f029643fc1a8404980fe001469591bb1856012414e804d825601440a5404980fe099469a83a5000a34ac8dd8c2b1a4a31d43798019010a00dc3f186bd0d7e1c4437b83c900920f32023c07f000a34ac8dd8c2b1a4a31d4042856b008e0cdc6e387e314621af435f86170e221bdc02682651a6a0e948d183c9009313c4024814f052a07ca026c56b053a1d5409588bd0f2e0152023c3110ad6349463a807f1856006401b834b0d7e099437b84f7234613c40a6811b025a038c0e18d28808702147a9804c804b006401b86b91e0a021402681ef020213c40a6400580fe0014188832b008630aa002cc75000a00946158047033e26c418986c4808f3ab469480a90706021403f804f02021e0436086c90e621bdc1e485f9040e011c0de81d303b21ce43638d211a72048c08f8d350b4e32fc6778d2f014e46e2027c0a918560e0c042807f062a1d3c1e484f10bf22872012c0051a4a31d401283830d8a0b3a012c3131855001663a8383004a00ec0048cf7028634dc295818d1a4a013c8a086c5000a43d20c6cd2d0706009415a849105aa021c399870d1d6634d43cd841b081e3cb465f414380fe010c1a18d33078e34b2054c3a7074a34e43868d34807701fc01d404b832a46dc0cf8d390096074477e40a38c7618c42008cb0811f09a4690407f831a01fc0d7863b0c6201d40388b9b012630ac6ab8bad053901fe049840f00fe34ac6988c2b1a5a007e00f82b50b5901fe698807f074634b203fc07f011e34cc2128cbf067e06bc03880731856036c64f80a300661004061814304220a22047c07f086a06bc318863d085e06bc318863d048602a43dd407f80ea01cc694808f18ea024c5cf8c2b1a4a070c0e28d3300fe047c0ed8cee803b0ddc00e41db81c226f464f407f9856006416f807f1d810716694807500e62e7c69281c3011e31d40498c2b00320b7c03f8425197e048c76041af835e023c63a41af835e01d40c68073173e024c698801d1a5906be0c68d3106ee0df41c18d2f1a560af48929139012630ac0d78d33053a038464f8033038a027c18741c580e200cc04f81da835f024c0478c751a6234b40c6807500e62e7c0d7801d9a4a33dc00e8f6f009d06be6968d31066a0ddc0c6808f18ea34c41be8d2f070634ac15e822b19de44941d8807500e634b45cf8d2507462eb45cd8423084a18fc65f85af023a360c69c418d85ca34b4038807300ea34c469a8fcf18ea024c6158019012e349416f831b1a5e0c7c1e0818d1a7207140f681af1a490c7e038807300ea3f3c63a80971a4a06bc038807300ea34c47e78c75012630ac3a383350d890c6e69880971a4a01c403980751f9e31d40498c2b074a0b7c15c837d035e2d8c36286c11dde1cc487b84cd06a90b9669a8d2d011e31d4049831b05ca34ba18dc0931856006418d8d31074a0b7c0f7818d812e34940498d3100ea0ddc1c1831f1a56348415e836f0b42063438483358d76007218fc37707063ea415e8d2a863734e418d80971a490c6e69882df1e861d6c35d8093003b30ac00e8cf6862b1d6c189c6bb1b8d0bce0708c9e85cb30ac00c8d31074a0b7c1be81ee835f06bc67b42df862234c43798d2d06262e34695418d831a33da167c04f19ed094e67d8f7a81eb1a4c5f440f184b62fcc02840ef87ca352400a40ed81ea0f9c89140e58caa19da01ad0b704a5008e31985350cfe03bc7a682c30d0218cc1bb819f0a720b9416f88ad2266106424380ed03760f2c74a80231f5e00d42a585d902420392076c67f1e9a121c3408377033e03c402b81b1007a151c2a584d70742022c0e080ed0bb21e3427985d705721b0c0908b5c81db174c2ff90770c3203b447b40ef8c661a0433f81b90a7206d407880ee85870b3c33f82c3098e0c047dc42cf85860b3c02f84c71f720c042c691111d6a435c01e837517fe384a167cd4f059e164402842cf9f720b0e67d853905ca0144812405380a6459214ccca3217e1a42143cdbd00a109866d089d919ad093e4ff81f5197108c66bc8d71082235da085cea3117e1d2410d86950a0e08c445f85ef1d46))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c02980b301e500a60148095007d074616c882283530a940d440a1a186003e066865f220e003c2328011a1fe053a007c011001e02e461b400f801201041f180cd0432004432f800f075611040628f9f2379003e066865f220e0044007922b1c7e43fc12c87b30012010405083e3019a197c7c88e1f1d16074401182fe83a337dc27f8f86808f161402341c9938e2aca0e3c59116b507161f18a4c835f01ac0dd419d91e224145c088e28333078479082b0828327fc0ad4055816e1fec0ce8c65246a066402a81af06f611240a080bf1e2106be2e08572833b1124556419998ca47c42248199109e129c54d419986f6112421a8199109e12c4538419996d6019a049c06b012646ec0a940e184ea03820cbc27323b50636321876e831716446a7418789ae008c102417f8b9a12bc168848f044503d632080f482f300e4333417587b239d4176401b86ca006c599415191a212cc3fa814d88da1c9a0a5c05104b6164c5f8414388a23e0a0a0c46b23d504f61888232822b129408a409b896a026a097c51d2451047608e913c825717ac8e0412785de0672091c6450d99048628989ec823f0f8421741158b863f9a089c46109bd043633c82591ce2428c05641038ad60e2a011c68b004503d61e081c681cb172435987050dfe3514166850907a901a6349858700d102a6054800081c7320c5e383790e3903862e586ce80df0b8c3ce806f1d8e306a06fd13b127a06ea06ec58317b5036e5fd87ba8157097445a40a98a2643a2053c84700cd028e87f80e68043164401040918b060392047c6990436184a018c0311ef6163434c8b5b214611c43168679222a02b2018c08f01220aa404b869913ee3ab459b818b241e052c7fa812f0062140c1358023053100c601886991c96479483681be8123023c04b8699012227dc10e8e2917c62b447ed879f0c6e028c3f8409197c6163c028408f9092014434c86191fba21240188001048100c634c81750152029c5ac809110921a645ee808f0a2614d405b853900620bd47ed8477076902a604880a70a2614e401881ba814f0244424804101222124054858d014e02dc51940a7815216340488849011e029c6ce8ae2814f1a6465180910d32186425e84b5098202444248c4d0c02315405382f88153024414640a783760c9a04dc4dd0931024604880998b1a00ea048c0910a2614cc8fb8b370c01024659a860d1639023e33f85f1011e144c05b85390e26014404c828b13fe024422f825d2156065c650409181220266289871300a214e4047867f0422197c14f40918a2614e4389808f016e14d433f91e9230602441b6906d02fe22b40bc88bc8123144c389805120f6023e2c690a2810f0bbc171859a80ff0244723406f88d62dac1f6404f8aa20e246d4832518850136871808b0535012e61a8c3c809322240014047804200ee05b891e806f1dfc12a4035800643e451a40259e5635ea010c4690cae1c5c883809f236500761dc8ec48037491427340198b0e03d2002c5b31bfd000e6988003000a01ac615400580320014001807f0036053428184bf1a660414179401b803200140018b9b025a04ac00e8cbf029e036c0c387db193d006603f80050032007400d814a803b000c035812b197e000c5cd8c2b053a036c2828c9f1bee072a00dcb9b00fe001400c81411de10066001806b1a5a01fc002814d025632fc0978d35083604b4694811b1c66053c57d83a300062e6c61586f30112036c64f81cb1d8e1f6c1bb901d1a4a25b40e18d391de617d477791be800b34b41d1800300fe04440868115193e33bc0028c2b0de6036c070801b197e34cc095801902a2007409581211a6a3e0421280ab03ba139a00ecc2b17360a9c3e98d291a4a070c8d640198006044464f80051856038469981151736099a002c06b000700146958003006a30ac14e8cbf01b6327c20080df003a04a4677809d025a34a40978d35003202a408d807918ea021469686f30836008469782bd004a0cf461b909d142e14c45d48bab04d234842d98d391f7e07445158ed7143228442a48545045211fc2418628804b31d400e812919de04bc69a8d2d006a1bcc0018cbf0836008469780051a5630ac14e80db193e10040968d29003202145cd8d37004a00dc089813d04d21ee47998d20806f34a467787ad236e023a01ac0051a5601fc8dd402186fa0ea200ec003197e00640028d2b18ea01fc00e80211a660a7406e8c2b193e2b047858d37062200d45c28d28806b34b420a80a9010a048c01a8d350e1a34e404391b11dde0c3201acd2d010a13d401291af1a5e0df470740259a72021c2fe8202804300146958019000632fc03f8b9b067e30ac06d8c9f0042052c86a811304cd00860028d2b000632fc19f8c2b01b6327c20080330042051c3cf402180320abc0018cbf00fe0014695833f1856036c64f8b9b170e053200ecead0495000e00c80051a5631d4042807f173604ac00e90e501ae034c86d8c9f001e026467780210152040c01d8c2b01c200d46998025008e11dc23c84bd0a0234d400181211a5e012412380371a51012612682a30232052a023c12b01a6004400480d70cda102486488630a62458c17e40258032007401d8c2b006a1bcc63a812b0152035c03f8d370072009469780471a72021c2b185fd1452289c32c8b76807704ac06980090075) (ReplayFast.packedGroup 6 0x1043e4872f0e3207d401689451fc2266a02cc1f51182016400788be80b301043db8273093501063db800f03ea060c0738663139a010402c89d1130227242e6898b0c9a15f41de8c811cb6278c3df87c50e7a03941c2920113c901660fa80e713ba01365a5857d117d010600780e70cc627343db81f513ae264c54289cb0b9a15f47c1400f8082016400781f501ce2774073804d13d1003e073800f0082228202cc05901050106041804100b3039c33180aa8083003c0fa804100b20c5c4618ea50f7e1d840fa87b70c8209cc36685291c76230202cc5790ade1edc32085cd00b201345428cbb0f7e09cc366405991a617343db81830cc6190416882730d122f8438f882f089a10dc6f48b41153d01363258ba108762cba020c00f04e61edc0fa8641230e199c3df8761011a0c5c6e8899b148a292c71d83d10a4d003e0c18041001e0134031805907e202544dc89a109c2271204ac2730a4a48c432687b7011b17347a34063805a3f647eb87bf0f920b4438c872f12a23f844d04059809a07d42928a7b01f5013647a8082801f01042e680e7010600b4026800f238e232c1648c8112550136020818301ce27e44f48b4b0ade15e44fe83f11401010607381f513ba020c47a803f030616840fa802d0f6e010481f899b148a29742268fd90f7e1ef43e387c90e2a1cd4397871904e60a041168de9031a01340b782968083060c1f881f5026609cc0c183f10f6e07d491791ff133500fe0fa8a52805b00b402081f5007e02fc774402d805a1fd2020c0670a4a0104482805914ba12ac0318087a43e1efa031ce0708b6250c3354059807e03a4482803f033e149491880590f7e2344924848480b319ac21a8e652469010601f9227204500fe0cf92490cc6028c0cf8059030607d401f8041123a41ec318855e80b300e43db85cf11c624142268dd0808315e42e78fc5120a03d4468403f81ce07d401f903f0f6e173c2928062807f149413c803f0ade16fa01fc52513ea278c4ed88a7169500b608080830b9e09f401c802d0ab62412016c4ad120900a60148041000e0f5c7858351007e100480b8bd500b200b42ca906480b3003c0a7403f801e47740a7402d800e043c8c14029801e1ba40a7400f800e0f5c2628029017e1ba4007865b005a40b46eb8432805b0104028400f80821aac00381b7017e01041eb8fcd228e0cfc355800f000200b2007c0bf07ae0104043803f1f9a451c19f86ab018a003c1988058810f02fc01484c50dd21aac003825d205a375c754821e807f00a426280bf0232017c02083d71f9a02f48a3833f0dd21aac003867f1946048401f825d010e1a7c62985b7117e182c0b1403f87ae02fc8a38041098a328c33f8fcd067e1aac00782ad005b16742764029817e01040288007157e0104014803f000e02bc262906b04ba1ba414589ff179e021c016805f065e06ea043c4c520d61ba402089890fb100b6003828b098a41ac12e83d7228e010417d802d066500fe262906b015e0974374800d1eea04a47168291028222fa014c4c520d6001c12e83d7228e1ba40208ca30d3e02a4043803f001a0af481d860b117e00a40b1403f87ae451c020803f05f5021e262906b0dd2328c34f80a9000e0974020805f0a3e3dd40948291049e014e0ad88be8083014c17582d918ba23d402982eb05b21e7491589df11ea014c17584610f3a001c1eb808d010e45b408280711d4201040038a0f1c1623d43ce806700a60ba416484611be63ce457381b522860d9c1388af2810f02340038a0f17f623d402982e908c21e741eb817504260b2481481b300ce1eec316865702ce097457781891626165c8a185ef06ce2bcc69f87a306a5014e791868f08c2001c1eb8053010e025432b8b1917762fec05d80d100810256003808704ba0236230845d0439021e02980070226208c2308df303fa07ec3e185971db20d32029d1c70f3a11840dd808d068d010612e8657085d007600985210326014a007c69b0fb1001e00388f5000e007487f84610f3a08442b083d7010e10148a582d90f9602540078040812b197c34081bf0a8240a40c7803d04be08e421940418ac21e7402082110cbe0f5c0798c6c810f001c00e879d0ac2197c1eb868d01290076230879d008208442b0865f07ae1b2c0e8882301963f3434682eb0142484c07940078422088c10886e70cbe0f5c003801d010e05849154087810e197c1088255000e31b4128801d07ae10bc50283ff02760a849158bb31ece06d200ec211000e31b4043817323ba197c08f83ff003a094412a82a1206a053a00ec007042231b428d80130c4d001e043802902e6477402090710ac2089c207841909d2105c013801d00260acc7af8f290702032404e86d7000e055c0ac84871eb6135200ec6810d160f5c0e581d31c4e00f400e8e950c3205b20e9c65f1409072e062865f08661a04319865f1c4e00f411b8f150ad105ce32f83d7080210ba007c3d718da12347da800e810f010483882110ac2197c1eb80cd02e61004019802903961d5c24682fb010e41920e5c68103960af487d4095812a06fa0e5c0c51d2600f20b9d03523ba08ba020c21104460844020877118d9010634691810c66331410881730046010411181cb02ed05ce01186810ac24342079c523012b002c19c4059943e16540b940538b7232742de403f80b2)) (q (ReplayFast.packedGroup 6 0x3ee76387e081f318f485b802f1dcd01be731806e81a747d406983dd081501163318ed9008a27da05bc5170ccd01b605b8663117e0144486857d003a01b42cf81f501f20bdc07d825d1b0903ee1b088be81f324340288fc3010503d62e388e481e719344c340e58caa1a5408640e38aea22fa06ec459117d02b600280ac81a344ec2638ca305760aac81240cb877e22fa064c67f1dd62f7c0c981bb07222ef2037c06f018102f60ab87cd174d02d61d38042807f051c02f87a905762c1c584807b00f244ec08b86ad00be1a04345867f007e05c41ad40ab8a1a038a054c1c31ef9026e7248dfd1da102662608ca2811b2f0c71d407d80fa1634371404f809e22fa03ec0dd011a01f42c68feb163a1ec2046c58d0d26186a03ec0990a6a1a4c04c85130a22023404d82530a7601f40dc409b8d260264289808d0c66026429d8691072606e203fc1ff22d101f603f86a880db00140c1867f000a17c40414047800e1efc32086cc800f001c8528178800f01f400386e9000a02fc3ce8066800f01f4003806d0136011c026409b8072116c335406d807219ac0bc864900d901f601c90950cd501b622d8ace808f011c002404d959a00c60168966804724747e28882800b22fc000c005004600043e58259006201342f8906101550136740832880770ebc02640318f960964028904a804703e40008a24800b00140008ea3189900163e582590002014423c847b0642053a000c02304220144000865d006214443e58259047208ec712803b0ad2160410587571dd23c3c1fd8cb10586486c67982c5033600140ef812b028a01f4067813101362a4a018c0010cba2e340118211006203147358033013e1dd41fd848c8063008c00082110cba08e411d803b0eae01b41088023000200c458f865d047208ec01d80a91c7208ba054c559044501b661b8222807718cc8a78fe5007900c6108821d0002008c11d806d058203444a78ee8800341c41088223000200c42cc8b8d027a0d6401182110076092411d87571b1e30ec4a780ca807700040188599171a008c01d823902c500ee011809f000200c42cc813d171a084401d8d8f18761d4c19180cf01923e2a01dc023000200c42cc8b8d027a0d64108823f0eae253c3a4403180022e34018803b04b2058a018d0710b39000605480bd0b1a00c4000822e81533ba40198b8d0046084488a80a90bd20d6405a80bf0f2a0bdc32f823f125902d65c69115061602a60188138804701443e582590152008c2cd859d006200040a7402381521f2c12c821100a2197405a89f701ca45840bd8553004616040798f6118a600f2079c75701e5008e01982110b3e257441e8023216232cc4ad40e584b201444fb80330cba084411b80e50b3e0d04288856903ca17cc33f84d1024e1d5c6798e1081cb160407285690c1a1f440dd40e58c66147416080f2816b197405487cb04220144774803301ca2c7c05a80f513ce08145e885810c1a1e542b48237229d03d677487cb0152039405a8211163e00cc32e856b04b22e3402880f50eae1dd410580b71fba188c679885f03e2174c13f81e9123a22a426d860681eb084431a84a901ea4582072c0330cba09645c6805101ca03ec3a690ab018602dc2888fdd216207a40c340fb8066197410880b907f603d412a84a9091903d632e821102f637f42a9843903d618fa072c0330cba084402889e7040a1604306874d01720fec5e8848d0ad23afc8a740a9971a0844054865d025e03941ac8757044600cc915877881e748ac3ba40e581521f2c12c8b8d00a203945ed89f70616096402889f700662f6c097865d04222c7c27187830f2a0bdc21c806d007a3afc06f40e5815219743e58259171a084402880e5163e41244fb87790f060af43ab806d007a3afc25440e581521f2c12c8ee901ca2f6c51140e581522e347ee830a815308440688eb901a21f2c12c8b8d04221e4423d80a906b2088c12c84770cbe11ec01985a9086613fc6fb90c081a32e343a440cb8646366a064c40108ed02a601c80a915dd02f6838859a8157019c48f40a98aea17a4018891c813b27ec40589e8804719fc011827a812b1a9c3ee408da18a3eb47e081f70c2901ce3c4818c80c701cc03a813e80b305ec0c98e188093096c0788048809b01341d983a51b9d01366e583a71ba901066cf85431b1900fe73d8b071e96184a014c4710d2a164c506808e803b003c01f88bf0afa00742558457077a37d4335401d8a4a003c33180e703060164020808303ea00a400e8b97117e15f401f85cd0592320481586670f7e1f2438c872f009a27d47f089b680b300fc2e6802d01ce020c020800f03ea016449289330c9a15f4166866719021f144b086b301d2258c28a90410c11016601f802d01ce003c255805912460cb424d40598c9a24d42be84570cce1f1c39a8dda807f00b40fa8945001e22fc041818303ea0104073801d098a14943318029001e00fc23c914a807f020c331800f0082039c0fa85250052060c00e8b97007e115c3be912d08720c3c2db85bd0ba6062402c810913ba013472b8998809b010404184c50306328c0738663009901664e98e57132100761ee83d907b600741788014809b03a434f404183ea010452981f500822a1400784d30f6e173445f857d028501060078059009a003c0fa8a0900b215f4226866b0f7e) (q (ReplayFast.packedGroup 6 0x2ef40588181019a2f3412a89e91e263f7a013c68f07e2197c33f90610192186431c8521061e39e40668e5d0865008e01b867f20c2002c758400f806e002400081f5001e0b5c173800b0036131c02f867f0d22321c679860f21d5006e05080c3190d003e01b82d705ce000433f800920c2002c0fa9199001e12e41b283fd004603bc07b801a801f00dc00481f50592001c3df876111f63b9433f906100162a143e38735223229c2004c67f006e002c00081f5000e1efc3c980390a4a198c0048597001e009c0168031009a064403082c900da0d7c1b2838d0d221a7c039813f00dd01ce5358f550ecd01be47d8037001607d400387bf0ec23b9478987891f360682036c001006e002c0fa8211000e1efc3b08793007216dc31c85091e3620dc11180d115160682030c5250b2e00ae005802a809b14942cb800b0b760134015c02b00b70d240358152809b0e3c0dc4031a24e06d489391a5035e002c29285970ec2284c2d9807907722c1c1a4908b08960b2421a88fb1dca3c4c039891c805b002c16b802d005711d41a240278cfe002c142825711a9003e0008037001607d4149802721fe003a013c0d111d1003e0fa8001006e0a4c004800f002a033432f82110c4e0954096806e801f19fc108805d05ce088c31381bb037202cc01580bb051e25cc0574009800219fc01b800b03ea084400387c90e5e1efc3b0865d0a3204ac31f8059004e003c004800d21fe412402e82e105ce0fa411187cb03761edc01581e70176109c0368a6113d23c4c14d400f800207d4108865d0a3219fc31f8059029243fc00780010a3200dc016866321fe002c108865d0cfe18fc02c8027168500b625f83632459003e33f80010cc6486c01b81f50422197428c863f00b2009c273800b08ea003a013c5dd1079006e25c867f075a0f948918b33026a006c57b8e690c5a01ec8de82548047064c8e640018146009c00387c90e5e0004455924900460a6a013c0870003000401884f1005a220a000c027009a000406992490c82016c3db890f0d99016e013804d017e49240308b3711f602e44a84027809a000405f80d30f26492401b8311004e084401c80a911a1009e01685cf0072418459b88fb004e301c05c88dc804f0ddc01684f10b9e00e42fc82c902a601ac2a584f307460ad41e2875b1dde1cdc1848b83004e02e4169404d818203a400080bf0072034c3c9852512d201d4026805b059220e447d407580ea00b202dc0bf000e1f04924864121c22512026cc0712e1000684c8001017e034c9248211163e00b429286410135000684c802d125e149492480bf213200b402683770cfe034c3b080e1000223ec01b8211163e016c84787b712a2098c3e58a610445000600387c90e5e1f1c39a80390bf2128422d84fd196a0a6c27c8283099e0002070c62f0c5a197c09a89571c8223ea04dc82b01361b32069c7bf000e02fe0c19099003902a60bf88e280eb01d401b408785164334102866304ba008c6ae40618b82173c2e3897b09822b8c4bc4031806200dc05f87f50106001c3df808700c2263c51040618106018405484b112a102a600387bf2492149432086cd0b8225444158979169a255c4198e42810f27a4258892f010e001a030c0610106001c3df92490f1240344034061915623ec25380370106001c3df87730f8249242928a2100c2011c415897b12a203ac25f869907a62c34245834f09961f5c0d3878e8003000405440c1801600da05fc00b00cd02e62518046815f109c7688bfc80eb11ac393407180e2089c05780751051026e4a284af12a101d63db864d01da20245a6871b0f82199c72d856b166229a2038c22703ea20a2037cf67165606d2036c43510622f52032c2cb117d0186321826e80030c440004037800a01b2007c00f123e002c2ae400fa0e2149400780371eca053a01bc28b04ba093c6bb8ca124221ad2007c28b2242053c7b2825d049e3d5c227400b801611bc6f9800f1eca2dc405f814e801f002c5b880bf08de37cc8e284c30f3a139c8378695087d002e005806f123e003c032803711f60b8c261879d230e2ce454e885300c2396c3df8773072a0d3c2448aa680df0b8c5ec863d0c6a002c142907a80cb002c5b68b8f09860b8c05f840b07ba0f3c206843500161e7401b88fb09ce0184032820d1406017c0378ad7094207245598af515ce1b444be841d0c861c94070406f801e318c3e3873516a22b32032c28b00c9018603081a280cb09741278d7880c3003c0be403796d621441ae846b05c62d1c3ce89bd215e1be2005c00b0fc201ac171834708d639ec008400b80161f84171806f168e1e744238f1d1a020c62005c00b006e1f84428837500ea0eec4238e7c806f03ec16e400b8fc201ac04d8061220a1f84035800b0136018417184c30cfe00bc0328a390b723c248af80a5013e06a401b40658fc200bc035809b05c6130c1ca83630f3a0fdc1a4806500e1026e3ce8b7107ee3032030c00b05c6130c1ca87e100d60184773802f0692026c05c8a3881370d8c1718ee7005e019417184c300e319fc68481ab0b2d01863f0806b0f3a0fdc00586390b721f8403584c305c619fc0608ca30d3e06ac1a4400b81f64414423800a806f3bfc24a400b89860b8c20583dd072a1f841b180f90f3a002c0ca84450135002e317800b02ba018403880d3006d) (ReplayFast.packedGroup 6 0x1f6c31e90190046000402780570092073434b828700a237cc90880f104fe0ac401786d9044a11bc3cf80171c664074218819f0236066401b803d02ae078c0fc8b3d02d2021401d8eae807b015c44c40378002013c143827f203a01446f98697005e01844868057242203c4371856b033211bc3db8435176200dc2858890806f247413b890d073a14bc47987990e6a462c46840278002013c34b827f05620a1c017806722ea457401b8e09004d00de000804f0d2e09fc01e806700a237cc237802f00da00dc348406d8002013c0288df30d2e09fc01e82b1044a1f6c371833d072d019e000804f00a237cc15d821d0c62187419e8bf080c3013c4108050809f015c86640338b4a2452002c0010d2a399c2388004805f000434a802f08e22cea017c051000a43340008be5000a3304000804f00a20014751828b00661a5407286550cf611b42c38333217601843d6879f005e06ec037406180023a8c06290b2809f00040288ea3018a42cc3d3403380020014028828b1d462f94019846d00ce113c0028051219900ce0028051219a00040288ea3018a00141458be5009e42cc019404f8442085406a83328067000403680511d460314002828b083e140c0279059006638a4030406f8f4e0a2c7fa819517a6220a036c0010d2a2cea035c38711e1019e031912120ae101a031c4c5097a00046f9814e80c30c042cc405f973a017603b8e60808b00fc071804480b7153c8b340598002118c32b805707ae036a02bd0710001007600a801d002611945e4802a80ab01f4486404d81c62472023c311060d011619d88be8087114c45f403f860622fa01cc57b117d00de23e84c8806311f4275402d88fa03fa015c49711f5009e24e88fa80470d9447d401d89b223ea00dc4bb11f5005625a88fa80270f7c47d40118ada02aa007c2cd117d00361de88be8003000448f40098996023a003c571117d000621680090002029c01b4001800e060c00e80830cfe17c4917800d0012001c073889d001a001c0008009133619347db8666801b001c0738663001e12bc006852d04e603cc33387bf05a212bc2e68d1307e5003e00380830306007433f85f1245e001c07389e904e617340418641016e1efc3e086cd21c223ec03889a0801b020c0c1801d0cfe17c49174007a1fe003c00680070f7e00243208133002209cc68686cc8023003c01c80091f2e2772007c009148a003c87f827313d1003e108800f2092003400480f5000e1efc3d087930f8200e432090e10d9a23ec0088a0b1522301c1bf8b11162a06241b482c5060900460078001000e1efc0068485150a051c32087c121c223ec1089049002214f47eb82c909c6055418784d1058d004600780070c821f0487088fb151a1a0410880012092138c182805909f5003e0048066801b00dc000800900ce028c00387bf0ec21f0401c86410422088c82484e3016200343db800f02fe462480483ef07ea0f3c2928a4b013a197c13980fd23aa1ada007c0090422000411180390146003400387bf13d22a1413984851489003603385f1166e1a6400683590b12003c6f185470bbe479a007c09906e6004c0888f60801b018c022400983ea000401b8009001a004c005821104460adc20f400983ea002401b800b0422000400387bf0f421d843c980390a4a198c00785c10a1a301c164839b044623a40588f5f00ba0054052809f0022006c54588fb004606247a68ee30b56458401e836915f201545e640238422088c04f8f5f00d643fc00581b502d648240ea803d22c2165c57c834d00b611d200dc2110446027c2e0850d0736002c4748f5f21fe14941a78b11031206d40b59209022e075486791610b2e2be4015401183ea08440008039000e1efc3c9800f04461e842e0850d180e0b241cd8037001623a40048f5f00ba0054035805721fe198c008834f07222c440c481b503ee268c72c8b372292041c30884e5115d00463eb87b7142a011a007c663000207d401c80070f7e1d8401b8009001e002c320801100362cdc910882500461a0c6a14023904a1f043df8525004e1ada00dc037002212fc000800b0cc607d401c80070f7e1d84004800f0046017400d839506ea43fc907401b91f6001c3df87610592006c02a8ee5152100463318009000200dc0fa8039000e1efc3b0800f0021009e0c68af08047002400080370016198c0fa8039000e1efc3b0800f11d23d7a007c2bb04ae003c01f8b372049003e12b82112092017c84d913b1c7a003c34081771f564352007c00f2136017c7af81651e9a131c86f8211044602c489d810100160c4411383772436431c2fc8399004e008c1cf8375181e0672013cc9718b630a478c4023804630a40214023991e304c63c81cd011202f2007d13b00be131c080831106ee106490d90c70f7217e46398d1f1a2e30a405a40098046003c00480370016000433f90610cc611d40fa8211044601fc76c8346804700dc004800f1c8623ec0008e7b0cfe418400581f5000e1f2439787bf0ec2198c1f890ff00460d7c016802713d2203c6898bcc805b002c32f82110cfe088c06f81b50b6a42c2013c65f0422079c0fb86db019e009c13f887704a9009e13982968047000401b81f50012003c87f83f10cbe390c47d8e7b0016084400387c90e5e1efc3b08395072e0174011802703ce07dc0d8822311d2)))) (q (q (ReplayFast.packedGroup 5 0x42cc8cb40298002414c01480d9121900960008f5706d62d4a00cc0010b82171c48c80191239008e2e380390c09007e000801308de176c2c98063100626ac6a8401b80021a5400180ad08e2071a00cc67f0601005e00382348027000412d80038f96004c001828b000203c448a40138026000c48a40138002004c00b858b0036006448e8d7b01e242ec6ae86031ae9000e0018013804e005c75180528007000400d853d030a000c00b801f050e06b40098e5f16ca43ba009c001003e0a1c145853d003e004c00d81850055004e0008bbb0d1606b423482870cae103c00d81850006005c89385f500f21a9c1db8d751aee35cc6bc8d5d1f4a10a427a808b03820714009823d005a33c200fc0010a7a006c00b801f004a37cc33e80230bea1a9c1dc82308047009400f80011be6006c29e81850006005c01790ef026e02540114025803e006c29e8185005e0094660802b006a0d0c19e804b14da006c29e8185000638dc13083b3039e15346678d891afe049404486dc8057000c00b90ee804b007c00d853d030a005c01580250bea01e41dc80d721e635e2012c025000100ae01b801b0a7a00ea00fc01b0a7a061400f802b006200dc01dcedb0be900de0009171088500c60008017006200962c98024806314f400b85f50bde0e7c1db85a11aea35cc6b8802505720cf40238d6f0e761d0c1ab402b8002006c00b802f1be619f42fa8aa50d4e0ee46bc8db91aed007e000801b0a7a06140018017006a164c877802b06860cf4025801721de007c6c88d891d5a12046af401f8a9a361c00f8d98805700046f9812d0521008e0018d8b1c6e104c51f401b8002006c01381e502be075c011828701e2484448a803500020a1c2c9891d13aa22dc01e402780a20a2a00dc001002e00bc013805d1af201dc06b8ccb024a00ac0de80230d2e115400d82b1020230c40ec8d7d0766418c08889bd191233c404086a5023900ae015802f004e01aa015c001113201dc03d802f00623dd41439211116e3352013c001050e008e0178f74803700046f98e230dc5005e000802f04fe013c34b828701e20ac404b8057004e0d3c02f80170036008c01581d9009238dc01b402b800200bc027828701e21a5c13f8057004e0d3c158809700be005c00d8037004600ac0244037955606944db402b9c6e010430683b70be9008e55b89b880370004017804f050e1a5c13f82b1012e009c02f801700ae4844078819900d62cf200bc0170036087431e802b137a089200bc001009e1a5c13f82b1012e00bc57d8017040e0874318814a802f0004027869704fe0ac401780511be6457471985fb004e11bc112821d083e) (ReplayFast.packedGroup 4 0x42004c001000a226473889150ca2009400a890d1232143400388d1095e0b4400b88f107a210f406391ed145e02343af856b123a1dac004841c802f00047388005214606b400e856b0066206a00ac001002a008400d401580020094468807d123a1a540038091122a032c026801511c6016425e88f10c9e00fc00b867f16a5008e000802502a1005e48e89190b4a143c02d401580021a540038091122a01f4026891d004a234406580171232143c2ea8014802f0004009802511a201942578645000e01f448e80cb0b9219fc00b834f070a1c848598a150d9d005e00085130d2a024403e8b35048a042a003c001004a234421a846708e211b447888e3095e01948f687650dfe1c0c38286b3000e005c486807d0a26247406580452256245200bc00100ca12bc2e68017122a01a448e80cb00460e142e9834f15f9001e000846711e211b447183d108e210d401288d1123200a44868cd9000e00e448a8201123900a6000802511a2246423688e3095e119c478847100ca47b43b287050d2a01f448e80cb022a00562fd80150d210096009800111560014005802511c600a4322809305164334139836b0eba42cc7bc40258016238c25f80010026001486680030412119c01380250055002e000800300b2002c104402b80023a8c02185a3194a)) (q (ReplayFast.packedGroup 3 0x1edc00c8196800f004c4558005120a12ac02b88990c8617340cb4005802600944688015121a173432188ab0012001400b800711c6008c866875c800f00040048017004a001400a890d000e23441f582d10022003c21e8e7111e2245408190a2802f0004009869501322852008c013000200544868025000e001447188d105a2003c73889150a1612bc44c88ab041e3e4c1b8891d035a23c2007c013004e010c17b90cd1b4d00260008013002a2434003802511a2000c0028009001e08240138059219a238c17b80431b4d00260008013123200944688015121a17343218e71122a00244718023029a007c50a891d0066) (q (ReplayFast.packedGroup 2 0xc26288e30c8a127c4558057032e2262001c013000222ac0028007121a01f448e8003110609e46dd85cb0e5200246b488e30f6e048a001c007121a000c004c013000a053a001c0010026015c0018005120a0b0c0c58d4f11a2037400680270cea43346d74007802622ac00280571132190c00388d10016) (ReplayFast.packedGroup 0 0x240008003098e234400285c90b9a015448e40058026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31355 : (runProg 6 (evenMask 217) (s31355,get4 s31355 0) p31355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h118 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s31355 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4933,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1228,(R (R Z5651 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2177,Z6668,Z2177,Z2177⟩,Z2890⟩,⟨⟨(R u7 Z335 7),(R (R Z5071 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u29 Z1554 29),Z5771,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2304,Z6983,Z2304,Z2304⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z652,(R (R Z5175 u20 20) u84 84),Z652,Z652⟩,⟨Z1764,Z5960,Z1764,Z1764⟩,⟨(R u80 Z2487 80),(R Z7513 u82 82),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3500⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5433,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1931,Z6284,Z1931,Z1931⟩,⟨Z2693,(R (R Z7743 u28 28) u104 104),Z2693,Z2693⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4985,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5695,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2219,(R Z6757 u99 99),Z2219,Z2219⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5118 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,Z5799,Z1639,Z1639⟩,⟨(R u62 Z2351 62),(R Z7128 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3318⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z6028,Z1826,Z1826⟩,⟨(R u121 Z2551 121),(R Z7568 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨Z1077,(R (R Z5472 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z6424 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,(R Z7767 u28 28),Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5013,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1378,Z5714,Z1378,Z1378⟩,⟨Z2248,(R Z6849 u99 99),Z2248,Z2248⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u90 Z486 90),(R (R Z5138 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1695 65),Z5829,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),Z7223,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3372⟩,⟨⟨(R u80 Z794 80),Z5265,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1860,Z6128,Z1860,Z1860⟩,⟨Z2620,(R Z7614 u99 99),Z2620,Z2620⟩,Z3649⟩,⟨⟨(R u7 Z1135 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6492,Z2044,Z2044⟩,⟨(R u62 Z2777 62),(R Z7810 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3860⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5041 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u29 Z1450 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨Z2270,Z6880,Z2270,Z2270⟩,(R Z3069 u127 127)⟩,⟨⟨(R u12 Z561 12),(R (R Z5155 u20 20) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1746,(R (R Z5859 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2434,Z7268,Z2434,Z2434⟩,Z3437⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6212,Z1902,Z1902⟩,⟨Z2661,(R Z7693 u28 28),Z2661,Z2661⟩,Z3708⟩,⟨⟨(R u71 Z1172 71),Z5611,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2852,Z7849,Z2852,Z2852⟩,(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4955,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1233 u84 84),(R (R Z5662 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2186 u122 122),(R Z6688 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z5092 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1600 u93 93),(R (R Z5778 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2316 u61 61),(R Z6992 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z678 u16 16),(R (R Z5180 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R Z1788 u3 3),Z5980,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2507,(R (R Z7527 u28 28) u82 82),Z2507,Z2507⟩,Z3521⟩,⟨⟨Z1023,Z5445,Z1023,Z1023⟩,⟨Z1949,(R Z6356 u82 82),Z1949,Z1949⟩,⟨Z2698,(R (R (R Z7749 u28 28) u99 99) u104 104),Z2698,Z2698⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4991,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1353,Z5700,Z1353,Z1353⟩,⟨(R Z2236 u99 99),(R Z6804 u82 82),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u65 Z427 65),(R (R Z5125 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1649 80),Z5809,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2360 62),Z7148,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3322⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5221 u63 63) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨Z2572,(R Z7588 u28 28),Z2572,Z2572⟩,Z3615⟩,⟨⟨Z1081,Z5476,Z1081,Z1081⟩,⟨(R u7 Z1990 7),Z6440,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u61 61),(R (R Z7777 u99 99) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨Z267,Z5017,Z267,Z267⟩,⟨Z1387,Z5719,Z1387,Z1387⟩,⟨(R u12 Z2252 12),Z6855,(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z519 u3 3),(R (R Z5142 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1712,(R (R Z5836 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2396,Z7244,Z2396,Z2396⟩,Z3380⟩,⟨⟨(R u80 Z804 80),Z5270,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6148,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2630,Z7627,Z2630,Z2630⟩,Z3663⟩,⟨⟨(R u7 Z1143 7),Z5588,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z6516 u104 104),Z2053,Z2053⟩,⟨(R u62 Z2786 62),(R (R Z7823 u99 99) u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5055 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1461 29),Z5755,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2276,(R Z6907 u28 28),Z2276,Z2276⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z606,(R (R Z5160 u20 20) u84 84),Z606,Z606⟩,⟨Z1752,Z5863,Z1752,Z1752⟩,⟨(R Z2450 u127 127),(R Z7285 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3447⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5299,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1914,Z6232,Z1914,Z1914⟩,⟨(R Z2665 u99 99),Z7727,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3715⟩,⟨⟨Z1197,(R (R Z5616 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2131,Z6596,Z2131,Z2131⟩,Z2858,(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4959,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5671 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2194,Z6727,Z2194,Z2194⟩,Z2922⟩,⟨⟨(R u71 Z363 71),(R (R Z5097 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1604 u127 127),(R (R Z5785 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2332,Z7012,Z2332,Z2332⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩,⟨⟨(R u80 Z689 80),(R (R Z5184 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u121 Z2535 121),(R (R Z7548 u82 82) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩,⟨⟨Z1053,Z5455,Z1053,Z1053⟩,⟨Z1959,(R (R Z6384 u82 82) u104 104),Z1959,Z1959⟩,⟨Z2706,(R (R Z7753 u28 28) u99 99),Z2706,Z2706⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5003,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,(R (R Z5706 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2240 u99 99),(R Z6839 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u121 Z2957 121)⟩,⟨⟨Z440,(R (R Z5129 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1654 u94 94),(R (R Z5815 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2367 62),Z7168,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3333⟩,⟨⟨(R u71 Z742 71),Z5248,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,(R Z6076 u99 99),Z1834,Z1834⟩,⟨Z2589,(R (R Z7592 u28 28) u104 104),Z2589,Z2589⟩,Z3620⟩,⟨⟨Z1105,Z5483,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6460,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,(R Z7789 u104 104),Z2758,Z2758⟩,Z3830⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5029,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1391,(R (R Z5731 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2256,Z6861,Z2256,Z2256⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1729,(R (R Z5849 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2405,(R (R Z7252 u28 28) u104 104),Z2405,Z2405⟩,Z3386⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5276 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1876,(R Z6180 u82 82),Z1876,Z1876⟩,⟨Z2640,Z7639,Z2640,Z2640⟩,Z3674⟩,⟨⟨(R u7 Z1149 7),Z5598,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2792 62),(R Z7827 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5063 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5760 u63 63) u127 127),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2285,(R Z6955 u82 82),Z2285,Z2285⟩,Z3115⟩,⟨⟨(R Z621 u5 5),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1756,(R (R Z5870 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2454,(R Z7353 u28 28),Z2454,Z2454⟩,Z3454⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5303,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1921 u69 69),Z6252,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2669,(R (R Z7734 u28 28) u99 99),Z2669,Z2669⟩,Z3733⟩,⟨⟨(R Z1207 u20 20),Z5625,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2160,Z6620,Z2160,Z2160⟩,(R Z2873 u127 127),(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4981,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),(R (R Z5686 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,Z6746,Z2206,Z2206⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨Z387,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z387,Z387⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5792,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2345,Z7033,Z2345,Z2345⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1822,(R Z6012 u104 104),Z1822,Z1822⟩,⟨(R u121 Z2544 121),(R (R Z7560 u82 82) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z5459,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6408,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2715 u84 84),(R (R Z7762 u28 28) u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3782⟩⟩,⟨⟨⟨Z180,Z5007,Z180,Z180⟩,⟨Z1373,Z5710,Z1373,Z1373⟩,⟨Z2244,(R Z6844 u28 28),Z2244,Z2244⟩,(R u121 Z2961 121)⟩,⟨⟨(R u90 Z476 90),(R (R Z5134 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1672 1),(R (R Z5822 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),(R Z7204 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3352⟩,⟨⟨(R u71 Z749 71),Z5260,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z6100,Z1838,Z1838⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7596 u28 28),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3642⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5493 u63 63) u127 127),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R Z6476 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2767 u118 118),(R Z7799 u99 99),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3840⟩⟩,⟨⟨⟨Z290,Z5034,Z290,Z290⟩,⟨(R u90 Z1424 90),Z5741,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2260 12),(R Z6874 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z5151 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1740,Z5854,Z1740,Z1740⟩,⟨Z2428,Z7261,Z2428,Z2428⟩,Z3425⟩,⟨⟨(R u1 Z817 1),Z5288,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1897 u5 5),(R Z6196 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2648,Z7654,Z2648,Z2648⟩,Z3690⟩,⟨⟨(R u71 Z1165 71),Z5602,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z6560 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2837,Z7842,Z2837,Z2837⟩,Z3878⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5067 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1515 62),(R (R Z5767 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2293 u76 76),Z6969,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R Z3119 u122 122)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5170 u20 20) u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1760,Z5906,Z1760,Z1760⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7497 u82 82),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z954,(R (R Z5309 u63 63) u127 127),Z954,Z954⟩,⟨Z1925,(R Z6268 u99 99),Z1925,Z1925⟩,⟨Z2677,(R Z7738 u28 28),Z2677,Z2677⟩,Z3752⟩,⟨⟨Z1217,(R (R Z5637 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2169,(R Z6644 u99 99),Z2169,Z2169⟩,Z2878,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4934,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1229 u84 84),(R (R Z5652 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z6672,Z2180,Z2180⟩,Z2897⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u29 Z1556 29),Z5772,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2308,(R Z6987 u104 104),Z2308,Z2308⟩,(R u62 Z3191 62)⟩,⟨⟨Z657,(R (R Z5176 u20 20) u84 84),Z657,Z657⟩,⟨Z1773,Z5964,Z1773,Z1773⟩,⟨(R u80 Z2493 80),(R Z7518 u82 82),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3501⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5434,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1937,Z6288,Z1937,Z1937⟩,⟨Z2694,(R Z7744 u28 28),Z2694,Z2694⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4986,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5696,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2221,(R Z6759 u104 104),Z2221,Z2221⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5120 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1640 80),Z5800,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2354 62),(R Z7133 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3319⟩,⟨⟨(R u7 Z722 7),Z5210,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨Z2556,Z7572,Z2556,Z2556⟩,Z3610⟩,⟨⟨Z1078,Z5473,Z1078,Z1078⟩,⟨(R u7 Z1984 7),Z6428,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2723,(R Z7768 u28 28),Z2723,Z2723⟩,Z3805⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5014,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1379,Z5715,Z1379,Z1379⟩,⟨(R u12 Z2249 12),(R Z6851 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z488 u76 76),(R (R Z5139 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z7227,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3373⟩,⟨⟨(R u80 Z798 80),Z5266,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1864,(R Z6132 u28 28),Z1864,Z1864⟩,⟨Z2623,Z7621,Z2623,Z2623⟩,Z3651⟩,⟨⟨(R u7 Z1137 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6500,Z2047,Z2047⟩,⟨(R u62 Z2780 62),Z7813,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5047,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u29 Z1455 29),(R (R Z5751 u63 63) u127 127),(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2271,(R Z6903 u82 82),Z2271,Z2271⟩,Z3071⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1749,Z5860,Z1749,Z1749⟩,⟨Z2438,(R (R Z7273 u99 99) u104 104),Z2438,Z2438⟩,Z3439⟩,⟨⟨(R u65 Z854 65),Z5295,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,(R Z6216 u104 104),Z1903,Z1903⟩,⟨(R Z2662 u99 99),Z7708,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3710⟩,⟨⟨(R u71 Z1174 71),Z5612,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z6584 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2854,Z7850,Z2854,Z2854⟩,(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4956,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1234 u84 84),Z5663,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2187 u122 122),Z6696,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z2909⟩,⟨⟨(R u7 Z344 7),(R (R Z5093 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5781,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2318 u61 61),(R (R Z6996 u28 28) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u80 Z679 80),(R (R Z5181 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1789 u3 3),Z5984,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u57 Z2509 57),(R Z7535 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩,⟨⟨(R u29 Z1032 29),Z5447,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1950,(R Z6368 u82 82),Z1950,Z1950⟩,⟨Z2700,(R (R Z7750 u28 28) u99 99),Z2700,Z2700⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4992,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1358,(R (R Z5701 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2237 u99 99),(R Z6808 u28 28),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1650,(R (R Z5810 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R Z7154 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3325⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5242,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨Z2576,(R Z7589 u28 28),Z2576,Z2576⟩,Z3616⟩,⟨⟨Z1082,Z5478,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),(R Z7778 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5019,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1388,(R (R Z5724 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2253,(R Z6856 u99 99),Z2253,Z2253⟩,(R u57 Z3021 57)⟩,⟨⟨Z531,(R (R Z5143 u20 20) u84 84),Z531,Z531⟩,⟨Z1723,(R (R Z5837 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5273,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6152 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2631,Z7628,Z2631,Z2631⟩,Z3665⟩,⟨⟨(R u7 Z1145 7),Z5591,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z6524,Z2054,Z2054⟩,⟨(R u62 Z2787 62),(R (R Z7824 u99 99) u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5058 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u29 Z1464 29),Z5756,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2279,Z6915,Z2279,Z2279⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u29 Z609 29),(R (R Z5161 u20 20) u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1753,(R (R Z5865 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2451 u127 127),Z7288,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3449⟩,⟨⟨(R Z887 u20 20),Z5300,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1918,(R Z6240 u82 82),Z1918,Z1918⟩,⟨Z2666,Z7728,Z2666,Z2666⟩,Z3716⟩,⟨⟨(R Z1203 u20 20),Z5618,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,Z2863,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5673,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z6729,Z2196,Z2196⟩,(R (R Z2925 u104 104) u118 118)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5098 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5786,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2336,(R Z7018 u99 99),Z2336,Z2336⟩,(R u126 Z3301 126)⟩,⟨⟨(R u80 Z691 80),(R (R Z5185 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨(R u121 Z2538 121),(R (R Z7551 u82 82) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩,⟨⟨Z1056,Z5456,Z1056,Z1056⟩,⟨Z1968,(R Z6392 u82 82),Z1968,Z1968⟩,⟨Z2709,(R Z7755 u28 28),Z2709,Z2709⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5004,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R (R Z5707 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2241 u99 99),(R Z6840 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u12 Z453 12),(R (R Z5130 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1659,(R (R Z5816 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2368 62),Z7179,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3335⟩,⟨⟨(R u71 Z745 71),Z5251,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z6080,Z1835,Z1835⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7593 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3632⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R Z5487 u63 63) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),Z6464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z7792,Z2761,Z2761⟩,Z3833⟩⟩,⟨⟨⟨Z287,Z5030,Z287,Z287⟩,⟨Z1392,(R (R Z5737 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u12 Z2257 12),(R (R Z6864 u99 99) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5148 u20 20) u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1734,Z5850,Z1734,Z1734⟩,⟨Z2423,(R Z7253 u28 28),Z2423,Z2423⟩,Z3388⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5278,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1879,Z6184,Z1879,Z1879⟩,⟨Z2643,Z7641,Z2643,Z2643⟩,Z3675⟩,⟨⟨(R u71 Z1158 71),Z5599,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6548 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,(R Z7828 u99 99),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5064 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5761,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2290 u76 76),(R Z6957 u82 82),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3116⟩,⟨⟨Z629,(R (R Z5166 u20 20) u84 84),Z629,Z629⟩,⟨Z1757,(R (R Z5871 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2456,(R Z7358 u28 28),Z2456,Z2456⟩,Z3456⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5306 u63 63) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1922 u69 69),(R Z6256 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2671,(R Z7735 u28 28),Z2671,Z2671⟩,Z3735⟩,⟨⟨(R Z1208 u20 20),(R (R Z5631 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2161,Z6628,Z2161,Z2161⟩,(R Z2875 u127 127),(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1317 90),Z5691,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2207,(R Z6754 u28 28),Z2207,Z2207⟩,(R (R Z2930 u104 104) u118 118)⟩,⟨⟨(R u1 Z392 1),(R (R Z5115 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5795 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2346,(R Z7043 u28 28),Z2346,Z2346⟩,(R u126 Z3305 126)⟩,⟨⟨Z705,(R (R Z5190 u20 20) u84 84),Z705,Z705⟩,⟨Z1823,Z6016,Z1823,Z1823⟩,⟨(R u121 Z2547 121),(R Z7562 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5463 u63 63) u127 127),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z1975 u118 118),(R Z6412 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2716 u84 84),(R Z7764 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5009,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1375,Z5711,Z1375,Z1375⟩,⟨Z2245,(R Z6846 u28 28),Z2245,Z2245⟩,(R u121 Z2962 121)⟩,⟨⟨(R u90 Z483 90),(R (R Z5135 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1675 1),Z5826,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2384 126),(R (R Z7205 u28 28) u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3353⟩,⟨⟨(R u71 Z751 71),Z5261,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1839,Z6104,Z1839,Z1839⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z7601,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3644⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5498 u63 63) u127 127),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6480,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2769 u118 118),(R Z7801 u99 99),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3854⟩⟩,⟨⟨⟨Z291,(R (R Z5035 u63 63) u127 127),Z291,Z291⟩,⟨(R u90 Z1433 90),(R (R Z5742 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2261 12),(R Z6876 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u12 Z548 12),(R (R Z5152 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1741,Z5855,Z1741,Z1741⟩,⟨Z2429,Z7262,Z2429,Z2429⟩,Z3427⟩,⟨⟨(R u1 Z823 1),Z5289,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z6200,Z1898,Z1898⟩,⟨Z2652,Z7683,Z2652,Z2652⟩,Z3691⟩,⟨⟨(R u71 Z1167 71),Z5603,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6568 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2849 u63 63),(R Z7843 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5068 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1516 62),Z5768,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2294 u76 76),Z6973,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3120 u122 122)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1761,Z5918,Z1761,Z1761⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7503 u82 82),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3491⟩,⟨⟨Z958,(R (R Z5311 u63 63) u127 127),Z958,Z958⟩,⟨Z1927,Z6272,Z1927,Z1927⟩,⟨Z2678,(R Z7739 u28 28),Z2678,Z2678⟩,Z3754⟩,⟨⟨Z1222,(R (R Z5642 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2171,(R Z6652 u99 99),Z2171,Z2171⟩,Z2881,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4935,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1230 u84 84),Z5653,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2183 u122 122),(R Z6680 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z5090 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u29 Z1564 29),(R (R Z5773 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2310,Z6988,Z2310,Z2310⟩,(R u62 Z3192 62)⟩,⟨⟨Z660,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z660,Z660⟩,⟨Z1782,Z5968,Z1782,Z1782⟩,⟨(R u80 Z2499 80),(R Z7520 u82 82),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3505⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5436,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1945,Z6292,Z1945,Z1945⟩,⟨Z2695,(R Z7746 u28 28),Z2695,Z2695⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4987,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5697 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2222,Z6760,Z2222,Z2222⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5121 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1641,(R (R Z5801 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u62 Z2356 62),Z7141,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3320⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,Z6040,Z1828,Z1828⟩,⟨Z2560,(R Z7578 u28 28),Z2560,Z2560⟩,Z3613⟩,⟨⟨Z1079,Z5474,Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z6432 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2732,(R Z7769 u99 99),Z2732,Z2732⟩,Z3806⟩⟩,⟨⟨⟨Z247,Z5015,Z247,Z247⟩,⟨Z1381,(R (R Z5716 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2250,Z6852,Z2250,Z2250⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z493,(R (R Z5140 u20 20) u84 84),Z493,Z493⟩,⟨(R u65 Z1704 65),Z5832,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),Z7232,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3375⟩,⟨⟨(R u80 Z799 80),(R (R Z5267 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6136,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2625,Z7622,Z2625,Z2625⟩,Z3656⟩,⟨⟨(R u7 Z1139 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2051,(R Z6508 u99 99),Z2051,Z2051⟩,⟨(R u62 Z2781 62),(R Z7821 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5050 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u29 Z1458 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2273,Z6905,Z2273,Z2273⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z5157 u20 20) u84 84),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1750,(R (R Z5861 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2440,(R Z7276 u99 99),Z2440,Z2440⟩,Z3443⟩,⟨⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z6224,Z1905,Z1905⟩,⟨(R Z2663 u99 99),(R Z7714 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3712⟩,⟨⟨(R u71 Z1175 71),Z5614,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z6588,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2855,Z7851,Z2855,Z2855⟩,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4957,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z5665,Z1235,Z1235⟩,⟨(R Z2188 u122 122),Z6704,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2911⟩,⟨⟨(R u71 Z361 71),(R (R Z5095 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2319 u61 61),(R Z6997 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u80 Z680 80),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1790 u3 3),Z5988,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z2512 57),(R Z7542 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩,⟨⟨(R Z1046 u5 5),(R (R Z5453 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1955,(R (R Z6376 u82 82) u99 99),Z1955,Z1955⟩,⟨Z2703,(R (R Z7751 u28 28) u99 99),Z2703,Z2703⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5001 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1363 u28 28),(R (R Z5704 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2238,Z6814,Z2238,Z2238⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5127 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1651 80),(R (R Z5813 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2364 62),(R Z7156 u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3326⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5245,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1832,Z6060,Z1832,Z1832⟩,⟨Z2581,(R (R Z7590 u28 28) u99 99),Z2581,Z2581⟩,Z3617⟩,⟨⟨Z1087,Z5479,Z1087,Z1087⟩,⟨(R u7 Z1993 7),Z6452,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2744 u61 61),(R Z7780 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5020 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1389,Z5726,Z1389,Z1389⟩,⟨Z2254,(R Z6858 u104 104),Z2254,Z2254⟩,(R u57 Z3022 57)⟩,⟨⟨Z535,(R (R Z5145 u20 20) u84 84),Z535,Z535⟩,⟨Z1724,(R (R Z5842 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2402,(R Z7249 u28 28),Z2402,Z2402⟩,Z3384⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5274,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1870 u104 104),Z6168,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2632,Z7629,Z2632,Z2632⟩,Z3670⟩,⟨⟨(R u7 Z1146 7),Z5596,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z6532,Z2055,Z2055⟩,⟨(R u62 Z2789 62),(R (R Z7825 u99 99) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5061 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5758,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2280,Z6926,Z2280,Z2280⟩,Z3105⟩,⟨⟨(R u29 Z615 29),(R (R Z5162 u20 20) u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1754,Z5866,Z1754,Z1754⟩,⟨(R Z2452 u127 127),(R Z7316 u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3451⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z5301,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1919 u69 69),Z6244,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2667,Z7729,Z2667,Z2667⟩,Z3719⟩,⟨⟨(R Z1205 u20 20),Z5619,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2157,(R Z6612 u104 104),Z2157,Z2157⟩,Z2864,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4965 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5678,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,(R Z6738 u28 28),Z2198,Z2198⟩,(R Z2926 u118 118)⟩,⟨⟨(R u71 Z366 71),(R (R Z5099 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,(R (R Z5787 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2342,(R Z7027 u104 104),Z2342,Z2342⟩,(R u126 Z3302 126)⟩,⟨⟨(R u80 Z693 80),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1820,(R Z6004 u99 99),Z1820,Z1820⟩,⟨(R u121 Z2541 121),(R (R Z7557 u82 82) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3572⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z5457,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6400 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2713,(R (R Z7759 u28 28) u104 104),Z2713,Z2713⟩,Z3778⟩⟩,⟨⟨⟨Z141,Z5005,Z141,Z141⟩,⟨Z1370,Z5708,Z1370,Z1370⟩,⟨Z2242,(R (R Z6841 u28 28) u99 99),Z2242,Z2242⟩,(R u121 Z2959 121)⟩,⟨⟨(R u90 Z472 90),(R (R Z5132 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1663 1),Z5817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z7185,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3337⟩,⟨⟨(R u71 Z746 71),(R (R Z5257 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z6084 u104 104),Z1836,Z1836⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7594 u28 28),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3633⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5488,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R Z6468 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2764,Z7793,Z2764,Z2764⟩,Z3835⟩⟩,⟨⟨⟨Z288,Z5032,Z288,Z288⟩,⟨Z1393,Z5739,Z1393,Z1393⟩,⟨(R u12 Z2258 12),(R Z6865 u99 99),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5149 u20 20) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1735,(R (R Z5851 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2425 u63 63),(R Z7254 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3390⟩,⟨⟨Z811,Z5283,Z811,Z811⟩,⟨(R Z1893 u5 5),Z6188,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2644,(R Z7643 u28 28),Z2644,Z2644⟩,Z3677⟩,⟨⟨(R u71 Z1161 71),Z5600,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z6552 u28 28) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2826,(R Z7831 u99 99),Z2826,Z2826⟩,Z3876⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5065 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5764,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2291 u76 76),(R Z6961 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3117⟩,⟨⟨Z632,(R (R Z5167 u20 20) u84 84),Z632,Z632⟩,⟨Z1758,(R (R Z5872 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2459,Z7367,Z2459,Z2459⟩,Z3458⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5307,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1923 u69 69),Z6260,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2672,(R (R Z7736 u28 28) u104 104),Z2672,Z2672⟩,Z3737⟩,⟨⟨Z1210,Z5633,Z1210,Z1210⟩,⟨Z2162,(R Z6632 u99 99),Z2162,Z2162⟩,(R Z2876 u127 127),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4983,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5692 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2212,Z6755,Z2212,Z2212⟩,(R u57 Z2933 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5116 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,Z5796,Z1637,Z1637⟩,⟨Z2347,Z7044,Z2347,Z2347⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨(R u121 Z2548 121),(R Z7563 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z5464,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6416,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2717 u84 84),(R Z7765 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5010,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨(R u12 Z2246 12),(R Z6847 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u121 Z2963 121)⟩,⟨⟨Z484,(R (R Z5136 u20 20) u84 84),Z484,Z484⟩,⟨(R u65 Z1692 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),(R Z7211 u82 82),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3357⟩,⟨⟨(R u80 Z787 80),Z5262,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1858,Z6120,Z1858,Z1858⟩,⟨Z2613,Z7608,Z2613,Z2613⟩,Z3645⟩,⟨⟨Z1129,Z5499,Z1129,Z1129⟩,⟨Z2041,Z6484,Z2041,Z2041⟩,⟨(R Z2770 u118 118),(R Z7803 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3858⟩⟩,⟨⟨⟨Z292,Z5036,Z292,Z292⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5746 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2262 12),Z6878,(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u12 Z550 12),(R (R Z5153 u20 20) u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1743,Z5857,Z1743,Z1743⟩,⟨Z2431,(R Z7265 u99 99),Z2431,Z2431⟩,Z3428⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6204,Z1899,Z1899⟩,⟨Z2657,(R Z7688 u28 28),Z2657,Z2657⟩,Z3696⟩,⟨⟨(R u71 Z1169 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2850 u63 63),(R Z7844 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5069 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u62 Z1520 62),Z5769,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z6978,Z2295,Z2295⟩,(R Z3123 u122 122)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5172 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1762,Z5930,Z1762,Z1762⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7508 u82 82),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3495⟩,⟨⟨Z961,(R (R Z5312 u63 63) u127 127),Z961,Z961⟩,⟨Z1928,(R Z6276 u104 104),Z1928,Z1928⟩,⟨Z2680,(R Z7740 u28 28),Z2680,Z2680⟩,Z3755⟩,⟨⟨Z1223,(R (R Z5646 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2173,(R Z6656 u104 104),Z2173,Z2173⟩,Z2884,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4936 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1231 u84 84),Z5656,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2185 u122 122),(R Z6684 u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5091 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1578 u63 63),Z5777,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2313,Z6990,Z2313,Z2313⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z675 u16 16),(R (R Z5178 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1787 u3 3),(R Z5976 u82 82),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2501 u104 104),(R (R Z7522 u28 28) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3519⟩,⟨⟨(R Z969 u67 67),(R (R Z5442 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1948,(R Z6352 u82 82),Z1948,Z1948⟩,⟨Z2697,(R Z7747 u28 28),Z2697,Z2697⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4990 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z5699,Z1341,Z1341⟩,⟨Z2225,(R Z6802 u82 82),Z2225,Z2225⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5122 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1642 80),(R (R Z5806 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2358 62),Z7144,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3321⟩,⟨⟨(R u7 Z725 7),Z5220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R Z6048 u82 82),Z1829,Z1829⟩,⟨Z2566,Z7584,Z2566,Z2566⟩,Z3614⟩,⟨⟨Z1080,Z5475,Z1080,Z1080⟩,⟨(R u7 Z1987 7),Z6436,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z7772,Z2735,Z2735⟩,Z3823⟩⟩,⟨⟨⟨Z262,Z5016,Z262,Z262⟩,⟨Z1386,Z5718,Z1386,Z1386⟩,⟨(R u12 Z2251 12),Z6854,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3018⟩,⟨⟨(R u12 Z503 12),(R (R Z5141 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1706 u99 99),(R (R Z5834 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2394 126),(R Z7238 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3376⟩,⟨⟨(R u80 Z800 80),Z5268,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6144 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2626,(R Z7623 u104 104),Z2626,Z2626⟩,Z3661⟩,⟨⟨(R u7 Z1141 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z6512,Z2052,Z2052⟩,⟨(R u62 Z2783 62),(R Z7822 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3863⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5053 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u29 Z1459 29),Z5754,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2274,Z6906,Z2274,Z2274⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z599,(R (R Z5159 u20 20) u84 84),Z599,Z599⟩,⟨Z1751,(R (R Z5862 u63 63) u127 127),Z1751,Z1751⟩,⟨(R Z2448 u127 127),Z7279,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3446⟩,⟨⟨(R Z859 u82 82),(R (R Z5297 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1911,Z6228,Z1911,Z1911⟩,⟨(R Z2664 u99 99),(R Z7723 u104 104),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3713⟩,⟨⟨Z1182,Z5615,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6592,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2857,(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4958,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5670,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,Z2913⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5096 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5783,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2320 u61 61),Z7007,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3202 126)⟩,⟨⟨Z683,(R (R Z5183 u20 20) u84 84),Z683,Z683⟩,⟨(R Z1791 u3 3),(R Z5992 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2518 57),(R (R (R Z7547 u82 82) u99 99) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩,⟨⟨Z1050,Z5454,Z1050,Z1050⟩,⟨Z1957,(R Z6380 u82 82),Z1957,Z1957⟩,⟨Z2704,(R (R Z7752 u28 28) u99 99),Z2704,Z2704⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5002,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1364 u28 28),Z5705,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2239 u99 99),Z6835,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u121 Z2956 121)⟩,⟨⟨Z436,(R (R Z5128 u20 20) u84 84),Z436,Z436⟩,⟨(R u80 Z1652 80),Z5814,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u62 Z2365 62),(R Z7165 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3328⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5246 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨Z2582,(R Z7591 u28 28),Z2582,Z2582⟩,Z3619⟩,⟨⟨Z1088,(R (R Z5480 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6456 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,(R Z7787 u104 104),Z2757,Z2757⟩,Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5028 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1390,Z5729,Z1390,Z1390⟩,⟨(R u12 Z2255 12),Z6859,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u57 Z3032 57)⟩,⟨⟨Z538,(R (R Z5146 u20 20) u84 84),Z538,Z538⟩,⟨Z1726,(R (R Z5846 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2403,(R (R Z7250 u28 28) u99 99),Z2403,Z2403⟩,Z3385⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5275,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1871,Z6172,Z1871,Z1871⟩,⟨Z2634,Z7634,Z2634,Z2634⟩,Z3672⟩,⟨⟨(R u7 Z1148 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6536 u28 28),Z2083,Z2083⟩,⟨(R u62 Z2790 62),(R (R Z7826 u99 99) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5062 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5759,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2282,(R Z6950 u82 82),Z2282,Z2282⟩,Z3106⟩,⟨⟨(R u29 Z618 29),(R (R Z5163 u20 20) u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1755,(R (R Z5868 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2453 u127 127),(R Z7322 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3452⟩,⟨⟨Z932,(R (R Z5302 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1920 u69 69),Z6248,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2668,(R Z7733 u28 28),Z2668,Z2668⟩,Z3722⟩,⟨⟨Z1206,(R (R Z5624 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2159,Z6616,Z2159,Z2159⟩,(R Z2872 u127 127),(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4980,Z35,Z35⟩,⟨(R u121 Z1276 121),(R (R Z5679 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,Z6739,Z2200,Z2200⟩,(R (R Z2927 u104 104) u118 118)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5100 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5788 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2344,(R Z7029 u104 104),Z2344,Z2344⟩,(R u126 Z3303 126)⟩,⟨⟨Z696,(R (R Z5188 u20 20) u84 84),Z696,Z696⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u121 Z2542 121),(R (R Z7559 u82 82) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R Z1072 u69 69),Z5458,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6404,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2714 u84 84),(R (R Z7761 u28 28) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5006,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1372,Z5709,Z1372,Z1372⟩,⟨Z2243,(R (R Z6843 u28 28) u104 104),Z2243,Z2243⟩,(R u121 Z2960 121)⟩,⟨⟨Z473,(R (R Z5133 u20 20) u84 84),Z473,Z473⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),(R Z7203 u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3351⟩,⟨⟨(R u71 Z748 71),Z5258,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7595 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3635⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5489,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z6472,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2766 u118 118),(R (R Z7798 u99 99) u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3839⟩⟩,⟨⟨⟨Z289,Z5033,Z289,Z289⟩,⟨(R u90 Z1421 90),Z5740,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2259,(R Z6867 u99 99),Z2259,Z2259⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5150 u20 20) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1739,(R (R Z5852 u63 63) u127 127),Z1739,Z1739⟩,⟨(R Z2427 u63 63),(R Z7256 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3424⟩,⟨⟨(R u1 Z814 1),(R (R Z5284 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u5 5),Z6192,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2646,(R Z7648 u28 28),Z2646,Z2646⟩,Z3689⟩,⟨⟨(R u71 Z1163 71),Z5601,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R Z6556 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2828,Z7837,Z2828,Z2828⟩,Z3877⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5066 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5765,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2292 u76 76),Z6967,(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R Z3118 u122 122)⟩,⟨⟨Z638,(R (R Z5169 u20 20) u84 84),Z638,Z638⟩,⟨Z1759,Z5890,Z1759,Z1759⟩,⟨(R Z2475 u64 64),(R (R Z7491 u28 28) u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3488⟩,⟨⟨(R Z943 u3 3),Z5308,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1924,Z6264,Z1924,Z1924⟩,⟨Z2674,(R Z7737 u28 28),Z2674,Z2674⟩,Z3739⟩,⟨⟨Z1212,Z5636,Z1212,Z1212⟩,⟨Z2166,(R (R Z6636 u99 99) u104 104),Z2166,Z2166⟩,(R Z2877 u127 127),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4984,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5693,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2216,Z6756,Z2216,Z2216⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5117 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1638 80),Z5797,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2348,(R Z7097 u28 28),Z2348,Z2348⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6024,Z1825,Z1825⟩,⟨(R u121 Z2550 121),(R Z7566 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩,⟨⟨Z1076,Z5466,Z1076,Z1076⟩,⟨Z1977,Z6420,Z1977,Z1977⟩,⟨(R Z2718 u84 84),(R Z7766 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5011 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1377,Z5713,Z1377,Z1377⟩,⟨Z2247,Z6848,Z2247,Z2247⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u90 Z485 90),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1694 65),Z5828,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),(R Z7217 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3359⟩,⟨⟨(R u80 Z788 80),Z5264,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1859,Z6124,Z1859,Z1859⟩,⟨Z2619,(R Z7612 u99 99),Z2619,Z2619⟩,Z3647⟩,⟨⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6488,Z2042,Z2042⟩,⟨(R u62 Z2774 62),(R Z7808 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z5040,Z293,Z293⟩,⟨(R u29 Z1449 29),Z5747,(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨Z2269,Z6879,Z2269,Z2269⟩,(R u121 Z3060 121)⟩,⟨⟨(R u12 Z555 12),(R (R Z5154 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1744,Z5858,Z1744,Z1744⟩,⟨Z2432,(R Z7267 u104 104),Z2432,Z2432⟩,Z3434⟩,⟨⟨(R u65 Z851 65),(R (R Z5291 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R Z6208 u99 99),Z1900,Z1900⟩,⟨(R Z2660 u99 99),(R (R Z7690 u28 28) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3707⟩,⟨⟨(R u71 Z1171 71),Z5610,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z6576 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2851 u63 63),(R Z7845 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨Z334,(R (R Z5070 u20 20) u84 84),Z334,Z334⟩,⟨Z1553,Z5770,Z1553,Z1553⟩,⟨Z2299,Z6980,Z2299,Z2299⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5173 u20 20) u84 84),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1763,Z5956,Z1763,Z1763⟩,⟨Z2486,(R Z7510 u82 82),Z2486,Z2486⟩,Z3498⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5431,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1929,Z6280,Z1929,Z1929⟩,⟨Z2683,(R (R Z7741 u28 28) u99 99),Z2683,Z2683⟩,Z3756⟩,⟨⟨Z1224,(R (R Z5649 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2175,Z6664,Z2175,Z2175⟩,Z2888,Z4932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31355 ok31355)
