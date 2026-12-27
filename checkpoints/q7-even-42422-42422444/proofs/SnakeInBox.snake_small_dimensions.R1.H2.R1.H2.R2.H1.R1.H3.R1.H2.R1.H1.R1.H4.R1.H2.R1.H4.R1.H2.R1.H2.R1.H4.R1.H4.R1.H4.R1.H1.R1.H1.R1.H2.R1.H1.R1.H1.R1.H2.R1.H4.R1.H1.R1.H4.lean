import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s24149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548273692) (lf 90117) (lf 90117)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867454554312) (lf 101164197216264) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309885)) (node (node (lf 1302673) (lf 864793387331960872) (lf 1302673) (lf 1302673)) (node (lf 4094124077) (lf 123159530176596) (lf 4094124077) (lf 4094124077)) (node (lf 2023655) (lf 6272586621870053474326) (lf 2023655) (lf 2023655)) (lf 3482023)) (node (node (lf 48929945346057) (lf 954873077803057196) (lf 48929945346057) (lf 48929945346057)) (node (lf 14564270217) (lf 1130496974353940492) (lf 14564270217) (lf 14564270217)) (node (lf 2056439) (lf 111063023091786) (lf 2056439) (lf 2056439)) (lf 1035933476740448320)) (node (node (lf 1368103) (lf 9150539923744552026166) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 138000521003056) (lf 14430134419) (lf 14430134419)) (lf 3178761) (lf 12482723864))) (node (node (node (lf 872488965) (lf 8265006121918684200988) (lf 872488965) (lf 872488965)) (node (lf 1515669) (lf 8855401035659521736776) (lf 1515669) (lf 1515669)) (node (lf 6510321749) (lf 6124985642184786214924) (lf 6510321749) (lf 6510321749)) (lf 3424585)) (node (node (lf 5436219409) (lf 1080976068271767592) (lf 5436219409) (lf 5436219409)) (node (lf 7084410014100092207262) (lf 136353804124246) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61030211084363) (lf 7969903249436533407766) (lf 61030211084363) (lf 61030211084363)) (lf 3416479)) (node (node (lf 711654513434574986) (lf 1080980466318344236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 113263322349706) (lf 1130514567077117972) (lf 113263322349706) (lf 113263322349706)) (lf 16712130791) (lf 1138778)) (node (node (lf 1400875) (lf 8486367067296275890234) (lf 1400875) (lf 1400875)) (node (lf 65427317907479) (lf 1130522266477199422) (lf 65427317907479) (lf 65427317907479)) (lf 3293455) (lf 1008918473160097816))) (node (node (node (lf 79791760605869320014209030) (lf 116558702215196) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101717107859607) (lf 954875277229064268) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034719) (lf 6272640659568023879692) (lf 53332690034719) (lf 53332690034719)) (lf 3408215)) (node (node (lf 12013723795) (lf 1080987063388209192) (lf 12013723795) (lf 12013723795)) (node (lf 17248559289) (lf 15435907174) (lf 17248559289) (lf 17248559289)) (node (lf 1957999) (lf 101166210383910) (lf 1957999) (lf 1957999)) (lf 85771235835932)) (node (node (lf 990878240020267148) (lf 126450951569452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14765629580) (lf 1130496975293464602) (lf 14765629580) (lf 14765629580)) (lf 16711884985) (lf 1080949679992307736)) (node (node (lf 1433647) (lf 8265105217603160948794) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 828739306377019400) (lf 66526426882133) (lf 66526426882133)) (lf 3244315) (lf 737304))) (node (node (node (lf 42334217805837) (lf 105557411594280) (lf 42334217805837) (lf 42334217805837)) (node (lf 136352328261814) (lf 1117004865827848268) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 828753600833699860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539297)) (node (node (lf 47830836387863) (lf 900822184887795756) (lf 47830836387863) (lf 47830836387863)) (node (lf 15503909071) (lf 1130494775062216712) (lf 15503909071) (lf 15503909071)) (node (lf 1974385) (lf 855785096081817648) (lf 1974385) (lf 1974385)) (lf 837769595577647158)) (node (node (lf 14966579351) (lf 7896071254737473241142) (lf 14966579351) (lf 14966579351)) (node (lf 44535388905489) (lf 1130522264866586662) (lf 44535388905489) (lf 44535388905489)) (lf 17248952545) (lf 117653515894808)) (node (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 747672310303211528) (lf 66526963769369) (lf 66526963769369)) (lf 3244331) (lf 918820090991149084)))) (node (node (node (node (lf 286727) (lf 7896026204447548293148) (lf 286727) (lf 286727)) (node (lf 131953275027600) (lf 8265060189303468556360) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232909905995) (lf 7969849198544423469064) (lf 52232909905995) (lf 52232909905995)) (lf 3309887)) (node (node (lf 1433739) (lf 12482723880) (lf 1433739) (lf 1433739)) (node (lf 4094009373) (lf 9150666041026793046100) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 7453250300183650320406) (lf 16577781927) (lf 16577781927)) (lf 3252619)) (node (node (lf 1261056275853262856) (lf 1080973869248479276) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 58829979623499) (lf 1130514566540247052) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 1071978769453793374) (lf 2056371) (lf 2056371)) (lf 112159514902604)) (node (node (lf 88858040197222780681601030) (lf 117659958689846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726248130400632900) (lf 1130525564072607792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293449) (lf 12885426200))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 34638307680279) (lf 13422510152) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241820701) (lf 7010429357724455305228) (lf 6241820701) (lf 6241820701)) (lf 3440973)) (node (node (lf 1187977) (lf 1008922871206674472) (lf 1187977) (lf 1187977)) (node (lf 864796144030826654) (lf 131948912394330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076801067) (lf 6272640667264605274138) (lf 61030076801067) (lf 61030076801067)) (lf 3539325)) (node (node (lf 1286173) (lf 1008923970718318636) (lf 1286173) (lf 1286173)) (node (lf 42336231399437) (lf 1130494776001740822) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 15436177510)) (node (node (lf 90068884532267569981440010) (lf 7822320309438543102010) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564384979) (lf 138004682096708) (lf 14564384979) (lf 14564384979)) (lf 3227925) (lf 963886874261880856))) (node (node (node (lf 1638537) (lf 10469720092) (lf 1638537) (lf 1638537)) (node (lf 135802505322663) (lf 116561923440716) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393488019486) (lf 7453250294686092181516) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 131948912394280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 16107044970) (lf 1663171) (lf 1663171)) (node (lf 61030076833839) (lf 999900283486847014) (lf 61030076833839) (lf 61030076833839)) (lf 100064886702120)) (node (node (lf 6375596059) (lf 136347495776300) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 1130514567479771162) (lf 7449747535) (lf 7449747535)) (lf 1007707) (lf 109955994943512)) (node (node (lf 7449485359) (lf 1116994970223067194) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 7969624018563054534664) (lf 53332287348761) (lf 53332287348761)) (lf 3391773) (lf 15033171992))) (node (node (node (lf 85771571798154) (lf 7113900072) (lf 85771571798154) (lf 85771571798154)) (node (lf 34638576050203) (lf 136353133035596) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 7969759133148945661972) (lf 15101321433) (lf 15101321433)) (lf 3457383)) (node (node (lf 84022336846697872777953286) (lf 1080966172666970156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 126458200178888) (lf 1130507969201946632) (lf 126458200178888) (lf 126458200178888)) (node (lf 1657386792527724592) (lf 972878686393663536) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 100064886997046)) (node (node (lf 15101075615) (lf 7896107283534492270646) (lf 15101075615) (lf 15101075615)) (node (lf 101553901283135817486237712) (lf 138001058709546) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162371) (lf 131948911886360)) (node (node (lf 16040583343) (lf 963875879414054976) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764553) (lf 828755799051681800) (lf 119311441764553) (lf 119311441764553)) (lf 3457325) (lf 10469310492)))) (node (node (node (node (lf 286739) (lf 7084387479601361141788) (lf 286739) (lf 286739)) (node (lf 1499315) (lf 112163608428616) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357961290) (lf 1071931485487398920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3440961)) (node (node (lf 1695919) (lf 1080969471201902632) (lf 1695919) (lf 1695919)) (node (lf 35738356211743) (lf 1080981565830021206) (lf 35738356211743) (lf 35738356211743)) (node (lf 16712081639) (lf 909828289865531414) (lf 16712081639) (lf 16712081639)) (lf 3449251)) (node (node (lf 50031738740763) (lf 1008918473160097836) (lf 50031738740763) (lf 50031738740763)) (node (lf 99739700883462732043010058) (lf 1130485979774369812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958549) (lf 118753162035268) (lf 958549) (lf 958549)) (lf 13691347020)) (node (node (lf 12215238823) (lf 9150593966940080570422) (lf 12215238823) (lf 12215238823)) (node (lf 120960776315090) (lf 138002266783818) (lf 120960776315090) (lf 120960776315090)) (lf 3244301) (lf 1008916274136809496))) (node (node (node (lf 319495) (lf 8265042150715703230492) (lf 319495) (lf 319495)) (node (lf 65425170161687) (lf 126457259802696) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304989) (lf 7969660049559096819724) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 1543675923) (lf 14227767336) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028284) (lf 16643981402) (lf 175926223028284) (lf 175926223028284)) (node (lf 109412288176133265261609002) (lf 7010528444612839030810) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 112159514787864)) (node (node (lf 10478164998020038606860) (lf 123151745499180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535388872717) (lf 1130507970141470742) (lf 44535388872717) (lf 44535388872717)) (lf 1693419988264583256) (lf 16644137080)) (node (node (lf 12483649674) (lf 9150485882748046737466) (lf 12483649674) (lf 12483649674)) (node (lf 14967038163) (lf 1130534361910591562) (lf 14967038163) (lf 14967038163)) (lf 3227927) (lf 1117009263874179096))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 9076653869361651925142) (lf 112157300310092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926440472734) (lf 972878683977744396) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151)) (node (node (lf 83418980732527781374738436) (lf 16643981352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 46734412161093) (lf 137999850315814) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503516619794991923246) (lf 972868784883367974) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 105562444922924)) (node (node (lf 1302683) (lf 16643981356) (lf 1302683) (lf 1302683)) (node (lf 1695947) (lf 1130534358689366042) (lf 1695947) (lf 1695947)) (lf 1007677) (lf 136347495235608)) (node (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 828744803935240200) (lf 53332287332425) (lf 53332287332425)) (lf 3260711) (lf 868376))) (node (node (node (lf 112160656171146) (lf 918834384642424872) (lf 112160656171146) (lf 112160656171146)) (node (lf 105015911276699) (lf 8855401042256591503444) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 972878684514615316) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 84023517546408279781031942) (lf 963875879145439276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120437257) (lf 1130522262853320712) (lf 44535120437257) (lf 44535120437257)) (node (lf 974965) (lf 972874282441506864) (lf 974965) (lf 974965)) (lf 12214951990)) (node (node (lf 15101075601) (lf 7822338321638029361206) (lf 15101075601) (lf 15101075601)) (node (lf 1728595) (lf 138000118448170) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 100062672109592)) (node (node (lf 35737416605737) (lf 1008911876090445888) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622493385) (lf 828759097586614280) (lf 123709622493385) (lf 123709622493385)) (lf 3244337) (lf 900805692213264412)))) (node (node (node (node (lf 1204363) (lf 837755299711893532) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 9150539933640156676168) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 8191327221019652587528) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 3288473613) (lf 954875276826345512) (lf 3288473613) (lf 3288473613)) (node (lf 11732412989545260630046) (lf 126458199326806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1974473) (lf 909809593067536406) (lf 1974473) (lf 1974473)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1117004865827602476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 113813212455107) (lf 792714906532446228) (lf 113813212455107) (lf 113813212455107)) (lf 8121147447) (lf 14228217940)) (node (node (lf 126456052433063) (lf 9150666024534118629430) (lf 126456052433063) (lf 126456052433063)) (node (lf 120960776315028) (lf 138004682702958) (lf 120960776315028) (lf 120960776315028)) (lf 3162383) (lf 13422362648))) (node (node (node (lf 40134926082057) (lf 918820093004709916) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957911) (lf 9150666034429723279432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008927826794610844) (lf 7453160222693544607756) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3424597)) (node (node (lf 10403094675) (lf 7114276904) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 9150666047623862812768) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315742765) (lf 828755801064947750) (lf 7315742765) (lf 7315742765)) (lf 85771235426332)) (node (node (lf 86322065875085) (lf 123152416636972) (lf 86322065875085) (lf 86322065875085)) (node (lf 14765629642) (lf 1130525562327777302) (lf 14765629642) (lf 14765629642)) (lf 17249018103) (lf 900805692213133336)) (node (node (lf 59926672416811) (lf 8265096210403906191418) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798002144061571222) (lf 1130534362850115672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073) (lf 117654858416152))) (node (node (node (lf 1400971) (lf 131951865233436) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 123158993305676) (lf 12953526455) (lf 12953526455)) (node (lf 122609909481630) (lf 7453160227091591118868) (lf 122609909481630) (lf 122609909481630)) (lf 3440993)) (node (node (lf 116558702747794) (lf 1035927976698888236) (lf 116558702747794) (lf 116558702747794)) (node (lf 14430052547) (lf 1130480481410842632) (lf 14430052547) (lf 14430052547)) (node (lf 131957436235950) (lf 972878685991010346) (lf 131957436235950) (lf 131957436235950)) (lf 360455)) (node (node (lf 10671579287) (lf 837769593363054646) (lf 10671579287) (lf 10671579287)) (node (lf 1958095) (lf 1130507971215212582) (lf 1958095) (lf 1958095)) (lf 2105565) (lf 105557411594264)) (node (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 6272640657369000624136) (lf 48933972287513) (lf 48933972287513)) (lf 3457321) (lf 85764860084252))) (node (node (node (lf 385055) (lf 1035927976698888232) (lf 385055) (lf 385055)) (node (lf 1126004372998078618) (lf 116555346821204) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13208400242012121219110) (lf 909808493958610964) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375473)) (node (node (lf 117659959222418) (lf 1080969471201902636) (lf 117659959222418) (lf 117659959222418)) (node (lf 1477229061188648968) (lf 666609718919331852) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 974931) (lf 972881985465417790) (lf 974931) (lf 974931)) (lf 102263910383674)) (node (node (lf 1008911880251736208) (lf 9150503894947532996662) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14430150867) (lf 101166881873968) (lf 14430150867) (lf 14430150867)) (lf 3350935) (lf 918836583665713176)) (node (node (lf 62125695639569) (lf 123158187999296) (lf 62125695639569) (lf 62125695639569)) (node (lf 1008925627905638600) (lf 7969786148149640167432) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3359035) (lf 85767947124764))))) (node (node (node (node (node (lf 155653) (lf 10469343260) (lf 155653) (lf 155653)) (node (lf 132504104607889) (lf 7822338331533634011208) (lf 132504104607889) (lf 132504104607889)) (node (lf 52233044189259) (lf 972878683709308936) (lf 52233044189259) (lf 52233044189259)) (lf 3211583)) (node (node (lf 1433745) (lf 102260621656104) (lf 1433745) (lf 1433745)) (node (lf 4094124061) (lf 126458065109076) (lf 4094124061) (lf 4094124061)) (node (lf 1892519) (lf 828747003898052630) (lf 1892519) (lf 1892519)) (lf 3359091)) (node (node (lf 48929945329673) (lf 963880277192015916) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646729) (lf 1130500272888872972) (lf 1646729) (lf 1646729)) (node (lf 2023635) (lf 118759604551760) (lf 2023635) (lf 2023635)) (lf 918844284475113544)) (node (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 954868679756480536))) (node (node (node (lf 1409359877) (lf 864776897476165660) (lf 1409359877) (lf 1409359877)) (node (lf 12349489300) (lf 9150548940839411433544) (lf 12349489300) (lf 12349489300)) (node (lf 6510321741) (lf 6272559594774731063308) (lf 6510321741) (lf 6510321741)) (lf 3195211)) (node (node (lf 9731940489) (lf 1117004865827602472) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299327662) (lf 1080987063388209242) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61030211084331) (lf 972859988790345750) (lf 61030211084331) (lf 61030211084331)) (lf 3441021)) (node (node (lf 837756402579759242) (lf 1117009263874179116) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1679437) (lf 137998642053140) (lf 1679437) (lf 1679437)) (lf 16712130775) (lf 123154631311456)) (node (node (lf 58827831877675) (lf 864793390150582330) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104422856315822162) (lf 1130525565012131902) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3326223) (lf 1035940071326973976))) (node (node (node (lf 1179785) (lf 8265105201110486532124) (lf 1179785) (lf 1179785)) (node (lf 135802102669463) (lf 8265096220299510841420) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909938767) (lf 828753600296828940) (lf 52232909938767) (lf 52232909938767)) (lf 3424599)) (node (node (lf 14161207443) (lf 1117015860944044072) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231119024) (lf 131956831289446) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856929895) (lf 909828290939273254) (lf 62129856929895) (lf 62129856929895)) (lf 85771235967004)) (node (node (lf 1302559) (lf 1080990361923141676) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (lf 1153058410315055288) (lf 10469212184)) (node (node (lf 3288719403) (lf 8855401027962940342330) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 630578719186059272) (lf 48934106603545) (lf 48934106603545)) (lf 3277083) (lf 123152416636952))) (node (node (node (lf 80999653353768227677749252) (lf 112155286667304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 13691076684) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 7969741118750436147220) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359079)) (node (node (lf 47832447000599) (lf 954865381221548076) (lf 47832447000599) (lf 47832447000599)) (node (lf 117661570236610) (lf 1130496974085505032) (lf 117661570236610) (lf 117661570236610)) (node (lf 62129856716849) (lf 101166881472560) (lf 62129856716849) (lf 62129856716849)) (lf 864791188308672523)) (node (node (lf 14966841503) (lf 8265006136212335362102) (lf 14966841503) (lf 14966841503)) (node (lf 62128917192781) (lf 1130525563401519142) (lf 62128917192781) (lf 62128917192781)) (lf 17248952513) (lf 6040158232)) (node (node (lf 16040452267) (lf 112163071557696) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 7969741112153366380552) (lf 66526426767385) (lf 66526426767385)) (lf 3260715) (lf 954848888546983964)))) (node (node (node (node (lf 155659) (lf 8264961085922410414108) (lf 155659) (lf 155659)) (node (lf 1080969475564880016) (lf 8486421118188385828936) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232909905947) (lf 909801896486141960) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 1695883) (lf 954868679756480552) (lf 1695883) (lf 1695883)) (node (lf 11658630518499585654812) (lf 131955623329876) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1974503) (lf 7969759134248457289750) (lf 1974503) (lf 1974503)) (lf 3375481)) (node (node (lf 1261056275853246472) (lf 13422362668) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 58829174300739) (lf 137998105182220) (lf 58829174300739) (lf 58829174300739)) (node (lf 1728691) (lf 972881979022803006) (lf 1728691) (lf 1728691)) (lf 1008918476045942860)) (node (node (lf 88859811084653856798556166) (lf 12214550582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632852) (lf 1071953476190060592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326217) (lf 918844280247222296))) (node (node (node (lf 4630683653) (lf 7527172387765978988572) (lf 4630683653) (lf 4630683653)) (node (lf 30239992635415) (lf 1008916274808094792) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 666609715228344332) (lf 6241755165) (lf 6241755165)) (lf 3457357)) (node (node (lf 11879456905) (lf 116555346772008) (lf 11879456905) (lf 11879456905)) (node (lf 860289795624386718) (lf 136347495776346) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61030076604459) (lf 828753601236353050) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 15944730714125) (lf 117654858416172) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928551710733) (lf 1130496975025029142) (lf 59928551710733) (lf 59928551710733)) (lf 16577650871) (lf 136348770959466)) (node (node (lf 102266259726474) (lf 7896107285733515526202) (lf 102266259726474) (lf 102266259726474)) (node (lf 14967054551) (lf 138002265931850) (lf 14967054551) (lf 14967054551)) (lf 3277077) (lf 116554273030168))) (node (node (node (lf 1138699) (lf 1008892085552283676) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 8486466156383682871372) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913148743045081579550) (lf 101164465553420) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440987)) (node (node (lf 1220629) (lf 868392) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 16643981418) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 1071957877524906022) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328869416)) (node (node (lf 4228112407) (lf 868396) (lf 4228112407) (lf 4228112407)) (node (lf 6375989323) (lf 137999044706330) (lf 6375989323) (lf 6375989323)) (lf 1007675) (lf 117653515862040)) (node (node (lf 3154468903) (lf 12482986042) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 828743704423596040) (lf 66526426882121) (lf 66526426882121)) (lf 3440925) (lf 15435874328))) (node (node (node (lf 918820095555379338) (lf 131948911886376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 94905178124558541550665770) (lf 963886874530332756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305049) (lf 828759098391920660) (lf 15101305049) (lf 15101305049)) (lf 3359083)) (node (node (lf 84023517438318590189256710) (lf 12482723884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 126458200178882) (lf 137997836648456) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175194289) (lf 1071957878195994672) (lf 16175194289) (lf 16175194289)) (lf 1008906381418037302)) (node (node (lf 12953297041) (lf 8265042165009354391606) (lf 12953297041) (lf 12953297041)) (node (lf 101553901350691461298487312) (lf 1130507971483648042) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3187075) (lf 136347495268376)) (node (node (lf 1450033) (lf 8265105220901695832128) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 765686708007419912) (lf 136903762043093) (lf 136903762043093)) (lf 3522861) (lf 819740897712635932)))) (node (node (node (node (lf 548883) (lf 7379535384781250838556) (lf 548883) (lf 548883)) (node (lf 1532083) (lf 7896161336625625464904) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 909801896888844296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3473729)) (node (node (lf 927837191354318986) (lf 12885426216) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638576148527) (lf 14362034262) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175128777) (lf 101165136740374) (lf 16175128777) (lf 16175128777)) (lf 3473785)) (node (node (lf 85231410240267290920763402) (lf 1035940071326973996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99740291179273090748661770) (lf 1130488178797658132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 999917870841004112) (lf 2023543) (lf 2023543)) (lf 116557561413716)) (node (node (lf 15436464295) (lf 123157516910646) (lf 15436464295) (lf 15436464295)) (node (lf 990910679573217428) (lf 16845832272) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260685) (lf 109958276907032))) (node (node (node (lf 1122313) (lf 8855337961075482624028) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 1080973869248757832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 8191020978444014092300) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 1812111379) (lf 1080981565829988392) (lf 1812111379) (lf 1812111379)) (node (lf 175926223011888) (lf 126458870415456) (lf 175926223011888) (lf 175926223011888)) (node (lf 109412288167125515646877738) (lf 828759098794573850) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 116557561364504)) (node (node (lf 10537361557) (lf 7114276908) (lf 10537361557) (lf 10537361557)) (node (lf 100344827939109294114947140) (lf 1130514567211335702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 206716307161204) (lf 85764859985944)) (node (node (lf 102266259726474) (lf 109963645616186) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134423) (lf 138003205521488) (lf 14430134423) (lf 14430134423)) (lf 3277079) (lf 14227767320))) (node (node (node (lf 614411) (lf 1080949679992946716) (lf 614411) (lf 614411)) (node (lf 9076626847213796245654) (lf 13690945612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340830) (lf 972854491232108556) (lf 123160269340830) (lf 123160269340830)) (lf 3318163)) (node (node (lf 10537312403) (lf 900819985864507436) (lf 10537312403) (lf 10537312403)) (node (lf 42336097181701) (lf 138000118751274) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507192058063) (lf 828759099868315690) (lf 132507192058063) (lf 132507192058063)) (lf 109960491499564)) (node (node (lf 1302679) (lf 7379535399074901999670) (lf 1302679) (lf 1302679)) (node (lf 14966972619) (lf 1130496976098770982) (lf 14966972619) (lf 14966972619)) (lf 14020074998952721350716) (lf 327704)) (node (node (lf 7449468967) (lf 1080966172667363386) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (lf 3309863) (lf 1117024657037197336))) (node (node (node (lf 253969) (lf 954863182198259752) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 9150548947436481200212) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808365607) (lf 7969849205141493235732) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 118209782145171) (lf 1008911876090232876) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 958563) (lf 104465953226814) (lf 958563) (lf 958563)) (lf 900822189384204346)) (node (node (lf 105563720745104) (lf 7896125297933001785398) (lf 105563720745104) (lf 105563720745104)) (node (lf 5839167571) (lf 1130522265135022122) (lf 5839167571) (lf 5839167571)) (lf 3252619) (lf 1080963973643681816)) (node (node (lf 62125695672361) (lf 12885639232) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930389) (lf 7010555456314998652936) (lf 136904298930389) (lf 136904298930389)) (lf 3309873) (lf 918820090991181852)))) (node (node (node (node (lf 1597579) (lf 102265050841116) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (node (lf 6241869909) (lf 8781623031379431981064) (lf 6241869909) (lf 6241869909)) (lf 3195205)) (node (node (lf 5435957261) (lf 1008918473160097832) (lf 5435957261) (lf 5435957261)) (node (lf 106115691405495) (lf 14362165334) (lf 106115691405495) (lf 106115691405495)) (node (lf 2040009) (lf 82468741349398) (lf 2040009) (lf 2040009)) (lf 3219847)) (node (node (lf 102815008792731) (lf 13690830892) (lf 102815008792731) (lf 102815008792731)) (node (lf 927853687049044106) (lf 1130500273425743892) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798679) (lf 123154631229530)) (node (node (lf 26940786663433) (lf 131953610063926) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 138001460527166) (lf 1761367) (lf 1761367)) (lf 3211535) (lf 954875276826345496))) (node (node (node (lf 79790579942186610048679940) (lf 112160655638556) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 675616915288408076) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 12013707411) (lf 131948912263208) (lf 12013707411) (lf 12013707411)) (node (lf 12953575601) (lf 131956428636256) (lf 12953575601) (lf 12953575601)) (node (lf 7584194637) (lf 7453250308979743342630) (lf 7584194637) (lf 7584194637)) (lf 819740903416971292)) (node (node (lf 121506572230805) (lf 1080987063388209196) (lf 121506572230805) (lf 121506572230805)) (node (lf 13758972044) (lf 1130534358420930582) (lf 13758972044) (lf 13758972044)) (lf 16712130745) (lf 918820090991050776)) (node (node (lf 59926403964941) (lf 954865382698156090) (lf 59926403964941) (lf 59926403964941)) (node (lf 1777753) (lf 1130534363252768862) (lf 1777753) (lf 1777753)) (lf 3522841) (lf 1080981565829988376))) (node (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 9150621000632472748108) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 7969669061156398088212) (lf 1843297) (lf 1843297)) (lf 3473761)) (node (node (lf 1237015) (lf 1080963973643681836) (lf 1237015) (lf 1237015)) (node (lf 15503843529) (lf 1130484879457419272) (lf 15503843529) (lf 15503843529)) (node (lf 131957436039342) (lf 1071957877793341482) (lf 131957436039342) (lf 131957436039342)) (lf 360459)) (node (node (lf 12819095707) (lf 9150422830154240180278) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 137999849914406) (lf 16040845519) (lf 16040845519)) (lf 17181917404) (lf 109955994976280)) (node (node (lf 12819243183) (lf 7896107289032050409536) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 828753600028393480) (lf 66526426865689) (lf 66526426865689)) (lf 3522857) (lf 819740897712603164))) (node (node (node (lf 647199) (lf 1080963973643681832) (lf 647199) (lf 647199)) (node (lf 1126004372998013082) (lf 14227816532) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1612353544697692198) (lf 7969903248337021779988) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3408241)) (node (node (lf 117659959279767) (lf 1116998268757737516) (lf 117659959279767) (lf 117659959279767)) (node (lf 1477229061658451976) (lf 1130484879725854732) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1007699) (lf 111063023042628) (lf 1007699) (lf 1007699)) (lf 1116994971498381370)) (node (node (lf 123158188507280) (lf 112162400469046) (lf 123158188507280) (lf 123158188507280)) (node (lf 14295916739) (lf 101166881923120) (lf 14295916739) (lf 14295916739)) (lf 3482023) (lf 954865381221548056)) (node (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1117015867454570708) (lf 855785093397463048) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391803) (lf 1008892084880769052))))) (node (node (node (node (node (lf 286725) (lf 6863008536317934354460) (lf 286725) (lf 286725)) (node (lf 105564995960976) (lf 7896125307828606435400) (lf 105564995960976) (lf 105564995960976)) (node (lf 52233044189211) (lf 999900281473581064) (lf 52233044189211) (lf 52233044189211)) (lf 3244351)) (node (node (lf 1695889) (lf 102261695397928) (lf 1695889) (lf 1695889)) (node (lf 4362575917) (lf 1080980466318524500) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 828753600967917590) (lf 16577847527) (lf 16577847527)) (lf 3391859)) (node (node (lf 1261056275853262868) (lf 1008916274136809516) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14564270217) (lf 138001058463756) (lf 14564270217) (lf 14564270217)) (node (lf 2023603) (lf 130854232637520) (lf 2023603) (lf 2023603)) (lf 13422911560)) (node (node (lf 56628540137507) (lf 963870381855916086) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933972254741) (lf 138000521101360) (lf 48933972254741) (lf 48933972254741)) (lf 3227913) (lf 105559156588568))) (node (node (node (lf 4630585349) (lf 8855301932278463594524) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 6493920523659648335884) (lf 6510321693) (lf 6510321693)) (lf 3244363)) (node (node (lf 1187981) (lf 13690830888) (lf 1187981) (lf 1187981)) (node (lf 864796144299327646) (lf 15033172058) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 59930564976683) (lf 8191327228716233981974) (lf 59930564976683) (lf 59930564976683)) (lf 3473789)) (node (node (lf 837755303000948874) (lf 14227767340) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 44535388921925) (lf 1130534358286712852) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 15033171975)) (node (node (lf 90067113590792198824411146) (lf 8855301948771138011194) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038939215151126) (lf 1130534361105285182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178773) (lf 1080976068271767576))) (node (node (node (lf 13422952585) (lf 9150548916650155622428) (lf 13422952585) (lf 13422952585)) (node (lf 105015642841239) (lf 954875278302806092) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938719) (lf 6494019602851450667020) (lf 52232909938719) (lf 52232909938719)) (lf 3277145)) (node (node (lf 12013756563) (lf 15033172008) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 62129856929871) (lf 101166210482214) (lf 62129856929871) (lf 62129856929871)) (lf 1116978478823964700)) (node (node (lf 2080595991) (lf 15435874348) (lf 2080595991) (lf 2080595991)) (node (lf 5436465227) (lf 138001058578458) (lf 5436465227) (lf 5436465227)) (lf 2056315) (lf 102258474024984)) (node (node (lf 3288719399) (lf 102261695660090) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 7453115184498247565320) (lf 53332287348809) (lf 53332287348809)) (lf 3293467) (lf 1080987063388209176))) (node (node (node (lf 81000833945388945089052676) (lf 117653515894824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638710399003) (lf 9150666036628746534988) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401323098192) (lf 6494019607249497178132) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408231)) (node (node (lf 30238650327059) (lf 1035930175722176556) (lf 30238650327059) (lf 30238650327059)) (node (lf 126457663258818) (lf 1130500272620437512) (lf 126457663258818) (lf 126457663258818)) (node (lf 1657386792662171728) (lf 909828291610361904) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918834388870463542)) (node (node (lf 12953313437) (lf 105565330604086) (lf 12953313437) (lf 12953313437)) (node (lf 62128917192777) (lf 1130534359494672422) (lf 62128917192777) (lf 62128917192777)) (lf 17248821441) (lf 123151745122328)) (node (node (lf 12819226791) (lf 8855392024062220468288) (lf 12819226791) (lf 12819226791)) (node (lf 103971162662587912732344344) (lf 8781397851398063046664) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309867) (lf 1008892084880736284)))) (node (node (node (node (lf 286731) (lf 9150404801462079504412) (lf 286731) (lf 286731)) (node (lf 131954281685136) (lf 918844282260521032) (lf 131954281685136) (lf 131954281685136)) (node (lf 52232909840411) (lf 74772159954952) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 1433759) (lf 105559156588584) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 2040039) (lf 828759098526138390) (lf 2040039) (lf 2040039)) (lf 3408249)) (node (node (lf 1269787) (lf 954875276826345516) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 1130525561656688652) (lf 58829979639883) (lf 58829979639883)) (node (lf 137455463973042) (lf 972881979022901310) (lf 137455463973042) (lf 137455463973042)) (lf 112159515033676)) (node (node (lf 88859811120685952419553286) (lf 8486511180285328752694) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 102762974726248130400518164) (lf 1130534360165761072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3178765) (lf 954873077803057176))) (node (node (node (lf 73735) (lf 7896107269240841109532) (lf 73735) (lf 73735)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 7453151215494289850380) (lf 15101305045) (lf 15101305045)) (lf 3178833)) (node (node (lf 1450129) (lf 1080980466318344232) (lf 1450129) (lf 1450129)) (node (lf 1581121) (lf 868442) (lf 1581121) (lf 1581121)) (node (lf 58830516477995) (lf 6494019610548032061466) (lf 58830516477995) (lf 58830516477995)) (lf 85771235328024)) (node (node (lf 33537051025421) (lf 1080981565829988396) (lf 33537051025421) (lf 33537051025421)) (node (lf 51132727140421) (lf 1130500273559961622) (lf 51132727140421) (lf 51132727140421)) (lf 1117028512710705334) (lf 1138794)) (node (node (lf 11678343306) (lf 900822186095870010) (lf 11678343306) (lf 11678343306)) (node (lf 16577667287) (lf 1130522267282505802) (lf 16577667287) (lf 16577667287)) (lf 3162391) (lf 1008922871206674456))) (node (node (node (lf 106507) (lf 9150593952646429409308) (lf 106507) (lf 106507)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162959) (lf 909828289194442764) (lf 123710025162959) (lf 123710025162959)) (lf 3473755)) (node (node (lf 46731190542357) (lf 1117024657037197352) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161633475) (lf 136355548954736) (lf 14161633475) (lf 14161633475)) (node (lf 13503521126143666798638) (lf 91264834371622) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 1138728)) (node (node (lf 6375596055) (lf 1117024657037197356) (lf 6375596055) (lf 6375596055)) (node (lf 7449731147) (lf 1130522264061280282) (lf 7449731147) (lf 7449731147)) (lf 2056379) (lf 7113867288)) (node (node (lf 4228243499) (lf 8855446063959214129210) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 7010429355525432049672) (lf 48934106505241) (lf 48934106505241)) (lf 3162407) (lf 131948912394264))) (node (node (node (lf 112159850864778) (lf 360488) (lf 112159850864778) (lf 112159850864778)) (node (lf 94905178124558541550665754) (lf 8265105231896812109908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942040) (lf 7969786154746709934100) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391851)) (node (node (lf 84023517546404981246148614) (lf 900825483422728236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1646665) (lf 1130514566271811592) (lf 1646665) (lf 1646665)) (node (lf 141303419363505) (lf 96762392510512) (lf 141303419363505) (lf 141303419363505)) (lf 100064887128118)) (node (node (lf 15100780689) (lf 9150485880549023481910) (lf 15100780689) (lf 15100780689)) (node (lf 101553901350691461298454544) (lf 138000118349866) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3195139) (lf 360472)) (node (node (lf 26941189365801) (lf 8486466149786613104704) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509769) (lf 765686708812726280) (lf 123709622509769) (lf 123709622509769)) (lf 3178801) (lf 837755296490553372)))) (node (node (node (node (lf 548899) (lf 7527109337371195686940) (lf 548899) (lf 548899)) (node (lf 1466515) (lf 8265096218100487585864) (lf 1466515) (lf 1466515)) (node (lf 104576584816600607743361050) (lf 7969903241739952013320) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506497)) (node (node (lf 1187857) (lf 918844280247222312) (lf 1187857) (lf 1187857)) (node (lf 11732417495893935505438) (lf 9150593984532266614870) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711999689) (lf 972878684648833046) (lf 16711999689) (lf 16711999689)) (lf 3506553)) (node (node (lf 85232590831888008332066826) (lf 112157300195372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99740291233317385855918090) (lf 1130494775867523092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8121147495) (lf 1008922874092453972)) (node (node (lf 15436529831) (lf 126456051843126) (lf 15436529831) (lf 15436529831)) (node (lf 118761551708308) (lf 138003206307928) (lf 118761551708308) (lf 118761551708308)) (lf 3293453) (lf 1080973869248479256))) (node (node (node (lf 22541666164741) (lf 9150485866255372320796) (lf 22541666164741) (lf 22541666164741)) (node (lf 11437512784544503578646) (lf 1117002666804592712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 8781316788803793485836) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 1812127763) (lf 1117010363385823272) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 1080987063388291168) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584194667) (lf 101165405175834) (lf 7584194667) (lf 7584194667)) (lf 123154631229464)) (node (node (lf 10537361549) (lf 131948912263212) (lf 10537361549) (lf 10537361549)) (node (lf 100344827939109294114947084) (lf 137998776270870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1693419988264583256) (lf 819740897712504856)) (node (node (lf 33538393350187) (lf 918836584605384762) (lf 33538393350187) (lf 33538393350187)) (node (lf 14967038103) (lf 138003608223824) (lf 14967038103) (lf 14967038103)) (lf 3293463) (lf 117653784674328))) (node (node (node (lf 1155211) (lf 10469851164) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651826838) (lf 1008918473831350348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 6272568606372032331796) (lf 123160269275294) (lf 123160269275294)) (lf 3375457)) (node (node (lf 14295408787) (lf 918834384642424876) (lf 14295408787) (lf 14295408787)) (node (lf 97926090784102505085681668) (lf 138002266234954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192058031) (lf 909828291207708714) (lf 132507192058031) (lf 132507192058031)) (lf 131950724382764)) (node (node (lf 1564831) (lf 7822257256844736544822) (lf 1564831) (lf 1564831)) (node (lf 16040714443) (lf 1130500274633703462) (lf 16040714443) (lf 16040714443)) (lf 2105595) (lf 100059182366744)) (node (node (lf 7449600047) (lf 12483117114) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 6272586614173472079880) (lf 53332287332377) (lf 53332287332377)) (lf 3326247) (lf 16107044888))) (node (node (node (lf 647185) (lf 963870381587218472) (lf 647185) (lf 647185)) (node (lf 102816351084699) (lf 117661971955796) (lf 102816351084699) (lf 102816351084699)) (node (lf 65428391780391) (lf 909808493555908628) (lf 65428391780391) (lf 65428391780391)) (lf 3309935)) (node (node (lf 100066162565266) (lf 1035933474257109036) (lf 100066162565266) (lf 100066162565266)) (node (lf 48933703852041) (lf 1130534357481406472) (lf 48933703852041) (lf 48933703852041)) (node (lf 958547) (lf 909831590682116158) (lf 958547) (lf 958547)) (lf 918836587893719098)) (node (node (lf 123155906789520) (lf 8265060179407863906358) (lf 123155906789520) (lf 123155906789520)) (node (lf 6107603027) (lf 1130525563669954602) (lf 6107603027) (lf 6107603027)) (lf 3260675) (lf 12214255640)) (node (node (lf 62126769446957) (lf 1008911876761583680) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762026697) (lf 792708305771692040) (lf 136903762026697) (lf 136903762026697)) (lf 3359031) (lf 954848888547016732)))) (node (node (node (node (lf 1597587) (lf 7379562406379015110684) (lf 1597587) (lf 1597587)) (node (lf 1515699) (lf 8265105225299742343240) (lf 1515699) (lf 1515699)) (node (lf 6241869901) (lf 5534689831825006821388) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 3288473609) (lf 1035940071326973992) (lf 3288473609) (lf 3288473609)) (node (lf 106115691405471) (lf 9150666042126304673878) (lf 106115691405471) (lf 106115691405471)) (node (lf 16712081609) (lf 972859988790247446) (lf 16712081609) (lf 16712081609)) (lf 3375485)) (node (node (lf 102814874558611) (lf 1008922871206674476) (lf 102814874558611) (lf 102814874558611)) (node (lf 927853687049044106) (lf 138001058529300) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798647) (lf 9329000538)) (node (node (lf 162730942472230) (lf 136351656640566) (lf 162730942472230) (lf 162730942472230)) (node (lf 52232775720983) (lf 1130514569895690302) (lf 52232775720983) (lf 52232775720983)) (lf 3244303) (lf 963882476215304216))) (node (node (node (lf 79791760533807327459983364) (lf 954848890023739420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 14161191059) (lf 737320) (lf 14161191059) (lf 14161191059)) (node (lf 17248559295) (lf 136354475212896) (lf 17248559295) (lf 17248559295)) (node (lf 7584194605) (lf 828759099599880230) (lf 7584194605) (lf 7584194605)) (lf 918820095219302428)) (node (node (lf 10537312397) (lf 1117015860944044076) (lf 10537312397) (lf 10537312397)) (node (lf 120960038027404) (lf 1130494776270176282) (lf 120960038027404) (lf 120960038027404)) (lf 17249018041) (lf 85767946993688)) (node (node (lf 11068532865974057410602) (lf 8855392020763685584954) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (lf 3162395) (lf 1117010363385823256))) (node (node (node (lf 1155085) (lf 100059182366760) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 126457528238156) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 8781325800401094754324) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 47830433718291) (lf 12214255660) (lf 47830433718291) (lf 47830433718291)) (node (lf 15503909065) (lf 1130485978969063432) (lf 15503909065) (lf 15503909065)) (node (lf 1080995317645164718) (lf 7453340383171314171946) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1138732)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (node (lf 53331750395977) (lf 1130514568285077542) (lf 53331750395977) (lf 53331750395977)) (lf 17249018081) (lf 112155286667288)) (node (node (lf 16040468655) (lf 8265042170506912530496) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 747672309497905160) (lf 66526963769417) (lf 66526963769417)) (lf 3162411) (lf 837755296490520604))) (node (node (node (lf 81605370723245044590002182) (lf 1116992771199516712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1126002723126591642) (lf 1008922871877861460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1958119) (lf 8191327227616722354196) (lf 1958119) (lf 1958119)) (lf 3441009)) (node (node (lf 13745439023113) (lf 12885426220) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101460473106039078920) (lf 1130485979237498892) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 811091) (lf 12348686404) (lf 811091) (lf 811091)) (lf 12483387450)) (node (node (lf 123158188490896) (lf 8486457137089800208438) (lf 123158188490896) (lf 123158188490896)) (node (lf 14295916691) (lf 138001058758704) (lf 14295916691) (lf 14295916691)) (lf 3514795) (lf 1008908577555300376)) (node (node (lf 91882494582086001678942224) (lf 12885770304) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1117012018962530504) (lf 101164197117960) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3522875) (lf 85769020866588))))) (node (node (node (node (node (lf 548869) (lf 7527091322972686172188) (lf 548869) (lf 548869)) (node (lf 131954281685166) (lf 918844281186779208) (lf 131954281685166) (lf 131954281685166)) (node (lf 51133398212635) (lf 1071957875511640072) (lf 51133398212635) (lf 51133398212635)) (lf 3277119)) (node (node (lf 1302667) (lf 1080966172666970152) (lf 1302667) (lf 1302667)) (node (lf 4362575901) (lf 14227947604) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 7969741119849947774998) (lf 16040911015) (lf 16040911015)) (lf 3473779)) (node (node (lf 10330573011789929414664) (lf 109958276907052) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663051) (lf 1130507969470382092) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1071975470918910040) (lf 2056403) (lf 2056403)) (lf 954875280517398604)) (node (node (lf 56628540203047) (lf 8855401025763917086774) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995510293) (lf 1130522265537675312) (lf 51132995510293) (lf 51132995510293)) (lf 3260681) (lf 1080969471201902616))) (node (node (node (lf 1409392645) (lf 9150449837458353291292) (lf 1409392645) (lf 1409392645)) (node (lf 34638307680295) (lf 1008916274136957000) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820749) (lf 828743704692031500) (lf 6241820749) (lf 6241820749)) (lf 3342667)) (node (node (lf 11879456909) (lf 963886874261880872) (lf 11879456909) (lf 11879456909)) (node (lf 864796144299262110) (lf 15435874394) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030076801099) (lf 8781623039076013375510) (lf 61030076801099) (lf 61030076801099)) (lf 3506557)) (node (node (lf 837756402512576650) (lf 117653784674348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535388921869) (lf 1130488178931875862) (lf 44535388921869) (lf 44535388921869)) (lf 16577781975) (lf 15033171979)) (node (node (lf 90068884478223274941366282) (lf 105565599039546) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104419557713788950) (lf 138002265882692) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195157) (lf 13690830872))) (node (node (node (lf 13422952585) (lf 117658213859356) (lf 13422952585) (lf 13422952585)) (node (lf 105015642742935) (lf 9150539935839179931724) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 828755799320117260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359067)) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1117024657037197418) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 972878685722574886) (lf 61030076833871) (lf 61030076833871)) (lf 10470121500)) (node (node (lf 4228112411) (lf 131948912394284) (lf 4228112411) (lf 4228112411)) (node (lf 6376005711) (lf 1130507970409906202) (lf 6376005711) (lf 6376005711)) (lf 1007723) (lf 105557411561496)) (node (node (lf 4228259887) (lf 1080966172667232314) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 630578719991365640) (lf 66526963769431) (lf 66526963769431)) (lf 3326235) (lf 1117015860944044056))) (node (node (node (lf 81000834017446539126980612) (lf 126450682658856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638576115739) (lf 131955086458956) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321437) (lf 828755799856988180) (lf 15101321437) (lf 15101321437)) (lf 3424615)) (node (node (lf 47832447049751) (lf 102261695397932) (lf 47832447049751) (lf 47832447049751)) (node (lf 126458200129730) (lf 138001058430984) (lf 126458200129730) (lf 126458200129730)) (node (lf 1657386792662171696) (lf 101166881570864) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 954863185889493046)) (node (node (lf 15100797085) (lf 7822320307239519846454) (lf 15100797085) (lf 15100797085)) (node (lf 101553310987325458780586000) (lf 1130500274902138922) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1157561459784024256) (lf 7113900056)) (node (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 6494019600652427411464) (lf 123709622509781) (lf 123709622509781)) (lf 3391789) (lf 85769020833820)))) (node (node (node (node (lf 548875) (lf 100066027552796) (lf 548875) (lf 548875)) (node (lf 3959873587) (lf 9150503904843137646664) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 972852292208853000) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 1695903) (lf 1008911876090232872) (lf 1695903) (lf 1695903)) (node (lf 35738356244535) (lf 1008923970718351446) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892553) (lf 7969786155846221561878) (lf 1892553) (lf 1892553)) (lf 3424633)) (node (node (lf 50031738724379) (lf 112156226453548) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979607107) (lf 1130534357749841932) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 972888576092618820) (lf 991349) (lf 991349)) (lf 1117004867103031372)) (node (node (lf 88859811120685952352403462) (lf 8855446061760190873654) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510599237781) (lf 138001461477438) (lf 121510599237781) (lf 121510599237781)) (lf 3195149) (lf 963880277192015896))) (node (node (node (lf 188423) (lf 900805693421453340) (lf 188423) (lf 188423)) (node (lf 65425170161703) (lf 123158724870216) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305037) (lf 666609716033650700) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 1204243) (lf 1117009263874179112) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702576) (lf 16107044954) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 109412288176133265261609034) (lf 828755800259641370) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 100064886702104)) (node (node (lf 10478164998020038606868) (lf 14362001452) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 59928820162629) (lf 138001058545686) (lf 59928820162629) (lf 59928820162629)) (lf 2039929) (lf 16107266160)) (node (node (lf 102266259726474) (lf 8265042167208377647162) (lf 102266259726474) (lf 102266259726474)) (node (lf 14564384919) (lf 1130525565817438282) (lf 14564384919) (lf 14564384919)) (lf 3211543) (lf 116555346771992))) (node (node (node (lf 221195) (lf 123155772080156) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 1008918473160212556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269340878) (lf 101164465651724) (lf 123160269340878) (lf 123160269340878)) (lf 3490139)) (node (node (lf 10182728842672787832836) (lf 16107044904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 42336097181763) (lf 137999045009434) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503521126143398363182) (lf 972868784883269670) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 100064886702124)) (node (node (lf 6375858207) (lf 16107044908) (lf 6375858207) (lf 6375858207)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (lf 1007725) (lf 131948911853592)) (node (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 7969660047360073564168) (lf 66526426882073) (lf 66526426882073)) (lf 3227943) (lf 136347495776280))) (node (node (node (lf 918820095555379338) (lf 837769590141796392) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 94905178115550791936065562) (lf 963886875604074580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7181492323) (lf 101165002522644) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 84023517546408279848181766) (lf 954868679756480556) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 48933703852101) (lf 137997836746760) (lf 48933703852101) (lf 48933703852101)) (node (lf 140753663541424) (lf 972874282441408560) (lf 140753663541424) (lf 140753663541424)) (lf 12214255627)) (node (node (lf 15101075613) (lf 109963377180726) (lf 15101075613) (lf 15101075613)) (node (lf 101553901350691461164236816) (lf 1130514568553513002) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3219847) (lf 918834384642424856)) (node (node (lf 62125695688745) (lf 8855401031261475225664) (lf 62125695688745) (lf 62125695688745)) (node (lf 136904298930391) (lf 7969759126551875895304) (lf 136904298930391) (lf 136904298930391)) (lf 3211569) (lf 864776894657429532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822257242551085383708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550856883) (lf 954873079279550536) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 972852292208951304) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 1140957193) (lf 13422362664) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893667069982) (lf 123159664394326) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2040049) (lf 1071957876451164182) (lf 2040049) (lf 2040049)) (lf 3539321)) (node (node (lf 85232590957989897477251082) (lf 1080976068271767596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 99740291233317385788735498) (lf 1130496974890811412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147479) (lf 116557561544788)) (node (node (lf 126456052433063) (lf 12214681654) (lf 126456052433063) (lf 126456052433063)) (node (lf 120960574963860) (lf 138003608961118) (lf 120960574963860) (lf 120960574963860)) (lf 3326221) (lf 1117002666804314136))) (node (node (node (lf 22541666230281) (lf 109961632350236) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512780695877238806) (lf 13422641224) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 675616914483101708) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (node (lf 12953575609) (lf 15033253984) (lf 12953575609) (lf 12953575609)) (node (lf 7315742797) (lf 972878684917268506) (lf 7315742797) (lf 7315742797)) (lf 9329000472)) (node (node (lf 14832345243) (lf 737324) (lf 14832345243) (lf 14832345243)) (node (lf 100344827939109294114897932) (lf 1130522263792844822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 206716307144792) (lf 864776894657298456)) (node (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577650839) (lf 138004682096720) (lf 16577650839) (lf 16577650839)) (lf 3424537) (lf 1008923970718318616))) (node (node (node (lf 1269899) (lf 9150666010240467468316) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 828744804740546580) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408225)) (node (node (lf 14295474325) (lf 954863182198259756) (lf 14295474325) (lf 14295474325)) (node (lf 11953832472922519257092) (lf 138003608412254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957436235982) (lf 101166478917674) (lf 131957436235982) (lf 131957436235982)) (lf 136348770959404)) (node (node (lf 1826975) (lf 837769592289312822) (lf 1826975) (lf 1826975)) (node (lf 1827023) (lf 138001058676774) (lf 1827023) (lf 1827023)) (lf 2056413) (lf 102258474057752)) (node (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 828747002958528520) (lf 66526426865737) (lf 66526426865737)) (lf 3424553) (lf 16643981336))) (node (node (node (lf 253963) (lf 1008906378532012072) (lf 253963) (lf 253963)) (node (lf 1126004372998078634) (lf 1008922871206723668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1612353545167495266) (lf 81369229721620) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3342703)) (node (node (lf 117658348609682) (lf 105560230330412) (lf 117658348609682) (lf 117658348609682)) (node (lf 1477229061658452036) (lf 666609718516678668) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1007735) (lf 104465953325118) (lf 1007735) (lf 1007735)) (lf 102263910252602)) (node (node (lf 123158188507292) (lf 8486421108292781178934) (lf 123158188507292) (lf 123158188507292)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 900822184887795736)) (node (node (lf 62126769446953) (lf 8855446067257749012544) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930377) (lf 792708306576998408) (lf 136904298930377) (lf 136904298930377)) (lf 3408183) (lf 963856087935975452)))) (node (node (node (node (lf 13020315786) (lf 7896071240443822080028) (lf 13020315786) (lf 13020315786)) (node (lf 1466517) (lf 963880278534307912) (lf 1466517) (lf 1466517)) (node (lf 6241869853) (lf 5682263784414951669772) (lf 6241869853) (lf 6241869853)) (lf 3408201)) (node (node (lf 5435957257) (lf 112157300195368) (lf 5435957257) (lf 5435957257)) (node (lf 105015911309471) (lf 131955757547606) (lf 105015911309471) (lf 105015911309471)) (node (lf 136355549855944) (lf 909809593470238742) (lf 136355549855944) (lf 136355549855944)) (lf 3391869)) (node (node (lf 6862900449933387776138) (lf 116555346772012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 113263389532298) (lf 1130507970007253012) (lf 113263389532298) (lf 113263389532298)) (lf 7986667575) (lf 136348770959450)) (node (node (lf 162730942472200) (lf 7379562422871689527354) (lf 162730942472200) (lf 162730942472200)) (node (lf 52232641470487) (lf 138001460625470) (lf 52232641470487) (lf 52232641470487)) (lf 3260687) (lf 112156226453528))) (node (node (node (lf 79791760605864921497911300) (lf 9150539909450900865052) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505339063) (lf 7896161338824648720460) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034767) (lf 828747003226963980) (lf 53332690034767) (lf 53332690034767)) (lf 3539285)) (node (node (lf 10403111059) (lf 123152416636968) (lf 10403111059) (lf 10403111059)) (node (lf 12953526449) (lf 1080990361923174502) (lf 12953526449) (lf 12953526449)) (node (lf 7315497005) (lf 855785095410728998) (lf 7315497005) (lf 7315497005)) (lf 963856091493089308)) (node (node (lf 14832345237) (lf 15033172012) (lf 14832345237) (lf 14832345237)) (node (lf 120960038027404) (lf 765696606900404250) (lf 120960038027404) (lf 120960038027404)) (lf 141303956054201) (lf 1035913683047514136)) (node (node (lf 11068532865974057410572) (lf 116560715481146) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 48934106603593) (lf 6272523563778688778248) (lf 48934106603593) (lf 48934106603593)) (lf 3195163) (lf 14362001432))) (node (node (node (lf 24740152582149) (lf 102258474057768) (lf 24740152582149) (lf 24740152582149)) (node (lf 16711688377) (lf 1080976068272013388) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517712) (lf 6494001592850987663380) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 30238650343447) (lf 864793387331960876) (lf 30238650343447) (lf 30238650343447)) (node (lf 15503909059) (lf 1130488177992351752) (lf 15503909059) (lf 15503909059)) (node (lf 131407076245678) (lf 93463857627178) (lf 131407076245678) (lf 131407076245678)) (lf 837769590141796359)) (node (node (lf 12819095703) (lf 7379562420672666271798) (lf 12819095703) (lf 12819095703)) (node (lf 62127843418185) (lf 137999850012710) (lf 62127843418185) (lf 62127843418185)) (lf 17249018049) (lf 116553870049304)) (node (node (lf 11745452199) (lf 8855337980866691924032) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 7453232278088559411208) (lf 53332287234073) (lf 53332287234073)) (lf 3195179) (lf 864776894657396764))) (node (node (node (lf 1187979) (lf 12214255656) (lf 1187979) (lf 1187979)) (node (lf 4362575931) (lf 9150593983432754987092) (lf 4362575931) (lf 4362575931)) (node (lf 16040911015) (lf 8781623037976501747732) (lf 16040911015) (lf 16040911015)) (lf 3457393)) (node (node (lf 48929945346069) (lf 918844280247222316) (lf 48929945346069) (lf 48929945346069)) (node (lf 1777865) (lf 1130494775330652172) (lf 1777865) (lf 1777865)) (node (lf 111830139851395718072385586) (lf 118759604551748) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 900825487919087680)) (node (node (lf 2886000675) (lf 8855392018564662329398) (lf 2886000675) (lf 2886000675)) (node (lf 14430134467) (lf 1130507971886301232) (lf 14430134467) (lf 14430134467)) (lf 3383707) (lf 102261695397912)) (node (node (lf 91882494649641645491159056) (lf 131954281152576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1117015867454570696) (lf 909828288926007304) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195197) (lf 1080949679992438812))))))
set_option maxRecDepth 524288 in
private def p24149 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15aa6c8c4ab1b22066c4364d9182862b74576814506422b7c00e8d90834f07ac0d34dd39ac62dba2f7c17f1b9a374c46541a780961d146a181550e9a0adc0418173034e0d241a685739ac62eaa0d3cd630a9a0adc15182250e9a078401881c9034e2bb45b7809d0336014403e8de31b4d15be34485ce834f04a42a682b7054608943a681e1012205546d581c900a6069c6e48de51c22066c56e8adf016a00c403e8e111c36166c0cd839b0ade2b7c22c85bf08a604520d3c0530252055401881c91c4201f42cd859d0ade15cc2ef85b10b9e069c5958ded0bde04cc71241a780a600c40e4817f1b4e12ac0cd81a7036e2b62712cb2b162e2b8c711c0fd01d1388604e809915b138466f3803100fa16742b985cf1b4e2cac6f685ef16dd161634485849a63358c57645778062066c708404b9b5617cc0258d310e8a155459485770286051459e874d00ae36446e4809103c2007457f84ef16be2d4c19081b709c62d74255894680971534025805103562d4a2bbc5f3165200bc3a28e1d039201f42d085770cea36d45a98d6316ba12ac5af84e30999387e05180429c3b0d245af4e1b805e01f46f480f09c33028403e4e178d5617e270ac08f055517be0298ddf168201f42cd859d0ade15cc2df85b1022a03c4206839b08b22dd22b5cdb502b6364405c8b171b7e04a401881c90a9a0adc6e482a31602089401380630b1a163c2b5856f0b9a17bc0c681fd0986252a709c12902293846011803a9c1f1534284850102aa1d3412982aa9c1b1a6c2c74da19b4207f2705c2251b4d38261d7846c9a6302845af468389fe154c69886829c0f38045da4e058d36177a6f1cde30b9d380e0188dfa9c030d5c6fc4dff96ba2bb46fd809d1ac115e603e85790b4537f62ce807c9bf705fc0c54df78a9a08946fb82a29bf30ed422c4df7856e2df26fac34d1be3358c5c14da580ae3692004c051036e026400445f39b6a375c2f98b689bdb02bc05a8dbb16812c166b18b488be737b43a285f31bae37c45824df38076000c0744df1836e37be2aa84ef1726138c4a74ded96fa375e0f28dd68be707946eb85f29b47368c03e4deb8d1216c26f4c5b11bc71a242ce4da38b3e355c07445f3814a378a2eec5770be507ee0fd8b4f029a2c9a0fdc14502922ce2004c1c903f6368c2f68009005e15ac59585dd1ac6069c2558b329bcf013c0288b409bcb028404e8aee9bc714246ee82229bc32d0c0a28b2c9bbf2d040a28b2a9bbb015409e80689bb71a642d64dd98076367e03e8d9f0b01375e11d81909bab19cc2e14dd38a9a068c4444dd18a9a06ca6e7c54d056a08ec1514dcd838a00c42a6807d1b46167415685730546173c11281889b3336642e64dcb828a03a26e4c1351b7d371e34c85cc9b8b01f42df869b0b35370e0aa854d03b6370615d82a68e8b1d145cc4dbf8a9a36f602b81229b77056c6c84db9816e03d22e8c5b30ce617426d4c0e9007616b46ccc6990b011d163a2874d9b5209642a68155054d1d166d4823b16ca08f459d8d991b6a2ddc2a6808303b62e341108b2500862bd407e819b0e8a068c3a64da98a9a36a26dbc69b0b4d36662a681551b6e2e6412c8d99055536de0aa854d054e3666436808303ca076c5b28d99171936d62a68db380b206aa6a5c05b1a9536c62bb85d28cdb1a843364daf847a03d26d6c5d300fa15dc2d04da58a9a36926d5c54d047a36a615b82a29b4f05fc0c44da5817e049a6d1c1fb1b4301f42f68d9f8d3216626cec34b1b37358c5d84d998336010c57a4d9781060aaa6cac1e5032119fe0f281928af715ec33f4d938aae141c1c84d918a9a0a9602b812685470a9404682a29b1f15340f484df1b1b023c1534d8b88660e422bec3eb0a8514d61c5863d0a6a15f434a4d898a2a14c26c3c10f025d35d66ba85f88747146c1d14d858422088a306c52504b6150a12ec5250abe09742a1457f8afe18326c0c37907d636026c1c379086a360606b83929aff18346bec6ab0be935ee22f86370d42195a11ac0e30469172e2e586398d2218e22dcc57d0b7135e601c83cd17a518d631a86478d56191a6bbc6471aeb1aac3454d738406080404943a58a3e0f2407183a4835707840d54d7183be06b26b7c511077e0dcc1c44d6d84f209f46b5c05903c206b2064c3b5076203226b4c0ab0085359e18280488ab31564217817702ea05541614d6585920c6a6b1c05b06a20b241904d6183fa357e2e686990bd909f62a6827c9abb0d5c0b083b508a1356e042808f02e9356605480449aaf19cc2d94d5586a2354e1728d51890214326a7c08b003d35361a882e29a970d4c1904d4986b6024a6a3c42f067935161a2836a9a8702a40214d41816e03620bec42f068105de0be808102ed34fe2a689d49a7b02b415f820a95e71a64316431b80b60d4418d445395da1034579444f88a6023c2274d3b86fe34e61c0801e9a6f154c157869f0d42183a69ac51907c214d2699c4370ab534c6355869c9a5f06f42f4c5530bd21a043524d2d885e156a695c549083a0c2420a4d298a1e145c1e785349a4f031c0904d258a1e0f7429b4d238a1e146429a4d21850e0a2447c4d1f904a0a143ff4d1d86f60df400f4d1b8972232268cc4bd03ea13a2135c54b041e0a3c13f826a9a2f10642a4843d06ee104268ac1f5097a06f2298c50f0a61295e1af836514ad) (q (ReplayFast.packedGroup 6 0x2d0a6f1c1cd03862dfa6d5c08f011a0d345978bba9b5307545bb4d9d811e0234597c47f09bd2c8e0168b230ca6174c0c48011000a36a2591c02d0b1216d46f94b1d869e367258dcde303192c4e03e82970b3e2bce339860692a70d2c6b18b32902b2dfc1168b2c8c1315340ed8dfa8c0702d40a2805104d208b40898e651bd6170201ac03915e6066c01a8b7d1cd22da428485011b862e3c1278603165e08b407e8101163a2e543048b4502a204cc6df46098a9a09a417f89528c0714240a980f50bcb02dc11145c78ca6179201acaf3033600d40e081d10396170c7348dc316d5170e2a68b670ae301640d9403595e614bc01a436f82fe0a5c30286090d12194c2e785a1031e01f4238834f1b3a077426f430b8b862d4201ac19b006a00dc01c802d0a1214041858dc3057e02b4130825701b636940a9817302f615c42e3845b0aae08840a08b1300aa393c027814700da08340ee832309c22c9459183490af20dba2e3c45b0252089401b8039005a155c06581411ca20154727804f028e02cc036820d03ae077419184e10b8e2dc413481130b7e1a6c30182988b8f051c027836f0c66182c2d185c700fa044c1a485c384d22dda2b8c45b015a0afc6e1802d0aae38e40278221163e050408180551c9e2e84036820d03ba11a419184e1174a2e7c5d1834f06de05242bc430b86162dfc6d58b2d044203f458d430b805a153414682211636040c07e8b87165a36945a18147061606c602c81b0861736945a18b1b0aae15345b38e6d02fe0c2c581814102562e041a08b8506622052185cb1b1b4a2d0c059804f00aa029471781130b8216fc2e186890d3619cc2b8859b0bc6005c03e81a9058a0d0c1858321170538be0a9854d025203340b9817504b203ec1f68e2f13511876344861c9cef13ac69e4e7584d20a62738c4eb04152d6e02a8dd095e72bcc1108b56962b077457fc4eb09b52bce5ab8b1501fa2ca46d28b3d0aae2bcc57f814102562d6c1a08b5f066220ea579cb1501fa2ca46d28b3d1b562d640a3804f02a6040c5b08037007200b47388b551b562d640e38af29ce7166c03e4af3814a01546d28b3d1b562d640a3804f02a601b41918af302f609641d780fa95e7116c2348b5f16c60d1c03e8af306cd39c605282bf02f6116c2348e4f16be2d8c10681c1068e138403e836d15e72bcc2cc4e6f8b4e033a736cb6704d22dfa735c0591c9539a62a68e6180b23982733c5850b21399605a80e89cc709a40d2441388320ddc21e84129c9315340ad81db054d38de02881a49623040c0808b108d1f0a140f882b28247392402b88cb046e155c284854d0a0e27540a881230266088c71b825b13fa1f44565827f0a1e252c0f882b30c221a443478397150e0f6c29b4e6183ae06ca725c54d1c9517ee35085fa9cbf09641284e5d8c66182c2cb45958bca194c2ca4e5b813e2d2a727c0a7040939267278e491625396602a80a700d1395e6e18b429c9f2d147278e559a862b7a727ce4f046e232c72887d09ca738f43084e51805a032c2ab80fd007200dc0818b27169a08f40a98241168e2cf40e8819b168602b40bd817308d205045a78b4b00aa053c1a3820d040a01b427081d706460da46f385798af218ca727c0cb1c6e08da725c1df036538de2848e3384b2088a4d1c5330beb154c34686a10d3d176634085d8846f265c7258e330bf2268c11b8b131b4a05446e48b1115f608b458e8b15057e06440ef8b1b0bea2c5a11bce330e5a17e44d188cb0a9a08dc6d281511b92048c0b580430fa2393c15f8ae701fa38da727ce4f15ba2cb40cd8039165228dc24781949c9f03f41168ad915ca2b840c881df15c617d60db894a846f08dc7278a86846f38cc69f85f91346392c5a287d1057e2d0c567820f1196155c066885504be05040b78acb156e146469a8e1f0d162b7c355819b01fa17d411b4e4f9c96155c726c507072d392e2a68e491c8f015c7234e4984422d12717c5570a0e38ba29ac50f06ea0f6c20d85349c8707640c84e418a9a0ad41514de58a123792025c04b16a9192635086489c67390c4fe872d1c661f4472482b71c72390458f4e499c920adc5a34e498a9a391e05c8133024938ce2848e33171d39160fb82ae9c87265c2a682ad05462e3c71c80db168e140428382611c8610ec3e880e3153615041dc4e4380ae15345d1815d024e02e458f87d11c8303f471fcd4315d138f6348868e9c77168403e4e39968e36945984e37965e38d66d28b448c6f1a8431b4e338446124c5a24e3183662daa2fcc2ad0bf234fa4d1c54d1345274e27189d29c5f0f9c1c949a38bf2268a716c0310a9a369c0d98b409c570ad45a245f9932e0a3c4fe457f855e15fc2fc4e29973a0d345d24e2780ae38462a681b09bf7056c1554def82a237226d2c1591b4937b602b854d0042008c5838b1f017204e40924ddd814a37722d3c5a70d36160a6f2c4930445377e5a084ab169115ae6ef87450ad607ac6f74ddf8ad607a46ef886d16ae066c0248ae688a7114c56f4ddf83d2373623f81928ad707ac2b58dcd0095124e05c8dba8093010c024808509be124c26d4daf82be36ba2b5c56b1b9b07a43a64d6183d20714018817f1b9a0d0c26f84db08e213846b08dfa8ad7350c2b54d91815205ca2b5c94b034e01dc03987451b6a36ac3a68089012236446ef8ae30336) (ReplayFast.packedGroup 6 0x2142038b6f039e01f42ce859f0d1219cc2e786070e9a38b415582a7044a2b5c5ae823b17212b5e0168da703362e4415a8b828e9b10345d881cf029209a414c82250322103e1348149039e0a641128295055a10342ab855516ba08b474180fb1c1205ea203c08b1ba106e66b18dad175e101c2078ad70e9a013c0168545176a027c1a28d47012207040ee81e703d2078c5c48b6317462dd40cd817f028e06bc03e84710b36167426b869b0d1213842ef85cf1b4206a46d381b9036a12b406d4d5f833607fc6af8da69d0f15342b84b97856a2e5a581c09d012e2c0a6d6cd4703d238b46a381e703ba07040488405081610340a4874d009e36b46b18e86845308a403e4e8d8c5a0da2743c02d0a8a2b545d58b8316ba027c1a3817f033601f40d785990b36167423886990d361a2426b85ed0bbe173c27081fd0352062425c81b508de036a6d6cd4703c610346e94d4786b23a223a6cdad0e9a07a46a38ba28e9b351c5d1874d172d36b66d68e8703d238b2743ce8706aa3a2626d848b09bd3a1e6d6840d173a07a43a68b909a8f15341348d4716e93a1605280929b5b15341348df31a8f01640f181b2845316742c2803e80130544114809f1696351c2a689cb02aa08a404f800904d22e7a004c0090452027c6d5ce6b16e1351e114809f1ac62eac2068229013e055c5da42298012023c04682291ac62cbc6a3422982a200247358de70286023c046802d0452054c0aa81571cfa36ac03e859b0b3e1a6c33985bf0bbe188c3288b2f1d0e04547428dac9d0f358c7448e871a7e02d408c82691d17059c5ce4e8796763a1c5d24e898a8a2b4c5b58dd316562dd45bb80b502322ab4141839e9d0f02d413481189d0b045408b80b504d22cc269fcb31166608c418b49538a9a168e13489ca8947168c03e422982a200247358de70286023c046802d02a605540ab8e2d1cfa37cc6d5826900fa166c2cf869b0ce616fc30389531ac63a047418229016a044a114c2690a8a107c1d08baf15aa102c69f82950532128c254828704510e86134854d07413a0e59c840d16653a065dd840d1b35396e7358b2f1cb539f673e81cd039e2cbc5d24e7d9cd62dac5978b129cf70d145db4e5b9ba60d345bb4da9962636a26d5c08f011a2cbc58e8dab06dd38b65d18d63081a2e726f9cdd3081a2dd26d6c0b5165536a65b581cf1749351e0048e6b02a22d160918ddf16a10c5e2558316962707346d444a7844a0642250cdcf172d0e8625589d4846307341348013002a046418781a8845308c41148682873f02d420684a70942046408a84470896099c21283a1073e1a0a582c1f303ea224a4a9cd9d001121be2cc807c8dc7378c0e38b6a8013054c004460586962c122fcc5f903a607545ac45f996ca07445d2436f9ac62eba117ce6916e1036e11782270d0501ae25589c48013002404680870a9a036c03541af9b5a062a06dc00902ae2ce44a98b2901b60544593804f0286023c046802d039606bc59d84df08e20dbc0c585d30ca6168403e809f16690dbe0cd8aff165906be0048157167205445938d63166610340b3c4ab1559036e04680870a9a05fc035c1b316550026284850101b639f40358009051a095c0b3822d06de351c2fc41679cfa01ac004822d01b61424280828d04ae0dbc2fc816702ae153473d8b7504d221ba0b3c02d03a208b41b7809d02ce17e40278151028602340438e81035e0d3c58941af8a9a06bc1854167811e023426f84db08e213840b3818c8bf307440a88143011a021c71682978b9e1a24302829686df08b40e881510286023c016819b1be617e45a28b43057e39a472d86e306de2d02728c26912b937ce0cd822d1a8f023474082690b861bbc15f89648ddf39a45b440099cfa351c004819b171e2dfc15f8e82801305446a38b471cfa036c284850104ae02340ab86ef00d637cc5c780091ca12bfe047808d15fd39460a88b471ac62e74206888c801339440a18081011a021c016854d02ca0afc40a809d1d0a2e941a781af16d600240348b069d0b0714047808d09be136c23884e10316059e6af81fe80d7036c0a8808d02ce055c0358e0f168d01ae0b382ad1cfa036c046806b0336383c741c081011a08145bf406b811a036c0b386ef1cfa021c2a68d4700d6072c718406b9ca202d40278143011e00b45cf809f068e01f42cc859b0b3a1a6434d86890b0215b42df86230b9e062c2388d63173a103408a812900d60b1400382e505da00fa035c081010e00b400b831100420c8c0358b068d0b1a8434284fe9be7358c5ce840d1315351e06d808d1c1d1bbe7078ba282cf0ab473e80db0a121404146822d04ae059c0ab887f010202340cd8205171117e60ab8b4e82cf17e4116898b03a20ab40b3815102860234043802d0dde3a1421e84431326358c7418b4900fa0c242ce897b0d12351c2e78df31c593a163778151028600b42ab8d6316920d2c184897b1d0601f470d859d00221a242e781891be60cf2741c1511cb5059e4c58143009e02d42068e81021e203c0b38993087a10fc70d809f0ae53a062a6895c9cff15344c5828f139539f60ab8b63011a036c7078b5902a22cf42a68e7b16a609a44e5840d1ac62d7273dc08d010e374273cc5850be1367e6cf80409ca30234043854d02fe38c2717c28f0f0137ee7348b769be70544046819b1c9e))) (q (ReplayFast.packedGroup 6 0x166434c8581007e00140d74167815a05d200ac0db0116024400a8d6306b22e742028dd102ce2daa239c31706222dac19384cd160d04466b18b9d058e2e6a00ac34301b6013c016854d028e0d642fc807d0b36167c34d86730c4619446b18473002a168c2ab8111088e0d741888a531ba6133419e4111975e2dd418884cd064e2c3200ac02d01b60d641a1804f028e17e403e80090b361a6c2df859f0ce619446b1811108e60bb42ce86890b9e0b140098015023209a4568839b05ce11c40c7828f0dde0afc4f94ad1828e0d0c048808b0a9a112c0d98b748983166c34d85df0b7e051c0278d9b1bf608c42604111828e0d0c02785450a9a2b445b18b5d16ca112c4e58aad088e0e6c132845b073e0444594447381b611cc2608aad14520b6c55384c30bdf126455744c18b361a6c311834301b6013c6cd8311064a2ea2239c59b0d3616fc0a3808501b6013c00480130232045413481290dde10ee15f817282230214284850101f605ec15f824e81b72e1c2398e9501b604446cf81e5165e17ca088c111170e3a5a06dc11101b610ec6fb84c11c52013c0048b5f170a38240cd8d63028a2eac1a685ef1cfb36d45b84e299b8613066fb84c1170e3a746b18e289bef3a545c384051d32367e5c38b9f02233a545c3811116b610141a48d9f0be62dfc0e48e9a9b3f04440ec8dc3170e3a540888b5b080a0d2473e8e9a8223036c0048e9508aa116c22c839b170e15542a68d9f080a0d2474e8dc309de3a3c70083ab1c1e07846fb84e31d3e05140888b290336221a74fc4e30692013c016807d0b32167434c86890c5a16c41b68b6105ea066c2f78b729bef013c0868de1165a02d46fb8e1a9d3b17e474dc0db00123a5422c839b170e013c0168ba19c020eac5988ba1016a05140808e8980fa37a40754d9f9d2a367c0e08e889b3f2e1c74a8b151d32367c6b1834517393a660f48e889b3f036c0048e9508b22e1c027802d16b22dfc0cd8e0107562cc45d0814502020bd46cf4e979b862e7a190c05b06413a561ab80da9d1f07240e98b549c0f39a45b74b8781b600245c38095013a025c04f8b851d1e09a4585805506ae3a446b18e069d2708b425589589c0f0d5c146843b0a1214042a68bab1c0e38245af8257045a2c544ac84ab176d3a460ec80929d1f2c2c2668b709d0f0d24716cb5b1b352e1e6b18b869a8b0bc41b34bb380b60c7c0ec8093014e05f25c3cb8704d2036c0048d4506862ecc7008e2d17632d6c5d88349175538b6599828d0a1214042a68b5d04ae3846116895c9767036c5c38d4504d20d1418680090686116421d80090a9a0eac3bf8e0902022eca6a2cb87039a051c06d804f001200b403e859d0d1216c46a283a11c020d5c5998459016a0e6c1d580eb02022eb26a2cb87039a013c0a3802d00fa167434485b101b600241ab84590736373c5ad8b611a8a06e47008b329b9f00241ab8459073600b46e783ab016a03ac0808bb89a8b036c004835708aa116c22c839b170e07340278147005a01f42ce86890b62166c34d85df0b321a64316826908762d840bf81a9061206e46e7847d09ae13846a28e099c0e2cd26e7ce01167506e60a3804f037136b622d836c9a8f0d6c5ad4b9386b62eda5c3cd6317262e1c1a4834d17552e1e5c981d5028e036c0278009005a01f42ce86890b622e1c7358e0106ae2cac22c80b507360eac075810116e52e1e5c980db09522e425b0c009005a38041ab8b2908b202d41cd83ab01d604045b04815805a20545c38b2d020203ba5d2c357172f02b40494b9183aa013c0a3800916a638041ab8b9116552e4e06d8ad7176239ec5bb80591c962d9414685f9028e013c0048e0106ae2cec5c8c459016a08b41cd8e1a95af0d6c56b8b5b83ce2cba56bc00906b611640a384a10e9a38041d5860716a62dcc5b38b2b0202066c56ac22d16451d360e381d116a9181e0f18e8889430d6c58a41b9816a08b470d40db9ac606e406d8bbb175e128404e809717122c346e18ba30c0e13360eb8b5a894306e406d8bbb175e13345d18db516ea12ac3a68b63094217ca3a6c0db0e9a2e240cd88ca8e9b00242a681db172e0a9a266c1b901b62eec2668e6b0c0f0e845ba44cd8372036c5dd834d009e051c01681d500fa166c34d85df16c612a45ba84ab04d205fc0d444a980b2384223acdcf172511ce04e809f173e370c5c2440f80962d5a205c0a70681101e22d817a880b1d145d242958042019a133c4c310a1036e6b181b9081a10142058b1d0292013c004802d1756027c06d81c100fa167c339860704ce2dbc14a8b9d03ca076c5ae8b830533066c2f74295810610345d58bb10aaa1534134829903b20a5214cc40d081e2ec2133cb1d009e05245d5809f005a070403e85a10ca619d40448bb115aa15142aa854d03c2392c0eb8b9d16ba13bc5c184e3033613344eb84cf1b42099c132847508e612e434140db881a2eac04f81b9176210142058b1d0292013c004802d080e3a1c5b781cf00fa166c2ce859f0d361a2433985df0b9e181c06d8299173a370c2f9429997562ec42aa854d04d21bf404980ad052b13bc5c184e313ad036e0e780090a9a2d7406d8b9d05560a9c1128ad681b72d740bf81cf15aa0524027854504d206940d48295053212e414284a901b5101e2068bab013e06e45d88b1d0292013c004802d0a9a) (q (ReplayFast.packedGroup 6 0x24420784d38906064a207c01306ae00d408b85f9013e024404580090a9a134c6d28127015e02e40d98d63006f0d0c0098123005a00dc028807d0b3a1a242d885a109562d74599840f164116860168b3b164a103c5b2403786860244045802d006600dc5a98b2b00a608b403e8de91c49134e009812316a2358c7348dde8983052c59d8b3308eb12ac595440f845a388a18acdc9161d0c2e0e88b528463015c5cb420b86121c4208bc3591629036e0098009012e027c5858dc9169501ae009854d168e2dac02b81b2806f15340d98b6e806b052c0a78b391b4a2d3a009c0db00261f0401b88bc8027036c009806b046200d43a285f30416045c70e4265805a357a01ac013006a01ac1188e7d068601ec06d804f0a9a2e145ad8b5f0336358444181a3117108be73f89f2841737d45c6406b8026036c0358231045e17cc10588bc845f00d4117849d16bd08be035822f03860024118854d03d20aac11282a7055a00d4027802d0336369c2e985cd0ca61a642d085ed00fa07fc0a484e10982136a118c035173e134c117c0351b5600d45af806b01b6045e0cd88bc80d700d40098b84806b036c00485090a02153401a834306920d141b78d9b1d0e3a646b18e01173a2d7456b8257166609a41168956806b004c06d8555022e13bc01a85f30e8a01ac27188bb0417066c207406b8026045c01a85f30e8a11d4027810d001200b4035807d029237847008b8880d7166c34d862300d62d9c0f085c280d7358c5c180db009e0c5c1638b80806b004c2aa811709de036c10586f7022e00d47358da9009e00b406d80130aaa13bc1058231028e01f42cd869b0c46177c2df85990d321604086854d045d00d60358009062a045c10580130aaa13bc06d8b29022e082c009855509de036c37b803500b2045c2fc804f005a01f42cc86990b02082c6cd8b650336099401f82f117510996027802d00fa166c34d86230b7e036c003800300420c4408a8b0f064604a40384035822e17e401a820a80d7082c0098555022e13bc06d86751cd636a4118814700d508c62028b6b09c6358c597406b809e00b403e859f0ce619442cd869b0c46177c2df85990d32160473580850026155408b84ef01b60434004854d06ae01ac132822f9b362ddc1858231045e2c6a33ac35715a2036c08b80130aaa13bc1058d630bf20244045854d0cea10145ce84e3155212ac71846758122022c2a681b3006b013c016807d0b361a6c31185df0b7e166434c85810026155408b84ef01b604342a686f71b362ddc1858231006a08be4e3835f0621082e0098555022e13bc06d804f005a2dfc5c68b0d028e358c0ea80591c962e0c03e8b550b3a1a242d8820b0cea2e244d6822e8ceb002422c83b507360eac40a422f828e013c01681d500fa168432986750b3e19cc328859b0d36188c2cc86990b02036c225839b088e133c1b28363045e0c42105c0130342082a4d6caad09862aba08bc1170b470d6474c4117822e12761ac8b5a822f00241ac8117062b051c0a28ad11bf22cc208bc49d06b2036c027802d0b462d646b18607033607145ce8b6b00fa166c23e869b09be135c2df86230112020c2708da1036e2c1c0368069064604a418a81a3022d168e06d854d0b4612740e383590c0e2d841788b6c893b004c06d854d06b2181c569403581b6013c016854d135a046458d8003007e00f424e803513912d86027802d00fa167434485cf0b361a6c2df85990d3217b42c080db16a62dac0cd84cd007e11c4001800509ae04640c484e1051e07fa597cb9d09562aa2594c6f708092c6e06d804f005a153408c89c70006004401f81f303492c362a68ad39cda272a37bc4e3155d11d62fc8e8f0e89082e04885c2802700240098e6b03b2082c1a184751cb62cbc58e86f7080a0d3456946f7963a036c004854d00d609a437b8ba495a72ed45d58bb308a911d61a18349068a38b21cfc359176d082e105801308ea0e7a260c35b17690e7e1058b9f01b615342d1820b1b56004a035c54d16ea2eec6b1826900d62eba105c20b0026076406d8009015a1c84049420b9b86082c1ab8ad08417004c735820b01b60e7c5b584051ac63a2a1cfc0131cd6082c6d4804f005a01f42cf86730ca2166c34d85bf010a036c004854d098209942d1835716e90996735804f0a8a153422589cb155a111c1cd826904ca116c6e98ad3073e2cac07b8175015e384a568c14702922e8a105c20b002639ac5b48b8f09a7036c4a9420b810a004c0ec82bf0416134c0c940139b86004a239cb1b00f900560e58da68027004c00a8b9e845f28a401682c5000e0bac01e803f092a00d455840158026036c2a689cb04d208ba009c473002a004c0278009005a0d5c22c8b15073617e45d046ef8d36188a00ac01508e70d0c1a48345162a366a00ac1470026036c0278009005a005422c839b162a17e403e859b0b3a1a6c34485bf0bbe188c2d88dcf16c2358c70081b91a7e2e44056843b80b2075c049411180b60c7a00ac3570027036c027802d002a0dbc0098ba30292358c5ce8b150bf2101403e859b0d36188c088847286df0d1c1a2836e8027005458a85f9009e051c016807d01b6153400985a30b361a6c31180db009e39a46e98311064a2db2009c59b0d3616fc0a380db009e00240098119022a09a409486ef015a10ea266c02d00fa) (ReplayFast.packedGroup 6 0x1534134803716ba384459940378a12140412b803704d2036c055805f024608b41d08b3a824f254c2068e83045a2d8a02fc2690a9a1b7c370895712b20c34206822709560c3c05a8b6517760d5c0bf8459073606e407885b30b6219cc34485750bc6170400b81a50226017c0948069161d048e1d08b6481b700242a68ae115ba3a4c57a406b822e2d142848501008a095c01b8b6b16de2d4c5958b77045a0d3403c835708b20e6c0dc800900d62b8a03ccdf3131501160228117168a350c004854d15d22bb457a8269095627147008452808b00dc6f3800915c62dbc5a980ab0062045c5bb834d00f2167c3398651008a38045ba404580122b8c5b78b77069a2d04206844708961f041e48b730602011203cc07d00d72dc404d8e1f160100de01b81cd03962d6201bc30b16d5004e0ee8e70801300dc6e18009002606d401b4009806e004c004854d03ca0aac11d8de5006e004c004854d03ca0aac1238e6b01b607ec6a3839e8027358c01b854d00f2015c0d58079001201ac01b801302460c7c3a281b31b9215ac09384ab036e2c22093c54d00ae002409380af1b7e04a401b84931b4a01ac06d8073162e08c4595802301fa39ba14cc6730b5501e6035803700262cf45a18db50026036c0398079006e00242a6839f168207a415382ab055a089413284e106b2136a0dac1b50be5036e6b1803701b60a642f985a3006d0a666e1803681b700dc284850101b60a646d2840b1c92182415a82528533027401b80131cad036e01b80db03820a646d28e0e8533153401b800903820a9c0098b3d038a38ac5a140db806e153406d805703560a6403580370026048c01680330a9a100c3a281b3069a387426384c51ba6066c44481a31bfd100e06d831f806e36940f48e0e8533036c01b831f03c20a64028805316dd0a66009812300d600dc06d831f03c207a40d98745005a01f42cc86990b0208c4255829916b90c7e6d28e0f006d036e035801316862d2459e80db068a2d2a06dc19b00262d240298037001200b42a6807d1b6a16741cf8b410d1207a42e78e0b055501ae01b801300121424280854d03b60a9c15582b51c6a094a01bc03701b6004c01b8e39168e153402b8009024e02e458f80fd015e01ac205812300a6100c5ac8e6b16d60c7c255840503ce103c204814d1a8e2e8a204c02d081201f2207c34316b51026016859d0d1216c425380e88807014c00980371c722d1c2a680570012049c05c8b1f01fa36fc094806b081637b45bf85770b061a6c2c78b9f1b922c1c1938064806f358c01b431589c60da20dac35516b500de0098123036a00dc735839f1b4a13040da80371cd60e7c2a680570012049c05c80af003a01ac2058da5162600b42018b3316422dbc01180fd00a20c5403e834317610c5601685990b3a1a6434485810b620c52201c1b5006e39ac1cf854d00ae002409380b9015e0074035840b1b4a2c4c01680530806102403e44038026048c7358227005a00cc2cc859d0d321a242c085b1080612ac58b8e25004603f4112803d01d60bb41cd819101220b8a201c59d0d1216c42cc86990b0200b4592802301fa0c5601e80eb05da0e6c24182e6806f06d403580130012155c2aa854d0806015c6d28127017200dc0a58035165a2cec599835708b237241d584ef166a0cf457e8b3709c60c9c58887a4806f01ac0da85f90806153402b8009024e02e42058da5006e103c6f84037836a17e4035840300ae3694205854d0012049c05780b9006e389c18a4409869a39ea18ac54d00ae002409380b9015e36fc0948da50ae6168418a440389520e7a113c475167506ce5c18b6709562e3201bc54d012206cc01b41b586b22d6c1ac800900d606d402b854d024e007423e84d709320b920dac74d002600245a18b49167a02740cd81b508b20ed41d58b27169a052c1168101164506d60098607168205fc09184a5095a014c5a1819b013a2b3c01685450a9a00d45a78605035e01f423e859d09ae1a2427085cf1b42369c0da81a30a3a089c4e5840908061a0a207cb5d16662c840cd822d01fa2c8a205c0091b922c0a118c54d00ae002409380b91b4a2d9c58b8b2b04622d4a18fcde30dc62d9a118c0fd0aed0346156817a80d7004c091811701a2101403584ab01b7358c5ce406b81a201ac0eb8b6a81a3045c004855701b6034473581d904620e7c02d831f08163a42068cd63022e17e406d80130246002401685090a02153420780571b4a36fc093823104ae04a405780b903ae170c22c839b0b4217342558b5d16662c841d5822d004603f45d680ed0b5a1a642d280d1070a2e9a2e6cda516de2cac0a585728b43002422c8b3b164a052c01180fd075616845dc85ad0d32169406883851751170e0eb854d1b4a004c0918035062a15cc6e98b5d166608b44ae81a311b915ce2a680570012049c05c80af1b4a004c091802d00a60d342558b53162e2cac07e822d01d216cc339859f00fa025c6e48b00862b004c01a854d00ae002409380b9015e36940168b77177616840288b1d0b6619cc2cf831500f9103e734839e862b025c18a439f80262d1206dc0130246103c06d8e6b073e2dc4255857281b7004c20785c3006a02440458117001215342fc8b4b1b4a049c05780b90366358c06d80368b8702440458013024615345c98353175612ac0d98b70881f)))) (q (q (ReplayFast.packedGroup 6 0x1182437c379072920562a285a309651d361bc83928def1bdc1c547458ac2156a388c65708bd1bde2d586950a611b8e31c838a8dc3158c2ad46df9c7a0e2c27c85308d3b106c34e46ab9ca60ac2354ce3d1a451a9e20b855a8d4b17d429846a3842609da337ce3d0cdd1a8671e85308d3f15942ad469d86ea105234dc0551d09131e2d084c6876305f4088416d86ae05441d884a102da114226dc0850106136a34cc0c50426047a348c15901e91a260a5822d01d11a1e04d80290662019a341c4850a191a0634080fd02063282340cc59020231ea33bc0550281090e11c82430ceb0b2c28646739b32062a0d5c1ab19e919c613182aa8cd70d5c175466980420bc4198803d1cce01920b0c16101e9199e6bf82ae8cc7077427582088cbf02340b9465d84d2051c0894653844a0aa2328c21704f918ae0b1862a8c9f0fa4322c3791b15190e07b801d05c518f621385528c670d6c26e462b83d2352230dc61b019d189e19880648c47020c04082a68c43385c2b4461b9bb6169230cc5cd1d1913760f484dc8c2f084c13e460b873611c4175460984c6044a303c585007d180e30180f48c0b170c2a946038182088a300c1490b9917fe0f482a88bfb0dd4168838884ab0bfc174424d849a141412a41af806206ba239c03108e509960e282648bf30b246aa45f380a2398a2f6c09f1a890c5e0298316837307440dc4559886e15622f5c54d1ad90a560268294809717cc025403f805a00fa01dc02d007500f6016803c808300b402044b38a8e12ca258c547096112be2a384ae882315242084113809e044a0c4c0310311019e0268066822b013c08a4119809e0462031c04d00c50c4e0298312831f00c40c7418b8062062a0c6c031031903c601780f081d700bc07540ed805e03b2077c02f01dd03a601780e88623014c1884065809a01921c6c51107190e2e288838a835301440d445338a1e14ca20ac549082909be2a5826e84db152c13645378a1e14da1c4c5110711179e6908d1e8bc70a1468a45df8d22199a2edc6910c85175e34886208ba71a442eb45b78d2216da2b6c6a10ad9173e35085e68b931a842e445a98d1216a22e6c69910dd130634c84c08b87186430b45bf8c3217f22dec6190bd516ee30c85da8b6718642dd45b18cbe19722d6c65f0c9d16ae32f863c8b471a0433845a18d0219a22cfc6810c551676355866a8b371aac33145998c1619da2c7c60b0c650a2e329828a8afb19cc32845778ce61912262c69b0989005e34d80168aeb1a6c30d45538d52154a2b9c6a70aa515b634f85528ad31a742a945458d4a154a27fc6a30aa5131e34384fe8517180414544c58bfe0a2a00bc56d002d13062b48016802b00c400a44ad816a00bc6e544138a92104a254c4351b01129e291857c894b01646b8407180aa01c2036c05500d90c7602d831c835b01640d642798a9a09e2034c05500d101be02a806e84f7153413d42778a9a09da250c0571a4d048602b8120823f015c08f412580ae0492249c307009100d60a3803488eb0024698445385923532225c00915e9111e0048af0881f0024577440b80122bb2204c00915d510160048ae48807002457143a180122b821cfc00915b90c7e0048ada861f002456c430d80122b7a185c00915d10c060a98db8846f02742bb42318aca34b2113c15301e907ee0a38031045a39920dac15708d205d20d5ccc3045a32420d2c14b1645049e30586268247163403cc6990b7901266e18037809200dc0048d4315da2ba402981511b7e04cc0948dc91b4a00245728add1c422b6456d81c7005e052c013812300c6163c34d859b00f22bba091c009036e389c57140498092045e0ec84d2809300dc0568da50a12140412b80090092010c574404982a236fc0998dc9021a08dc6d285090092088a06dc00915cd012605682bf008608bc004855715c22bb456e822d06120cf44bd4037806e39ac06d8b4503ce00240248ade81b7045c6a180db006e39ac24e800915ca2bb42aa8af509de06aa06dc12301b6350c0048aed07422bd206dc037001239ac06d41238012049c01b81231a8606920d9c1530125069613481a503b2393c00482bf15cd06960048aef015a155c2a68ad9067a0c9c37a89b508a6055c1ad8e90824700dc0048e6b1ad22b8a01bc0370012395201bc037022f002471f405f83c6137a01bc1a5006e017c2548555024613bc08b8d43035700242a68ae315de09a425589d2834b0024093cd4315d9048e0048d4315e9045e2a681b31cda275202fc05f00b2078c6e840db9a862b8a02fc0370012017c5768b6f04d2387c5b78b830a9a2c240db88ea80fb167c03e405f806e350c02f4079868a386202fc74d028e013c0048ae115de2b8c572803101420d14134817f00fa166c34d85bf0bbe06940db8ad900aa37740528adb00d202cc0948112806f00dc0048d6915bd00de01b805f00122ba4035c0810085017e284850100f22d7402f806a80f300dc0ab8078815700c430140798a12140402f8257015639a403c8269024e036a03ccb53165608b403c40db8a9a25644ab84ab1d0102ae57f803680d7095c5998e07045a1534728405f82a600da022c303008d00de7348037008a2d140a3814515a238045984045808a2d1c2508034808b128456840379bce00240228117168a01ac01b8d6915d100de284850104ae) (q (ReplayFast.packedGroup 6 0x2cd635a866d0cf6139a337c66f0a612bc62748af10a6d2bb615b8aec9667084c13c46c982fe1b22597c42d07252cae295852905cd2b8e51884c3146d271e3eb803911a1268e20f8d868e9b158c2774311858e0c94188459588fa1652398c0c705491cb605f8dae89b302b410244d789ae024426c472388360dd41c4470d8d1a106c1ba870c8e432b8c2324717802e39ca38ac22515a51c4e15a82a88e1b18dc1c447078a06142c12b457983ea044e14282b2802f01440bf8016805700ac089436b8af20daa37ec1a304d5000e04e819b038a173456e8581000600ea378c17f035d1bb60e58e028dd715bc0c546e98926102a373cc1306522f1a372c41b16711b7e1bc86dd88660e5a312c025007a0b5c2ba85828c0f07dc15945d18aea0b52091c18f0ba203c2089c09b029204ac20686270246044a2f9c6070c61171e68e83948b8b1874312459586b20b922c9c08f010a05ea08ac0850106137a089c0b302560452008c269036e164c0898003002216522c9c5c51baa171c2c985f3000a018a365c40d023116560e185948d93072c0c746c78d5614da361c5a30c991b062a6855a8d770de435bc52b0a190cde14484bf00c215142cf83368d6b130c23784ae8d5f07c40df46739972330c2558cca8b7f19cc01f41ab8dfa06ac36e816f0d8e1884390810f0e0e016402b8cae837710a40668b34835706ac0dd87308417068c66f41ab810e01fc0ba86af086e18842df86f116560224043805b055606ac396820b0e411abe2af86df0ab51ab63568c3b064a30da356c3270652326a2dfc08903210fbe285822284df0fbc59641bb8de22cac36f86210dba1ab4357826f0d8e06ec4e3871a8377143c044805500b2015c20f810f041e0a042a58caf187e320c0dd85530b7e09b41168191195509be36e86ad0c421abc363872d0e32068c25c820f0502015400c8059085209bc623812b01b2319a359c0d904451abe35b816f00b6016435784370e161c6c39181a306123352357c16f0e2a1ad4375851900aa015c0a080cb0a6a1c6a356c6dd0c421b2435786b30502143c2a586b70d821ab420c8d350d1a15b425c86c28d67188435786c70d66108420c87128d67116c140854b0d660f4c35d46b38d6612e438b46bb8502143c2a5805b00aa348c346856d097e2cfc21b833c8d5f116c140850f0a961bb435d86b7165e1b9c21085730b5616c4357842100b60154232870d086e1b9437483750d960e22386c42100aa015c0a080cb16761ba2364c12908b61b22365c331064a3132364c08700fe05d2310c6210db91af61f883908d731a3429946218c421bf235bc05500ae10d406b81408d6310b41f3874c8c43097c3988b2b0c422d0435b86b10d720afc15b8d430d92043c36546b180b202240c8808700fe01541108d43057e0adc0ba86c9085e1ac435e870d00c2268c5df819b18811c3602d80590d762ccc36046b796822cac12f87310c42068c358808700fe015402b82210d861adc0ba842d085e1c5c38680cd00c2307a5a0c6df16811b26044819100b2015c6408ca9195a32c45ea822d03361b225a0c2c10ab5268e02a8059188a04ac63246bd8d7a043c384471d8a1e268a383c1a30e591b7e044808700b60aac01b46b18e3a1b0a310c16f0dbe1ac421b86208dbf02240c882810a96143c25f87070dbe10d435982b716820f4c27f8e3d0a6214643784b4180b60164375871b16661c8a36fc707097e0a042a5850f00aa015c0a080cb01ae1acc36f86b50dd60f6c35484fe8dbf143c1e9857309fe16ac36f46b38a1e1acc37387150bea34d2383c05500ae105c21384230282035c38a46b18502152c287805500ae1ac4372870b1a6a38f459f84ff082e10840a080d70e0d2cfe25c870c967b0c242084b3b87aa2ce61ba838a966f2cdc080822d18c52cde5e6810118e508d628f8234966b0dcc1e1838a9667068c1848cdd191208b465d462180aa015c110814084df152c02c805704de2cfc310471d821e1c722fbc5fb0bed13060bf84c08ddb12e43764b31804200f47338294965f1b9c1e986ea965b148c2a14b2b8032021c07a4b298af61512371c6e309fd255e4ab8388964f1a5c2994b2598e232dc0958c509643077c0c94b1f83b2064a58ec3571aa52c6e68b83c7087a1186324865708c12c5e234845696270404077444988ba1122588c0ad161f05540494b0d815a055c0494b0b99fe0bc46814b0986b20ba2583c1d703592b9e0aa8ae685630a141584b03864e0c946154aed95da0982580c50f1a460a142fa4aff850a07d469b4afd8cde12c257ac4e715e315ec3494aed854615340aa8aec8d031a0457880fd0206329c2558c8a95e32bc40808c5509563172578cc69095631fa577cc3102023072576c17b0aba05cc218855a8b4f033c2d3803c95d702946174595836e1652574c2f505e232722cac0630b2a38da573c1db05412b960ed820495c716c42b94ae180b207840494adf816202d460f4add805e3a2256dc5290a190a5e0e6817f045a0a5c0c74ad989c607fa56bc3ab06ae0ba24aec35112b92b4e0ad827303c20a82106c0a700d9081e1068083040d2b4609f855a959f0a6c10b827693a7157c2ad49c9885a156a4e3c42d0d3d27162168390936b02e408f49ad83c20aa24aec2c905c925662a2857b09d1255e2d5857292a715742ad48838832) (ReplayFast.packedGroup 6 0x27e41428c68866719dc5218139179a13f433b8a43179a16745568375158e298c51b8389066610344ac459d8cee290c09c8bcd0b3a29445298ab113e628a449b82d107ba0a144ab8bb08b3b144433b8a4302722b1c2ce8c8113c629a448d8285102916762888a3d1906205229cc10d0bd513f64868a49151a249450d89e706ba143c142894d0f6504e609c855f0a9a084c12f82230bd604ec2ad41398a9a084c27e8437174e14f429c82230bd604e42868b6f067d13f633b84fd150213f424b89170cee290c5e685110b3a289c49889f1149e2a8c142835f16bd16765e68677148613f4288859d1912043452c87c918ce28bc18483d90c69167624b89f512720a1451544fd892e19dc246859d122e2a1c53c84fd1915167633b8c89021a290c24b848d0a221674505891716a619e22cec511122e2f34648838914ce246c53189e3050a167264dc25b1b0932462888a3719062d4a644c2130bd51ede1df83d90f6d0f161e283df0f51320e4f0828512150e261ba851106460b441e883890c6a16ac56383090ae627f4142894a941727cc142893692b30b441ae83d11af61c8a489c35d129916762a385690b3a15b433d891306120d8c2ff8d1912b207dc4334913941623fc6448912941707d468c84e706ca130c5054a7993ce24946418a8a8cf329e45e6856d0cf619e2645ca4914f62a0c54583090bfd31ee0aa89ac96a7151c48b85730b5a15b433d8b53191632446418c7a9923278c53b89f29917299c53b8aae96a72d4c49249ad84fa26b413c4c8989861b0a641c1f51a32139c1b28ae296a7151c2b6867b1506279c54584c314ab07d4273467992962d4c4fe8d191591166e2cd86789457244449c8a55156a22fc0f9849b12b20d7c5154b9f85a235ba521cb9f148532061ba830906670f44168835d07120ccc2cf863a921b243425f84b7123d243652284b9121931fe052806c8d3b1a745348309159531ee48d893714ef0dd46954a439486290621184191481290e521841d14ed255e27c8956902b2e7c5e68ac7102931ce5018423142920562b68c690d1a20525e6c547179931a65cf8a2f154a319c1eb8ba294a3294425b84b9121d244663484b709722442634ca55097e24e2633ca5905a228ba632c3d307ae0f6c3c84afd95fa14ca62eca8107ba286a62cc5151505311e0f882ae988b2b2c25c895096bf07d44ac43bd988e0ef45af8c448c6b106c31a4c4798ba31646234c5d94da29fc1e58a1498b30f041eb8a1c98ab015c2f541a5992a331c6018ce918e233e40e8822d01fa02740d24c47945a0efc54a4c4594e60f1450c4c418a3214544ca411b97060a6c08d80f7049930fe1ae8a5e987711bc26184b08cef035c21a83970cee347213dc05700b209ea08ec11d0bd5114604284508437086c00f467780ae19da61bc091010a0822555c5490a8e2aaa5eac1f5055d2efe2b486471a552b1e56384b70972246a563c94b097e298a554cbbf097212d44a74a5f887a1c4468b491794be12dc25c84b5122d25361ef8720926b253455484b91269253625a84bd1265252656384b9096a253248cc949096e12e448c4949929212fc5304a51926612fc5284b7f8bc606845bf8276979b15245564ba38a922e8a563cac7097a25225dfcac9097a252a53cc421083229e252fcbbf14be12fc4a34bbf897612f448a4bbb8bb6192a5d9c54d17652ee601c810a976f129413b429f842e0a7c05c827c976b0a143904bb3842e1aea5d8c50f0d492ebe28a8a5c975b149c28647e588561f925d5cbab14b210ac4274bab8846109441d4ba994f610745244b81970204425d3c54d1a652e9620d842714a52dd60868b7497470dd44ab4ba18a2a2a9a5cfc41b084e10845274b9d814a01a214fc21704fa0a7c0904b9b885e11b25c9c59b0d152e462948252971f170c347465f815a197c10249578a22255a5c4c63f0b66042a5c3c0e3170b18fc2d98104970302440428b809707085c14d8278970308145bb4b7f851a0aba5bbc35509dd2dd66bb869c853f085c14f827696e70dd427a4b7183d213ba5b7c2cd018e353c1904b4b8a2e2d2a5b6c15b054d1c463248710902b0f4c29b46c386ca139235cc37f003d1a16086869c89fb167433c44f58a8e11bc28a86850d7113ce27e84f309ea12cc361841489fb15a440a864709f919be28a866f0bfd2dae1288b6982b202fc0904b678b6211925b2c56d0d1a14da5b1c3650e412d86336867b09c92d361ea8b4c96bf0f1c1ee8a1296bb007c10d8b5b8702143231ac3750d3a18d41c446198142186239cc73916172c2c60146558c8e19525acc0cd0a692d562618a8296a72b241b28a3696a31a546924b4f8d56348a40ac547102928d61e883d3146904be2e5812e877b0f441e983bd14452d361e883bd0f1d2d2e1e386a48023071c008433788560cda5a4c3e10d8d2b660508ad8852f052c14b4449868e11220e6c1cd1ce9099604e826493470a0c4d140178062005a59dc41b16751b2e0a486ca8c4f026c3134b1183b62c4258bc157162d19a604d8668862f0d3418b46bd885a1af2188c345062105760ae8120968f077473b46b582a603da2ffc4b50d69058e0b185fe8d2302fc3484295812e0a525a2c54d024a00746de808f0642056c01b4b438a1e34d2137c55d04dd2d060ef857089fb13f420a4b3f842e093a59cc3e90721))) (q (ReplayFast.packedGroup 6 0x320249ac28f04fe2d3a3a2c4310e8924c61e88c6518b91c4638889ce923328f41688a8c920327844f182d113cd2056285824e87a328f454683d115791c3650089fb13ce27cc3868d8885732d3415c47b78f8210f43df47b58862254a3d5c0bb017a14323d4cc8d045a32f2388c9b3136e1c444df479393360a3c4eb471186ba1c423c7c5170a2a2a62388c2d107a2344236dc4310d3d1b663e083d914511b0e5d28ba8867b0cf41e083db0f690ec620d87c0867b1eac1e78a6a86330cf41d883191a950f5e36183d707b61d6a361c90107c61d7a357c6af07ae0f6c3c946af942e0f8c3d746a18d421abc1eb83e30f511abe3508a1b07b61e3a350c3c10796286a34ec6a10d5e1a721e1c6c30fa20f641e18a1e8d8729bc3d783cd142d1aa635486af0f320efc3df46af87b20f0c51246a9943629d41e687b28d4329cc3d883cd14311a763cb83bf0f791a1628c899a8553020c04082a88cfb038c64a466f8a8e2a1a330c4c308ed191e09c86398ac210c436046358a1e2d2a2d5c547083a2efa08ec3cf0f91046e109811d023512961bf8ada82372b3c14d8259094a16ac295811a8c0b098411142b1850a181415845d387ea28a229cc25b0a7116ae10b8bb7167d1676552841b150115a602d809288c3108420c8a7a879310f420c83c908c2345a29cc0d70445131607e8c8e888331ec599443f81c600e40848465078b16cc330438983ee251a1a9c46f0a3a130c0c1847886670b446888d0f064e314a15cc3c514260f243c6428b8f6e28741e1879083f307dc47641ef8c1e1a3a09cc139093204e424781ef057219dc55b8aa9127e2a0455d8ab3118a1f2428a84c303e60f6c14541ef827212640f78139091e0ae433b81f9155a10dc1098a8715820f4c2ce41f9891e07e449a8a7b126e2abc55388bd07a60cca0fcc48f155207e44928a8b11621ecc54181f307c236242618af48667145426181f305171a8433e84e683f310dc19c83d304260c1c2f58b750a6d07be15c813903de126448b894b14c62b2446581f90fa107be09c84990572245c0f78aaf126e294c45e81f90f8107be48b867714860ae409c8bcd03de29244928a8b11621ecc0fcc3e10c2107be48b83d305160ab419981ef123622940f985370d2615ec27384c3091e29720f7c3d306ea0c241b1866f0712297c21f844106c60f4c287812904c60d4c3088af10a6e1b6c36c81ef03f21a3473984c50ad90d4e1098c550a9a22dc25888c686670dd41098a670faa0d4c325833286a70f4c71e863916860e2c4cd80cb1c650a2e48b82130a1e0d4c14583d30a1e0c241b1866f091e27ec5da89448963149c208cd3b0a190d4e48b8a67129e27fc14285690c8e0cce29c8a7685730ae41998aca85730ae41998ab085730ae41998abc857304e433b835308222e9c2af8a8d04262e9c2af85631292123c4a888d10fae2b1456681f308de130c273867b0c6e19b459d84b10196068411182b90d45104633b8333151a0ccc1098919027229a44a888d1082216ac24c8acc8b5715ec1b181f309d1104632685390d390e2620c871108210d4e09c8353174e126c24c856686a7106409c8bcd0cee2b1c1998a0112a22a3414285110ad2154c32385c30d3a04345998499051a2f545664333893604e2145c9e3114a246c1428b8f0aa504ee1a98110827304ec5568389027604e41998bcd0cee2adc5438a37051628d453182d10e4616ac5a84389827604e4565413b866619dc09d8389145224dc55288bd07ba12e431a8ba70ac6174c55746359452349434a85b114f610841ee8a5309fb0d74232445f83e6139a1c4c13b02722ac209dc13906662f3433b838902762e9c2b18aa90516231449f8a2f15022aec0f983d70a6e2bc434686930c6e176439182f1033d0a2e5d3856315520ab433b812904c613f422f88b105162a2a22fc3750cee2e9c27e84190c690a2e1b283dd0832143c29b8af10d1a1a4c34a81ef03e607e42b6857b0b621b6c36c828b0d86117c1a784411c7518d61ee82130a6e1a3431b838b01960b0411144fd886e084c50d83d30a6e1a3432484fc827704e419983890cee04ec52c8a2f15020c2416883d70e4618d42d5810d0d2a2e0c33ccd23132504ee5638677148604e419983890426153409d86790ac6156c09b85ea8cf30f7433c8c81116224943088a8a8cf30f74452891b14ce174e1b285d282772b1c109854d1436242c508889707a6184451d85630ab617ac09d810d044629dc12c864b0d5225ba308c3630ba707cc57843898cee2af451e8951151a31144688419190229a45d38563159a0d940f984e90cfa174c4e3819e866719dc1c48a8107122adc1c4813906662f345528ba70ace106c55e893f145e27e425c83d709161a121c4c67707122a1c1c4813906662f3433b8a7b174e159c33b8419151a249450d89e709720f74142848b18b22ec21c4c13906660e2451a8ba70ace2b2c4fe894b09162b0446585150d4218443474389884204e41998ba70ace2f341c48ab113e624dc1e984b9050a122c5d08bb087130e2462284b907a6122c33c4389884210dc109838907a6122c342859d13f51a162888679050a2d9233cc437042625142cec5150d42192c27ec3390bd60c1c34243898842144421b8a0112a20a142a985bd0682017435788d0866719dc1998a810666244409c8abd127e) (q (ReplayFast.packedGroup 6 0x56c13b411f818a047a5d4c983137e0a3c4f34aff850a0a1c3f845ab896e16aa37cc37917590e2e1b983c1071509ae6918d7504d5015602d805500b2015c0308c49187a0c2408786f8939315844e4471b88660cfa385c42d07e20e62384c71b0e161064384471b883a108c38d4089897a2bfa043c089010e2ea2328c05900ae19420d5cba503552ea65d282a6974f2f642558be4974b016402b86169747151c25b842b0ad920fe41f842110992cf6424842515492bf614484250ad9058e15b8162944f052c51349a9813e255a2e5c5190b951ede3db87c88e2314a412b45c588de130c57e432f849e094c0af8a4f0d7603da0dec28103790cb61788cee85630d6c3884291858e0c4c2e282d683fb0ddc59e400f8a3214ca003c007013e00fc2c5858f0b121774007834909c626a418a822903fa0a44197832d05612e8621a839696730de459c48158a0620525cfc097007d08ce28e8183046515fe135828f0afd2e3e219839897031444214856c96ef02d40754b75804200f25b9c5190a2e25a2136c20f04d92dc60ef8190969b02fc5a64b6f86a20b241754b65816e03e25b0c15f01f52d7e1ed89f0910710f44414b5b868a0da25a9c0d71b092d46285850507711d7e5a8876507a61d7a49ec923127a0f543b54b5187c20f6c48e4539842214e2263c433068111de2638476966f09646c24b1b883e0a0c2b64ad98a1e10ac1438b6494ef2d84257431581420c52537c1551b8108a6016822882bb02fc0ae4a67857a156a30fc6370c3d290e663822d19f1287604e803e9417161c01e4187830e11e24f8c429176108ce107828f0465272e20c8b1a9353072456c41cd828e07324d3c0b70d69268e0178da292b303f459b495785e2009401e494d883a13fa48cc1f71a6d1cc62138b9e8d57085411145cb8d5614ca1bac41f06ea03341c585cb13451c460ee8b0c8e1b31c460180fd19290cfe02a805b067d1a960798a77077118e611f850c8c6b0a3c1574011813200422b5cc730842109c504440b884618d21e8c21905490c664d38a00841704cc22040ab891602aa0a0c21115b502ae0a083bb0e1a02ac06b83930a0e1d1410540ab82820eec3868a6f01561c442b0831908d902ae0a080ab14de102c1e885610c721a92205c141015629bc38885610c721d140048b810d5e35644f8803708160c3c0d8844b141612ac2b58be68e2324c40a041bd834606f20a0c14114de05f40a086390ac202ac53786a58e8a2e0401b86231416011c289c4050ad60c3a18dc5490a96272a0a0c1410916082e38680d7041602ac2c982e484170dec1cb41418282122c0558abd0e1a29bc1a08a8d084224620a0c13901561c34537848b0a6e082c19f8ac70282084450e831b135105060558a6f067e14dc34a85b108021a9419f81410a260544398431b8d2a16c44a68956859b01fc043817a841702ac29b848b02721c3453781b1059a08441a0820b143a25344d442cd88020d0429b86950b6204e4563831b059a144a352c2211ab21a92289ca431a86255c223850d0e22144c2a58958929b1a5c2e186950b621a3c462894d1149278e210846492af27e44f089e3129b255c27e472380fe0224102470d886a10c4498870d015610dc21a841709162462386c437086210d420b80ab091614dc34686950d2e18dc2d885c30e1a1c8c533890b0d1e225a48cc70d123225325a6c15901ed2b960f8819e9533122c58f4a5d84fe23aa505c62315c925364a88a69151a297455840ab82de02ac2b1894c8ad736d42b581b7080524366e18627953200da2fec0290c4d02ae2b18a6f01561b042ad84010bfa350c2238405061e282c0db81b1080517f66e183dd9ac600da055cb4d027e059421b84170ac602ac1ee82c31b0a2dc415543dd891609642fe40ab969a10046a18137027e059421b84170252398415f82bb179a0f741118d85042a02aa1eeca0b07a2319448683dc8157390c07a8c03196e331c66c8c7119f2325407e80aa969b04dc09f8b4d169f084c1114b4d856e2cca486c2810a1e07ac357890d034634ba1eec3dd13711a966288d0319fe2c2c1988a108bfb24c42fe43dd87a60f722fec6a50a1e17f2352ca8d0d4a2af25a5ca7903d23852513c0b101d5253621a80d71c9a156a3bdc3d30ef5246648c8a688d4b2b2c51e8a69129a2ac22fecac7179a3104298868d0c6e17f451382810d4917f64df89cb136617f44db4b3f864200da59dc253049e057c07b4a2b8d6e28ac35c4af1850a311a551cc0319d2066c6634a99860e11d253cc1e909bd29de1ab82e4946b28d44a849a793b20a3c4ce49018a1e2d9235bc2110d6d082e4f189fd11fa27e448089e1134e0d741054a6f891631fc21b895d067129ae25c88ca8e1b24043864a6789fa246c34788a48e472a945408c670e45297e5bb811094bb0a1425f8ba294a30a0414289a681a7007c50f80d3044526a650d8c83146e28c45178a3d0842151c25c85151761167643f8889051e224a1eec3dd13511186230859c949f094c520c0c30a1928d656581a313b128ae2958b5a944f23ac4a8894b124a24dc4a288dd041e143c5b94a1f842a007a50ec8eb127e254447e8ac70a9609fc4ab850f18821a9227ac50f09e9282e1eb83d093eb079c0c949f19b1e00da001c0310005266e52c83091549256613f8bb092af1084520494d896e) (ReplayFast.packedGroup 6 0x24c0228c1d15f605340a28c33183e05b4062823b0325032663d8c6880fb37ac2b780f10c161b22022c1d1015e007405f8c1f009e01f40648045186a07740f481e303ce30946148c23184231241348031091232246198c9d185a1b2c1a58dc4808b030c0608afb1aa201f40228c2503b2308401880c9017e307c02781d1024e32842be8e72824f02fc60f807d008a30940ed8c2903ae308c13481d9184205fc04881d1003a38140d484ab064230b2022c0451842309c06080c30482086c0ca404580fa020c093819b008a2ef2093cc4900fa049c619834f04c60c5c5de444986060b9218bc0830085098e06480bf183e013c0e8807d0122030c060801d15f6098c154c2ed1aa5098e11480251855049e63d8c4918a6032405f8c1f009e074403e8091003a0ed417582e308e203ce17684cc819301f404880bf183e030c060801d029230cc57d80c880fb02fc60f80c30182007457d812700fa052461980c9876a3544175407d8032002c093809315d60c5c61a81b3184a0d241548095089230a45798c21017e307c02781af00fa30b409380bf183e013c06081d1003a11c45b782e5075e03241768303186230cc6158c2f04aa2ef203ec317186a0d3400c800b024e024c04a844918522bcc6108031017e307c02780c103a202bc03e80f301920aac619826302923714365407d862e30d41a682a90032002c0938093012a11246148af3184202fc60f81d1015e0074175847100fa11646194317824e112461480c301822bec3418a7880fb00c4027814908e601f41128dd50ce10aa600c800b024e024c2248c2915e6308406180c1003a2bec6a98303177a066c6128c27047a0ad4154412795e630842be847f18460d0c01880bf183e013c0e8835706a20d646198c2d186a052420684a3024e316418b447f889230a423f8c27047a311a23fc351017e307c02781d106862bcc610803100fa37540578c2d0ae2098c36583571865112605f8c1f018202bc1468449194e3754654835b06aa11fc6194ca98892030c0608afb0d06137c224447f985a1b2c134847e99130ed46444ca7889215f405f8c1f028e2bcc6108031009e030c06081d115f601f43358c33185e0d1461683b50d062dba335c347185d1126224857d82b230ba23fc47f1845112661a80bf183e051c5798c210062013c0e88489194201f42be866b073602fc60f8147076a0ebc6198449186119ae05f8c1f009e07440a38af3184200c465084a3024e19ac6198b6f185a30bc2068311185519ae00e866a9943030405f834f069a30cc61680c916dd122600584890a4e14a407d44898186030457d850c88ff09e42b8423b8912143210dcafb00162eb407d41d1843630d40e8847f03a207040c9421b83a207040c881d5185208ec0e8cc21038a30940e88c29038229bc0e58c2303a230a400e8019043609cc2f546718ce21b2a64ec355064131165778c27047a3112648c14f188e08f46144b4785da11741a381590b1e268c1b34adf977a11741a381591856255c2c5858f134617b2396c14d0292053c60e8c1f0e5a30a250ec00b01ed0956016845d068e05642e6862d0bda09544d1c3231ac90c4e1a48c2d16b6095425582c7062513460188c2300a216042e68c27047330a40a58c1d028e307c05f800b188e08e4152c2770549133e0cd8a1c84ab05646168b5b068a0d9a035c4ab09a1002e035800b185e07361788c2a801730bc0058347099d06e64ab8c2a801730bc0ac800b039a30840a18d4302a605440aa8bbd183a307c56f8c29009e074411684cd1346066c61381b9184a2d1c61a4159813e314a005c06b08e230bc0e68c210062050c047815900160b944ae82c5185a30ac0298b03004a37f430e82d682b3073461081d102aa30a2005c2ff1856095461781cd184200c40a1802512ae32442c081831bb61734027800b183e03a40ac8c1c8aff09fc2bf4c9184aa07346108031028637640278c1f02b2056c56a8c28839b32446a18d9d186a30740e68bbc99230234579cc2704820642267c157186501ae0358bbc837306e412ac15315dd06e663d802d02a605440aa8c1d183e30a40e68c271842324457981d5009e050c04784a3037216641cd84cf08e209520e6cc27005e0734579c09f185d07360aa8c2903aa055c619834f02a2307c0278143011a01f42518af30b3232442678471032e2c8411281cd1845324604684e11a7a3094647c4e3185d322e2388b1e99130d6417541b3815a06ca224c449185d320e0f4859506b2006c049412380160034091461989c61862520c0c11481115e6d68456990303d460e4c7f876a30ca63dc349185d31e66108dd7184d31de1a28349185a30d423e8b6e98e707040e281c9184231a66e68c3498cf0afc613403f813e00fa632c241184d31760eb8204847708ec6134c59858e30aa378c0510de131565698c1e98a7350c5de4c49814230ba0d7c1c5035e05fc6b58c228e5b1cb461345bf800200342df4ad5983a2bbc56a4c47844e02fc60f81471852311615b82a915d930f606c8d84932b27ec4e8828f13292f9e1d683a90a192f9647e8bd991ba0a3c475493d8eea38bc3c4475f8ebe24f25eac43706712efe5818c7696b72d6c63c8329185d2d6e1988325185917ce04f85f316b52cc604b8b30976f0c945ad84ab062718bc377831296b70c945ad4bb584fa))))) (q (q (q (ReplayFast.packedGroup 6 0x30840e28d43177a066c62480010016049c6118c2b004a0bc406f82290b02014c0068dc7185a06241a8822515c20662093cc2f00e6004c01e8c21038a350c5de819b189200b40288dfd0b0a03ce61580df804a0bc401f4073985e19ac6198013007a30840e28c491a862ef40cd80df00e601146148349068a30d4616805b0c5501ce09383ab185630bc6a18bbd004a01ec009803d1842066c1a282f1007e30b42c0807316dd037e000800b01ee0ed4093406b844a000400580df190100f601e8c2f09a6077c61181e7186a350c5de8483185625740b68c2c807b134c0e081df184630bc0288d43177a120c07980e91865004e6128013022e3082009cc2f184a002c0c6801306920d1461a8c2d03ba15a2009c18f031a05fc61181cb00a2350c5de8c27185e0564612803d005a002c6fe856f0d9208940358c3503ba004c0498621056a09ea035cc25007a05fc61181cb185e05646a18bbd005a063c0288dfd0ade1b24112818d0002002c0358c2d00b6024c0ed8199985208b4640406b984a00f40bf8c23039630bc0ac8d43177a00b40c7805109461664035418f82fe309c612823903b60ad4102418d82fe308c0e58d43177a309c6178159184a00f4016809106860d5c1a88359186630b461a818d1922053460e418d89560144251859909961384104417f984e309415f8c5c807b30bc6338c5d18ce004c61a8471007a25746168d43177a308c615816d89560d3401282f116b60a4201ec2ed191630846338013186a074c00582ff185e30ac0b6843b007a308c619805101e500f6005843b1846350c5de8025185e05646458c2108e20d240bf805b16de024c1da81db15de134401e417f985e002c203831282db0d5c1a88c33185a014c079cc2b05fe30c41768d43177a1cb412a40f18126006c17240ef98fe3072076c001143903a658f80e906ae309407682eb07360ed460e8aef02da16046ed8195032608940f280ef029630a2076c0e918620bd40ac82c5059230ac6168345164227d46118c3509c62eda074c2ff15ad03961dd8c4480eb066c0e28c490002002c2c2856f008203c4577822501e901ce0cd81c5189200b423885bf01d2173200bcc2b004a0bd40cd81230be630b4003c58b0b1e16242ee85811bb60bd41dd819b038a3124005895d16de0e6c6158b4718660ed460e80451852048c0ff82ad000e005c3298b12802f01ec0754007804a16046e3858305ea066c0e28c49005a2bdc57c81e103d2308c61a8051002a0d242e6800701ca005a022cc1d02962b5200cc35b162d00066a18bbd000211c403a8225008a30740e8801d00322bec0c68c21045a30a461380ed00e605340a280df1866307c1ab82b7018a031c5698b11184630940bf819b0316371c2c082a9008103b60228c1d00ea06346108c27045a30a46a18bbd01da0004238822503a2002c0c780f30e263092079c045183a01d4613822d18520adc0008199090a0d640e88c4901da11c46a18bbd03361bc46118045183a01d41168c29031e089400e801900162bec1508ad316ba307c171804f01e506660e88c4901da00042388d43177a066c3788c23008a307403a822d185208940d481af0332013c1568c548353323c61a4199989206bc0ff800d0dd617c20c7c1db03c230946118c4903361bc20c6c4830001049e6178347186503b60008c2f01d30d24057c47d18690006617801d01d20b9417682eb008a307400c8159000230cc1d580ed177a2bbc057807b029630a45888c251856255c2c5858f02460da41918d6516b5048e27084e30c6630d2075c02502b217cc1b489a3185902be00e80e905d6000461983ab008a03b45de8aef02b20e6c60e80af01d6355c2c381b881db007407484488003056400e80e905ca011460e814d068e00041818bbc8003007407482e505da0bac1cd8045183a074405780ed01d62b746ab8001141503b600e80e905ca011409340e980ea08940228c1d012202140cc8c21045a30a45768c2680fb30ac4ab8bbc80eb011460e81d1015e007403a834306ae0d446198c2d185e053402981591c360e6c1ce8c3100fa0bfc173407d80ea0d5c6198045183a0d0c0a68c2f02b202bc0e88351185a014c70d839d18620e6c16d8c270a820ffc1fe846b06fa0e5a03acc2f003a01d4172847105c601140e8815901d230cc1d58c311a862ef409180ed15de0bd461285b51aae01f46d88587184200f4002818e8247007403a82e301d230cc1d5804501da355c577858702d903a60ac801d00ea0b9423882e307020e6c0228c1d03a202bc57d814d068e386c0278123183e3084062823a80eb01140748d570b0e350c5de8075184201f46128c2f024e05b662481b880fb01f40ec80c880eb350c5de80e91aae161c2da8db105da0744078816d184a01d403e416d808a0bfc57781b9185d03c60cd84cf000a0622074c2ed008a30740b68c2901d201cc03d814d028a01f46198c1f184a350c06280c7177a03c4610819b01da063461740ed808a3074057839b07562bbc076418d80fa30940e8801d00162bec17584710d06063461a85d509c6163c22b40f183ca03c2074c045183a02bc074416d808a3074057814b01d303a46a18bbd024f0bfc577407d808a307401781d1015e007409381d903b6075c6108c291846052c028807d0afa37f2093c01900162e5a078c0190016) (q (ReplayFast.packedGroup 6 0xddc21e87a7193625ec1d285db0cb2220a064c42d01ca034406480dd0612037c55e83c90fad037e1fa8a2f07921e6206ec5d315610326072839b01920e3c216841707760bb407380e907fe0374552835d1936262c07180df04be05da06fc2231926085407c40dd896e0c241bb80eb087a11142218ab308de146c06e8415021a043c4e780df1326038c1d386410cda12cc0d0861681db19d417340dd8a3611bc3938725096e192c32685d70bb6177c2d183a7095e12cc06e81cf118a00e417c82fb08f60b3c16983610e2d03ae1bb81fd0c9619242ed865707462acc1ae846281d30eec1cd87c10f6e1f2c1bb81fd17760e8a073c42d05da0e6c24683fe81cb03440648433085a0eec55b8a63155a2b2c1fa83eb146e1f4454d835d087a0ddc23186570cb219242ed8413074a0434087899713aa037e5c1817681a303245e68433085a105c28780d1156e298c55687d101ca0f2406f8a9b0cae196471e8b43132e2ecc4ea8ac71635039628780df0cae19642e48e3d1686265c6948a9b1766275458d810f05060cac09840df877613f44418a3707d22a6a068c50f01922f341dd80d101ca14dc71e8433179a105c06f8ac709fd039618487c1061212dc21684331336143c1c78417077603944c58b3713e60a1c489840b01d503961848417096e14640728bb081a310b421980c901a2039c25b8bcd082e0eec0748a2f07d22a5c28b8bb1085a0a2449f40e9979a0324068842d0866039c25b8417077603a407683e912020a2449740ed87760e3c25b80ed0a3225bc59b8ad913c103b620b8bb10512242a075ca2907d22a4a074c4b71396039420540e794a6296450883e913962932068cbcd0866034456383bb0866294c287841701be15cc5d885ad09f2146428b841512f629340878bb3136d037e2198289123503462878bcd071e105c1dd84b701be0d74068872101cb0a2449b40df885a037c1af8abb096e122c559893f0a2a105c1448bb081bf12dc216841701be0cd4030893e81bf143c314859f1c7a151414389f9166e19e2068cbcd082e0eec1ae84b70a1e037c19a80e509f2034429840e5896e1c8409684650caa34aa06fc59f0cb61192064c855085a032442d843310762124184884f01be20dc1f489cb108d037e064885b085a10cc41d884f082e0eec1ae853701a32d9c34a40c9886620ec4248309085a213c20b83bb07ea0fac41b8c3f108d02be14281bf03ea07c4467407d87a62ec203dc54b05062ec203bc5611a5901d614785ca80e713e427b84290dc501ae29b81050b721a52029c2111455011610882590586045c1274041992631bc07e8c00807b085c1e840178e1a005c62b810317a1005e08080ff179500560468192802705440ba400d896a30ea005c83f0852109453f4007868e053c2e6400583d22c3a001c1d91c862cdc1024001802602b46128c730002004c04a8d43177a000c005800515d631dc1a38349000e30cc61a8c21075601146138163185100160068c251a862ef40cd8c21000a000a006c0030026021463d8b151869002e00980ad000608940028c21185e0d1c619807b0002307400980951a862ef4612819b18ee2c8c1d58aee800f350c5de8347069230cc61a848701d1001600980830191000e0038c790016004c6a18bbd15d601cc0038d43177a000460e8003184e0adc0058013012a00b46e380050b9a01ac0a28015183e308c1398622800b0144027800d1846307c38a81888007001c00182b7184d000e00b8c250016001c01e8003000a162c2c7801300023074575814d1866002c0038d43177a010461580eb09c602bc091404180262bac6a181cd177900160098aeb012a350c03e4003802e30940058001183a004c04a80851a862ef401685cd1bfa376400185810ade00141cd804103160bb423882e8807b000460e8013012a350c5de8051009e01dc6118c1f0e2a2c8a00bc0ad0025002e0098d43177a066c00540078026002c0038053002602546a18bbd005a000460e8c29029600f42e68581002e30aa01ec0071852000460e8013010600346158053002e16046e3803d045a0622029c0130106350c5de819b007b064461040178026350c5de80df15d5001e003803d1841002e0568c24800f08940008c1d1852052c00980951a862ef457580ad184a066c615802501be0bc41148581001a371c0c44001802602b407683af1862350c5de800105ea30ba000c0ed076a30cc1d78c311a862ef461280011842066c009809500ea18c4617834708ba0d9c1b68b0309c630ac6168c3501be11f400340018002002c63280f48027014c00983570e5a30ca009c053185e00f461080131a862ef400580ef183a052c0a2814d1852307c6198ae100ae18ac6118c3509c6005c0358aef04ca11a406840179a862ef4009803d1842066c02980ef183a052c614800b15c2308c00b80e50b02371c00a80e70e9503be00b80ec81cb30bc6a18bbd002600f4610819b01e5005e6a18bbd002600f4610819b185e002c0778c2915c2308c00b84710dda371c039c58101e5005e0778c2900a630bc6a18bbd002600f4610819b189201cc60e814d18660eac6188aef05ea005c020407381de30a46178073007a30840098c491a862ef41d783b5186230cc07282f508ba2b7c03a8c2d0c622c0c1b340ef80a6052c0a780ee80a730bc0398013007a) (ReplayFast.packedGroup 6 0x12e425f8a0c8afb109441b45738ae609fc14288e88ae723e414089a48adf04e455a89f7131e24ec13589cc8ad315a451984b9121115a625a84bd120d1516144828710c113f614182810fb109ae0d1826a89db1eac06c44cd89da1332260c381098113ce0d18cda89db12d425e894089cf1f3425c876889cb226421587e289c7109c3f043e987d2364c02944d9811a020410444d18a8e232a267cd1b10d5133655f84b91285132e1948894898b144c01b447b88f600da260c52b0d4912ce2a6807688af23d414089a081e703cc22b82830512237a257c94505022742244c9a70499121e1088e5e890b0e5423fc0c9072d11ee374851288e7043c2d54463842208f42f280f688b30f3c1f189aa8657085c195827888af0a1c079412f850e04ba224c3e3144904c609883c1079e1eca08ec11d152e0f843df411d878e0472222c21705362dac5c14061897e0182221c0b704a510ee1438b80882b0dfc5d643a5817203621d1c3a5074620ba0c5c3db0315104e0aa8d9702e9102e216840a83fb0f9c0fe440b87ce11b2203c3bb069f035c1a78b2e87270d3c1c943d18ace34ca072c3d112be0f44072899e87a326cc147896e879319d46a943bf86ae039a1d3c4250e390e9620f842b140d0e8e20e882a873b054c07d4377810a023c0b9432986520dd61ba8327064a312a1baccfb06623132075c0eb0dce0c941988bc48653313c680832919f90d8606b8b4e86b7068c2bf4315862a267c14288e0869f035c1a7435585b6095a1a8c50b01cd0d3e2858604869b029c037434b8cda19921a1c1f7066b0a1c159432b969a094218ecaff103a0a2447643178a321c7218ac28104fe23b2189c547146d0bee1398dbc85f30aec26c42f7816e03da16dca4101ed03ae0758bc285a711bc330406b879e01aa167c4f709f61bda015cbcb17ae2f045fe8bff00563012116cbd3045a302215cc4c518d9078e26181e2856b035c12a42a98a2a12d4261818c854b15244a642a19486325214cc0d707de2e82148c56109dd0a2e216846c84eb12d426184e484db143413a857084cb0a0414187f084c70d4c2cd84e684ab10d41cc4241885203341c5423b8956339201ec03d054908de4a7823583e227fa0f2c51703c9019e1a2832706ce397403341fb9a3a0e5a0f5c1f510c903a635680e918720cc464f41d98692138c1b641258a2a171208fc4230fc9033e2a589d8818b0d5418e404f809e1802058c39d037d02660ad8271023d019621e8a2480c70a24471402786921862001c223042a361411381fb18de313c0138c93016201945a7806319ce02b40018cc50132076467b86890b5e36dc067812b196a054406240999ad20102031cc6f189e009c6498065169e07ac0318b410ae236cc6628083011a33dc1168125196a04ac11a809902ea159416142358162186c256412580ca031634c822280c7313c6378065169e335c031812b196a04940628222813336440204063836e02646378027192602c403185910b52033c6a1804083f701945ce4135969e361415140659a8608ec6378c01004636140948b4f192601040588065046a033c65a85a50532376c03c8587026a33140fd823719ee2b9c67341359b2a2dc467b865d19ad01966378023025202c406782990b0e16a42c885a5005a36145a78135189e013404b81df00ca09046738cfd1cc2390c1678cd70982331211ac223042a142c6c2812918de05bc0b280f5192602c41328cb5026a313c01380cf0b4a0a646ed85871a86300412a826303be33dc11a8a271a060e6c5d083f884cb09946a18c0084cb31bc0588d850252008c06785a50532376c03c858704c633dc0fd865d198a2dc466b42638576339c11b8d95198909566278c01012e31bc013812905da089c6008c6f1926010405885a6848302c404c8027019e16942d48ddb0b22018c0db8cd7168236cc662868919ed08ee1118d85042a089a11cc215075e1ad211ac2f319f908ce1df8d6f0c3e0bda114c3d506e9086e14786670465079e0f385f7046508661f58644840b0f7c5dc41fd86f227120f4cacd11a207dc50041e7851e09b20f2c5191311078e25e8a54819310d406441bd897206f20f0c349062900460a3801083bf025c5ba41dd80422e7a0ecc1db14dd074e09e807081a304cc06841a5954606920e8c54909e5073e10c8a4e839b12fc3084033806625620e5c6a10d3906fe0a28b768373078c0d641af885e0ce20d4c5611735065e147819680d7038c0354199886a2ce20cbc20f0469063e28886e2831b2bd4299418b819a1bda0c4c289097a13fa0bfc3cf0cf905b6143891882c70a1c27f4159958a2b342618aca80c30a24030842b0bd206fa0a7c499015504c653a83db0f7d04b615c828b142a1eb41e68a6c824f2dc40cb81e504ed048e1518ce0822f13b42ad40f381e61fbc13f87ec81e70a14140881081df0a2414388f281d730341938c0a81d31ab464c40e78cea0b8a072c28f13c100360d1800c81bf02f435c40dd81720482068c0b902a20482064c43301a2039406480dd01be0c2455883eb1525037e21980d10192037421680df15422af41f48a3d06ba356c0888d59138e304a06fc43301a2032406e838f085a0fd41f58c9b152e28941ae87bf02ee097c111821501f2359c02040dd94d20fac52640c981a20e3c219842d077603245298a6914b2))) (q (ReplayFast.packedGroup 6 0x17ec297826100d619241d28829059e174a035c2070a3214c434a85b91c7a14bc130850f02ee01ac0bf810903e633a46b38bf100722782084c8ed03fa00e408488f082ff151c3ef88610312107c446406b885a146429886930b420fc459c837d138a05fc2478c9506e201ac4f640f9807e08bc28c85310d2e170c297826101f207ac1d28075032d07ae0f580f9007e08bc10385190a621a5c2e186930bb214bc130822b119e09ac11b833484d720cc3ff803915c908ae21683f1167233a40bf8387116507ae01f8176832f151434788e881f300fc11785e70a3214c434a85b90a8e209423c842513ee1814448852f04c203e44ef803907ce27bc084c0e3021103e621683f116720df42df403f8a3214c434b85c3007e03e40cb85790ed9065e01f878881f300fc11787d4807f08bc28c85310d2e170c297826103d603e4103803f03ee33a40cb848f0af215cc485419785fe127a01fc22f040e07ac07c864b0a3214c434685fb0a5e098401f849f045633a45be83fd10da1b3437e8d3b1112084c5d6403f832e07ac07c822f040e14bc130803f07da33a4115c1f510d900fe17681eb01f2123c28c85310d2615ec01f81e3118d00fe432803f10cd03e60f581970c9608bc2978261040e08ac07c8457059a07c45be826b0e5e084c25842cd8daa0b3222bc2070a5e127c1f6823719d103e6117864b03d608ac103852f04c203e424783fd19d217541c3c1f1125903e6117864b03d608ac22b82070a8e14bc13080f9097207c45808a9f01c6338c646838716ca31aa07cc6d5125a250c06980e3030600740ca80f91909115e103852f04c218044908a71169e07c40718b65191908ae2a388ad10d6133c580841b117507ae0cb864b045e146429886930b4214bc130820713fe224c1a981eb0456127c22b81f313c215ce01c8d5917e1115e29782610da20b3616f80d284570fb42478ce903e623d20f5c52f03d6123c1fe865483d727b438088f501c6034c0f985b51919065e32585190a621a5c2e186930b4214bc0cb822b03d607dc1a98457056507ae3258197045e08ac103852f04c20b3406981eb05b215be16f849e83d714bc13083fb0ade07aa115c22f0ae608aa0cbc64b045e146429886930b42151c29782610272081c23c81970c9a0d4c32b82cd01a60b7c4fd44578272098422b848f08020c54320c0390c81195e297826107f619562b78ce903e623c2326c88f11162184440828100f9065e4f28573032d192e2978261053107ae0f58ce88a8b01d4443422f8a5e09842f085450c9619341178653050e146429886970b861b1c3478bd88ca715344e483a4845f1464298868d0a1e0a1c5d185610a8e01d4363865309720c5c20b841f045e156a329c8630966217a326c5190a621a342fd85610a8e200c14284b90dfa0c5c20b86c11035192e2f081768a8b14bc13085e10a32151c414864b0c9215143ac8783097227c22a2c5190a621a542dc85e1093220a42a2864b0c9a12e42a3852f04c2192428c89f113cd193647688ef00720334085464b8a5e09842f084f502ed151629782610a3214c40bb88290d1a1d1c4308545097213d4167888a8c9303cc1d2c213169e0e942f543e787ce19066ac8c028bc314bc0a745af850e1b1a2cccd9516e21a8a212c42512010c1618280da8adf14bc13085d489eb272428380db0d7a3562264c5190a621a5c2e18ac90af2252a167c0cd08520b3c5c04479897212d447c4275883e107441d4163896a058a135c9d704d6253a115c1390a8e14642b7860100fa12e427384c911d1065e2a388f90ade12e403e41879082174c2598598830b10a42d74125850e0a143fa406b8a3211bc26184f5045611e201fc0e31a461a2c6be81970d2a16e4349857b0b421464237818703c60494261827508f2061471b85e100d604242c28023007d18ce14382850fd513261478b4885f712e457e418788de13240c341e785960e420ecc27f03cd028605081d8824b12d4092415b82b60bea278c37b0db901d613f807480e713c4039407d884201f2013c1c9004d146e25a8a7685a7146c16940638c660a0c0314633902e0a043fa462b96ca1aac07c461b8c360a2414088188c37239c14187fc8c2f185c30d83cf0c531cdc144875881df03bc410461b91e20a2440f4619850a09fc4734617850a0a1c39983cf0fed16262c48829051223f2308c61111ee0a244114611850a0a1c3fe43518a060d42305c2df143d18163c389e516be2092300c9e512fe2a14490826b137917de53e84251079106659e8419083e213a2f9c41f0e3917c62bc89248bd3152c27b84fb0a8e20644dd818b0efd17960f2871c8bbf105c38485dd872217241cc45db850221b227ec4fd0fba0a2442f417f87e20df40bf45d790a60a244a345d5873a05fa2b9c1390ae5174e54389bf13ce1bf449245cb8f360f3c51f45c981aa17161bd801e8b7f1e1c0bf89ee8b6b007407c437d81f22d941be8b2e8b5f109c39d45ad8b5a20f421388388b5b10a42158a448b57261c1e7877288af115c142827f11c916a654183db0f95169e4c683d312f9169614488ea8b4726d4111459f943e088a2cdca5114ba23f2211c423084a10ac4ba4599885210ac524411f823e226c21287e08b130a1c14288028847201c211880a89cb151c42a44e389ca10a4271457f8afe23fc25b89068aff) (q (ReplayFast.packedGroup 6 0x6ec31d85a105a625dc43c81878072065a085c1870ef100364be895511ae0b4c1a5800c820b28ec08287bb116600e412f83a5125a06c44e181710346011c5f4410590b202f454587d50376033431f85b3020902f605e825c820b041408580e3007221ea005c12d0456096412f82dd05fa002c17d82d10fae216c11988d085fb04b4511883514321e5c4b681bb019a2e1a168c7c7109a230c16881bb019a00e431f85b3020d002e00587b114fe29cc4c088af06ca10fa17dc7bd152a211411988b485bb04b44668a390fa6215c54e8a89007203345c481ba845708ac51e82dd04560fe40968d0306ca2af216ecacd04570fe42af85430a0a1484115822285a31f1c0718990859b0d7453242a581223852117c2a5045d0abe6a08222854b126c565418f8852152c141818e84d70d7c1688336845f27f41358acb0776097c2af8b2d078608bc2a18521165a08a2135c9fd040a2b2a0cbc42906be065a102cac904be157c10284a703d707ac24682299ab60ba2102c1eb04be044c11487af14fa285c455836508ca19642db82050196000a114c1eb04be28dc2888113074a186c13584bd12721ff43b388e7045224ca135c31b16c62ada119c365007203344f183c5021507ae2af825f04de07ac2a185050a42088c115822f84be157c2a18503138908ae06c801d05cd07ae12f855f08d6359c06d855a830f0d7c0c340bd84be2cdc1088525187a359c05e80db0a19065e16880cd05fa187c1c6418785a208ca039c4290a8e12d4039416382c610ac20e87f882c71fcc20f890e80e701cc5d84125922a247c4958731120d044e2fb84210852212a084c6990b4503be5ff8c0709562fa203ac069067501ae2a382fa807f01ac3e8806b007e0f6c5438075007e0f8403581fd156d01d601f83cf153601ae035877500d600fc1ed898300ea00fc1f083e3079e01ac1dd8109022603bc2168b3912dd03be3228547101625ac2118975050e12dc077411387c60f3c2a3880912d20a1c4c2841f093216ac25a85e4821325844af896301f310b459c40ef8e3a145416e898c80eb00fc1ed864b130601ae03a806b0a8e03bc3d9876d050a12e41d8831681df1e2403ac06b007e0f6c03a80ef01f2249425c81250a8e146438e85330d2e170c34685fb030e17c454540f98a3214cc34b85c307b60f8448e868f115101d601f83db07c601ac50d80ef007e01ac1ed851907c201d407c84310212249425c8547050a1c7429786c3067e098416c80d2821301ac08440f9827226e2077c03f07b6279c035c5190a8e00fc1dd850f00d6192c08980f90a661a3471e81630c8a065c0778316832f12e425b875c82ff1c6c6c585c9171d058e28c85330d1a38f407c85470776143c6c9816309720c5c20b8391073202f41bd80ef0e36007a0b1c5190a661a3407c85470a1e1ccc3b0876317460f1c20f875d0eca0c5c03b84b509cd044e325806b0a32151c3ac87370c5212e42f9878481f30a1c142873281df03bc5d1841f0f3d03be39e82a50e7501ae28c8547007e0eec29783cf07c60f84035807501de10b407c8645167215fc1a7831d07461c7207cc03f079e0f8c1f0806b00ea03bc28c85330d2e170c346852f0a1e03e44818459050a101c4168ba30af228142598a2081f300fc1e783e307c201ac03a80ef0a3214cc34b85c31c7a151c1dd850f0e16271405e837b093203e430b811309721c740b1841f0af22a420b1c6bf003d044e2a389270fee24b420f816281f300fc1dd852f069d03be28c85330d1a151c1dd850f01de191448880f9120a26bc504828502722e8c41840f99672066420b8317050e0a143fd40ef8a8e24a44e08285097204e438e8113108501ae01f83e107c60f3c28c8547077601ac21680ef16722782077c5190a5e143c47889db13d212644f785331c7a03e440f841f031101ae2a388f300d612e420b843501de1c72089c41f151d0426098803e81f310d406b839280d727ac59c89dc807f00fc4cb803f0fa2146429886970b8600fc07c861100d6044c147817f02121a3c473417f807e03e4035852f04c205fc32984c882ff03e40bb41138b5e0abc3f381f10ff9042603a888481f300fc297826100d6044c07c85190a621a5c2e1868f126a239a07cc6190a3214c434b85c30a5e2214084828f01f22d2445f41138a5e098414c806b0a3214c434b85c3007e04e41098599169e17ac07c80cb0d22081c0bf8285032e044c0f887a8832f22ac29a88b882ff247c29a893282272bc41c482ae821321a4464888503ea18d207cc74501560c145ca406b93fa00fe01f8775007e044c08485370d2e170c035887f01f207c419a880e81f31fac1a188da80d7042429b86970b8600fc089852f04c201ac347803f02260424297826100d614dc34a85b90d1a18cc28787eb0d8e2e8c46a80f9074a2f9207cc6cf086607ec065810b093200e4469406b8a6e1a34319854710ba12e403584f501f1044e01f852f04c2042429b86970b8621fc2f082070d1e236c0fb82a911b2123c2b988d2821300fc4b240f990e610ec3ed406b90ee10943ed403f8a3214c434b85c3045e00fc035878901f21d0c14386070ea503e628c85310d2e170c3a7868f0ed101ae01f80f900d6146429886970b8604240fb83350226200a084c5190a621a5c2e1857910d901ae07c84b5007e08bc28c85310d1a) (ReplayFast.packedGroup 6 0xdfc33a805f0382089c0008799112e00cc0ff80e901fe041a019c1c500c900060198197017a074c08482f505e6000401c803b19d9042608482ef17d62fd40db8bc283a7074c1f1875283ff280c1ed8a0e83a722bc1ec8750839b21bc1bc847e831f0874107825f00160bec6ad81cd080224c422384b1031d0736110821d041e097c00581fb0aae1be40c7c49f024b137c3a6410b8eea060c3e5406580ca2f8a019c09d076e17e401980650072042a032c1ff179e08b4403876f019a25c2019c065013a0494085803301fa041c438412583fe08b4438410997ee2f1c0db8bec820f2d6c5df8c74817b0f5c49183d90ed501ee03d835d06ca228203dc8c106be226a00bc75307c60f7c461400b9ab2002c0b7800b00f6097c00b829907f101ee005826b002f002c00b825f0abe150c2808505044604fc4e9406599462ba45e9401780160ad40e5818f002e2cdc24f8065134e14a415e848680cb2cdc2238ad10015005e005801708a62f5200bc07b00160ad40b7856b00ca18ac1de818f19fe300c64a81071a06049405e80fd16e614c400b868d03a618dc628838b0662281203dc00b00ca0ad40b7807a80cb0b0400582b502de0ef42238d330212063c00582b502de0ef4110839d024a113c0328c19194a03f463e41258f161e543cb87910e9207343ad4109831e002c0b782ad056a0ef424f8483013a120423e845308e2111c10e822102720e7407381b101220214047820905560424077812504750a5e51c8a0f06c628b2135c16f07fd099612f80aa824b066c092418f801605fe24b80aa801705fc110820f04be002c0c78d1d07fe0e520bfcd5902fd09065a6824c8477113c11787b71a2508be11d87c506be1e820bfc17f001610b411785651bba10b412082c30a26156a120c565085a24342ad422986522982102c67f163e0b0a0f5c32910e105fe0bf848b045105fe0f5849f04820994005820502fe01c410f80d508a6131416942658482002c102821f01aa114c37482d2848307ac1ff423b86ba0d943d2422f87de0e5a102c3ef072907fe6078bc90662305a080ccc7020232120cbc19717c20bcc666419785ea0bbc5ee411386522842005cd590226065c0058b090e9907160e2819b0571071663180fd190d065e245800a824b1a04465411380160afc15d8a9905ba093408984970396111c1508775002e122c29684ec8227125c1fe410b800203bc0e2803a81df0cb4678409d97c6333c1788cd080fb0bc4662407b877a2c2a039c073033603ba039ccd3047633aa01dc09d033607fc73c803a8017356403d807300160f0c22382ad046208bc48b85ad07862f3429b89010d1a18dc092828910a901ee00580730786111c03d849f00fa087414b407d801601ec08980730786111c24f810b05ba0e9430d8197002e1f3c3e687b90f5e1f0c3b887670bd2147c25e807c832f0c7424f410b84b2042a03dc07304be157c2a18521045101ce00583bb040a0ff2031c329113d002e6ac807304b2002c297849f07fa072c2238221043a0bf4118869f032e01c420b82b702d207940318b3309423542031c52f039614c434686371c7a245c1fe850f0a8e06c4120845308fa09ac34084ff00c601ec199873a80f701ec14487568483143c27f826500c6204c4d582410eed0bf60058073043a14bc24f83fd0396111c14bcd5b034b1204073410997de2f8c5e98297181101ce00583a50a5e127c1fe81cb088e042c16e8305034a15941188169058601c40848d9505fa14bc1fe81cb01962a8c03941a5860a002c297849f07fa072c223810b05ba0c5c17d8191034a111c18ec48109d90bee04182fa862f002c1d2852f093e0ff40e584470216104a182c00b074a14bc24f83fd0396111c16e8e59020a05a4084848109da0bf600b8b250e710bee046817480e713f427182fb10f621cc03987da85f7146448b854709fa2ec216ec62b04220aba169c48105a319d46a780e680cb28a40328a2e8003008c010800084d72fbc60d84ab1829099e5d38bde84bb2fac60884ab181508ce28982c28457104c161420f84b22e94310418f885a08841cb85070d3d061e6828d010956335a0c2cae314750416056800d82ea0234104400b8d52002c00683fd020a288c41a8a3914321e5c06684b5030a09640cb896d01c6088462d418594321e5c41a80cd14460dcc1fe8c71020e30f405c818f170626c2083c797144618ac33e896c820b002c00683fd020a061412c87d7151a065c55084b506e6041c0718186832f05a407d418791a235646bc4107901a041c0668231031e15344ad4185801600341fe83a5036228d466c410b966e30f429487aa820f203443e818712f10416005800d07fa1f4c42b8a9d151203340dd863f0b66041c12c8104820f1f4c32088cc820b266446680e30072041a006c48d001a041412f84d715c6341c5cc846b13a502f63c6896701c6284a006c48d020a003412f80bd0c56135c0ca83a5036205c402380db0462042c0c28233108e065c45b4185830a038c11588050fd6099c279418584ba099c64b410b8a8e09ac3df8185041e042a135c5110e6a1dbc1358754841f0dcc28885470a3e083c3e5846f098611da006c25f017a18ac24682d1074a1ecc53a80e300190b4626b8b55192d09760dd80cd170908ce43a8809030e25ca0cbc039032e2f6c0c18a4a8457)))) (q (q (ReplayFast.packedGroup 6 0x145451841db800209820bfc48b09322572083c49902fd00ce01981070b390766151803683a711f458441cd868a0c942f6403b8002073400082610a8214f401d821d03b2148400081d30b26039a0e9c5210862074a0ecc00104c200ec10e852100020ddc07341d3877e11b20e8c0d1088100ee000803b039b35642a682a30c4d071600081768077087400082610a7603b2008c4d7089e004401d406d80da1caa00ac525042200546c241b189ae112a0d5cb210cfe09da0d1c4bd1652117a05bc529016d05960b285290889005600a867f0337110c59d401584a2093c00a82f680bf017c55c82cd147102de5c880b71675043e046808f09bd042608781091371065e00e84c0831b057c0c6418b8852062a0c7ce2704d906362318b60830f076c17c406183e60182089c1130fa9019e04d806682e305c41e783cb0f3105c622487be82d302446c64165959e2e0c5908b69049900ae2e5802b07821e7209fc54b111104de45881371505003e00788dc826f260c545800f150d04960d5803e822b04542d2881a822b0a04141880282270f3c54f41118102114207fc4bd01fd043e1f0877a8217130c184851a81bb240406e871c82130f6c3be4107843a2a8a007c00f17260d4a082c10f03b103fe0f9818c81e30c240e840df803e037c05b83b881df01a4053807281d7090413c40e996de0ce206ec5150a32169a039c11505210116022807311f502f62f5809d01b901ce0228072813b02340d68bb480f71a444d6815f04f101de4e789f9051e264a03aca8b16aa2a1a039c287100101b636b81a30df5017e52b8296808b0a241428826806700cc604403b82b23422015c3db0b95005e14e8b3280232af4558843d1541002e62085328003356400b816f0056002c00b800116a601140088b37007615542958211091a081415d824e8077155401d4045802e05fc00b802b166e002c295800100be157c022813f14cd017e2958211093e1adc24183b304a500ae00b816f005500ee09e82328057000400b802b0a12088c09e803a80231004008402b802e05fc0d580170002034c0058d3b0056084c20a850d0a46127a015c017000201d42af848d1a66065401582c302ca05ac0748db300da027415284dd12ba017c0398753099601ec020402b802e01d42af8d33000230dc04e820d13a6059409b84550222044c03b8003005600e4117409d80ea06ac0058d3b0a46024e10f850c80ef0ca445240758356005c00080d30ade002a02fc32914c5005e00080db002d00ee6b1847a802f005c2b2800100be0b0c005803b0a56084459b807504a619fc37c84ec80eb002c10881fd055d017e005803b0a56005c2b282bb008900ee00b85650002017c01d82c302e205a4075403b802e017c03b85650002002c137834d035605a46b9844d0816156c2358d6506b22c1c0898b0b0076061c17a82ef04b9017e0d5805f0002088c00b800b04de182c24f405f843e06ac00b8001001612c4137849e80771abc11440178002036c000800b0076157c29184a7002e13b459b40178076005c000805f0dc2124403a855912ba027203ac2031ac601d202fc0010076157c00581ab1a76148c2868213020a08aa01dc00b0076005c00080bd0ac6024c161815500be257404e80eb990613ba04ec0a50675017e05e85630002024c161815500be2d3c15584d509dd017e005805f0a4e13b2039c0730ce5024e049809d002d024e05e81ab0402017c000800b0a4e0b846b981530126088c2858401161a0ee2049c1ab012502f624f81ab0002002c16f80930b3d02764ae8e590675024e0058527043e1042031c21f0ce9017e00b805f08661b8424f405f80161b7c10f86f8802f002c01d80010016005c2af84a70872274a00bc017093e000402f8223042a002c16f81ab003d017e00b849f0016149c276801700be06ac24f80010446182c005405f843e002c00b86f9093d005e24b800b002e00ee59b852b01e213b200bc0170ac610e42ad40179ab6005c0e6800a802f02f40008201040606ac04981531c86002c1a6810702a22c34599831b022203fc2b8837916a22eb426f85df0226027400b805f013a03ac077803b07c62c2a00bc01700c5041e15d80bc81ff0e3c37040ef8ede060c3d1409d832e027205ec00b017a100407780f184221aea015c02b000503be0008563058603bc209406383d613f40318329113a218c451851d09722ec2077c0010ac602f42008b4f071e156a05ec56300020b0c17d800b017a2cdc108852b01de3504123832e81df14ac2698252817b158c00082c302aa0bec05e82aa81d30c0430140bd8ac60004161815502ea01fc6ad82fb0d36002c1098d3b1b2a17e407480ef017a01960328197033630041778bfc81df005c26540e995462c2c26540bd8652283c3c583e11411019603280bd05e60bd467640bd97ee0bbc5fa406581de2fe2008cd831262111a000c01100020994107825f00160874258849e80030afc000405f8072042a01dca5b12f229840c18266806734341788d0a80030044005820f043a000412f82310962127c17d8d5b0249004615b83dc8003063c0b8806f056e0884000854d168a0c34202831f06160c3c0d8812b0022100a000c18f02e201bc00582b702d208843588565043a083c12f8259055a12c434f8195093e11ac270874d14be16541ac80f1003a) (q (ReplayFast.packedGroup 6 0x3304003801907362cb42af8cc5012a2f6c4d485811bb60ed46428157037e05e40998caa801b00640068cc9198e009c22e8cc4804f001c6638cc105e61e42012c09917b633140268cc7004a01fc64280830706001c66089a90b02376c031802707360202031c0071352162c2c785870aee0f940e6839b00c5026601280958032011a03fc04d198e331403f808385de330203fc04d198e33140128d5d1992117403f4081837e0344655407f800e1e42012c04d198e33140128cc1000e0c0c5ed89a90b16163c01381cd19862dbc6b2847d0646332c1a485ec804f11742278cc8804b193c1768cc50706001c00c830317b633040cc802513523594037858319860ca42ba8026809b0bfc026406780862f6a031c453198501366628cc1026a00f60038798805326a419282c70ba2160a013c2c705a9001e66280071c3e001c0138ddd18c1009e5ed8cc101fa040c6428cc702a60ebc17f8b4d19560bc4229864319860d5c664840d1451001e6608019000e0bb4178800d808e2f6a003cc43066200840138007030e00a2003c187197e00bc5ed802d0662026c0268019000e04a42fe858d0b2e163c1b484e1041213640e081d70b9a052c0a38c85195602fc01e8690800f061c65f802f17b600b4198809b009a0064006862d0b1e018c033820903821734003814b028e3324642815d1955019e017809b009a2d5c0338ccb03aa17340a58147190a2da465540678562045c235803280c7061c65f8bdb005a013400c81670286128c0ea8663199500362f6836908b613840064029997e015c02c805b04f632ac65c833b04d21bd2013c02117b6310c65e80630c3a008465e8c43066200a4013805900b632e4661833b036e0b1c381806705aa0f5417f8cc680c70cc42c88631052a07840db80a0804f32f45ed8331009a2d5c03f8c61004e0c044d3852b014e0ebc03180de804f00b45ab8c8502020bfc04080271996074c10f8be6810305340708cc90756289203fcb57020603f46638c8505fe08e41d786b5003a030c6a882e6805f0d241a38ccb05623322010c0430033006466480850102020c34d80ad188632f40178c610042170403f81b7014a32e465581490ae204ac059860880ff00842c880810106021434d8c43198a1a1c6604021805e31840408083010a1a6c62180a917b600840d4858503be03f40818c850472331a017c21f00410066660807f010a020c040869b188602a45ed80210352331404a8331005e32ac00c86690256318405d801f058a189200cc02f1956020404180850d36310c6628331009a02a45ed802d00fe2c3465e8099004214140d48b5705b632140808145004e0064665402f8102020c042869b18863314198807f161a32f40548bdb013200840d480a5166200bc2348110805f331c0178100814b0084282850b010606dc0524099998a0e6c66080c101522f6c4d485811bb60ed46428099037e32fc6558a2701a23182060c0a917b6029e1d583b5020102960c78cb881330e6c01081a9010a0204041869b1886077c2c08ddb014a32140df8cab013209c40b58b6c814b008412280c102c100be081869118c2085c7234021814a02a45ed80a7198e0084040802f0202040c63083b505ed00be062807f010a00840418b0d197a02a45ed81a9005e2cc2062c20f1989029e0108085010211a422a4021998a02145ab8cc90042117466382ff0146069417440a385fe0eb41d483c8805f06dc0d68cb8804300840178c43014e32f40e481c301430414665402f999233141a380a10b2e163c01781b88143332401081d10142330c662834703720b240d481c9005e332c31880c50b0a0c8c0ee81ed052902866628347014218c4317861d0dde38340dc8cc5038e070c65f8cb90146310c66083110bfa1034094815b1955028e0518bdb035233146608025064a0b1c16b40a18352331404a8367064a3302010c021014900be0d48cc5012a0db405084e109b6332a010ccc519920d1c0d48095009a0084642802f029a173410a4021998a33241a38095010a020c03f80a903662f6c016802119860b2410e804f195601fc05f801e843b06a46628095042b18b41b3820f86623302010cbdb004200b465e804d198a0d1c0d4809501060c9c0338367036e18b465c804f000e15c46558273197d06a666281a9198e0bd40e8c0a917b506e60568cbc814b029462141a9998a330409ac2f11ace2f6a087cb31036e04160dc8cb881eb030c383406585362b3c032852b166e0964590848880cb2b3c10b829b04b22c8412740338ac211b4019849900ca1244306800113c210c441b80f5112e25bc5148a31020a26ca07ac0010862084c0e8844104462da40a8803b0942148c1dc4065893200cc0878a3c80670bb4000810f0ac211b42ab828b1ab203d410784eb093a074c02981a9043a087c10981350066019446841a985da165400e800104c210c4359410f8ac211b42ab8215021e05ce24c8000821f158423684310aae00fc10881b9021e1a8c5da827d053e128431c8b4e821f06a42b0846d0862105c18d80f3044d01ce087807302e5089e2878499091607ac2bf85f4842b0bb4000820f03a6014c01f420f8036165207ac1d30b2a2cb4291801d06fe0ee40a9824301e9059614d825902c90816000803e840712f422f4201895214e401d836083ff096c01d41eb8a66) (ReplayFast.packedGroup 6 0x140008d59040e013c202870500a500be000801504b6127c00d8029815605da00ac029000a060400a8897000200bc51e81eb0d2617640ce8037121500d60c08035112d00be0148005005e28940c08015112e000401ac48b009e067451e85bb0a2e2c9a017c005005e356406d8052805f225c000805700b22e9404386f30dfe1b4c39181f1006900a60008211005214ac127808700b6014a014c211002a00f400d8b910052084400a803d003614a4127800102d2188c02380db005e2b6a01ecd85038a005410880b70156127a01bc1f113c100d66598cd304d2338200ac0050e0a00140008497009e081c5be8053091a005200fc00113c100760028a3c8037006424f4005803e084400d82c9000a00dc51582cb02820ba404780850cea000401a801902f5001600f82cb003608440008d59000a018c33a8a2b028214941748169169e00d405580bc800b0b2400e801b042208fc11e86750a9a0e7c6dd86e90c4605a41868405028a00140d3401f9ab201b4025825b0422007c012803d09160b9a01ec54d17cd007e0368001003e05a4025823d042200f405182e2807b11d41cf8d63092611ec2028def0b2a00f4186406d803e0004036854d0c46011c207840905de111a036c01f02aa012c00f823d16560844036808101072c741dc408180da000400f80871a7101b6025801f0002096c17182e701220a9c2458024803f2cac108801f08a60b8c1738037011e120c1aa401f9656084400f83af04ae01b41708b3f010101b617280910325007e036808b05c2065c00f406d85ca2cfc036408184222f9a036c2111aa2120c1d987108097356406d804b05ce0b9404580528097036c59582111aa2120c0e788151722057c1d980f6806b1494240849e801b15741f980351389001e0068ab1000e126c514400d800e28a42f78937117a001c51481f3091e2a9c1548aac800f22f40038ab1001a14dc34b85c305da00044f9868f126d001e1768001092e001a010c02117f1003617687c10db20f7c1e68a7b154a07f45494007926e27cc1038aaf000e12f414288bd03e20acc307800d02ee0a1445e81f1000e0acc30784bd009629ec230851100ab2f342b6404b81ae012c12a400d96f62de42b6817705321182003c8bd03e2001c45e825b13161234553800d1559001e3e0855d117a09bc0038aa70a4212542a18a2900723564010400796fa11c400382110a4a126c076400795261f0445e898b01c6001c64680fb011a0642028cb7b00a1004633b8011174a1c6c36b86c50e3e1c3c03680548023020406a85c5002102060fd80c90b8d004606a801105b2007a008c499091e1af4110801080ff144431e407d8502068a03cc079158a326c292825b0ca2153410880530356066a03cc07900fa01fc34b85c30d1a173c10888c7128a2bc414682770342251408385e3158501fe29985370f1e0eec6c185a880fb19442a6807d0a66014c3c7407d8d2e170c03c88c710a225140f8833480f301944fd40738b3604e42c4406f87b60f3c45340678a9a0762031cd5901b5016e6a180da8057047401583bb026210b415a8399043e02f408a402b8032016c2a3802b02e2044c25a871d091e1e3a02dc7d1079e2a6a015c02b07760ad402d402b867a107401584170a5e072c24780e880b7016c1e78743083e0f3c3e0405b908e107c54940498e6e1cd43a080490e7d01465bc8d36809f225c51d81f303f1013605c813301b1012e1f583f503fd01260fb821a808710b42ee400d896a003201ec145034d00d6281837903fe150a019c49b000100b6720802c80630f6c167402f8a0e0d42016c54d1696012a013c237119d009601282130446076c2a6849f15b6084c2a68ba5145614a42f580c705a100961108025042602f2012c213174a15340698025004e034413c802d049219d2016c2131722127a013c2130a9a009c01484a5093d00a6109818d01d5009e109854d0356091c12584a50655009610980010415008e0ca8006804315045f84019892e1264010842f01560062010c1730ac200842358467006613bc218865e8043126400084970046122c2b0802109dd008e24c8d5909161584270845b160e13ac58f820d0ab601246e18da90812103c1858403061e0e8409d833106de00d4028809b00620daa010c499015601ca00cc48b01de0d0200bc001085a0fc46c9869e800f060c0034013832a001a006c4c303ee098a003ccc1009a331c00982ed001a31840108bdb0046358c6618007070a00a4662401380422f6c660807d007900366608013003233140138d4317b600340348c42801b001c0268cc705ea077c2c5858f012e003422d836706920d146658cc300b6043c0178cbc8027004c09e8c4280273304094801900ce001c3348cc4801b330400c8013005a332400b8cc7198a0094642800d000e02c46ab858713520c0c5ed40258032054c0218024805b350c00c8157198a00965ed802502e9009e00c8323066201bc6214017998a330400b8d4317b5005e0038019005a027c4d485811bb601e401281b502ee05d4664814302a605440aa8347190a32ac00b8cbf037e02d4256804f05261df421e8118804b001c094813d004d0036012800700323304006804717b60fe41cd8cc5135216046ed83af190a06fc009ccab0266004a013c6691885003666380251262331c012812d001a))) (q (ReplayFast.packedGroup 6 0x3a017c02f00de010a03ac065009e002c1ad801480e3014c004801c80df106c0034065829e00640bb4045808a005202ac12f0375002602c800300aa01bc020803700ca015c01f801b002e002c00781f30012060c02d80cd057e084c03281270442317a037c055091e0092033c2130bd60274090405582e601060018015007e0104022c4b90015010602280470036005c005803b170207ba001c067002201bc0ed801100ce01d435886df00820154001404180de019c00880750dbe01e4055817f03b6016c6ac804100e20dd4018407980ea0ebc437407581ae00440fe81c480e70044000406787d621bc10c8523006601bc1bc8067012501be00f806d89360012035c02909d10166109814f006e153409c86db0076001c33b801b083614442a4805900da154c035800a80db153409c86db00d2002a035c1f50b8616f45bf4069850a00ea02fc27904ee043400381a100bd0166323805880cf3594033401385e2004a01cc0390025018e1ec801280c30d94009401189360042025c0050095017e20e80f080bb033402d4023800e107c00b40098012008a00fc009003d0046004801080b700243eb40598012252202bc00915890116004804480ab002402f40538012033a027c00903d1013600481588097002418c404780122aaa021c009148d00fe00488d080770024500403780122b32018c00914d100ae00489d8803b0024550401b80122a3200bc00910b500560048aca801f00244ce400b92a20026026800b0cee003c00580090832005401580170a2a1e3c39483e8802f002c015803b002d005600780650029003e00586770016081401d8037188200240078bab002f126418d8917022a1c72007c00b024a084c68e80bd0909002e026801700121184005831b001e010c266801a801f002c00b800900623104021801d1296003c4a7401d86363104230801d13aa0a04554871c803b310423084b9001e037414089d6803712bc06e400b802e002423080310272006c005868d1c7a011c2a8801d007e175a00ec1390aa2002c346850f009e002c71e81390039011e230850f009604e4230854f008d013e42c8abb00d6253a01fc94b0a1e062442a401d9882143c007894503122142007c05b001d006e02180178012013c00d868d08c20054287802b04b22cdc24780cb00ca0c6c554856d003a005c003401d8a5e1d7c1408108802f00ac24784d700361a3431b852f0dca01d46838b990e32014c1fd4015802a013c00b8417007e245c00e800900e5005e20b802b007e006c346850f086e12645e68aa90b1215b200ac02b007e006c346852f0012143c00a80170076126423085670d820c6c079804b955215b200bc0150012013c297803f0ace245c36080f31756007200ac0090cee118409c831b007e006c346850f0b3615b40838aa8801300640048aa900aa00ac247817d00ba05bc01f80150036005c34685cf015e012c4ff405580ae002201bc48f0409005e4a5894f05522512004c0070032005c00d80090d1a252c48d894f0cda0c242ff80271289005e02a80168013005c00c803705020a1400489ff0236275a004c037050a00c400b801b0d2617640f9819f00121b6c025c9fd0552009c4fd4037802e2b1c00e86770d85005e5638007002e09d400e800704ea005c5638bcd003200c401b850f0e3a1464342880f00c225ea01bc04b02c61c7200bc007003200c408a85890056005c2a68ba502ca084c01b848f026e0164144885510a2216402dc4c301fd01663b68b591005015e5ce817c80ab05bc01f40318062116c02a81390a1e1344465886d0fd212e40358289074e1a3428c801b10fd015602a803108b619dc09f803b09fa047c43688a5097e24041f0875280ab22242ed813f0062116c23088b110da0f4c5358900809f1264015404d891e00aa021c499040900c601888c5007e224c00c88cf0086009c463404380361a4c2bd886d03c6232a018c03100322312018c8c5008600ac467875301f221b445884bd07b614dc346816f0fd20a240184043805601341f886cd008501363a9806f0a6e1a3431b8753116e22c40dd816f0fd1012e28c88dc808f143c2b684f709f6151c272866f03161f42011c22500462b1201ec00104262d3c0268440807700ec219834106720c84042867700d100ee2788ddd098d00de62084b103c900b6002803a80530d7c009401f80220012009c013091a00a2009ca310052125c51d801f121607d414282ad002611c418984d7030a00b444b40358a9a1ed409c402d8346081c5c5401388e2001444b896f0306001400084170052004c0ff8d59005a156c4a9853f08c228bc6c1857c805b153401680e5061500be20e800680570004002803e805300141028a3c8017006c0054027891e001200ec01b0d1a143c02a401b8a6e00ac2998515004e007400d86b109f2143c01780d700f2193c42889d1095e001c5d784731581007600d85370a66145400e4027803614cc28a85a90a6d007655983e10f95006e247802e802b009c58288fd03ee21b2002c037000a00bc512801500020074015851704b60c5400d83ff1ab2111c01483130ad2159c353871c803700dc002802f144a005412d82110002006c2948019040e013c6ac8035080a039c1688d5102d203d201bc001002a096c0128019027205da00ec01504b60072017c02f0916) (q (ReplayFast.packedGroup 5 0x152c0008d590616006c0058017085202243b64013802a00460008d590012138400780070072008c01081f7004a2fca004c0110012004a008c001001a356400d8009000e004400780230fa9000e00180348017002c6994021800600c200ac0030f65004e0018a8a80231e4c015400580720082001c00308b6005415a8012800700140138019085a002c001846c800b004400240238072008a007c02d001d000600d8000801700cc007400386ae002c00181e705d5002624b8008804300840044017802e012201dc017132900de00b893c806b005c5d440338a7a0022018c01713cd00be00b8788805b1504004402b802e27fa014c01713f9009e1f98008804b005c10340158012000c1fa802d001d001e00b80091126001c4628753092e233c43685790c2a16c400a8677116211841ea84650936018200ac01702ee001e004849b001212344638497119e00544528029119611bc0858006802b00742178017002a00342ce80010012350c1858952800b005c004800f000a35640068001118a07fc03b87c90072000c54085410047018c604401f897601aa009c01702ed003e004806d001e00740008d590025007624d80088003000400682a2801f0024019800f003701b4004400f8012003c24d8d5880331234004400f8012006449e859d001e126c01c400f8012125c00c859d040e2f940078bf08033002424d800c802f00cc004401397f633cc0098cf6802b00242ae860d07ee0012007c1f304690036004800f0a820032007c2130002001403d8009006a0024006802d0a9a084c29d800f0702019a007c675010500360048001000a00f4100800d02ed002e21a8009006610b40bb40098012006400b800e80130024008801f0016013c103802504c2005409140178cee002200ac00b0095003e0bb800b80e6002600d8511007e002c00a8023001e016c004801d040619ec31b81bb002e01640154009801e006c288803f00160054011839b001201c4013400f801e000401184e1091e0132015c053004f01f40154015801e008c2708461002a00ba011c03702e6003a00ac001046205f42478e1f009a06c2007c065006e006c007801700761444007802300ca0114143805d002a0104103804f004e00fc0b6805104422c62013c28d166604340078023003a015402d4015808a014c21d860f068600fa007c045001e010c013803b003600c42888427001601a400a804701120a3402b802b042e017a02bc03b001601a400a804700fe16f40fa81bc804f0194021800f008a00540138057009a135c0278207171a01bc1838b3480df06bc1e8404380ca00da007c00f00b200aa007c03b00ea) (ReplayFast.packedGroup 2 0xe801b1ab2003400484e1000e0004001803700c6002c0fb80250009002e00c801b0002003401d800909c2001c01b80390006018c0078d5909ae00a42618c1a80030044017800d00221e04004800703ee09fc72286130af6007c3d3800909c2006400680110f0209fc00380130a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24149 : (runProg 6 (evenMask 217) (s24149,get4 s24149 0) p24149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h99 h104 h109 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u50 := (R u114 Z2560 114)
  have u113 := (R u116 (R u114 (R u82 Z2590 82) 114) 116)
  have u118 := (R u116 (R u114 (R u82 Z2599 82) 114) 116)
  have u98 := (R u116 (R u114 (R u82 Z2602 82) 114) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s24149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4935 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1217,(R (R Z5652 u63 63) u127 127),Z1217,Z1217⟩,⟨(R Z2294 u76 76),(R (R Z6843 u28 28) u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3603⟩,⟨⟨(R u71 Z320 71),(R Z5102 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1509 62),(R (R Z5773 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7176,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3830⟩,⟨⟨Z555,(R Z5248 u86 86),Z555,Z555⟩,⟨(R u99 Z1853 99),Z6056,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2954 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4452⟩,⟨⟨Z917,Z5471,Z917,Z917⟩,⟨(R u121 Z2125 121),(R Z6504 u98 98),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4984,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5677,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2360 62),Z6888,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3654⟩,⟨⟨(R u7 Z344 7),(R Z5145 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1600,(R (R Z5816 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2722,Z7279,Z2722,Z2722⟩,Z3875⟩,⟨⟨(R Z647 u109 109),(R Z5274 u86 86),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6148,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z3046 121),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨Z1023,Z5516,Z1023,Z1023⟩,⟨Z2208,Z6588,Z2208,Z2208⟩,Z3388,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z166,(R (R Z5020 u63 63) u127 127),Z166,Z166⟩,⟨Z1375,(R Z5709 u109 109),Z1375,Z1375⟩,⟨Z2405,Z6959,Z2405,Z2405⟩,Z3718⟩,⟨⟨(R u65 Z427 65),(R Z5175 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1651 80),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2825,(R (R Z7589 u28 28) u98 98),Z2825,Z2825⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z703 u94 94),(R (R Z5303 u86 86) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z6248,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,(R u116 Z3117 116),(R Z4748 u76 76)⟩,⟨⟨Z1129,Z5552,Z1129,Z1129⟩,⟨Z2245,(R Z6721 u28 28),Z2245,Z2245⟩,Z3445,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5060 u84 84) u86 86),Z267,Z267⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5748 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7097 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3764⟩,⟨⟨Z500,(R Z5223 u86 86),Z500,Z500⟩,⟨(R u99 Z1808 99),Z5980,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2878,(R Z7688 u28 28),Z2878,Z2878⟩,Z4316⟩,⟨⟨(R u71 Z749 71),Z5434,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2043,Z6436,Z2043,Z2043⟩,(R u126 Z3304 126),(R (R Z4775 u76 76) u86 86)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,(R Z6813 u104 104),Z2261,Z2261⟩,Z3521,(R Z4910 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4957,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5656,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2306,Z6852,Z2306,Z2306⟩,Z3611⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1520 62),Z5786,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u99 Z2659 99),Z7232,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3854⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5255 u86 86),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1879,Z6080,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z7767 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4524 u109 109)⟩,⟨⟨Z938,(R (R Z5480 u63 63) u127 127),Z938,Z938⟩,⟨Z2157,Z6524,Z2157,Z2157⟩,Z3357,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4990 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1353,Z1353⟩,⟨(R u62 Z2367 62),Z6892,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3674⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5150 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1604 u127 127),(R (R Z5832 u109 109) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2732,Z7320,Z2732,Z2732⟩,Z3879⟩,⟨⟨Z652,(R Z5278 u86 86),Z652,Z652⟩,⟨Z1931,Z6184,Z1931,Z1931⟩,(R u121 Z3059 121),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1049,Z5522,Z1049,Z1049⟩,⟨(R u99 Z2217 99),(R Z6628 u98 98),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3415,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84)⟩,⟨Z1385,(R (R Z5716 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2426 u63 63),Z6976,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3735⟩,⟨⟨Z436,(R (R Z5187 u84 84) u117 117),Z436,Z436⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2838,(R Z7594 u28 28),Z2838,Z2838⟩,(R Z4132 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5308 u86 86) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),Z6272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z5564 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z6727,Z2249,Z2249⟩,Z3452,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R (R (R Z5069 u84 84) u86 86) u117 117),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1461,(R (R Z5752 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u80 Z2487 80),Z7114,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3789⟩,⟨⟨Z514,(R Z5232 u86 86),Z514,Z514⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5996,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7693 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4340 u109 109)⟩,⟨⟨(R u80 Z794 80),Z5445,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z2053,(R Z6456 u28 28),Z2053,Z2053⟩,Z3317,(R (R Z4781 u76 76) u86 86)⟩,⟨⟨(R u71 Z1175 71),(R Z5617 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2270,(R Z6819 u28 28),Z2270,Z2270⟩,Z3531,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4966,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5662 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2316,(R Z6862 u98 98),Z2316,Z2316⟩,Z3616⟩,⟨⟨(R u71 Z332 71),(R Z5124 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1559,(R Z5793 u109 109),Z1559,Z1559⟩,⟨(R u116 Z2697 116),(R Z7251 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3861⟩,⟨⟨Z615,(R Z5261 u86 86),Z615,Z615⟩,⟨Z1893,Z6104,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7808 u98 98) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5492,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z6548 u28 28),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3375,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1360,(R (R Z5701 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u126 Z2390 126),Z6897,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2741,Z7334,Z2741,Z2741⟩,(R Z4008 u76 76)⟩,⟨⟨(R Z676 u16 16),(R (R Z5285 u86 86) u109 109),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1937,Z6200,Z1937,Z1937⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z5530,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨(R u99 Z2226 99),Z6672,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3425,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5050 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1390,(R (R Z5728 u109 109) u117 117),Z1390,Z1390⟩,⟨(R Z2449 u109 109),(R Z6997 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3754⟩,⟨⟨Z462,(R (R (R Z5192 u63 63) u84 84) u127 127),Z462,Z462⟩,⟨Z1723,Z5902,Z1723,Z1723⟩,⟨(R Z2851 u63 63),(R Z7623 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4204 u86 86)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5312 u63 63) u86 86) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6292,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u62 Z3183 62),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,(R Z6754 u28 28),Z2253,Z2253⟩,Z3503,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z5091 u84 84),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1485,Z5758,Z1485,Z1485⟩,⟨Z2613,(R Z7133 u28 28),Z2613,Z2613⟩,Z3806⟩,⟨⟨Z519,(R Z5238 u86 86),Z519,Z519⟩,⟨Z1831,Z6016,Z1831,Z1831⟩,⟨(R u57 Z2933 57),(R Z7723 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u80 Z804 80),Z5454,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z2083,(R Z6476 u104 104),Z2083,Z2083⟩,Z3321,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z1193,(R Z5625 u109 109),Z1193,Z1193⟩,⟨Z2279,(R Z6829 u28 28),Z2279,Z2279⟩,Z3547,(R Z4925 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4975 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),Z5670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),Z6878,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3620⟩,⟨⟨(R u7 Z337 7),(R Z5138 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1579 u63 63),(R (R Z5810 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 (R u114 Z2704 114) 116),(R Z7266 u98 98),(R u116 (R u114 Z2704 114) 116),(R u116 (R u114 Z2704 114) 116)⟩,Z3866⟩,⟨⟨Z625,(R Z5266 u86 86),Z625,Z625⟩,⟨Z1898,Z6127,Z1898,Z1898⟩,(R u57 Z3022 57),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5506,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z6568 u28 28),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3382,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z161,(R Z5008 u117 117),Z161,Z161⟩,⟨Z1370,Z5705,Z1370,Z1370⟩,⟨(R Z2396 u109 109),Z6911,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3710⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,Z5850,Z1639,Z1639⟩,⟨(R u62 Z2781 62),(R Z7568 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4052 u84 84)⟩,⟨⟨Z683,(R (R Z5294 u86 86) u117 117),Z683,Z683⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z6224,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,(R u116 Z3102 116),(R Z4739 u76 76)⟩,⟨⟨Z1080,Z5544,Z1080,Z1080⟩,⟨Z2238,Z6700,Z2238,Z2238⟩,Z3437,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1421 90),(R (R Z5737 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7047,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3760⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z5217 u86 86),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R u99 Z1793 99),Z5956,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7648 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R (R Z4249 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5427 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6416,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3202 126),(R (R Z4771 u76 76) u86 86)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,Z6806,Z2257,Z2257⟩,Z3512,(R (R Z4904 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5097 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1496 u94 94),(R (R Z5764 u109 109) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2635 u52 52),(R Z7158 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3826⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5244 u86 86),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6031,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u57 Z2940 57),(R Z7737 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u80 Z808 80),Z5462,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u121 Z2112 121),(R Z6493 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3328,(R Z4815 u76 76)⟩,⟨⟨Z1201,(R (R Z5637 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z2290 u76 76),Z6835,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3589,(R (R Z4929 u86 86) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1228,Z5653,Z1228,Z1228⟩,⟨Z2297,(R Z6844 u28 28),Z2297,Z2297⟩,Z3608⟩,⟨⟨(R u71 Z321 71),(R (R Z5107 u84 84) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1510 62),(R (R Z5782 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7178 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3833⟩,⟨⟨Z561,(R Z5249 u86 86),Z561,Z561⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6060,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u121 Z2956 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4472⟩,⟨⟨Z926,(R (R Z5472 u63 63) u127 127),Z926,Z926⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,Z3352,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4987 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5678,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2362 62),Z6889,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3663⟩,⟨⟨(R u71 Z361 71),(R Z5146 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1601 u127 127),(R Z5820 u109 109),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2723,(R Z7283 u104 104),Z2723,Z2723⟩,Z3876⟩,⟨⟨(R Z649 u109 109),(R Z5275 u86 86),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1924,(R Z6152 u104 104),Z1924,Z1924⟩,(R u121 Z3047 121),(R Z4660 u117 117)⟩,⟨⟨Z1032,(R Z5517 u117 117),Z1032,Z1032⟩,⟨(R Z2210 u35 35),Z6592,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3390,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),Z5022,(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84)⟩,⟨Z1377,Z5710,Z1377,Z1377⟩,⟨Z2412,(R Z6961 u28 28),Z2412,Z2412⟩,Z3719⟩,⟨⟨(R u65 Z428 65),(R Z5176 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1654 u94 94),(R (R Z5867 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2826,(R Z7591 u28 28),Z2826,Z2826⟩,(R Z4108 u117 117)⟩,⟨⟨Z705,(R Z5304 u86 86),Z705,Z705⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,(R Z3120 u122 122),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z5556,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,(R Z6723 u98 98),Z2246,Z2246⟩,Z3446,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5062 u84 84) u86 86),Z268,Z268⟩,⟨Z1447,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R (R Z2479 u16 16) u64 64),Z7103,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3784⟩,⟨⟨Z503,(R Z5225 u86 86),Z503,Z503⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5984,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2888,(R (R Z7689 u28 28) u98 98),Z2888,Z2888⟩,Z4319⟩,⟨⟨(R u71 Z751 71),Z5436,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2044,Z6440,Z2044,Z2044⟩,(R u126 Z3305 126),(R (R (R Z4776 u76 76) u86 86) u109 109)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z6814,Z2262,Z2262⟩,Z3522,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4959,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1233 u84 84),Z5658,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2308,(R Z6857 u98 98),Z2308,Z2308⟩,Z3613⟩,⟨⟨(R u71 Z326 71),(R Z5117 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1521 u26 26),(R (R Z5787 u63 63) u127 127),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u116 (R u114 Z2693 114) 116),Z7234,(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3858⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5257 u63 63) u86 86) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1883,(R Z6084 u104 104),Z1883,Z1883⟩,⟨(R u121 Z2963 121),(R Z7772 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4528⟩,⟨⟨Z940,(R (R (R Z5487 u63 63) u109 109) u127 127),Z940,Z940⟩,⟨Z2159,Z6529,Z2159,Z2159⟩,Z3359,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4991,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,(R Z5689 u117 117),Z1355,Z1355⟩,⟨(R u62 Z2368 62),(R Z6893 u98 98),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3675⟩,⟨⟨(R u71 Z366 71),(R (R Z5153 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1605 u127 127),(R (R Z5833 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2735,(R Z7322 u28 28),Z2735,Z2735⟩,Z3881⟩,⟨⟨Z657,(R (R Z5281 u86 86) u117 117),Z657,Z657⟩,⟨Z1934,Z6188,Z1934,Z1934⟩,(R u121 Z3060 121),(R Z4716 u117 117)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5523,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u99 Z2220 99),(R Z6656 u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3417,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5038 u117 117),Z194,Z194⟩,⟨Z1387,Z5720,Z1387,Z1387⟩,⟨(R Z2427 u63 63),(R (R Z6993 u28 28) u98 98),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3737⟩,⟨⟨Z440,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z440,Z440⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2848,(R Z7596 u28 28),Z2848,Z2848⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5309 u63 63) u86 86) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1992 7),(R Z6276 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z6738 u28 28),Z2250,Z2250⟩,Z3454,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z5070 u84 84) u86 86),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1469,(R Z5753 u109 109),Z1469,Z1469⟩,⟨(R u80 Z2493 80),(R Z7118 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3801⟩,⟨⟨Z515,(R (R (R Z5234 u63 63) u86 86) u127 127),Z515,Z515⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6000 u98 98),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 Z2911 116),(R Z7696 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4344⟩,⟨⟨(R u80 Z798 80),Z5447,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z2054,Z6460,Z2054,Z2054⟩,Z3318,(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z1182,Z5618,Z1182,Z1182⟩,⟨Z2271,(R Z6821 u98 98),Z2271,Z2271⟩,Z3534,(R Z4922 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4967,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5663,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2318,(R Z6869 u104 104),Z2318,Z2318⟩,Z3617⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1564,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1564,Z1564⟩,⟨(R u116 Z2698 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3862⟩,⟨⟨Z620,(R Z5263 u86 86),Z620,Z620⟩,⟨Z1894,Z6108,Z1894,Z1894⟩,⟨Z3018,(R Z7843 u104 104),Z3018,Z3018⟩,(R Z4560 u109 109)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5493 u63 63) u127 127),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z6552 u28 28) u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3376,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨Z141,Z4999,Z141,Z141⟩,⟨(R Z1363 u28 28),(R Z5702 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z6898,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨(R u1 Z392 1),(R Z5162 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5846 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2744,(R Z7343 u28 28),Z2744,Z2744⟩,(R Z4012 u76 76)⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5288 u86 86) u109 109) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1945,Z6212,Z1945,Z1945⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4734 u76 76) u86 86)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R (R Z5531 u63 63) u127 127),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨(R u99 Z2230 99),(R Z6676 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3427,(R (R (R Z4867 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1391,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1391,Z1391⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7012 u98 98),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u90 Z472 90),(R Z5210 u86 86),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1725,Z5906,Z1725,Z1725⟩,⟨Z2857,(R Z7633 u28 28),Z2857,Z2857⟩,(R Z4208 u86 86)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5419,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u71 Z2018 71),Z6404,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 Z3194 62) u64 64),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨(R u7 Z1148 7),(R Z5581 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,Z3505,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5092 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,Z5759,Z1487,Z1487⟩,⟨Z2626,Z7141,Z2626,Z2626⟩,Z3823⟩,⟨⟨Z535,(R Z5240 u86 86),Z535,Z535⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R u57 Z2935 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4376⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5455,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u57 Z2086 57),Z6480,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3322,(R Z4810 u76 76)⟩,⟨⟨Z1195,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1195,Z1195⟩,⟨Z2280,Z6830,Z2280,Z2280⟩,Z3550,(R Z4926 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4978 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),(R (R Z5671 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2354 62),Z6880,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3633⟩,⟨⟨(R u7 Z338 7),(R Z5141 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1580,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1580,Z1580⟩,⟨(R u116 (R u114 Z2706 114) 116),(R (R Z7267 u98 98) u104 104),(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩,Z3868⟩,⟨⟨Z628,(R (R (R Z5267 u63 63) u86 86) u127 127),Z628,Z628⟩,⟨(R Z1919 u109 109),Z6128,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u57 Z3032 57),(R Z4624 u109 109)⟩,⟨⟨Z976,(R (R Z5507 u63 63) u127 127),Z976,Z976⟩,⟨Z2189,(R Z6572 u98 98),Z2189,Z2189⟩,Z3384,(R Z4849 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z5011 u63 63) u127 127),Z162,Z162⟩,⟨Z1372,(R (R Z5706 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2401,(R Z6912 u104 104),Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u65 Z421 65),(R (R Z5169 u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u80 Z1640 80),(R (R Z5851 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 Z2786 62),Z7572,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4064⟩,⟨⟨Z685,(R Z5295 u86 86),Z685,Z685⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6232,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,(R u116 Z3106 116),(R Z4740 u76 76)⟩,⟨⟨Z1086,(R Z5547 u117 117),Z1086,Z1086⟩,⟨Z2242,Z6708,Z2242,Z2242⟩,Z3439,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 Z1424 90),Z5745,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z7049,Z2454,Z2454⟩,Z3761⟩,⟨⟨Z493,(R Z5219 u86 86),Z493,Z493⟩,⟨(R u99 Z1797 99),Z5960,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7651 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R (R Z4251 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z745 71),Z5429,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),(R Z6420 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R (R Z4772 u76 76) u86 86)⟩,⟨⟨(R u71 Z1163 71),Z5589,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z6808 u28 28),Z2258,Z2258⟩,Z3515,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5099 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1497 u94 94),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7159,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3827⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5245 u86 86),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6032,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u57 Z2943 57),(R (R Z7742 u28 28) u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4416⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5463 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u121 Z2117 121),(R Z6495 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335,(R Z4816 u76 76)⟩,⟨⟨Z1203,(R (R Z5646 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2291 u76 76),(R Z6839 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3591,(R Z4930 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4952,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5654,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2299,(R Z6845 u28 28),Z2299,Z2299⟩,Z3609⟩,⟨⟨(R u71 Z322 71),(R (R Z5111 u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1515 62),(R Z5783 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u99 Z2656 99),(R Z7217 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3835⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5251 u86 86),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u116 Z1864 116),(R Z6064 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2957 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z932,(R Z5473 u109 109),Z932,Z932⟩,⟨Z2151,(R Z6516 u104 104),Z2151,Z2151⟩,Z3353,(R (R Z4830 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4988,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R (R Z5679 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2364 62),Z6890,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3665⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1602 u127 127),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2729,Z7287,Z2729,Z2729⟩,Z3877⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5276 u63 63) u86 86) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1925,Z6168,Z1925,Z1925⟩,(R u121 Z3048 121),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨Z1044,Z5518,Z1044,Z1044⟩,⟨Z2212,Z6600,Z2212,Z2212⟩,Z3412,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z5027,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z1379,(R Z5713 u117 117),Z1379,Z1379⟩,⟨Z2414,Z6971,Z2414,Z2414⟩,Z3729⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R (R Z5868 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2828,(R (R Z7592 u28 28) u104 104),Z2828,Z2828⟩,Z4116⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5306 u63 63) u86 86) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1981 7),(R Z6256 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3124,(R (R Z4754 u76 76) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6725,Z2247,Z2247⟩,Z3447,(R Z4886 u76 76)⟩⟩,⟨⟨⟨Z269,(R (R Z5064 u84 84) u86 86),Z269,Z269⟩,⟨Z1450,Z5750,Z1450,Z1450⟩,⟨(R (R Z2480 u16 16) u64 64),Z7107,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3786⟩,⟨⟨Z505,(R Z5230 u86 86),Z505,Z505⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5988,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7691 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4328⟩,⟨⟨(R u80 Z787 80),(R (R Z5442 u63 63) u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z2047,Z6448,Z2047,Z2047⟩,(R u126 Z3306 126),(R (R Z4777 u76 76) u86 86)⟩,⟨⟨(R u71 Z1172 71),Z5614,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2264,Z6817,Z2264,Z2264⟩,Z3524,(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4964,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5659 u117 117),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2310,(R (R Z6858 u98 98) u104 104),Z2310,Z2310⟩,Z3614⟩,⟨⟨(R u71 Z330 71),(R (R Z5119 u84 84) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1553,(R (R Z5788 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u116 (R u114 Z2694 114) 116),(R Z7238 u28 28),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3859⟩,⟨⟨Z599,(R Z5258 u86 86),Z599,Z599⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨(R (R u121 (R Z2964 u113 113) 121) u122 122),(R Z7787 u104 104),(R (R u121 (R Z2964 u113 113) 121) u122 122),(R (R u121 (R Z2964 u113 113) 121) u122 122)⟩,(R Z4540 u117 117)⟩,⟨⟨Z942,Z5489,Z942,Z942⟩,⟨Z2162,Z6532,Z2162,Z2162⟩,Z3372,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4993,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z6895,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5154 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1606,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2738,Z7332,Z2738,Z2738⟩,(R Z3976 u76 76)⟩,⟨⟨Z660,(R Z5282 u86 86),Z660,Z660⟩,⟨Z1935,Z6192,Z1935,Z1935⟩,(R Z3069 u127 127),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z5524 u109 109),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R u99 Z2223 99),Z6660,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3422,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5040,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1388,(R (R Z5724 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2432,(R Z6995 u28 28),Z2432,Z2432⟩,Z3738⟩,⟨⟨Z453,(R Z5190 u84 84),Z453,Z453⟩,⟨(R u65 Z1703 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2849 u63 63),(R (R Z7607 u98 98) u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z723 7),(R Z5310 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1993 7),Z6280,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨(R u7 Z1143 7),Z5569,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,Z6739,Z2251,Z2251⟩,Z3498,(R (R Z4898 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1470,Z5754,Z1470,Z1470⟩,⟨(R Z2501 u104 104),Z7124,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3803⟩,⟨⟨Z517,(R Z5235 u86 86),Z517,Z517⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨Z2913,(R (R Z7707 u98 98) u104 104),Z2913,Z2913⟩,(R Z4356 u117 117)⟩,⟨⟨(R u80 Z799 80),Z5452,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z2055,(R Z6464 u98 98),Z2055,Z2055⟩,Z3319,(R (R (R (R Z4783 u63 63) u76 76) u86 86) u127 127)⟩,⟨⟨Z1183,Z5620,Z1183,Z1183⟩,⟨Z2273,(R Z6824 u104 104),Z2273,Z2273⟩,Z3545,(R Z4923 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4968,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5665,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2320,Z6870,Z2320,Z2320⟩,Z3618⟩,⟨⟨Z334,(R Z5127 u84 84),Z334,Z334⟩,⟨(R Z1577 u63 63),Z5800,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u116 Z2700 116),(R Z7253 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3863⟩,⟨⟨Z621,(R (R Z5264 u86 86) u117 117),Z621,Z621⟩,⟨Z1895,Z6120,Z1895,Z1895⟩,(R u57 Z3020 57),Z4564⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5502 u63 63) u127 127),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6556 u28 28),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3378,(R Z4846 u76 76)⟩⟩,⟨⟨⟨Z155,Z5000,Z155,Z155⟩,⟨(R Z1364 u28 28),(R Z5703 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6900,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨(R u1 Z398 1),(R Z5163 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R Z5847 u117 117),Z1637,Z1637⟩,⟨(R u62 Z2774 62),(R (R Z7357 u28 28) u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u80 Z680 80),(R (R Z5289 u86 86) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1948,(R Z6216 u104 104),Z1948,Z1948⟩,(R (R Z3094 u28 28) u64 64),(R Z4736 u76 76)⟩,⟨⟨Z1078,(R Z5534 u109 109),Z1078,Z1078⟩,⟨(R u99 Z2233 99),(R Z6680 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3428,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1392,(R Z5734 u117 117),Z1392,Z1392⟩,⟨(R (R Z2451 u109 109) u127 127),Z7041,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3758⟩,⟨⟨(R u90 Z476 90),(R Z5211 u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1734,Z5930,Z1734,Z1734⟩,⟨Z2858,(R Z7646 u28 28),Z2858,Z2858⟩,(R Z4244 u86 86)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5421,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u71 Z2019 71),Z6408,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3195 126),(R (R Z4769 u76 76) u86 86)⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,Z6767,Z2255,Z2255⟩,Z3506,(R (R (R Z4902 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5093 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1490,(R (R Z5760 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2631,(R Z7146 u98 98),Z2631,Z2631⟩,Z3824⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5242 u86 86),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1836,Z6028,Z1836,Z1836⟩,⟨(R u57 Z2936 57),(R Z7735 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4380⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5457,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u57 Z2089 57),Z6484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z1197,(R Z5634 u117 117),Z1197,Z1197⟩,⟨Z2282,(R Z6831 u98 98),Z2282,Z2282⟩,Z3572,(R Z4927 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4979,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5673,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u62 Z2356 62),Z6884,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3635⟩,⟨⟨(R u7 Z340 7),(R Z5143 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1582,Z5814,Z1582,Z1582⟩,⟨(R u116 Z2709 116),(R Z7268 u98 98),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3873⟩,⟨⟨Z631,(R Z5270 u86 86),Z631,Z631⟩,⟨(R Z1920 u117 117),(R Z6132 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3033 57),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5508 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2196,Z6580,Z2196,Z2196⟩,Z3385,(R Z4850 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z5017 u117 117),Z163,Z163⟩,⟨Z1373,(R (R Z5707 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1642 80),(R (R Z5852 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2787 62),(R Z7578 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4080⟩,⟨⟨(R u80 Z689 80),(R Z5296 u86 86),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6244,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u116 Z3115 116),(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R Z1098 u18 18),Z5548,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,Z3441,(R Z4874 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5058 u84 84) u86 86),Z247,Z247⟩,⟨Z1427,(R (R Z5746 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2459,Z7052,Z2459,Z2459⟩,Z3762⟩,⟨⟨Z497,(R (R (R Z5221 u63 63) u86 86) u127 127),Z497,Z497⟩,⟨(R u99 Z1799 99),Z5964,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2876 u127 127),Z7654,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4252 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z5430 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2041,Z6428,Z2041,Z2041⟩,(R u126 Z3302 126),(R (R Z4773 u76 76) u86 86)⟩,⟨⟨(R u71 Z1165 71),Z5591,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z6810 u98 98),Z2259,Z2259⟩,Z3517,(R Z4907 u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5100 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1498 u94 94),(R Z5770 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7167,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3828⟩,⟨⟨Z548,(R (R (R Z5246 u63 63) u86 86) u127 127),Z548,Z548⟩,⟨(R Z1844 u52 52),Z6036,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2945 57),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5468,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u121 Z2119 121),(R Z6496 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337,(R Z4819 u76 76)⟩,⟨⟨Z1205,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1205,Z1205⟩,⟨(R Z2292 u76 76),(R (R Z6840 u28 28) u98 98),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3596,(R (R Z4933 u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4955,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5655 u109 109),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2304,(R Z6847 u28 28),Z2304,Z2304⟩,Z3610⟩,⟨⟨(R u71 Z324 71),(R Z5112 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 Z1516 62),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u99 Z2658 99),Z7223,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3839⟩,⟨⟨(R Z570 u28 28),(R (R Z5254 u86 86) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R Z7765 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4516⟩,⟨⟨Z935,Z5478,Z935,Z935⟩,⟨Z2154,Z6520,Z2154,Z2154⟩,Z3355,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4989,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,(R Z5680 u109 109),Z1352,Z1352⟩,⟨(R u62 Z2365 62),(R Z6891 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3670⟩,⟨⟨(R u71 Z363 71),(R Z5148 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1603 u127 127),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2731,Z7289,Z2731,Z2731⟩,Z3878⟩,⟨⟨(R Z651 u109 109),(R (R Z5277 u86 86) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,(R u121 Z3058 121),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1046,(R (R Z5520 u63 63) u127 127),Z1046,Z1046⟩,⟨(R Z2213 u35 35),(R Z6608 u98 98),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3413,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R (R Z5028 u63 63) u127 127),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z1384,Z5715,Z1384,Z1384⟩,⟨(R Z2425 u63 63),(R Z6972 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3733⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z5869 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,(R Z7593 u28 28),Z2837,Z2837⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5307 u86 86) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1986 7),Z6260,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5563 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z6726 u104 104),Z2248,Z2248⟩,Z3449,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z5068 u84 84) u86 86),Z270,Z270⟩,⟨Z1459,(R (R Z5751 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u80 Z2484 80),(R Z7108 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3787⟩,⟨⟨Z512,(R (R Z5231 u86 86) u117 117),Z512,Z512⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5992 u28 28),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7692 u28 28) u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4332⟩,⟨⟨(R u80 Z788 80),Z5444,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z2052,Z6452,Z2052,Z2052⟩,(R Z3315 u127 127),(R (R (R Z4780 u76 76) u86 86) u117 117)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,Z6818,Z2269,Z2269⟩,Z3528,(R (R Z4917 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4965 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1248 57),Z5661,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z6859 u98 98),Z2313,Z2313⟩,Z3615⟩,⟨⟨(R u71 Z331 71),(R Z5120 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1554,(R Z5789 u109 109),Z1554,Z1554⟩,⟨(R u116 (R u114 Z2695 114) 116),Z7244,(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩,Z3860⟩,⟨⟨Z609,(R (R Z5260 u86 86) u109 109),Z609,Z609⟩,⟨Z1888,Z6100,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7804 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4548⟩,⟨⟨Z943,Z5491,Z943,Z943⟩,⟨Z2175,(R Z6536 u28 28),Z2175,Z2175⟩,Z3373,(R Z4840 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4994 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1359,(R (R Z5692 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u126 Z2388 126),(R Z6896 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3690⟩,⟨⟨Z387,(R Z5155 u84 84),Z387,Z387⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2740,(R Z7333 u28 28),Z2740,Z2740⟩,(R Z3992 u76 76)⟩,⟨⟨(R Z675 u16 16),(R (R (R Z5284 u63 63) u86 86) u127 127),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1936,(R Z6196 u28 28),Z1936,Z1936⟩,Z3071,(R (R Z4728 u63 63) u127 127)⟩,⟨⟨(R (R Z1073 u86 86) u117 117),Z5525,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u99 Z2224 99),Z6664,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3424,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1389,(R Z5725 u109 109),Z1389,Z1389⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6996 u28 28) u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3739⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1713,Z5890,Z1713,Z1713⟩,⟨(R Z2850 u63 63),(R Z7608 u98 98),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4196 u86 86)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5311 u63 63) u86 86) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3181 62),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z6744,Z2252,Z2252⟩,Z3501,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z297 u86 86),(R Z5088 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1472,(R Z5757 u117 117),Z1472,Z1472⟩,⟨(R u57 Z2518 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨Z518,(R Z5237 u86 86),Z518,Z518⟩,⟨Z1829,(R Z6012 u104 104),Z1829,Z1829⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7708 u98 98),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u80 Z800 80),(R (R Z5453 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2056,Z6472,Z2056,Z2056⟩,Z3320,(R Z4802 u76 76)⟩,⟨⟨Z1189,Z5622,Z1189,Z1189⟩,⟨Z2274,Z6825,Z2274,Z2274⟩,Z3546,(R Z4924 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4969,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1274 121),(R Z5668 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2348,(R Z6874 u104 104),Z2348,Z2348⟩,Z3619⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1578 u63 63),(R (R Z5801 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z7256 u28 28),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3864⟩,⟨⟨Z623,(R Z5265 u86 86),Z623,Z623⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,(R u57 Z3021 57),(R Z4576 u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z6560 u28 28),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3380,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z5001 u63 63) u127 127),Z158,Z158⟩,⟨(R Z1365 u28 28),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),(R Z6909 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1638 80),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2780 62),(R Z7358 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5291 u63 63) u86 86) u109 109) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1950,Z6220,Z1950,Z1950⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4738 u76 76)⟩,⟨⟨Z1079,(R (R Z5541 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u99 Z2235 99),(R Z6688 u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3434,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5054,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R Z2452 u127 127),(R Z7043 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3759⟩,⟨⟨(R u90 Z485 90),(R Z5212 u86 86),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1735 u50 50),Z5942,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7647 u28 28) u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4248 u86 86)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5423 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6412 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3198 126),(R (R Z4770 u76 76) u86 86)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5585 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z6769 u28 28),Z2256,Z2256⟩,Z3510,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5095 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1495 u94 94),(R Z5761 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z7147 u98 98) u104 104),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3825⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5243 u86 86) u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6029,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u57 Z2938 57),(R (R Z7736 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5459,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R Z4814 u76 76)⟩,⟨⟨Z1200,Z5635,Z1200,Z1200⟩,⟨Z2285,(R Z6834 u104 104),Z2285,Z2285⟩,Z3574,(R Z4928 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4982,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5676 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2358 62),Z6885,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3653⟩,⟨⟨(R u7 Z341 7),(R (R Z5144 u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1591,(R (R Z5815 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7278 u104 104),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3874⟩,⟨⟨Z646,(R (R Z5273 u86 86) u117 117),Z646,Z646⟩,⟨(R (R Z1921 u109 109) u117 117),Z6136,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z3034 57),(R Z4644 u109 109)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5509,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2202,(R Z6584 u104 104),Z2202,Z2202⟩,Z3386,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨Z164,Z5019,Z164,Z164⟩,⟨Z1374,Z5708,Z1374,Z1374⟩,⟨Z2403,(R Z6922 u28 28),Z2403,Z2403⟩,Z3715⟩,⟨⟨(R u65 Z424 65),(R (R Z5174 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1649 80),(R Z5863 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2792 62),(R Z7588 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4088⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5297 u63 63) u86 86) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6245,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3116,(R Z4746 u76 76)⟩,⟨⟨(R Z1102 u18 18),(R (R Z5550 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2244,Z6719,Z2244,Z2244⟩,Z3443,(R (R (R Z4875 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z259,(R (R Z5059 u84 84) u86 86),Z259,Z259⟩,⟨(R u90 Z1433 90),(R Z5747 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2475 u64 64),Z7096,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3763⟩,⟨⟨Z499,(R Z5222 u86 86),Z499,Z499⟩,⟨(R u99 Z1805 99),Z5968,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7662 u98 98) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4313⟩,⟨⟨(R u71 Z748 71),Z5431,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2042,(R Z6432 u104 104),Z2042,Z2042⟩,(R u126 Z3303 126),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨(R u71 Z1167 71),Z5595,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,Z6812,Z2260,Z2260⟩,Z3519,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 Z1504 62),Z5772,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u116 Z2646 116),Z7169,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3829⟩,⟨⟨Z550,(R Z5247 u86 86),Z550,Z550⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6052,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u57 Z2948 57),(R (R Z7744 u28 28) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4424⟩,⟨⟨(R u1 Z823 1),Z5470,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2123 121),Z6500,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1207,(R (R Z5651 u63 63) u127 127),Z1207,Z1207⟩,⟨(R Z2293 u76 76),(R Z6842 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3599,(R Z4934 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24149 ok24149)
