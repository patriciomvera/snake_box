import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38289 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 909828290939273254) (lf 155653)) (node (lf 53330676293661) (lf 128653330300956) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276495052932) (lf 1035947767908483130) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 1130525563267301412) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1138699) (lf 3359091) (lf 1044953873959813188) (lf 1138699)) (node (lf 26940786663433) (lf 16107044904) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429406408) (lf 8043744296414825070664) (lf 131956429406408) (lf 131956429406408)) (node (lf 7315693613) (lf 7231790284410349322248) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 109960491499578) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 8855446078252865290324) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056403) (lf 1044923083875680268) (lf 2056403) (lf 2056403))) (node (node (lf 828750302433935496) (lf 1035947770123173978) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711688377) (lf 9150539923744552026166) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 1130493675819008012) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 127553415725078) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3211591) (lf 999900283755282474) (lf 1204359)) (node (lf 12953329809) (lf 8265123215508996046876) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 8412616123096857378880) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 138000118366250) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361715875) (lf 1035951066443415592) (lf 129204361715875) (lf 129204361715875)) (node (lf 14430134419) (lf 119860995244116) (lf 14430134419) (lf 14430134419)) (node (lf 61030076833871) (lf 693629114103578632) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295408787) (lf 12886040640) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607919) (lf 8634058105779951190060) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762026697) (lf 9150593984532266614870) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986798679) (lf 909804095509413900) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 774704901707366428) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362559535) (lf 8855446061760190873654) (lf 4362559535) (lf 4362559535)) (node (lf 1585320401457348696) (lf 137998641971220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 972878684917268506) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 972874282441424944) (lf 2483134469)) (node (lf 15235080355) (lf 1008900880973791272) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 8265096213702441074752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803273) (lf 15570763893) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1302667) (lf 981870490002604060) (lf 1302667) (lf 1302667)) (node (lf 90673421238057828838834188) (lf 8855256905078282829868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217476) (lf 126458467762266) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317645164718) (lf 828759097586614280) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256777031044682629126) (lf 15301927012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1053942375476838454) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 9150666047623862812768) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 141303956185305) (lf 101165002440724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397517) (lf 7822239228152575868956) (lf 88521223397517) (lf 88521223397517)) (node (lf 140750441873584) (lf 13422362682) (lf 140750441873584) (lf 140750441873584)) (node (lf 17248821409) (lf 1130534358420930582) (lf 17248821409) (lf 17248821409)) (node (lf 3227927) (lf 127555698163744) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3375461) (lf 122058139484230) (lf 73735)) (node (lf 56628540153895) (lf 900825483422728232) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164155175485482) (lf 138004280311896) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 7822284272944942678060) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621101266) (lf 131957099724906) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16175177905) (lf 972852292208869384) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805764233) (lf 1026937272601968724) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 9150485880549023481910) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 1130491476527284232) (lf 6241869909) (lf 6241869909)) (node (lf 2056413) (lf 738672806958759958) (lf 2056413) (lf 2056413))) (node (node (lf 2080595991) (lf 7896071240443822080028) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692867) (lf 15704342586) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772442819) (lf 1130496975696117792) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 1044931881579446308) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 1071957877524906022) (lf 286731)) (node (lf 10625756967207516225552) (lf 8043735265026314502172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 1026943867054456890) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808365607) (lf 1130500274633703462) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 614411) (lf 3375481) (lf 1071967769371164742) (lf 614411)) (node (lf 1333091880732491784) (lf 1008922871206674472) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1080987069697294480) (lf 8855401035659521736776) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177957) (lf 1044916486537379848) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 117656804573242) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 7896161321232462676012) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 9150611997831264501844) (lf 123709622509781) (lf 123709622509781)) (node (lf 1728691) (lf 747674508655378444) (lf 1728691) (lf 1728691))) (node (node (lf 972878685320429704) (lf 1117015862219309152) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4094124059) (lf 8634040096878999814198) (lf 4094124059) (lf 4094124059)) (node (lf 105784551419033653416149022) (lf 137998105100300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3285391) (lf 1044957169407737878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1044953872214982698) (lf 1335435)) (node (lf 2617548835) (lf 8855419025868775440412) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 9150485886046581620800) (lf 13490495625) (lf 13490495625)) (node (lf 1108013067185963174) (lf 138004279935018) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 774704907278172292) (lf 3359103) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1053936882281627786) (lf 1117018059967332392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 128657088397396) (lf 1744981) (lf 1744981)) (node (lf 7449927727) (lf 7969714090555602108424) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 954873081225707592) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 8855473077860397006892) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272265) (lf 8412724223781565628506) (lf 15101272265) (lf 15101272265)) (node (lf 16712130775) (lf 8781623033578455236620) (lf 16712130775) (lf 16712130775))) (node (node (lf 981870491076804746) (lf 7895981168451274506268) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 3959873583) (lf 8855473083357955145782) (lf 3959873583) (lf 3959873583)) (node (lf 15101321437) (lf 1130488178931875862) (lf 15101321437) (lf 15101321437)) (node (lf 3326221) (lf 1044953871141240858) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8191327243009885143088) (lf 4630814725)) (node (lf 1351717) (lf 864791188308672552) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 8265105220901695832128) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621465800) (lf 1130514570298343492) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1433735) (lf 3892641803) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 11543199788) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573102740) (lf 125359358771296) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 202317723713644) (lf 1044931879700398088) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 12282159251) (lf 15704342539) (lf 12282159251) (lf 12282159251)) (node (lf 12416491669) (lf 7822284278442500816950) (lf 12416491669) (lf 12416491669)) (node (lf 121510733373595) (lf 9150666053121420951658) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 8191237155624174780436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682637) (lf 864776894657544220) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 1008916274136809530) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1130496975293464602) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 127554086813728) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3359079) (lf 127556906319946) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 1026926274868150312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1827023) (lf 9150666030031676768320) (lf 1827023) (lf 1827023)) (node (lf 129207851638955) (lf 138004683096174) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187981) (lf 12214255627) (lf 1187981) (lf 1187981)) (node (lf 385067) (lf 8412580083304722071596) (lf 385067) (lf 385067)) (node (lf 1108007568621101206) (lf 8412679184486756958292) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17248952497) (lf 8191327221019652587528) (lf 17248952497) (lf 17248952497))) (node (node (lf 14563860617) (lf 981902375571374166) (lf 14563860617) (lf 14563860617)) (node (lf 1107986675685277862) (lf 123157516910646) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820701) (lf 1130500272620437512) (lf 6241820701) (lf 6241820701)) (node (lf 140754267504860) (lf 1044928582104989718) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 981901273039798330) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382426148) (lf 137999447277600) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408169) (lf 8191327236412815376420) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 127554489466918) (lf 548899)) (node (lf 12953329823) (lf 8855392004271011168284) (lf 12953329823) (lf 12953329823)) (node (lf 98531217785703672605851654) (lf 1053968763756265530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 137999849930790) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 3473785) (lf 1071978764487606342) (lf 1663115)) (node (lf 58826892337187) (lf 1008923970718318632) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107603027) (lf 8634085142770878251080) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 828744803935240200) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 126453166161978) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446953) (lf 8855392013067104190508) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 9150639019429028773972) (lf 136904298930391) (lf 136904298930391)) (node (lf 958549) (lf 7231916387398939181068) (lf 958549) (lf 958549))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584825526706189451290) (lf 8412697182392592056374) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008928926708973774) (lf 1130534357749841932) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3514795) (lf 720660607472500762) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3293515) (lf 101166881488944) (lf 1597603)) (node (lf 6644097059) (lf 8486529180390187106332) (lf 6644097059) (lf 6644097059)) (node (lf 15638143177) (lf 123158187999296) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 138000521019440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 33538393350187) (lf 819749694074175532) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632852) (lf 123159664394326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058063) (lf 7969732104954111623176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 1117002667811340360) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880016) (lf 900819985864540214) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 963875879145439290) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 1130496975025029142) (lf 17248821471) (lf 17248821471)) (node (lf 3260687) (lf 747685503771656224) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 107764488126532) (lf 13221568645)) (node (lf 125905692565667) (lf 1116992771199516712) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 8412697187890150195264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030211084331) (lf 138002265882694) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695919) (lf 123154362794024) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 1008900880973905964) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 136354475212896) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363561) (lf 972878683709308936) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14429905047) (lf 16643981323) (lf 14429905047) (lf 14429905047)) (node (lf 11946721428) (lf 8486367065097252634678) (lf 11946721428) (lf 11946721428)) (node (lf 120410684874907) (lf 138000521404464) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056427) (lf 8191327227616722354196) (lf 2056427) (lf 2056427))) (node (node (lf 990879889489084556) (lf 981870486714007580) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 1080973869248479290) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 137999044624410) (lf 6913024035) (lf 6913024035)) (node (lf 3293467) (lf 828753601907441700) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926016521) (lf 3391851) (lf 127558248497246) (lf 40134926016521)) (node (lf 127005875364007) (lf 1116998268757737512) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 128656283091016) (lf 16040845519) (lf 16040845519)) (node (lf 9224435015574619766954) (lf 7453115184498247565320) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 11879587985) (lf 11879587985)) (node (lf 909359) (lf 9150449846254446313516) (lf 909359) (lf 909359)) (node (lf 48934106603593) (lf 9150548947436481200212) (lf 48934106603593) (lf 48934106603593)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 1026938372113596502) (lf 14563942549) (lf 14563942549)) (node (lf 1107986125593821334) (lf 131953610063926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 1130522262853320712) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 882806692101259286) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966595743) (lf 8633977032190565351452) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 1080980466318344250) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425509) (lf 138004279853088) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1071984265803972646) (lf 1204357)) (node (lf 12953329821) (lf 8412679153700431380508) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 13208400242012120989734) (lf 138004279902246) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 1071984269159415896) (lf 9887652990688889487364)) (node (lf 90068884532267570048622602) (lf 1035947767908483112) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 8634112164368642523208) (lf 14295916739) (lf 14295916739)) (node (lf 7584211047) (lf 7969669054559328321544) (lf 7584211047) (lf 7584211047))) (node (node (lf 1243008891726479364) (lf 900825487650652224) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 91882494649641645491191824) (lf 8855401020266358947884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711885015) (lf 9150566962934502342742) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 972878683977744396) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897477251082) (lf 10469310492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575917) (lf 9150566945342316298294) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 1130493676355878932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1071957878195994672) (lf 1409359877)) (node (lf 12013838499) (lf 94561892663336) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296242312) (lf 131954281152576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835915977) (lf 138004279984176) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 900805696709787676) (lf 1187975) (lf 1187975)) (node (lf 59926672416805) (lf 8043600165833586163756) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 131955757547606) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317913796814) (lf 747672309632122888) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295474325) (lf 14362435670) (lf 14295474325) (lf 14295474325)) (node (lf 1499315) (lf 981884780365168694) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 9150666044325327929434) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161204) (lf 1044926382947483668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888187405) (lf 819740897981153308) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 1035933474257109050) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 1130514567211335702) (lf 15101304993) (lf 15101304993)) (node (lf 3195157) (lf 1044931881311010848) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 127556503666756) (lf 11074183301)) (node (lf 125905692565637) (lf 119852807700520) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 58830516477995) (lf 1130522267282505802) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 11543085067) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 1080958476085575724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511405016791359471638) (lf 136354743648356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363505) (lf 882780298453483528) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805764245) (lf 981901276059746388) (lf 10805764245) (lf 10805764245)) (node (lf 3691405335) (lf 109963377180726) (lf 3691405335) (lf 3691405335)) (node (lf 9224362949183415074970) (lf 1130480481410842632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 761917) (lf 1044919786011836438) (lf 761917) (lf 761917))) (node (node (lf 2214846491) (lf 1080949679992553500) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 14630469690) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 138004279803930) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 1044928583044513828) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205152083120300038) (lf 3408241) (lf 999906875724578884) (lf 9740205152083120300038)) (node (lf 1035927981531652230) (lf 14630469672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16175079625) (lf 8412670170690432434248) (lf 16175079625) (lf 16175079625)) (node (lf 7315742821) (lf 5903624711100845686792) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 117659287601196) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 8855419056655101018196) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023651) (lf 693631313126834188) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 1117010364392734806) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 8265096208204882935862) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 1071957876451164182) (lf 17248952545) (lf 17248952545))) (node (node (lf 999887088878043286) (lf 119857237147676) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1026937276696404162) (lf 1026938369496236090) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474179749) (lf 1130500274499485732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178801) (lf 7969786164642314584102) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 972878685722574886) (lf 286725)) (node (lf 10625612834976808796176) (lf 131951865233436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276696404100) (lf 1053962166686400570) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1062975421309026468) (lf 138004279885860) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 106507) (lf 3391859) (lf 1044957172494745668) (lf 106507)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159128375440) (lf 8265105225299742343240) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175177963) (lf 666607516339306504) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 475147) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 128654404042796) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691792317210438565960) (lf 9150593983432754987092) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056371) (lf 1044925282898968588) (lf 2056371) (lf 2056371))) (node (node (lf 972865490509791368) (lf 1026943867054456843) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 2039993) (lf 8043744286519220420662) (lf 2039993) (lf 2039993)) (node (lf 6510338079) (lf 1130494775330652172) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 1071939182068809750) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3227975) (lf 127555698245674) (lf 1335431)) (node (lf 15101075617) (lf 8412697168098940895260) (lf 15101075617) (lf 15101075617)) (node (lf 1477229061188665412) (lf 8486403099391829803072) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1108016365787996386) (lf 1130514568553513002) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 702640716170477700) (lf 3473789) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 1080987063388209192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 61030076833839) (lf 7969687068957837836296) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312403) (lf 963875882433953856) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 8855419034664868462636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368585) (lf 9150611998930776129622) (lf 14564368585) (lf 14564368585)) (node (lf 7986798647) (lf 127552744636428) (lf 7986798647) (lf 7986798647))) (node (node (lf 711654513434574986) (lf 7084324429206577840156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532539) (lf 9150593966940080570422) (lf 532539) (lf 532539)) (node (lf 12986944728738600517664) (lf 1130514567077117972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244301) (lf 999900282681540634) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 999895880608301104) (lf 4630618117)) (node (lf 12013887651) (lf 1026915279751708712) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 8412670166292385923136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465828) (lf 16846225592) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433739) (lf 1026906483658555403) (lf 1433739) (lf 1433739)) (node (lf 90673421238059478307602444) (lf 9150404810258172526636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217428) (lf 128657491050586) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1076488969238724782) (lf 7231916385199915925512) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256777044239291965446) (lf 15301959780) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416606373) (lf 1080963973643714614) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287405265141786) (lf 9150666049822886068324) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956185273) (lf 972878684514615316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 8043600157037493141532) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441873568) (lf 954873077803057210) (lf 140750441873568) (lf 140750441873568)) (node (lf 9445746397716005191840) (lf 1130491477735243802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277079) (lf 882793492593016864) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3391845) (lf 15570763846) (lf 188423)) (node (lf 88858040197222780681601030) (lf 12885426216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245347) (lf 1130534362850115672) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 9731940489) (lf 100064618299446) (lf 9731940489) (lf 9731940489)) (node (lf 401455) (lf 7896071249239915102252) (lf 401455) (lf 401455)) (node (lf 999917878962176150) (lf 136355146301546) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17248952553) (lf 999873890375745544) (lf 17248952553) (lf 17248952553))) (node (node (lf 12416458903) (lf 1035944471588290644) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669463) (lf 116560447045686) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 1130493675550572552) (lf 6241869853) (lf 6241869853)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 253979) (lf 8043645193033766928412) (lf 253979) (lf 253979)) (node (lf 55531042054213) (lf 16107044922) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1130500274231050272) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 999900283352629284) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 7969876236634862157862) (lf 548875)) (node (lf 10805829789) (lf 8265096193911231774748) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 1117015860944044090) (lf 56630687883331) (lf 56630687883331)) (node (lf 56631493189671) (lf 101166210785318) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 3408249) (lf 999917870841004102) (lf 1155211)) (node (lf 1400875) (lf 1026937269984591912) (lf 1400875) (lf 1400875)) (node (lf 131956429357200) (lf 9150548940839411433544) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175177901) (lf 8781316786604770230280) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 119852807700491) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441764553) (lf 8634112170965712289876) (lf 119311441764553) (lf 119311441764553)) (node (lf 1126035161941164210) (lf 828755799320117260) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 972878685320413320) (lf 1035953267681312868) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 3959840811) (lf 8855401025763917086774) (lf 3959840811) (lf 3959840811)) (node (lf 123710025195735) (lf 1130514566540247052) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 8781650060673777647638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3457353) (lf 1044957170749915178) (lf 1597579)) (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906181) (lf 116561118134336) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108016365787996326) (lf 1130534359763107882) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 1053937981793255562) (lf 1080990361923141672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 131955623329876) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192090855) (lf 1044923083607244808) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1286293) (lf 963880280480464968) (lf 1286293) (lf 1286293)) (node (lf 864788446912544912) (lf 8855491092258906521644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 8486511200076538052698) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 1071984264059142156) (lf 16712130743) (lf 16712130743))) (node (node (lf 981871590588432522) (lf 8043555121041219354652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483383) (lf 900825483422728250) (lf 483383) (lf 483383)) (node (lf 15101321433) (lf 1130491477466808342) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 738678304516898848) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1044953872617635888) (lf 9463472261)) (node (lf 55528357437477) (lf 12214255656) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 8412679173491640680512) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 1130522266879852612) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1695879) (lf 1105960) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 954857684640153644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 126458870415456) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171696) (lf 882806691161735176) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14429642899) (lf 15704612970) (lf 14429642899) (lf 14429642899)) (node (lf 12349489316) (lf 8043645207327418089526) (lf 12349489316) (lf 12349489316)) (node (lf 122610245066955) (lf 137997837049864) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410315055288) (lf 1044942875622146068) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572181645) (lf 10469457948) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1026930672914726970) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1130500273828397082) (lf 6778806307) (lf 6778806307)) (node (lf 3195163) (lf 1071944679626948640) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3424615) (lf 999917876880851032) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1035933474257109032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958095) (lf 119860189937736) (lf 1958095) (lf 1958095)) (node (lf 9224444023324234498250) (lf 5682227753418909384712) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10805715081) (lf 12214951990) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8486367059599694495788) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 8486466160781729382484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445818464107210014896) (lf 1044953869933281288) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14564139159) (lf 1008923973335646294) (lf 14564139159) (lf 14564139159)) (node (lf 1107986675685277846) (lf 125356540198966) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305051) (lf 138001058430984) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 792716002487304214) (lf 974959) (lf 974959))) (node (node (lf 778271) (lf 8633941003393546321948) (lf 778271) (lf 778271)) (node (lf 117111478853827) (lf 1008922871206674490) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604253569890156580) (lf 1130514567882424352) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457321) (lf 1044953871812329508) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 1071947978161831974) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 9150539909450900865052) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821732469624815622) (lf 1080990361923141690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400242012121219142) (lf 1130514568285077542) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 3506553) (lf 1044953874362466378) (lf 1155085)) (node (lf 58827831877675) (lf 1026938369496236072) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 9150593976835685220424) (lf 6107619411) (lf 6107619411)) (node (lf 7584211051) (lf 7231799291609604079624) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161240211) (lf 128649974464519) (lf 14161240211) (lf 14161240211)) (node (lf 62125695639569) (lf 9150539918246993887276) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101272279) (lf 9150666041026793046100) (lf 15101272279) (lf 15101272279)) (node (lf 991351) (lf 1044931879968833548) (lf 991351) (lf 991351))) (node (node (lf 50031738707987) (lf 774704900767809564) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575931) (lf 8486484158687564480566) (lf 4362575931) (lf 4362575931)) (node (lf 8265145767599913156766) (lf 1130485979774369812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178761) (lf 7969714100451206758426) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 972878686393663536) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 8634103132980131954716) (lf 3422904355) (lf 3422904355)) (node (lf 14564270217) (lf 125357211287616) (lf 14564270217) (lf 14564270217)) (node (lf 128108608659657) (lf 1130514568956166192) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 125358687682646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192058031) (lf 1044925282630533128) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1745045) (lf 14228185172) (lf 1745045) (lf 1745045)) (node (lf 1080969475564863632) (lf 12214288438) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52233044189259) (lf 8634112174264247173210) (lf 52233044189259) (lf 52233044189259)) (node (lf 1117028512710705334) (lf 828753600833699860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15944730714125) (lf 8633850931400998748188) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575921) (lf 981890277923356730) (lf 4362575921) (lf 4362575921)) (node (lf 15101321377) (lf 1130500273559961622) (lf 15101321377) (lf 15101321377)) (node (lf 3293455) (lf 1044926383752790048) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 909834889216999492) (lf 10000375941)) (node (lf 15369281699) (lf 105557411708968) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173398212746) (lf 8486484164185122619456) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 59930564976683) (lf 138003608223814) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 1026915279751823404) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 126459138850916) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194345) (lf 999900281473581064) (lf 16175194345) (lf 16175194345))) (node (node (lf 118208171532435) (lf 16644137080) (lf 118208171532435) (lf 118208171532435)) (node (lf 12349374612) (lf 8633941017687197483062) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675210) (lf 138002266234954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 1044953870738587668) (lf 2056411) (lf 2056411))) (node (node (lf 990878240020267148) (lf 1026906483658801180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1117002666804314170) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3391773) (lf 747687702794911780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3441003) (lf 1071978769453793374) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 954873077803057192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101190345) (lf 136352864600136) (lf 15101190345) (lf 15101190345)) (node (lf 9224444022773874507946) (lf 7969624018563054534664) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1319057) (lf 1026920777309929483) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 109962706092076) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 8265123246295321624660) (lf 66526426882133) (lf 66526426882133)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 12416360585) (lf 1035945571099918422) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 136351656640566) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1130525561388253192) (lf 15101304989) (lf 15101304989)) (node (lf 17249018097) (lf 972878684648833046) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 9150485866255372320796) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 1117009263874179130) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 1130534359092019232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260715) (lf 1044928583178731558) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 792726997603581994) (lf 1335429)) (node (lf 15100813469) (lf 8634040082585348653084) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 7896107289032050409536) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 1130534359494672422) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 1071984269562069086) (lf 9887652997285959254020)) (node (lf 90068884532267569981440010) (lf 1080983764853276712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 9150620998433449492552) (lf 14295916691) (lf 14295916691)) (node (lf 62129856897071) (lf 8191029983444245594120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981046450943836164) (lf 900825487919087680) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494649641645491159056) (lf 8265123224305089069100) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709622493385) (lf 8412724221582542372950) (lf 123709622493385) (lf 123709622493385)) (node (lf 974951) (lf 127555697999884) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 981870486713860124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575901) (lf 8412724203990356328502) (lf 4362575901) (lf 4362575901)) (node (lf 1004422578034032798) (lf 1130494775867523092) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293449) (lf 1044928582373425178) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 882802288686039088) (lf 2483101701)) (node (lf 15235063971) (lf 864785690750451752) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1130534360165761072) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302673) (lf 10470121500) (lf 1302673) (lf 1302673)) (node (lf 59926672416781) (lf 8264961094718503436332) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237829) (lf 136353804124246) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913796782) (lf 7969741112153366380552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408773) (lf 14630871130) (lf 14295408773) (lf 14295408773)) (node (lf 1466531) (lf 1008906378532044854) (lf 1466531) (lf 1466531)) (node (lf 50033349713947) (lf 8855464099248444571744) (lf 50033349713947) (lf 50033349713947)) (node (lf 1693419988264583256) (lf 8781397857995132813332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521677) (lf 7084369465202851627036) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695665) (lf 1053947873035026490) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821465) (lf 1130522263792844822) (lf 17248821465) (lf 17248821465)) (node (lf 3227925) (lf 101165807747104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 1071964475802632260) (lf 13221666949)) (node (lf 15369281669) (lf 125351036928040) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 8486511185782886891584) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475786) (lf 1130525565817438282) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 3288473613) (lf 11543863340) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 1116987273641410604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653084887) (lf 128658296356966) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194289) (lf 8191237149027105013768) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659209) (lf 1008922873824018516) (lf 10134659209) (lf 10134659209)) (node (lf 3691307031) (lf 7822320307239519846454) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956382669815962) (lf 1130484879457419272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711431637323710524) (lf 720658408449245206) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214846487) (lf 1116978477548388380) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 15033172026) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1130534358689366042) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 828759099465662500) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13490004101) (lf 3441009) (lf 127556502732868) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 15033172008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101141137) (lf 8634031099575349706824) (lf 15101141137) (lf 15101141137)) (node (lf 7315742765) (lf 6124985639985762959368) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812111379) (lf 105557411708935) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 119858310889516) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332425) (lf 9150566961834990714964) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 1117010364661170262) (lf 14563942537) (lf 14563942537)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130485979237498892) (lf 53332690034775) (lf 53332690034775)) (node (lf 17248952513) (lf 7969876227838769135638) (lf 17248952513) (lf 17248952513))) (node (node (lf 1318945) (lf 123155772080156) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 1080981565829988410) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307497435301) (lf 138001058660388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211569) (lf 1044931881713664038) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 999900283486847014) (lf 548869)) (node (lf 10625756950164884652048) (lf 136349911810076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 1080983764853276730) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062977070777794724) (lf 1130534359360454692) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 221195) (lf 3473779) (lf 999910174259494982) (lf 221195)) (node (lf 1333091880732508196) (lf 963886874261880872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 131955221397648) (lf 8412679177889687191624) (lf 131955221397648) (lf 131955221397648)) (node (lf 15906726117) (lf 7969660047360073564168) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 1138746) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 131952938975276) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900403601495457864) (lf 8634103163766457532500) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429716) (lf 1035951068658057312) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 8265105215404137693238) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 1130496974353940492) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 1044953870872805398) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3260743) (lf 1071957877793341482) (lf 1597575)) (node (lf 8265006124671624773776) (lf 8486484144393913319452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270277) (lf 8633977051981774651456) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1130522265135022122) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774698310208405636) (lf 3506557) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 1117015860944044072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 125358553464916) (lf 14698569875) (lf 14698569875)) (node (lf 7449960527) (lf 828750301493461000) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670547) (lf 1035933476472012864) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 8855464070661142249516) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 9150639020528540401750) (lf 16711885013) (lf 16711885013)) (node (lf 7986667575) (lf 8191327223218675843084) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362526767) (lf 9150611981338590085174) (lf 4362526767) (lf 4362526767)) (node (lf 1585320401457348640) (lf 1130525562193559572) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260685) (lf 127555698114586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3227993) (lf 127555160555568) (lf 2483200005)) (node (lf 15235113123) (lf 1116987273641295912) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150539929242110165056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461640) (lf 130854232694894) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 864785690750566444) (lf 97318390292645) (lf 97318390292645)) (node (lf 972894631594852500) (lf 131956025983066) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1974385) (lf 792708305905909768) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416606357) (lf 1116992771199549494) (lf 12416606357) (lf 12416606357)) (node (lf 122610379350219) (lf 9150639029324633423974) (lf 122610379350219) (lf 122610379350219)) (node (lf 136904835801273) (lf 127555698065428) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 8412535038512355262492) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441808032) (lf 963880277192015930) (lf 140750441808032) (lf 140750441808032)) (node (lf 1859683) (lf 1130493676758532122) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 1044942876427452448) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3424613) (lf 130854232637510) (lf 319495)) (node (lf 88859811084653856798556166) (lf 981890277923356712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 8634112159970596012096) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962027) (lf 138004280361054) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 864791188308672523) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 8043645201829859950636) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 136355548954736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419314353) (lf 127552476200968) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563942551) (lf 1117009264881107028) (lf 14563942551) (lf 14563942551)) (node (lf 135801968320663) (lf 117659958689846) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 1130494775062216712) (lf 6510321749) (lf 6510321749)) (node (lf 2105565) (lf 747680006213517334) (lf 2105565) (lf 2105565))) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 11953868501719538221060) (lf 16643981370) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 138001058627616) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 127555698196516) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 8191237165519779430438) (lf 286739)) (node (lf 106113677910173) (lf 8412670146501176623132) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687948871) (lf 1080989262411497530) (lf 56630687948871) (lf 56630687948871)) (node (lf 65428391780391) (lf 138001058676774) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1269899) (lf 3424633) (lf 127557845057606) (lf 1269899)) (node (lf 32438747504683) (lf 1117009263874179112) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 5682272789415183171592) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 119856096297018) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 8412670155297269645356) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384981) (lf 8855473099850629562452) (lf 14564384981) (lf 14564384981)) (node (lf 991349) (lf 1044928581433901068) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 1053967664244621323) (lf 1269787) (lf 1269787)) (node (lf 3959840795) (lf 9150548930943806783542) (lf 3959840795) (lf 3959840795)) (node (lf 123710025195727) (lf 1130525561656688652) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 1071984264730230806) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1071984266072408106) (lf 1335443)) (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 117660629778496) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846502) (lf 101166881873968) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1080992560946429992) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 136353669906516) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090831) (lf 828752500516749320) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295474325) (lf 1008916276754251848) (lf 14295474325) (lf 14295474325)) (node (lf 1080969475564880044) (lf 9150666019036560490540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885001) (lf 8855446081551400173658) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 7231799298206673846292) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 450607) (lf 12885426234) (lf 450607) (lf 450607)) (node (lf 141302345490649) (lf 1130493676490096662) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 8781623053369664536624) (lf 10000343173)) (node (lf 10773096719422698307588) (lf 981884780365135912) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314768067) (lf 8855401031261475225664) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 1130525565414785092) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 327691) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 963864884029112364) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 128657893703776) (lf 52232775721031) (lf 52232775721031)) (node (lf 202317723697200) (lf 101164197134344) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 12282224791) (lf 16107044875) (lf 12282224791) (lf 12282224791)) (node (lf 12349489300) (lf 8265006136212335362102) (lf 12349489300) (lf 12349489300)) (node (lf 122610245066907) (lf 137999447662624) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531562716496056) (lf 999880487445512212) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 720662262378037388) (lf 954848888547131420) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1035937872303685690) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 138001058578458) (lf 7181492323) (lf 7181492323)) (node (lf 3244315) (lf 1044953871543894048) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3457383) (lf 127557845844056) (lf 1368199)) (node (lf 100617059360931) (lf 1053947873035026472) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 123158724870216) (lf 14966972619) (lf 14966972619)) (node (lf 9224444023324234498218) (lf 828739306377019400) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 11879456905) (lf 11879456905)) (node (lf 385063) (lf 8633941012189639344172) (lf 385063) (lf 385063)) (node (lf 1777753) (lf 8634040113371674230868) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 1044957168468213768) (lf 974947) (lf 974947))) (node (node (lf 10805747849) (lf 1008923973604081750) (lf 10805747849) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 126456051843126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 137997836664840) (lf 14832853205) (lf 14832853205)) (node (lf 974943) (lf 1044931880639922198) (lf 974943) (lf 974943))) (node (node (lf 10805829787) (lf 8855301932278463594524) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 1026937269984591930) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382180388) (lf 1130522264463933472) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162411) (lf 8781623046772594769956) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1044953871946547238) (lf 1106053)) (node (lf 123708011454623) (lf 8043744272225569259548) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848774) (lf 1080992560946430010) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219110) (lf 1130522264866586662) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 1044957172897398858) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 1117010363385823272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 8486529204579442917448) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929871) (lf 675614715594063880) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 128652189450298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 8043744281021662281772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136903762043081) (lf 8412697199984778100822) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 101164465569804) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 85765799608348) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 8634058111277509328950) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708973726) (lf 1130488178797658132) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211529) (lf 1044923084815204378) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3375445) (lf 999900284157935664) (lf 1089541)) (node (lf 11208532131) (lf 8855464061865049227292) (lf 11208532131) (lf 11208532131)) (node (lf 15638012041) (lf 126456722931776) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803303) (lf 1130522265537675312) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723245044590002182) (lf 85770966892555) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400518164) (lf 126458199326806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994831) (lf 828753600028393480) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10537312389) (lf 14228217940) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 954863182198292534) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 8855473103149164445786) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 7231871355800711905300) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 8855211860285916020764) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362477601) (lf 1008911876090232890) (lf 4362477601) (lf 4362477601)) (node (lf 141302345490593) (lf 138001058545686) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 7231916398394055458848) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 972885284000301124) (lf 11074117765)) (node (lf 11611185285) (lf 109955995090984) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173196812426) (lf 8634058116775067467840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076801099) (lf 16846225478) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 819749693805658123) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 1035922479140782124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 128658162139236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 127555697967112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 963886877550231636) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 8855301946572114755638) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 138003608412254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 893021) (lf 1071984264596013076) (lf 893021) (lf 893021))) (node (node (lf 990879889489035404) (lf 1035913683047759900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 14227767354) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 1130522264061280282) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 130857454469230) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 963880277192015912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174932169) (lf 7896161336625625464904) (lf 16174932169) (lf 16174932169)) (node (lf 1941613) (lf 1044912088490803208) (lf 1941613) (lf 1941613))) (node (node (lf 1450129) (lf 1035927978913873974) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 8633977040986658373676) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 8412697198885266473044) (lf 53332287348809) (lf 53332287348809)) (node (lf 13651122103079349665842) (lf 675616914617319436) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563844233) (lf 1035945568885194763) (lf 14563844233) (lf 14563844233)) (node (lf 1515703) (lf 7896161326730020814902) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 138004279656456) (lf 14832803997) (lf 14832803997)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 981902372551442490) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132933) (lf 1130494776941264932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309867) (lf 828759099599880230) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1044931881982099498) (lf 1597573)) (node (lf 123705863938193) (lf 8855401011470265925660) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8043681241621995257920) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726957799) (lf 1130500274902138922) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 1117012562409111592) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 9150639012831959007304) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 1044917586049024008) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243039678052057092) (lf 12886007872) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106114751783085) (lf 8412697176895033917484) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 8634085150467459645526) (lf 136904298930389) (lf 136904298930389)) (node (lf 974935) (lf 1071957875780075532) (lf 974935) (lf 974935))) (node (node (lf 120407194837147) (lf 1008892084880736284) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 8486511180285328752694) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130496974890811412) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 882806692369694746) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 7969876242132420296752) (lf 4630585349)) (node (lf 11476983971) (lf 11543085096) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 7896161332227578953792) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388489) (lf 138002266783818) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1433745) (lf 954848891969896476) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 8486322023603420708908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307415701) (lf 123159932829786) (lf 119311307415701) (lf 119311307415701)) (node (lf 8855513644349823500462) (lf 1044926382142177288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1026920777309962294) (lf 1466515) (lf 1466515)) (node (lf 12765570287955625001034) (lf 9150612004428334268512) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 206716307144792) (lf 7231916391796985692180) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85837127663780156267462668) (lf 7379517370382741323804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197630113) (lf 1080969471201902650) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101272225) (lf 1130525562327777302) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 111063023042630) (lf 13221798021)) (node (lf 1026915284114751620) (lf 128649974464552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 8634085138372831739968) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 138004280197194) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 2214731785) (lf 1026915279751708683) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 131956831289446) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177961) (lf 1044942874816839688) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416376981) (lf 1008922874092453972) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 8265042165009354391606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 1130485978969063432) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 7969714098252183502870) (lf 2105595) (lf 2105595))) (node (node (lf 270367) (lf 105563585773596) (lf 270367) (lf 270367)) (node (lf 1017928978064244931) (lf 15301640250) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363)) (node (lf 3178789) (lf 792723699068698660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490069641) (lf 3457393) (lf 1071964470836248644) (lf 13490069641)) (node (lf 26940786663461) (lf 15301640232) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174882961) (lf 8855392028460266979400) (lf 16174882961) (lf 16174882961)) (node (lf 7584194661) (lf 6493920521460625080328) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 105557411708939) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 8412724220483030745172) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 720652910891106316) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 1026940568519524363) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 1130488178260787212) (lf 6510338139) (lf 6510338139)) (node (lf 17248821441) (lf 1044942875756363798) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528793629) (lf 125354795368476) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026930679425286276) (lf 1008926169741606970) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062977070778040516) (lf 137999715713060) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 127555698212902) (lf 155659)) (node (lf 87046201075363972919820304) (lf 7896161312436369653788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 1117012562409111610) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3252619) (lf 127556905418822) (lf 352267)) (node (lf 1333088032240467976) (lf 981901273039798312) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131956429406352) (lf 8634040106774604464200) (lf 131956429406352) (lf 131956429406352)) (node (lf 15906726061) (lf 8191020976244990836744) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 116557292929082) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 136350985551916) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449987498056) (lf 8855464092651374805076) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1859763) (lf 7231871351402665394188) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 1117015861950873696) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094124075) (lf 8486466144289054965814) (lf 4094124075) (lf 4094124075)) (node (lf 6376087631) (lf 1130500272888872972) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 8781623039076013375510) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3293511) (lf 1071950177185087530) (lf 1204363)) (node (lf 1335331) (lf 8634058096983858167836) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 8855337980866691924032) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 1130525563669954602) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 774704907479523466) (lf 3539325) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1053937981860438154) (lf 1080989262411497512) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043744303020015894674) (lf 126458065109076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449927759) (lf 720650711867850760) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408787) (lf 13422878792) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833297) (lf 8634112148975479734316) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930377) (lf 9150666042126304673878) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 1044953870201716748) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590655615114) (lf 7822194192156302082076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532535) (lf 8634112154473037873206) (lf 532535) (lf 532535)) (node (lf 1585320401323098144) (lf 1130534358286712852) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293453) (lf 909811792090808346) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 1071953475719970864) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 100059450884136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 8043744292016778559552) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117020816129425608) (lf 138004682702958) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 900814488306401324) (lf 97318390292621) (lf 97318390292621)) (node (lf 990909030104334484) (lf 136354072559706) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856946225) (lf 7969786148149640167432) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 15704342535) (lf 10671546515) (lf 10671546515)) (node (lf 12013838485) (lf 105565330604086) (lf 12013838485) (lf 12013838485)) (node (lf 122610379350171) (lf 9150666050922397696102) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153058410315186392) (lf 7969876226739257507860) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88521223348365) (lf 8486322014807327686684) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027619828400288) (lf 981894675969933370) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 1130494776270176282) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 999887084515278880) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3457381) (lf 999910180299456586) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1008911876090232872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695947) (lf 8855491103254022799424) (lf 1695947) (lf 1695947)) (node (lf 131407411765419) (lf 1130534363252768862) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 1108004270019068054) (lf 8265105231896812109908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16175145137) (lf 1071931485487415304) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416376969) (lf 1117009265149542484) (lf 12416376969) (lf 12416376969)) (node (lf 828762948696850582) (lf 119858981978166) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 1130496974085505032) (lf 6510321693) (lf 6510321693)) (node (lf 1941725) (lf 1044926383081701398) (lf 1941725) (lf 1941725))) (node (node (lf 253975) (lf 8412580074508629049372) (lf 253975) (lf 253975)) (node (lf 11953940559313576148996) (lf 963886874261880890) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426180) (lf 1130511269347491872) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309863) (lf 1071946878650204196) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 909818389160575014) (lf 548883)) (node (lf 123705863954589) (lf 8486457122796149047324) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1117018059967332410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 1130511269750145062) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3449251) (lf 127558247759942) (lf 1400971)) (node (lf 58827026571307) (lf 981902372551442472) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839167571) (lf 8634058121173113978952) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 125351036928011) (lf 14161207443) (lf 14161207443)) (node (lf 35737416572945) (lf 8634031084182186917932) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709622509769) (lf 8855491114249139077204) (lf 123709622509769) (lf 123709622509769)) (node (lf 958565) (lf 828759097855049740) (lf 958565) (lf 958565))) (node (node (lf 50029725442067) (lf 1117018061242564708) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959775259) (lf 8265123229802647207990) (lf 3959775259) (lf 3959775259)) (node (lf 122610245099727) (lf 138004279689228) (lf 122610245099727) (lf 122610245099727)) (node (lf 3482023) (lf 828750302701420570) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3195211) (lf 882806693846089776) (lf 1597587)) (node (lf 3422871587) (lf 8855446047466539712540) (lf 3422871587) (lf 3422871587)) (node (lf 128106595131529) (lf 119859653066816) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404901) (lf 138001058758704) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1117024657037197352) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 119861129461846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 738665110377365512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220741) (lf 1035937874518523976) (lf 1220741) (lf 1220741)) (node (lf 1080961229026328720) (lf 864791188308705334) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9150593986187843240136) (lf 9150593986731289870426) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16577781943) (lf 7969687075554907602964) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417493144888000542) (lf 954868679756480570) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123710025179297) (lf 1130494776001740822) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 7231871362397781671968) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 1071984266475061296) (lf 11074084997)) (node (lf 11611185315) (lf 1026920777309929512) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084363) (lf 1130534361507938372) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695903) (lf 117656804573224) (lf 1695903) (lf 1695903)) (node (lf 130304007577765) (lf 981879282807029804) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 131956428636256) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192107241) (lf 909828288926007304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 16644104312) (lf 14429708439) (lf 14429708439)) (node (lf 101167016476820) (lf 8412580088802280210486) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245001371) (lf 138000118751274) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153058409375531192) (lf 127553281507348) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990879889489084564) (lf 963856087936090140) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 1053952271081603130) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1130511268944838682) (lf 6913024067) (lf 6913024067)) (node (lf 3277083) (lf 1071984265401319456) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3359083) (lf 1071975470918910040) (lf 1122313)) (node (lf 127005875298467) (lf 1080969471201902632) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 125357748158536) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234301610) (lf 630578719320277000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187977) (lf 963870384875814966) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 8855301941074556616748) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 974931) (lf 1071984263790706696) (lf 974931) (lf 974931))) (node (node (lf 12416458901) (lf 1026938369496236043) (lf 12416458901) (lf 12416458901)) (node (lf 1107986675685179542) (lf 128655075131446) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 1130514566271811592) (lf 14832853149) (lf 14832853149)) (node (lf 909407) (lf 8781442895090918227990) (lf 909407) (lf 909407))) (node (node (lf 10805829783) (lf 109961632350236) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1035944469373550650) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 1130525562998865952) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195179) (lf 1071984265669754916) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1044957170481479718) (lf 1138821)) (node (lf 10805813393) (lf 8265105201110486532124) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 109964048269376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 1130525563401519142) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 1044957173836922968) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 1008926169741606952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 9150611991234194735176) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929839) (lf 7453160220494521352200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 136348502523962) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 8265105209906579554348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384969) (lf 8634058128869695373398) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 864776894657396764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 8855419040162426601526) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708908190) (lf 1130491477332590612) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3391829) (lf 127555698294832) (lf 872488965)) (node (lf 11476967587) (lf 9150611967044938924060) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906121) (lf 128655746220096) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 1130525564072607792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187979) (lf 900805696441352220) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 128657222615126) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407411994799) (lf 7231871349203642138632) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670533) (lf 14362402902) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 8855491117547673960538) (lf 52232909905995) (lf 52232909905995)) (node (lf 1693419988264583256) (lf 747678906701889556) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129237069837) (lf 9150359765465805717532) (lf 51129237069837) (lf 51129237069837)) (node (lf 1441187618913386528) (lf 1026926274868150330) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305049) (lf 137998776188950) (lf 15101305049) (lf 15101305049)) (node (lf 3178773) (lf 792721500045443104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 999906881764573252) (lf 13221601413)) (node (lf 15369347237) (lf 475176) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 8855419045659984740416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 138004682096710) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 94567328596012) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 1053936877918699564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 131956697071716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952559) (lf 1071957875511640072) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 963886877818667092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405351) (lf 9150449851752004452406) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029609626) (lf 138004682154094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 892989) (lf 5903651740395191353366) (lf 892989) (lf 892989))) (node (node (lf 1302559) (lf 1053928081825677340) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 14362001466) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130525562596212762) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 1044926384021225508) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 909834881834991684) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 8265096218100487585864) (lf 16175079631) (lf 16175079631)) (node (lf 7584194667) (lf 5534689829625983565832) (lf 7584194667) (lf 7584194667))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 8486484175180238897236) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 1080981567373705302) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 8043735279319965663286) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 1130534357481406472) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018049) (lf 127555698081814) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579351) (lf 117658213859356) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1008923970718318650) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132901) (lf 1130496975964553252) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 792724798580326438) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 101166478835754) (lf 1138823)) (node (lf 123708011454621) (lf 9150548916650155622428) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 8265042170506912530496) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 138001058709546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 1026943867054456872) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134467) (lf 117661971955796) (lf 14430134467) (lf 14430134467)) (node (lf 7449960551) (lf 828747002958528520) (lf 7449960551) (lf 7449960551))) (node (node (lf 1220755) (lf 12885426187) (lf 1220755) (lf 1220755)) (node (lf 132503030849709) (lf 8486484153190006341676) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277)) (node (lf 974903) (lf 1044942875085275148) (lf 974903) (lf 974903))) (node (node (lf 120407060603027) (lf 6715389547731715719196) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362559543) (lf 8634085132875273601078) (lf 4362559543) (lf 4362559543)) (node (lf 53332690018337) (lf 1130500273425743892) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 909823886718713904) (lf 1409392645)) (node (lf 12013854883) (lf 981879282806915112) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 8043735284817523802176) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835899593) (lf 138003608961118) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 963856091224653852) (lf 1695889) (lf 1695889)) (node (lf 90673421184014633310388236) (lf 8633895976193365557292) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510330671253) (lf 125358956118106) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913600174) (lf 765686708141637640) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10256632915856606773254) (lf 15033524320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 8634112177562782056544) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 141303956300009) (lf 792714902975676436) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88521223397525) (lf 100066027552796) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 1116998268757737530) (lf 106115221553312) (lf 106115221553312)) (node (lf 141302345441441) (lf 138004279771158) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211543) (lf 999900283084193824) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3514795) (lf 118759604551750) (lf 1105927)) (node (lf 1368103) (lf 136347495383080) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535279146) (lf 1130534361910591562) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473609) (lf 1053936877918584843) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068439) (lf 136354877866086) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856689) (lf 909801896486158344) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563860629) (lf 1026937269984591883) (lf 14563860629) (lf 14563860629)) (node (lf 101717107859607) (lf 8486403093894271664182) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 1130488177992351752) (lf 6510321755) (lf 6510321755)) (node (lf 2056429) (lf 1044923084546768918) (lf 2056429) (lf 2056429))) (node (node (lf 6375612447) (lf 7822284264148849655836) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 15435874362) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 8191327254005001420868) (lf 900799099506311300)) (node (lf 22542605918217) (lf 15704342568) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079569) (lf 9150539933640156676168) (lf 16175079569) (lf 16175079569)) (node (lf 7584194605) (lf 828743704423596040) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422773267) (lf 109960223064122) (lf 3422773267) (lf 3422773267)) (node (lf 1071953480082866342) (lf 125355869110316) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426865737) (lf 8634085149367948017748) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 7969714092754625363980) (lf 2056419) (lf 2056419))) (node (node (lf 14564139145) (lf 1026940571136852058) (lf 14564139145) (lf 14564139145)) (node (lf 1581241) (lf 8855392018564662329398) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 1130491476795719692) (lf 6510338135) (lf 6510338135)) (node (lf 1157561459784024256) (lf 999881586957139990) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 35736342732817) (lf 126454307012636) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 1026940568519524410) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040484) (lf 1130514568150859812) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260721) (lf 101166210400294) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p38289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4441d522785ea44d2245c48b0b4548863b080cd017607b4910832aa44b1c4c39c52238b3e133c2bc84e50b863472910c2cd03a9487e1bf834aa43b22b4425c89f1095486e0f68219034d2236447888ca4331ecc05a5217822e0d32420c84110be22ca41bc89f106d4856095834ca427144c2e1520b86fe0f0a904c3b10ea2482c904520f8ea2483a908c75115ae0e8c576520fa4162eea906c0650ea2452413191a51b91482e1d5875107462d4a904c3a716811fee14d87f10fde221c44c87e30ff645248d183a70c0e0c6c36286b8a40f02343a882a9054e00b4066912ea3df47bc6d4520583da45d28a3c1f3228d480e0468753020a070c0d4518181ca46023dcc7b911321e52900cdc90cae374a85fd0bf1abd47fe3a990c2a3fb134c07e91d6a3f711ac06951f985be0b8470351f788c2384289dc2831be9365605d80c1227535e68fb8d951af206bc6be4d95837206c46ca51f79b2e370c0d98d7ea3eb0d246ad51f38ea21aec36186c508b20c628f8cdeb03b636e28f7c13f01fa03e46ca51ed80ca1ec43f280b50d4e09aa8f0c0b522ce1fba3f6c8970fd9471e8f091c71b0947ae22c91cf0f0147a6032914904d2183c71051e7827e36c28f2c0df01b635628f1c27d0502358a8f0c2b7056637da8efc7d923bb221c3cb51c580ca0a048e251d581c247546ef51db8cae384a8ecc4631c21475e03180b5230e05128eac0df02f235928e9c7530996134c2cd8e16a3a3183c72a51cf8ea647363a891cb8122114a8e4c0e101be35828e3c2af1b01471601c8072a387384c3078e50a38322643d05143a2860c5a8dfcdc70c1e374285cc6f50eb642e444051538bd21bd48a98860a37b03a48dbc055014146ce8d991b68fc31f8444c87eea30b46143f151bb8f56225c3cf51b981b60adc18b51b78116012c05051b58ea21a4c60851b38ec205848d8c15b039d467e3b0804b009a074a594c69316511e36233919e8f03117c2318e50800b1f7c3f387810f1a1e4c4138004a35f1ebc05a4005800a01da8d6c0b508221ebc8d5c887104546a616482a6a34f01940338e10a34b089c15551a3845a09928d0c3cf082d467e045919d8ea61d44229519b9c6246661e784d3082d465e01682aaa32b45d46f1519388c638c28a3c08d228d46463e0813ea31f01cc000813ea31b013c86c4319863202d28c5c09108ce034a3c4c7890169462644387c094df1d44536869314dd461e3e09185910e1eba3c4c7890f610c663d9831910031e344004005800a10428c1c085010e37228c0c08b038e44ea8bfc8970f79366604581ad035e02840298d98a2fb01cc89fc0b5227e1e4a3e7c8750f9d2cae5958699164d45ee1d88202a2f31f943c4c7890f8604fa8a6c753228a44e48a6517783c204fa8bac1c122c145ce0b6834ca2e3225c3ef516f91321f2a8b6c2db22d708dc1555169912e207a8b3c8990f5945963ea8204a2c7080c05a913f0fa945863a9915f811a069a89ed13d0362022c6c8515d81760caa8adc13f00e645663de88970f25455e3eb915591321ee28a9c8ab1101454644f8870a29f1f9c05a878d0f65451e3a99146a29b430c733514b811a451a8a4c22d04c5451e08581aaa28b0c548a1c0b522831fe489fc8970f5544f60d681af0362369c6c8913b80a6028289cc4611cad44de7029135846a09ca43ec3770e911e3e3c7887ca2671d7c37f804f00a2180a898c051218944be3a9912d811a06aa11fc23f04821c2a895c6390e8d1e463c88892a25305441b651278e2a1cda892c21703a9448e390840909a9448619c834ca23f1cac1bb874aa23b1cac3bb837b0e9544063b99100a23705442735119847200ca88bc5a30e22123c42d883909612c961888b24a22b08dc02a825c900722ac401511381a21662888c3830699443e41b889f10b1443624a850d221715d409684c2a2130dfc883c1330699441639485190eee0e043a54839911e20e2881c34d00b20972424c8ab1091440631a8746a1ff19043a3483d915620f2454c3290642034a367c6cf0ed121de3b886c9115222ac43b50fd8e6e43ee2d0848b911a223c42d4481890202fc24550f98bfa1d9c26050f78e2213c424784aea1eb006401783faa1e71dd43a750f18eea1de432550ef8fbe225c3fc50ed904a43ae43a87c2a1d303140658032a1cf1c3c2f6823b8eb6219444788a0847308e411d870aa1cb11c406950e388d207c42c950e18eee1d3a86fc7270e9943761ea83d7068e1c2a86dc531218642fa86cc069086a01fa86bc5270e9d43562348488a1a7033411250d180d203b403f50cf81e20ee419850cd823e093c01950cb85ee1b02274c4e90df6138a864c5c10b721da22d8c5b10b521da2863c469091202ec2cb50bf9ade14e46b9459581220f4c85f45918b2a033c2c850c580d203bc214807ea18707c42d990c188d2165a85fc467089d42f612d8253006542ee29e875b109242e6455889aa16f0bec15350b5847a0a8a859c70d0e7217a4858c88b10c7227c43150af8e121bec0f9836aa15b11cc23d80d2a1572224854c8ab1151429e3ba837d1a3f14ac3a54d01a14e34042798d1ea14f13dc27e8cee8e771c3438c873a95df0e6c1ce8aee93db27b41cc89b4a14b126424d80328d2f1a5434b80b4a14708f417c827aa143157c2bd909f892614f284ec30d0cfe0af239bc70d0e6d) (ReplayFast.packedGroup 6 0xc6a960d273226a37da95cd2b9257f49cc1aa81ed03ae033c06680c7018201843a9875104e600b401881a908ae06b46f58e2301ba021c17480b50f56225c3ea83a704054ae69398355246e063492880cd018e018495c865704f2181c8cc8e20a26b03340639134a5730d5495c9236a26f0d5406680c7226d4ae606680c700c209e430391991cae45e472a52b58506380a94ec41d082148ee1d88330a46f451c0fa8dbd11fa36bc6df923722f3033c06687510c3e1b0a47ec1ed03ea451c0eb80cf019a01843a888fd22f236ac6de80dd05da4a6491d929d016a1ebc44387e3252209fc6d692711b6208b413586070d8648da948c0cd01821d448a48263234a36c291dd14722f20bb40f68dab01ba23f438186f704be0dc4030875d078a36cc14083b511ca48ea8bcc1ed00de45e494892a381ba47246f15291a2f223f48a387030dee097c1b8818d24a207b40fa81d7019e033403092a3050209fc71b8de31bf24a4443a87c30fb64ac495e917aa54723f40eb82ed22b54a5e06680c10ea2452413191a51bc1456e030918f10a61f9c131800d0006456a8bcc8fd03ea075c06680c100c21d4495182ed22f24a5c8c788530fce452413191a51c4d463e030879b0f8a463a8bcd2a305da23f40f681d7019a018406e80d71afe480c9418d971bc203e48bc9148a52f4a8c17688fd03ae033c06680610ea24a5c43a87b10fca098c13480090c0e02d436192af88ca44e294bc8fd255e4ac494b5185a30a09a294bc1ed019e03343a89296a55f4a8c47e91470e061bdc12f83710ea62932951d2a3019a02ec95a833103da09fc95388fd228e1c0c37b825f06e2063492881f503ae033c03092af252221d495e92b903da07d495f92b11cce1b5473252bf9be21b546f952bd8ea64aee1d18b38a57309fc0c69251019a033c0fa80bb256a0cc495780c10ea61d4432b876f256f114c72d52b18fb61f0c0eb80c100c21d4c09f814301ee15ec0d481ad04094abe95b92711c4e4ac471452a3819a02ec95a833103da09fc95381f525464abc95bce011c061dbc36a8e04a56b07b413f92a703ea033c066875107624a8c9578df71c02481c19286bf25671dbc70252af83ea49c47138e29255e4ac636a92aca55f49c406780cd0ea21afc956c76f1c554aae43a880aa55337849388ddca54f02ec06680dd01ae37746f88d7f059a4a96373832ea54723f40c6925103da07d40eb80cf019a01843a8929110ea1f0c3ed917b1bde4a5e6f8876f24fa37ca8bdc1d7018201843a9813f040603dc94b48fd86b607b48a380610eba36ac06e82ed22f60f149108281076a48ec1d588fca477451c0f68dab076a07d46de929903ae033405a87ab112e1fe418d86c524754a7e9148dc0a2f7451c8bd8d7b006e07d46de929905da07b46d580dd03ae0184066929d016a1eac44b87d50f3e02ec0608753253e06a40d68203012a4a861d882ad06554a7e8a381ed1b5604146c981b9012d45ee8a381f51b7a4a6417681ed1b5603740eb8061019a4a7405a87ab112e1f543c992031b2600e4039827f1b5a45ec91f529d810e020c6d8929ba50635ea94cc4611b6d4a5e0d681a8a4430d6c6d9517b835a07b48a381d71b5a36ac8bd9220a52b075c05d80cd0ebe0b646ee917b06554a46173822d010e1d443d887e5016a09ac30386a10d864a42949c0d501ba035c6e18d7d07720b343738332a52344e4733528f81fa0784043838f06b6065493491890f994a369048bbaa2cf004c05a91670f054a2e42987f4a2d71b5435d4df98ea237e470e808f22d549fe3a8822d25160ebc1c7876f1bb249fc6ed528b8ea22024406888710a61f8c3d9826b016a181c232913905ee1b0a943d2871bb549c611b9270a513115c6ff5287871e38aa40dc887103520a64078828a50b0b7494182e91c0d4a0e0458751058e0a9a940c75108b2476470d927f85ee49f636a86bea37746ec05a527b8f5a02d293cc7b90231481606e80d71bbe48146c1527781f603e46e391471b5d49d61c78e1ca4e7023c91e481390260eda938c751011e0b14154526f871e0652936c06101ae025403a926ba3ba1e8a934c0fd027d499e1c78294a4cb157c249857b0a7d49860789260a4c701b4913526183da44bc010802d228e023438186f706e20bd413a80d324ae0cc292fc08705294976912925b850a49663f58890a45f48bc05a52258e1a489292bc6b10dfe1bdc31141a7811a1d843a982f5065602ec07381a7225e04140ea525587320c1c1db52538ebe1d4416d82d905e60aaa91ec7512479494647b924106ea451c38186f706d5201644f8804a49f018406e81db040604fc8c487d8a49b1d4c2c884730b35488e3b086f70eba1d443809222a4970dcc1b552498fea491e42987a6a48b3714921c0e7059a0caa920c8f706ea373291fc08b01ce0b348db4813911a204a91ec23d05f20aaa3c5c7f50026214c3c5523ba28e1d4406781f50d7e48e66de92378ede370291ac2f504e548c639c921b8eb6222c44f889c8fd721fc3f548f791ee0eac90d4b9f8dee1c04275816509c123de904920f0ea61d445ca88f7246208641088223034e2e7c2be90c31bad48ce00c804b03aa06a2918d209241e1d74905522f90ea1ec2916c75d02da05cc1e1522b82b20f0a914c6db0d7d486e3a889152412483c1bf87530eba373490d83c28f23)) (q (ReplayFast.packedGroup 6 0xb523ffc2ad00c24a0c1648e091bea0b8c141803b062a01cc8ee87fc8753383c6c181431b8e00d406e81d7019a0304030875104061ef43ed83a9071e21d470387ff05560a9c9418237055a38246fa82830629383e0a18dc7010a00d406e81d7019a030403087510362080c3de87db071e21d470387a5054e0ab401b80948f7b03f404283a103291a8602980a287431d4c3e687cb110e22643e087d702820814265859d0b2100d61d383b101ba050c0eb80bb019a01841d082671b8e021493487bd0f86225c43a879f0f261ec435080b5006a37d401d8073050638241959285055a48146c1403581ba02ec06080611c1e01cc01a80371b0648fc0508e09059247e2707c1431b8e02141d880dd017603341818e09247e0cac6c182ad1b4b00dc90246a1819e033437f86f70ea2476470d86c3076a3824940862884cf050c0eb80cf0176033406087530ea2380c3508dcb24a2099c6e292710662376436a8ddb08a64802133c0dd0286075c06780cd00c21d4413f822922b6463c17788531bb61f9c13346a183ae380c35080dd00c2021493487bd0f86225c43a87930f621f946d28d871c1e00dc13f80729c07037414082e122b5369603081d724d21f0c43a87e50f7a225c3c9879f0d42037406780cd0ea23694701915b00e60bbc001803b2322099e133919d8c0e1b0a701c0dd01760334030827f06560cc41569237233a0bbc8c886d51c5249c47015237810a03340608751044e000c1558d85240b06c404a519d810a075c3f280cf019a1d4413586070d8647b48c8ce2b24e238126d2c06103ae49a43e188750fe6021405d80cd045a0b9c19588fd855a499a350c0dd03ae02ec066806111fa021493487bd0f86225c43a87930f621f943f98da5050209fc707928306560cc492182ad1bee380c11682e70daa0a5c05a826b0d423812707c1d7019e03343a88df9045a0b9c05a826b2326181c3618e3a87430ec40fd81430ec207441d088fd010a1d840fd814303a201840eb88fd24d21ef444b87930f8621d43f28da504fe0a043e088870f9a03f40d680cd032a383c6fc828b24e9383e066928324864a3c6fb4da581ba075c06780cd00c21d448ad807305c20b9c1778003007637e413392830c0e1b0c71548fd81ba050c0eb80cd11fa456c17082e71b964a0c6e448fd82860334140827f248a372a1d2c0cf018246721d0c143035a037409e81d7019e030403087530ea2371c04280fd24d21f0c3e08875110e1ec43e68195032e0e842298e12874302140eb87030dee0dc490483a1087a02d20a1c1d7019e033406087530e061bdc3a8914703ea07b447e9237074a050c1b892051c2e377c9658e0f1c0e481c15582ad005a00c40d48457035a384c0448da5076a4af470492b1250621d46c187a50129369696592050406493c3ed927710ea366c3d29203012a360a0a1c0cf01821d4c3a892731b4a45ec9638142a2f7021c04180891b0a0a3e3c68e22828749cc1d2923703da075c03081431bc203748bd80b50f5e0a3c4438001232145ee93980cf019a1d4417882e31c5648a470e428fa46e07b49398de101ba36941d281d70176033406080610ea61eac3d78897110e1e7c3ea87c1027e45ec07b83b1076a06a470e81ad06564b14156809482870a3c1d2923703ae01840a1800124d9050e14783a5246e075c06080610ea6050c0d480f724db04fc3e188750f6249b2147c1ed00de03748e480d7252a378a0a1c1ed00de0a3c951828f05d206b46d283a5246e07b40eb8061016a1eac3d792c5112e221c96787d50f820acc0a192d31bc50a3e0d68da503ae0184147929524da4b161d2923703da075c03087ab0f5e225c44387d50f8204fc0a180f9258a4b4e2bf8204a5a30dd41b552c59afe480c6cb5295831a49440f680cf019a1d4406e8d7f0f1a4b146f5428f835a49cc0c6925103da075c03087610eba024c06b81d5259e0ab414782b5016a1eac44b87d5034e4a541a483c2a59f035c0eb8061012a1e8444c87ad24db0ba405a4da5a4e60e9491b81ed03ea075c05d80cd018201843a98def1c4e037404382e924da02d43d587af112e221c3cf87d50f8245ec09f83b1076a03dc00080f91c6e06a46d2832b035a480c15680951b1949b693981f51c4e021c06780cd01821d4c3a892cd1cb6115c729802f07a6118c0d48e4d1cce06b401e841d0f1a1afc6c686db24da0acc71b52cd88b6394a1d2c3a503ea0d5447e8e1724e6389c0c69251019e033406380c10ea61d441398e65006245e422b8e672573195c72d43a591fa07b40eb80cf019a030403087530ea24ae49028ddf23ee4b2c7078e07240e0aac156802d006208dc0d484571bea06b47098089074a22643d080951b064a0c70483b505c60a0c8a243a58f5a1f5c05a83a50405383e47e91f7246e48140c6925103ae033c06680610ea2021c17480b50f5e221c4118e0f1c26195c70d86c30c0e466470852cb806e00e46c192031b35383e47e91f7246e033c06080610ea61d4422b8e1107920f4c269840f083a383a95cc0cf01821d4c3a892b9258f117423092bf88a6394295cd2b91046221c3d7927303da075c03092c71bc2037495f8e29011245e405a92c985e238aa963d2b91046221c3d7818d24a207b40eb80cf019a01840378751010e0ba405a80dd2392378c95f92c58cae48a46f952c3876a) (q (ReplayFast.packedGroup 6 0x1ece01a86951b7a4a646d78697028636a404281d7019e0334030875105ce23f46e086c30d7e181c6fc82650fce214c3d980b51c1f037c36d8db29bf30a046d98da51b7d23f601a86950ede36f234ac03502861c0c37b875103ee0dc46d48daf0d2a0a0413f8db31b5a36fc9388db1071e36946e088fd04c21a7c5a048fd806a07dc6d78695050236cc6df8da5028636a413f8dad24e236c41c788fd0dfe1bdc3a8862d182123f60fb80351b5e1a541408db31b7e36946e081431b5209fc6d692711b620e3c47e86930dce304a6d2c0cf019a1d4493e48fd8dfe1bdc3164695806a07dc6d781f11b561c0c37b83710d2a48243ff8697028636a404282ed01ba075c067806111fa1f9c42987b3016a10f48e78db891fb0bb43f2c3a704c51a5601a81f71b5e1a5c17680cf019a01843a8869504ca181c3618dc10f4f183c6db4697819a03043a88227045a0aac6d8469580c200d40fb81431b5236bc0f88dab01ba1a5404282ed0e061bdc1b881d7019e03343ae87510fce1f7c42988970f661fe43d39221078a0c6c90786c50d2e1afc6e047a783ee00d40f88dab01ba050c6d480851b5e0bb40eb80610fce214c3d980b50fc6221c3f887a7019e033437f86f70ea21f946d8822d071e0a6c3528dc111cb1b0c35f86d50c511f960a181f71b5202140f88dab01ba03340608751054e4a0c1568da51af51a5604282ed03ae033c06680c10ea61d4494887e70fbe1f8c4298897110e1ecc3fc8809016a0ebc1c78db105560a9c01882ad08ae0c546dc8db308be4a7a01ac1d7019a018438186f7027a00d434a91b705da0d6c1b888e511fa37e48f680d71c1e07c43f292971afe1f8c94188871bc220248c74e0f86b604f40a181f921de03f41ad82ed019e033406080610ea2383c1c7821504d2098c30382270d860aac956421583ae1d4c3f388530f8a05142bf85851c0608545c751ed83ae0d6c17688e522b545362318de8a1df050c0fc8e3f1c6e0ee4701926d165d37e601a8695236e0d6c09e87030dee0dc447288fd05da018418080df1bf243bc3f2914d1ccd1f961ad88e511fa1d740f883c50fc9453604282ed229a389c1c78a46a29b075c06780cd01821d4c3a882ab054e00c41568457228a117c72d50ef80c20bb41ad88e501be37e447e80850286075c06680c124ee383c3b78751229a4a1c6fdc2ad054d37e606780cd0ea21b0c35f86070d8a43bc13448fd85da050c06780cd01821d448fb920d0fbe225c3fc876f1bb61afc36288fd1b96037c18d48fd819e1d4406686bf02861b546ec48e586b60bb40a181d7019e0184140827f11fa370c8fb8dcd1b9637146ec83b924e24a4c472927f1b9123f613f828106b60bb40eb80cf019a01843a8808511fa378c95392a9045a0e3c1d788091016221c43a87e323da09ac8ce8df291fb09fc140835b03e237e447e8e3f077238da6fcc0cd1c1e0e3c6fc8dfb0772380c0c8857d1376083c5a64dfb9c3e49c46fd4e0f8ea6383c59c528585c2033c06687510d861afc30386c504ca43be877831aa5030aac6f04883913e220c37a527780c2075c94b87e710a61f1493451b787621a5401a813d02861c0c37b835b06e246dc8fb87e511fa4912936c08505da033406080610ea20e3c0c88e2705560a9c9418227055a363413180d7006e0254923d2470fcd49161d18a4691fb02ec06682811c6e481473247e5810a0d6c17681d70176033403081f124d21f0c43a87e50fe64a5c140827f1bc64aa4195822d11f948de1568294a40b1b9c19851f9910e1f0493451f79bae07c46e151b786b604f40a1857903f24af41d18e0f8afa084c59d4695806a04f40a180cf019a03043a987030dee1d443808dc71bbe07c41b88e170d2a1ffc29c8e1308ae3844275803109a60aac703838f074e2cda3ffc3a725791a5601a8ddf03e2385c8fb80cd027a1c0c37b83710286371c04281d7019e030403087530ea21a5470d86bf0d8a1ffc70382ab054e00c415684571c2614e470183251c12037c17183189c071d4c6cdcb4b07562eca3ffc0351bbe07c470b813d0286371c3a986f70e020e3c3ff8bb30b0a13ac5d847ff819a00d46ef82e9019e1d4434a8e1b0d7e1b140f88e1723ee08343ff8e09077238323ffc1431b8e02140eb80bb0182018406f8319055a0acc1578d83236e37d234ac0351bbe07c41d4c76f1c2d099e030827f007601ca01ac1d707521ffc701803501ba07ec06680c100c21d743a882ed22b609fc34a82a71b3603f4934924f0f8206b40d8888704ce20241e283af071e361491f8df69b37050c06680bb1b964a946ec46958ffe075c1d48e03027a1c0c37b8371006a050c06780cd0dfe1d4434a92511b96099c19286bf1bb646fc316869317511a560eb80dd05da456c13f81fb019e033403087530eba1d4404280fd24d2493c3e187c110ea221c13387b110120f1419280b5075e1afc1c7819123222e5434a8b968fff0ea40fd813d028607e401a80dd03ae03340308dc701fa49a4707924f0f82360c0d681af110e366c4048d950ffe381c174918f871e0eba1d4c1fb027a050c0fc803501ba075c066806106b6371c04280fd1c1a383c6c183a9035a06bc6cd8d95055a1ffc70382e9071e463c91f8df502ee00ec1158e15052a1fc43f7888711321e5c3e087d700ea050427a8208a31f366c706875f0692) (ReplayFast.packedGroup 6 0x116c95b41938d2a00d48bc81931be11a5634a803524e60b8c0c981432306075c030875d0ea2297434b80b50ffa1ebc6e18de1078a221c1c78bbb1046195c40447fd83e2064c01a927305c61a5452e81432306075c03080b50f561ec444b88750ff2202c3b791f71c4e0e3c1d78355226a1ff47004a5d828600d4939918303ae01846f98e2b250e07c47339139016a1eac3d8889710ea1fe440583af226e1ff614182af06291a5601a927305c6064c0a1918303ae033c06080610ea61d4434a8ddb1be64a1c0f781f11b82399c07e9139016a1eb43d78899110e1f2c411819b0a72397c22b8e5707920f4c269840f083a393a34ac061028600d40c9927305c6460c0eb86950ffa195c34b80b50f5e221c41188098d2e033c06080610ea61d443b7869f101207c46f584571bd20f241e98411083a379a404c0cf018201843a987511cb6115c72983c907a6393234bd14d08ca1a5a34ad18324821a543fecde10f2f07c434ec76f1c4d1a560eb838f0ede1a543f788990f5a02d48a6869788c607c472946958ea20a641838a5c83270ed434a8035019e1d4406686bf0eba07ec1e281930d2e49cc17181430ebe1a746ed8e2b22820b5411a803524e6050c9438ddb03ae0334063806104e6391c1aa835f075e37048fc88088d3b050c01a92732306075c06780cd018e030403087530ea21a748a282830f2e09cc960920f006208d432b92888f2f050c01a92732306075c030869d016a1ec443a880b0f56225c3ea87530ea20d541d78693248231540c882028d2f0c241868a5306120c340678751019a1afc0a1803524e629bc94341938eba07ec01a80cf0ea2033434a86bf078a49cc0a187530d2e0ed462b8bbd18ce0a4c7158dc90ede064c0c883ab1c4e07dc9278db08d2f00d493980cf0ea2033434a86bf05c61d740fd83c50286075c03083b523061d4418c8bbd18ce1a94943469583f6050c01a92732306075c030875d0ebe1b1434a86970dd60f141718797055a0b5c3c68781076a0c623c0c7811cae116c72f47978d8a07ec0a1803524e6460c0eb80610f2e440c6cc87fd05660ed48a0921106321a946ed47fd828607dc01a927303ae01846e48db103620ed407e87bd0756493a3cbc06100760a0c0398797110e1ff49614d9983f600d4939814303ae02ec030910303ee453c6d68dc51b0236646fb838f0f79453e01a80cd018e1c0c37b823525a209ca881c0cd018e07e48818e00a1df1eac05a4697806a45e434b92b51c860dd489a4697a29e43bc159803522f21b140a192732306075c0308e550d2e363c22d878d1cb943be01a917921dd453e01a917924e638a43af803524e6453c16b878d0d8a050c8c181d700c20b7c8f683b51ba2374c22d8318a3db0b7c3ae875f006a45e4939914f05ae1e343a886c503f6050c8c181d700c21d4c1e283b5071e0c645d98bbb087a39728a7c03522f207ec93981430eba0f146ec8e2922830ed41c78ac48d2b033c06087530ea24b1c2bc86c503f6050c01a92732306075c06680c700c21d743af86950dd607e4171914105060ed418c82ad2566440e381823504ea09cc317835f22051a562bc81fb028600d4939918303ae01848bc869505c64502877d2731c511a5e9398e2905be450234ac03502864ad4721913506be07e201ac0cf019a1d4434b86bf006a1b4c70c4035819a1d4434b803503de1a54060806121de37bc06e91ed229e38dc1da9285044e08b41558e26a1df43bc06780cd0ea21a5c3618607006a07bc0a181d7018201843a991ed2412370c06e920d24ee0aac018822708ae23f40448dd2a4ef460c6e4822d11f948362308dd0a41347b487780cf019a1d4434b86c30c0e1afc01a81ef03ae01840429209241a49b447e84611bd149b606f86db1bc5483606680c10ea2089c1169280a413037404291ed21de033c3a880cd0d2e1afc36281d700c2453c9069209228302d41da91410635483606687510182118471883b5250a089c11682ab1c4147b60678751019a1a5c35f828123d936966d28dd8a413033c3a880cd0d2e1afc8f6d14f236f1b4c71c514f819e1d4406686c30dfe1bdc6d28628a1df0bb434b82e31c12369470c46978d2e37e617882ed1c351a5e34b803503de1a540a181d7019a030403087511bf2386c6ed8df31cce44e404280b50f56225c3ee90ef1c560aac1538227046e0ab4702827f00760932877c1431bb602140eb8061227202d43d688990fde1f2c06780bb01821d4c3a8838f045a0a54156913d033214e42298e5e9bf31a5c34a81430ede385c6eb8df91c4e0e3c87784631ca543be6fc8e27045a050c6eb808503ae033c06080610ea61d4405a87ad0f5e226444387ef10460a6c32b8e5b08ae394c1e483d30c1e393694e8e4c9bf3050c6eb808503ae033c06680c100c21d4c3a882ab0062089c11b84571c02396c13f845f11fa183c72947b38a7238ca3d3c65718051a5e01a81ef0d2a050c06687530ea2037406f80d71b8637bc6f98de31afe4a0c3c68de11bd60e3c32b8539180500d634a80350286075c06680c100c21d446d48daf1b7a021434b92990f6636c415582371b5a09fc6fc8dc105de1e9c47e80df01ae4a6c6d94df9806a050c6d486951b7a03040678751019a1ecc6d882ab1b5e08dc6d6827f25321a5c04281d700c21b0c35f86071c1e0bb447ed14f04c9)))) (q (q (ReplayFast.packedGroup 6 0x361a2c3c2fb05fa0bdc16e80d100c2388c7198e1301be0a04914822d0ea21ae4303858711f949be14088fca48714e423591cf247711ac3a886bf24531b4c72e47978ea2023c15580230f2d44de6c582d70f4f0acc8a047978ebe1d4404782a70556034c11b8796874b000403a401f874a007c06487a6803f1d441c787a71c4e008c00f82aa9013009406947a7806a1d7c3a8838f1c4e023c17d82a7055608dc23586bf01a61b6c3cbc0e905b51e36047875105f60aac018875308de115a1d2c38f0a721d4c3a8846b0742472c71143a188d61bfc37b8751011e48f417d81938d7e1b0c3698628828702442378452806b1d4406680cf0286064c06f80d7006a372c6be878d245244da01ac19301be033c06687530ea20e840f883a5239e1e5c8a7923b006a396c733838f0f4d00d63b787970ea6490c06680cf0326037c1d2914f074207bc6e0803517ea133c2bf8e630b7a2ff201ac1d7028600d493991830f2e0e840f7923b019a033c0c980df074a453c40487cd110e1f046e080fd00c249b62658140a4870e3c91dc0cd019e00d40c980df074a453c1d081f123db49cc3de514f8ea21afc36d8e308f2f064c06b80cf074a473c1d081f101be03343cb8e57246e0e941d081f10a72394a707c5bd09051e5e3a8878b0d7d0e961d081f103de064c06b803524e61d4c37b87510e0213ac3cb83a50f7a0e3c6018bf5229a195c70787fca29b399c2698dc0874b1e5c1d081f10326035c06f8e0f0ffa14e41d28e369c1f383c3b7878d1b19383e3c68d908ffb48dc72f43a5806a49cc0c980d7074207c4147838f03de1ff407e8797015e050c8c180cd079e14e47338d8d0cae0e94700923f041a490a3fecda10f1a35ea147ce271b0a14e414747978e020e840f886f703de13ac0c980df006a49cc06780cd0ea61d4435f8e0f0f2e1b6c93a8e370f67134c5fa47978326037c0678751019a1afc1d081f101ae1e2e36d8d871c6e1e343d943a18326037406b8d7f0f1a37ac01a92731bc20e846f986570ea20e3c5f043a580c200ec115878b05350e860c980dd019e03343a8926d0d7d064e0a183a51ba20e940c98143006a49cc8c181d700c21ff41d081ef03e247b48a680b50f5a22643e58796901349bc6e047979b6e49bc71043a1a4760e8440487fd074a1d4c3a8914f0f2e0e3c60186a51cad1e5e8a78035074a47b40c9814324e6460c0eb8061016a1eb444c87ef0f2d49be07e9269871e066a91dc03524760e948f6523b901200d40c983a5229a1ff40a192732306075c03080b50f5a22643f787cb2306075c91d8199071e1ef291dc7bd0f2f0e3c3cb52398ede4ae289ecdf3227a0e3c156819b001a0a523dac7b5016948de3b78e5aa413195c21f84429b4336f429c8db898cf1dbc72947fd819e0e943fe81f101821d4c3a88e530a724afa3fecc670ffa0e860fb83a5028600d4939918303ae01846f48db71b4203f41d051ed85d249cc7104da19b6e388407e926e8ffb368440483a5019e395c22f87fca33310f45f05179910e1e126d0c03524e6202462a8191074a064c0a1803524e6460c0eb8061016a1eb444c87ef229e1e5e0d68de9035e06c46d08d89247e36543cb8dfca29f00d493983a51c41453606780cd0d2e4abc7294c67874a202452ece530ede395a34ed1830d3a066c07e92388d3b4a1c1c7869c8f7b1a747154797845648da350c06102810e960a1803524e6460c52e81d700c2202462a80b50f5e221c3e087ab112e1f541d29137229a38ac3cb8de118ce1a843de869c8d4300d493980bb018206b40d786a11b39453640483a5226e050c01a9273230629740eb806118aa02d43d688990fde0e3c8a78295055a45328a7c809074a44dc1c78143006a49cc8c18a5d03ae018462a80b50f6221d4405819301760334063822724e6315437f86f704ea09cc31183550dce48ec1d7514d90120e9489b838f028600d4939918314ba075c0308c55016a1ec443a880b032602ec06680c70dfe1bdc197914d0dce188a8a6c27906560d541d883aea273018405a87b110ea202c3d7888710461eb444c87ef083a0f2c208860704ea09e41138355052a4a841d75137806a49cc0a19103a4a248046ed4e4d9b16364429c8df78cae11126f8c38d1b330e2485c47bd828600d49398dc903ae01843de4c67806a49cc6f081431b92075c0308d8503621dbc71387bd83ee36c493487bd073e080a62ac2e9259129be6e7803d083a01d252ec809006a49cc0a181d700c2118c23087811bb638ac733878d03e207dc6c8838f1be637040d887bc9013064c06780cd0d2f1d4491441938326033c06087530ea21a5c718845b08a638ca21fc2e9071e003c008819b087e0a6a34bc143006a49cc8c181931c3a0ba40eb8061016a38e43d788870f82050c0c98dcb006a49cc70e838f03ae01843af91791c761a5c6f1876f1c6e07dc6d980fd027e1ef41aa81ad035e06c46cf8d87226a0b546ca469783e21a563b78e368327050c01a92732306075c06780cd018201843a987510d2a1b0c8bc860705c6064c0f781f10d2e02d43d78887104620247328dbf2332134c72e84170792115a404c143006a49cc8c182e303ae018405a87ad11321f2c0678dd11ca638846db838f01fa066c29c87fda39e394234bc0cf01821d4c3a886971ca6117495f4697819e03043a9875108c2) (q (ReplayFast.packedGroup 6 0x20bc3fd4011803e1d4c3a891a90021063e20f841d1c95004600f80110c2239440c78011071e1d448cc46118ea600d422c85970b3a078c030845b0f020f44861923b1bd60bdc17e8e331c260a041da807923be0822008c18f05d2078c0428061016a1eb444c87cb0fde20bc00886110ff63942308c011003e184472b86510ea20bf4361861f1ca919463a9801f0c22063c174808503c6018405a87af110e1f8c1c7875d0ea238441168e570ca2354c35c90c30da60f145d683a722920a0471c4d5380c2181c47e82811c61194617b86508d8f078c04286c68ca3184434b8e568c2311c472b4011831e0ba404281e300c202d43d7888710461eb444c882f0fde1f2c1c7801f0af200d43a986110ff6354c730859b0b2e132c1e88011081d0f4620f85ab1cb100463f787cb010a003c00883d1032a0a6c14a8563073a194485d4e6188d2007a438c6e71cb91fee0f180852411184630887fb1cbe0bf491d47fb831e0ba404281e300c202d43d7888710461eb444c87ef0f96007c01a8753087e4a7c06882fd0b364a742cb46118ff6063c174808503c6018405a87af110e1f8c3d688990fde0e3c00f85791cc2384c719822d05020a6c14a91a30cf6173432d861110e2227c950c8ad0ee139860c782e9010a078c03080b50f5e221c41187ad11321fbc3e5828b003e00d43a98751087e11a494d859b0b2e0bfc265840f082e107c30386b90b561b4c73047fb8ff60bd494f923b1cbd4a7e0c782e9010a078c03080b50f5e221c41187ad11321fbc3e5801f087e4a6a3fdc01f0dfe1bdc3a8929f1cbe11c43fd529f831e0ba404281e300c202d43d7888710461eb444c87ef0f96007c01a8753087e11a494d859b0b2e0bdc94ec4cb081e16ac731c41f1cc54a6e01a80610ea61d44234859b0b2e132c2078417083e181c36185ab1cc5063e00f87530ea2063c8d4c0911c49399604887530ea238962368452831f007c732878123520bc40f1801f010a018405a87af110e208c0c792731c46388470ad273079e11a401a80610ea6166c2cb84cb081e107c712418fa3520bc40f1801f2536063c70a801f03c6021470882f100c202d404787ab112e1fe43c987511c620a0494e82ad055208dc1338dfca53b0bc43a98315076a4a668618de89c2b0bc404281e300c202d43d788870fc61eac44b87931c2a384c8e18e330502099400180729c2b021403080b50f5e221c41180350ea60f3c6c08e09049a03442cd85970996103c20f87dd8b563852126c08f0f56225c3ee8751054e0aac1568227046e37d401d8283049936061e78061016a1ebc4438823006a1d4c94c418f811e021403080b50ea20bcc9388357054e0aac1568227031e1eac44b879f010a490c6c4418f810a018405a87ad11321e0c3d588970f3e360401d8dff1c26360c1e7818e9bff0184307827f11f936063d688990f061eac44b879f010a01846ff8d81079e00dc0c7c18f01294a6e178808503c6018405a87af110e208c7118e071c4200d40308753079e4a66307841709964a5e234859aa353007c7328e5f0f0238ac047923d1c3637e40f1808500c202d43d587af112e221c3c98823232238ec14091a91cad4a5626591d6a35300d43a983cf2352107c731929388d216ac2cb51a9811e00d403087530ea2103c03b84cb006e00ec2cd8d911c0a03448d451918f56225c3c98e2b011e48f470d8267232139963a884711cca49cc17e92918d86187c7144e659b3246749408e64a5070a048adc35b22b54a0670083a11c41380622d8e00a33b0b8c1768e089ccb366423881e3010a01843a880b50f5e221c41187e31cca388494082fb23394a0603087511c223884718808f05f60aac140822704c939963a9803508e2166c265859700c21d4470083cf082e103c303841f0d860bec712c5ab1c4938061d08e229b3311c4472c6ff0dee1d443fdc2f711c91b1e07e835b23ad007e944801e85730244940401f803e1fec7338e5b0572037406f80d71bde38dc6c683571c4e195c1c786091cca0bd437390cf1c7d18363738e648c13385c73386ff0dee1d44729862d0767183c608435785e64a0a15cc7fb1cb6007c3fd8e6708be021403081e305e202d43d688990f961fbc41782b924e6482471342b9803e1fec733845f010a078c03082f1016a1eb444c87ef1c2e0ae47138657071e08b414d42b98ff6385c00f8e6708be02140f1806105e202d429a853b1aaa4a4471b828105721b1c729845f010a078c17880b50f5e221c3f188230dfe1bdc1e7860f0c5a23f420b8269236a08bc11887251b310ae604782f1016a1ebc44387e30f56225c3fc8d550ea20c6c8a183b3055a0aa4113823711fa098c700860d0c120d5c15c90b8a523023c3d588970f3e1fec042875105e64a0c1538d8d055a490a0c7c18f00251fee3fd928981221d4c3a89280a50f02fc198528188ce114a404c0910ea61d4423380f51012115a93fc5e504b949f60308e1b1cae38ec7278281007a107403b5243806e02623fdc01f0a72050e3b78e5e803f1d4c3a88143003d161e23791ce803f161c00f808500c21d4472d846b24fa0b7417b82fd05f638dc70b8e2701be08b414081e3248610f43fd524388d601843a888fd0c0e490c35c527d88d6161c3a886bf24871b4c7324587a4860344061853903ca02143a9875108a6161a914c0df01ae) (ReplayFast.packedGroup 6 0x1d4c3a8838f121a066c0068295056611ac36180d30c3e03a46c7431585fa49cc3a8846b252109360f183a5010a01841d08df9016a1eac3d6889711321e4c3e5824d062a004434b87530ea20e3c60191cf0752476c70d43a983c60214008838f03360004030828100e50c561268e11049a078c0428061074237e405a87ab112e1fe41d2801105020ea418a8e570ea61d4434f869918060e8c18d43a9849a388218ac08f016a1eac44b87f90ea2099c47e8355044e1ffc15482ad062909360f1808500c20e846fc80b50f5a22643f787cb0f56225c3c983a5049a0e3c37b86ff0c5a03fc00880850ea61d44601890d03360664600800d01f606b434f82951b4e49f415682b300b63644131c0e9014109361d081e3010a01846fc80b50f5e221c41183a504c6386c703824d0fba0ea2126c0d10499098e00880ff07421bdc37f862d03c602140308df9016a1ebc44387e30f56225c3fc83a5006a1d4414084151c9e023c3cb80bd1cc61b148a1831b055a1ffc1548355044e098a731c6f70dfe18b400887530ea2453c3078e631bf9453e07f808500c202d43d588970f2649f47349139884e1212727c7531c5647a430783ab180110561d081e3010a01846fc80b50f5a226441783a50ea2031406884691c9e0aac20a82a69c9f38ac6c4c76f1aad0e860f183a105d20e94008808500c21d4c05a87ad11321f2c3f78d89071e24340cd8199001a06b414a82ad05660abc6c191bd1be936263d788870fc61eac44b87f908d601843a882812292468c1aa86070d721b143ff831a87430e943a8846b074246640f18e4f083238a436986bf017a121220ac227055a44e21d2c0ff1c6203fc0f1808500c2105471d82f1016a1ebc44388230f5a226441780350ea6453c9398e1d074a362420f8d57252638d28a7ce3b0d2a11a43ee441581fe1d44235841505fa46dc35f441581fe078c0428061233a02d43d688990f9638c407f81e3002202141d08e1d24ea0e940cd841f01f603f420a513d871e0d6c59c5139810a018405a87af110e1f8c0088281228a098c1aa87fe9cc71a4c69946958d2a38ea1d2c08500c203fc17480b50f5a22643e587ab112e1e4c145801124ea0e92727c08500c202d43d788870fc61eb444c87cb0f56225c3fc879300221d447038281253e01dc303800100061ae40cd82630d8a0e7c18d4e159c6e134c6d94dfd8ea61d4469b869f1a6936263b78e3a882b36cc71a815f1b3d03fe01a80ff082a116417a8809234a1e0220ac1e3082a03fc17a83010d2e453c6fe4bfd8ea6393a34bc46918ce10fe2358e56882b03fc17a92730022021401a80610ea6385434b8c55016a1eb43d78899110e20bc41184151b12355c2cb91cf087e0f441e78bfd25351056042806101fe49cc17a8e150d2e315405a806d002200d43a984151c9f0e3c48680f501a5385607f9273010a018470a846b18aa02d43d68899105e11ac07f927308d2355a70ac0ff24e611ac62a808500c202d43d68899105e1f2c05f80ff05ea01b40088753082a0e3c89c819b0ede393c00785950882050a6fed27300221d4c3a88e57239e38841c78c031bef195c7284d898f5e221c41187ad113220bc3e580ff24e60044042803500c21d4c6ab859b0996473c207843f001e49a26abc011010a399c71392891cb62ff61e78df693031d4c5fe857f17e9182e2698140887f1ebc443882324e6385471144158ede4642133d185016903fe07f845911ca06de3a984590ea2472c3c040ff83c6021403080ff08d223946fc80b50f5e221c41181b70fba384407f846903c60214030803511ca37e405a87af110e208c0db87dd0f56225c3ea87930ea6165c2ce90c31bd2081413381ad036237f491f8d88836f1d4c01a859b0996165c0308e570b56398c20a4101864a0a9a07fc43f234a4a640f1808500c210fc8d28df9016a37e400880350ea61bfc37b87510c5a297407f860f130234cc600838f0ede1a4c713929d1a6903fe3d688990fde1f2c0f18011010a1d4c3a88e671aae464407a838f045a300c0cc819b052a30043b6913d01f6040407f82ad073a19ec30590b91b4e06dc8c08d90a34b0bdc34b443f88d637e452e86ff0dee18b494c81e3010a018405a87af110e1f8c06880c500221d4c3a8843f0c1e30041c783ab0ede389c8d2826a887f078c0428061016a1eb444c882f0fde1f2c0088e672322119c0a1843f08814a9e41092a5913220ba951c08f05e6034a1d2c3a503354a76179929ca53f018405a87ab112e1e4c03b800311f94a763a8808f054e0c9c06952999c2e1dbc70d523b9c0e0d5c6c14415881e10541e483cf155a470c72f52098faa08228d4c0b5230e05028ccc6ff0dee1d4416e81928fbb118c3a980350b36132c2cb80610fba0f241e78aad23860f4420a4aad8ea61d4404884568fbb118c3a980350b36132c2cb8061081e105c20f860f0fb92aae555869f155942ee2298699182939866f5924f1b71114e8da8c12803f2f8434f8bde8023007c3a9801101ba114c94c4e4b86b638e632b8b4088a7007c00880dd01ae392c04580df1aa61fec1c780d5006a1d4c3a88e611caa114c71c4e5580da0bd40694e4b8ea6430c6bf4e398ea61bfc37b875111ca18b48618deb1be6377c32b83b29aa71d4c8618de28ff71d4c8618de106ae35fa328ce2b06ae3642308c7cb0fde))) (q (ReplayFast.packedGroup 6 0x1ef43e58e33010e08b48e1926e81ff1d4406882ab01fd14ce3c080110ea6376c6e98dc70a66077403890c31b8514ce04480111b96037c6c0865080f3004401a875308d601e46c7806d05fa374404691610356034c08285329b1f10fc235807914ba451c699919d1c6238446ab8d8ba50636da299c7611b15064e29b8533217101e623580350ec21d4c03c808d22c206ac010810503260bf40698d8b81e603a40ea419388d601e48a38d57087e34cc8ce819305f6207c7198d899c264a0c6dc4d57802200d43a986f70e02079c0ee80711b56166c2cb85af09cd34ce01a80dd01be4654914481f879e116c044919d0ea6023401a81ab01ee451c03080b50f561eb43d788971132221c3c987830f821f8c40f8d331aa736bc8e981409a671d4c04680350356041407b914700c208b400980391b3e364c140835b2291207e3a9808d006a06ac0828e1d1b3a471470346958b3634cc2cb407988d600443a88dd300f20bf4361831b8c3e376203cc3cf08b610fc0088dcb01be00d43a98dc705020c6c2cb80790b56375203cc753006a166c2658061083e103c40f88970f2601e218dc0111b8e0a040c982fb1b9208b422d808905c6037c030875100e202d447e87ab0f5e181c44b88870d721fe43f186c50fca0c6a0c9c6ff0dee1d440c9447385d20b8c70e443f833200d43a98751087e1a5493982f508e6472c4044695887e004401a87530ea21a546a9809108ae374401781aa9aa71a540cc8df9087e0044928803514ba11cc1798e571bee451c7118db103ce209e3a9808d006a06ac07b914700224944030808908be195c7038db106b604fc3e188750f6202d406e80d71bc245d46c247cb802201c43a9808d006a06ac07b914700c238ac7338b9f010e4abc3e188750f621f2c05a4695887e1d4c3a891cb087e1d4c01a86950b36132c2cb81991bf21bdc3808827228e34ce28984e6904f1e0400880611bb6371c6e988090c1e0f3c93884171b8a209c114827f10a61f9c1324695833210fc00880350ea61d44699809108ae00bc89786949a6706646fc843f0022494401a87810d3a11cc17987bd010e48e45fac753011a00d40d580f7228e00440388dc1229a386c1ad91d70f97037406b87ca88e71d843a9847290130044881443f887e0344065819924e62fd48a38753018a00d40d5802d04ea03dc8b081ad0e061bfc37b8623246a0d541b58809017e034400892510dce433c19883b11a66354c32b8e609aa737049278df29a6736c49278de097eb004492880351bb62024900443f802211a406880c524a200d43a9875117ea10fc6e881ab005a0aac7108657101239425fac0d1006a20240088071033237e406880c524a200d43a9875117ea451c0d5802d01ee0aac07f80dd01ae1ef43e586571bd645d46c54bf588b20344062801124a21d446ed8dc71ba64804044927106ae0aac6e28d7d044e035c6ff40ff88b20044928806101fe021c05a87af110e1f045cf86571c261f746dc4b9f80c237043ee8e1a81ff116406880c500c203fc7038db101120d6c05a918723cd29760088dd0905f079c6e08db90ff7195c6d847dd86b604fa3e5cdf322ea36423cbce2b0c1e381a34ec0110d2b376c328c76f1bad183617482ed1c0d11ce04691610356008408280d301ce03c40ea43a9881e0e968b48792833311ac8d240ff802200d43a987511ba6388c8cb81aa80e3079c0f58dbd228e375a008c0ff01be03740cc83a9006a004407f860d05ea20241d280d50ea61d441c78c03121a39542349239006a004407f819901aa18343a9890d1caa11a406e8df31cce296423480ff00221d4c0388bc7173e11cc4c0460d8ea600441d2838f03321bfc37b862d180229640cc875300221d44601869f1c3603fc06e8df30e061bdc1308e47167210560b18370874b03fc06f819901ba0e941d4cd530d290e9607f80d7033203743fd91ed01fe035c91d80dd0ff60664328801103321d4c37f86f70ea218b452e860f1a661a4c3b7860d1bf9066607f80df08d64694718846b234a03fc06f803503320e3c07f80df01ba378c6a980110ea638bc5cf81631c2a2fd21d0c3b5176503fe07f80110ea60e3c5ec424d8ffe380a07fc24d01fd0c561da8e02836f1d4c3ae8e2b1cce023c91e90c31c360f146f98281076a299207fc1b701fd098e8c98e3a849b03fc0cd8e2108c238047328e2683371e3494041999c3a0bec3cb40ff874a0044042806103c60b8c05a87ad11321f2c3f7831501fe093434b82e303c602143a98751071e300c486819b0332003407d81ad052a0ab415982af239e37dc131424d81fe0c540f1808500c20e94126927305c602d43d7888710461eb444c882f0fde1f2c00880350ea61d441c78c03121a066c0cc800f001a03ec0d68295055a0acc15783a104c61dbc34f8d57082e132c2cd42639b4e3644702805904c50e863a98011071e243404280bf08d2119c6ab8e4d0ede02846d380591c0903fe12692731c3e38841d0824d24e60c540f1808500c20e9407f82e3016a1eb444c87cb0022063401a87530eba0ea43ff8e03078a430c0b1869c875349cc042875306aa0d7c3de8db10b3603f494a43a1849a49cc18a8e2b03c6021403083a505c602d43d68899105e11a46c4431583c6021403083a5049a0b8c05a87ad11321fbc3e5831505fa01b40088085006a) (q (ReplayFast.packedGroup 6 0xea61d983a9036e47421d9c753167e2e4c0c889c6875300146b68d591ac2183c0d889c680f31bdc37f862d00f20ea40db83b31c31194637b86ff0c5a00146bb81b71cd110fe38186f700220dc403880cf11ca1bfc31680bb018e18240fc81b70d3a08a4108824c80231bdc03880cf11ca1c0c3ae81ef03ee18240b383690786004412641019c26397c8e1843f06e236e41ad8b3f174e0e3c1d186931c462d440808ba8887f07dc91b43b386b60ecc1c78db087531d441d48263871e38e203cc0051ace0e3c21f407180e206646ed8dc70e061bfc37b862d1ba2183c03c83710ca236a2038c0710ea2023c17982ab00461834131465186b62db2131c1990ffa01c43a8808f05e60aac01181990ca203b437b86ff0c5a06dc380807909d61c0c1b8801b0d3a08a403f90ad0756098a34ec6f70dfe18b470c87010dee13ac3a9869d17262e0c8e8914d1cad1a763a885390a7614d47338d5523a22e9c59f86550c9e1a561c683890ed642e2328c60d0c1101e60388751011e0bcc155802300f2183607a846901a501e60cc80710ea2023c17982ab00f218260028d770b0f1dbc6b94457a2f21e8a03cc02d00461c0c37b870102ce0da403c815680ef46ec04c407180ee01c40f1910280e3078c6cc807087a3214c3e28144845314e46d0835b1c2d01de37b81990dfe18b41e891030e0601dc1b8838f0452384c6dc8e5f23860d6c59f422987a206648818077045211a43a986f70e021a52229c9b9074e27221d9c75106b636dc6e08533076510fe00287511aca35747258d768453063c034822887a3066488187030dee01dc1b88e231c0e36c41ad83a99c56353c3a986ff0dee1d44710862d0f2e2cfc5c98ba7071a0e2429d85350ed60e7e32a864f2171064e3b683870716064a131c7531672260470b835b1b79063e38186f706e200143a98d651aba42fc89e407780ee06648818263031e1bdc37f862d00d61d4c1c7839f1c26394472f860f0ede114c4888e5b1152166c5dc83a702a22cfa1cfc38f0dee1bfc31680ed00d61d440db8e690cae30448e88e1884530e3c11486570ede1822114c6f70dfe18b40768e67036e08a2134c6572175098e0cc806b00ee063c23480bf0dfe1bdc31681b70ffa08a4733838f0cae1822114c76f1cd106de37384350c8a44cc03f418f800a1bfc37b87511aca35bc6bb838f0cae18b41d98d6c81ff059c71f407982d2138203bc0051ace058471181991c56117c7038065000a359c076860d23061d846f0807700f202d406c8d850116012c8d880a280f338ac22f8e0700ca1d4c3d7888710461ef42cd8e2109960f3c3cb841680ef38ac3b784691c4d00d671e80118a7238fa002c43f00221d4c3a880790122001493984730b0e00d47128070806b1d443a98091002200d403b8e571ba206ac017845708da319a03bc7510ea6024401a807701fe004401a80610ea6372c6d491831bb6037c23180b50f5e221c41181b7155a0f241e98dcf083a103c26584d30b36375a03bc01100c2451c6e591831bb6037c23180b50f56225c3c981b7155a0f4c53740058ea601e421f8011006a018400280ad016601c4236859b155a355c26583c907a6451c26e8dcf1b9637446e3818f007a0a041d48076800b10fc8ce8011000a38c46e88e1101be451c6c54005887e01e43a88753012200d400280ff835600bc2338456800b467407f801100c2376c6e58dc7237e118c06f8281036e2ab41e98dcf083a4a7c002800904c906de236869c81ff1d44008803500c211bc3c68aad005e0f4c8978dcf1b9637446e38dc9007a107406f828100ee1e4c44b87df2346181c35c86d31bb101e607f8e5100f206dc07f801124a249cc72b86571c4106de07f8a5d228e06dc0f38db6836f10fc03c80ff1bf229746999147036e362471841b780f237e421f80ff14ba0044928839f051608a4131845d08be10f40db4229a40e0ab40448753011a00d40d580f722c206b4699914700c202d43d587af112e221c3cf87930f822e7c1e88229259602546c18073059244ea114c08900c202d43d788870fc61eac44b87f90f3e0ab4008925105020c5c34888fd04d2000c114835b013236b41648d7a87a301846d987dd1c110e7e4138e5681ff01e421f801124a203fc9398809228e34cc41788090ea6023401a81ab020a31543c08061073e19447118da3010e00e405a87ab112e1e4c03a83d1218119463a9808d006a06ac07b914718aa00449288061011214cc05a87af110e1f04234926d0b35182e1da8202873f20243a9808d006a06ac07b91470f0200449288061073e022405a87af110e1f04299860b0cae45340a0460b80c2182c71345338ff637021cfc0611c4636e472d808709a646a2133ce331c3a195c71d40ff80f210fc0088df90a66451c07f807108d2355a07fc43f00f237e42998753011a00d40d580f7005a1bdc8a38d330e0203fc34a80791bf210fc299808d228e34cc3a98035035600b407b80ff0f0201841cf80b50f5e221c3e08d5300f210fc6fc8533228e0e7c3a9808d006a06ac07b8d330f0219443e59207055a099a1cfc7010dee13ac37f862d0112397c6dc8e5b2386134c4ba426785021bdc37f862d00c22fd48a291430c1e46d41cf82668f9738cc9108db31c2a02248eb46518a6602348a38d330ea600d40d5802d01ee03fc3c08061103e) (ReplayFast.packedGroup 6 0x386c8ec84690b2e066c3ed88750f62469c05a41ff81c20ed40f180850ea601940ff845f016a1eac44b87d508d2066c2cb41ff80ca03841da81e3010a1d4c234859703361f6c43a87b1016a116c72b419b8b3a082207fc75d00220f14038860903fe066c07f8e1683ff1d741e287030dee1db46f7419b8eba0f1438186f703360c540f1808501c201948ce845f016a1ebc44388230eba0f1407f83b50a6a14ec6aa845f00ca1bfc37b87510c5a394c1e7860f082e2ee4632871d071a0e241cf419b8e061bdc73385390629063e3ae83c5000a1d4c6b480ff1c6e11a42cb859b0a261bdc38084e7000a35a40b38e2e8203023c3af875122da0a9a07fc7030dee1db2038c07101fd01e622b8d6e80e31d7c008875100e2023c17d82a7055608dc16d807901ca089c011919d0e061bfc37b80cf03de1b0c35f83710c0e04043ee81f103de00146b290bf1ae6478c6ae80650ffe099407e835b042903fe3af80110ea201c404782fb054e0aac11b82db00f2039401191fa80f300443a88071011e0bec1558237044e008c00d86ff0dee01e405d80cf0d861afc08080ff000a35946b091c923c601941da92848203008c00d80050dfe1bdc6b480ff887e18a203cc75f0ea2023c17d82a7055608dc16d8023055a0a2c0cd919d03c6021407f8079000a35946b091c923c601941da914481ff00146b4807981c647ea038c1e300221c0c37b875103fe033406786c30c0e01c47098e2300f207bc0f883711b72040472d4079800a35bc3a880cf019a1afc36180bb018e1d741e28deb052a1a7472e40718ea207fc06780cd0d7e1b0c05d80c70dfe1bdc03881ef03e201e407f87dd031d03fe05d80c7000a359c34e8e2880f300441038079031d01c63a881ff019e033435f86c30176031c00887030dfe1bdc3ae83c501fe07dc1b8807107420e3c3de87dd8d3a18a23dec0051aca35a46b08d5d076a0d6c597469d809610fa1d0c0cf0ea2033435f86d31c5101c638186f703fe03fc0fb807081ff1d7400883c5074203fc70b85390d3910fe31b807e83ff004400281ff1ade10fc22bc1791c7910fe711838f000a35bc0348e330ea61d741e28deb076a0a54071804b061611c42cb807f0dfe1bdc3a8843508f2115a185c75317661d843ae8e5b0b0a15f45d8921317690a567118e330ebe44da0ffc01103fe0a54185843f0ea6430c29c876b82f238fa187c75d02f20f02185c75321860044002818f217e058c1e842958ea6430c103ce270a720f4400281791acd07fe2358011233a078c04287530eba1d441e281ff1c0e38246ef838f076a038447d8bbb176610f429c80b51c2e1eac2cb88970b3a48220ffc75d00220f14235919d010a1d4c03280ff0b2e166c2ce84cb0ed603a4103838f045a07fc3ee87cb0fce1ef45d6830b061e0a543f888870fc61f923f3c45b1bd11ef6116838f00ca078c04280b50d8e1eb43de8daa8fbb00146b087cb876a2eb20ffc01100ca03fc8ce875d078a11ac3a9859b0b2e16743b58207071e03a426580051ad2378c3ee87cb175a07fc717928f02ce36ca3efc2d501491f7622d8e308f9700146b4822d071e01940f18085016a1b1c3d68db30f7b22643f782950f4f0ab48d942078ea611ac2cb859d0b361d741e2919d1c3a37841da80e10f4e081c5d647a78e061bdc126815106e1081e0f180850322081c3ed88750f624a0405a476b899601940f180850ec21d7c3a882d703a20a3c1c7822d0f7a1dac3d38d7f0566036c56b8295087a47823d3c7a7071e1dac3b081d10ea20ed4070914117762724159843d1af21b1c0ad8d7a8f4f00146b087a71ab11ef61c784cb0ea61d446f18d8701b206c44eb89d1139210f41d386c7137205446d9428f83c602143a987511c3a36146f081b101b60ed410389eb13c61f6c21e922e84531ec405a40ff80ca1d7400883c5233a078c042875107421944147838f0f2e1a7429c8def076a03845dd843d016a1ec443a880b231e03fc114469d8eba0f1438186f70d391e5e38186f71c6e1db629c869d87a21a74126428f81261d741e287030dee38746f0828f062b0c541e8869d82ce0dc2328c7610ebe0b5c0e88651071e1a743b585391bde1e9c6c6476b8ea62ecc56783b5056635fa34ec7531bc6361c71b81b10a722742328c7531c3a36146f08e2703620ed429c89e2874300143a98d671ad2358485f838f0741115e31486b887670acc56440798ebe0b5c03c838f0766363429c843f82f20f4638186f70eba0da41e0824c87671d4c5648bd9056614e471b40798ea61c0c37b8e270a722f641d5817906d22d9a038c37100f100463a88071018203340eb80111ba6371c044806505da36948818ddb24e20d5c153845f1b8a35f4156804100ee03643b791f68753195c94641b7a48a2922080c35b01fa0bb40328753071e08b459c826b0b0a0f443f340798ec20744080838f166606dc1ad8ddf00f2360a0dbcdab00f235ea080cde11c0e36146d881b106b626fa03cc1b11395004637b8071019e239437f862d019a03043818751020201c406788e50dee1bfc31691a7010a02ec06680c701821d84381875100220dc421f81f10ca201e4145927106ae0a9c15581d1055a089c1d481b71c2236bc6ef923b1bea0f3c07e81b1008203640098457012906de002835b1aba06dc6df43a9800a0ea46b281b71c31))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc0cc8c550156066c0b0817906d6391c13180791c79098e0088071033249cc62a80ab033609a43af826305b2012c078808b0432028a131c0f105ea01b438186f7065e0cac18583b90036098c91a419b871e49cc8c180051ade35b41e780051aee195c22f80f105ea066c19582ad05321fd44298831088509a60bc826886170ee407882f500da1c0c37b816106d6084491a8279005210fc92b8e54852b07bc069426980da1c0c37b922704c705841b54207800a050c6ba419b800a0ee46b5414385ea1d4430f916a81570044038800524e6359c0bc8e1e80e31d7403883c5002249cc03680050ebe1d440558d6f1c6637ac7118295076a0e3c02580e317760c2c0a18e5f0d261a7c5de8bb9087e1baa0a1c04b00da1d4417e8471040e1afa055c01100e21d741e280ab0286066c1c7826304d2022c055838f04c603bc939806d0dfe1bdc3af8701218a01fc1ee84350c4617f43ef806d0e061c0411a828f04ee00cc8668149022909a6939865108d249cc3af82d7071e03bc03686ff0dee1d44862807f040e10d431185fd051e09a43af82d71c7637cc8e39140851f08d412e419b8eba0f1493984731c5649cc70e8de1076a1dbc713846901c2117c07781e3230601b43a986f70e02388403380b50f56225c3ea828f0096066c2c8859703ee139c219807e851f117c8c181e31c3a37840708067016a1ebc4438823079e0ed43b78e270ec21d4c3a881d11b0a0a3c0d8859d13d6164434f84cb082d050e00880710eba0f14055927300da1d4417e846b0d7e1b4c0a18e29071e081c131c04d0096467c6bc89ca840f03bc3a986f70e0201fc219847904c5050e3a882fd08d61afc36280ef03c61d741e2927308e6460c03686510126022c06981f9029a093429c878b1bde394c96683b501c2019c3d38318815749cc0028d671ad235841c787ca80e306640088005015635bc438807081570664055801105ea01b43a986ff0dee1c040a180ed00e21b9c3118275003600a403f860d086611e4103407181da0bd4939875d0ebe0cc419783c300e20e3416c4143a4e60bd403680050ea235dc6b3845f0cae0e3c48a86111132208430681f71aba35b422f8005079e050c3738d7482871d4448980050ea6305434c8411082e106426890c70b5635c2055c0ab1cb606640a140ab83c6004417a92732306066462a860901da0e7c1958331055a0f4420a83a901560e847338e270cae0e3c03c829906aa0d7c3f891f91b790e8620a82f500da1bdc3808539049a0d7c0fc83a117fa0e3c23b84eb1301105671f876f1c8d0f4622e845f1ccd0ea69398c5503c6460c3a883a91cce389c32b838f1226478414c43a9a4e631540f182f5230601b429c824d06aa0d7c0fc83a10ede2ff46e091fd0d2d0e8693992ac873f03b417a927300da1bfc37b875d0ebe0f0c038838d05b20cbc373862306f209e21c6c0ed05ea01b437f86f7009601fc1bc84350c4609e2038c06d06f2489a008c01100e203fe6e6800502f2357a008c0711b8e01946e98089002246746e592410eba1d441e28dc303ba0ed4070838d01fe440c6ed808f08be02d43d588970ff20e7c8a292c3055a1a44154822711f903fe6e380ff08b6374207fc0e103ba019404480b50f5e221c41180ff01c2077403280b50f6221d440587ab112e1fe41da875125860c6415683a11b92023c85b43a19bb200146af806924820a4c15983af177a35f413080e30d3a2ee207fc4710ea61d4436286bf0d720334303859b01fe37421c6c01100e2371c8ce8dcb1b8603846e9808903ba01946eb920d016a1eac44b87f9000a357c1cf92c30d8a0e84881808f071a37621d0c0650ea211ac35f86b905f6181c93b439f800a357c077827d1b8a46346ec438d81de01a43af8751086a463403f801b00960b6c154431585f61b0a0ffc06903fd098e2cb82078b2207dc27341ff809e01fa07fc4cb234101c63a980ff218601c20c7cbbd07562d5203cc751071e0ea2038c0ff00e2001403c407180e203fc0088005031e1dac6b9418f8e061bdc29c83d1082a0932080c0050b0d01c63ae8011078203fc03881790c1103fe0388011233a078c04287030dee1d743a883c5031e030406680ff1c2638cc72f8deb00ca0ed407081431cb607dc1b88db9241e0d6c597838f0d4a1a4c7118dfb063103fe0c780cd01821d7400883c500e21c0c37b875101fe07dc1b881ff054e040416482631bbe35346f18df31b5637741ad827d248a081a131c2ad0e061bdc1b8824d233a078c0428263076a0384907843d062a0e7c6d7806307190e7e9078065071b1a4c18c43159c363814032827d2289098e38186f706e238246a88e3b2442081c10ac3a31665081e12685350a76081c90741ff8e061bdc1b8875d078a46743a881ff042a377c6f08df31b560d6c1314215849a14d429d81e3010a0ed4070920f087a14cc03180b50f6221d440582150cae19543278d4f1c0e0d6c3638b2f0e3a37c210ac1e31c3638ac1ad918e83ff1d441339275251903fe3ae8011078a001407f87971ad1063e0088071233a078c0428753031e384c7198e5f1bd601941da80e10286396c234859703361f6c43a87b123d602d20c7c01100e21d4c0c780ff03fe379423485970b3600146b085130dee1c040b384e6840f19543278695165d07fe8ce81e3010a1d4c1da80e103fe) (ReplayFast.packedGroup 6 0xf0405540b5802200d403887030dee451c1b5875d078202ac05a927308e502d6008803500e2050c0cd8069031a1c0c37b914706d623dc3ae83c1011a1d843a9875f049a10f40559273016a44bc0d480cd017607d4139823505aa02940ea81750332081c6f240b5833601a48a386ff0dee00b4082827304ee061405e82fd00fe10dc3114071806a0044002807102f235bc04481ed22c206fc0d69175228e00143a98d691aba47946ac8d5b05c6018c0f3803f032602543d088990f5a02d422e90c31ae5064e00282ad0566481c6b3407180e201b43ae8035078a00448a380050ec21bdc38081931ade38cc6f58db902e603841da817f1cb2069c0fa8e5b0b861394267859f1891069e72c91471b72368c07c80051ade018c0cd8deb23e21d848b081ad03aa080c07187d900fe221c3e081410996133c9268e5a832700d4038927308e601b43ae83c50022064c0cd817302fe066403181e7034e033405d81f500fe106413382071b2e37b46f780f9099e098a103c6f7228e1c04272875d0ec2170c0f3821501c20ed4103426788ba4b32103c063011202343a98207035206b48b142159c6a38dc267859f18920e8c5fb420780c60224036802d01ee09cc13a83550c0e04fc3e188750f62209405a80e1233638da0d3c011006a1d741e2927308e6064c0cc81e700c6066c036808d0ec21d4c8b081ab03aa03dc071807f0832081c0d3821504c705043e18875104a43146f38de9079a103a10acded0996133c9268dee840f01b422c80d305fa1e020d3c01122c206b401a875d078a49cc23981930332079c0318089034e03841da9162834f01b4008819b0ec245840ea80e300fe023401a9273228e1bdc3808e35034e099c9118e3709ce49320d3c06d05fa47ea0ccc089006a49cc2398011228e06640d3845b1b6d06660338db6832702248a380051ad247246ae8d6100c6079c1da81931ab603e40cc81f51ae6117405a87ab0f5e225c44387d50f82082409f814106aa15ec1264199800a451c6ae806301121d4c8b081ad04061f643ed888710ea1f043d88141016a132c22c845d0b3635ca0c9c0051ace35a46a587530ebe480c0828d5905ae44bc159921115ca07d456286530cb2064c6b940718022451c38186f706e21d7401a83c5000a1d8438080711ade384c7198deb1b72066c0b9835b076a368c0bf84c31cb22d2425690c51c9101c600891470e061bdc1b8875d006a0f14126919d031a23dc0388089087a06640bf81a703ce085405d80d5040e02d210ac011006a451c38186f706e21d741e2819902fe066c03487610dfe1d7c3a8807f086a18a410a80cd019e07d436185c30dd6121a10ac19902fe09340c688f7087a451c038919d0112069c0f38207016a01e41ad91d51c11081e8a38071011a1d4c8b081ab035a03dc0f387ab0f5e225c44387d50f8204fc1ad8e091bbe475430541a7a28e36ac6d981dd01c20ed405a87ab112e1f5410482031b76167c0d68dbd03ea45820ccc24d031a23dc21e8089233a451c03880051aca35a48e48d5d1ac20d6c0f383b5016a29243d791e3110e1f048fa810181f204fa01ac03505ea01b40089147011a1d4c38186f7020207b407881ab005a48d41b583b9240a4982080c03524e601b40089147031a1c0c37b875d0ebe06641e1836b034e23dc913923505b2040400d920301ce01fc2198184833300d417a806d0022063437f86f706ea23dc91a8279003600b489780bb020201fc0cc84350c45040601a9273000a35bc6b382070cae35da01ac011006a451c38186f706e207b48b081bf228e1c0c080834c828700146b54101877205e40028d651aba0d6c03c40ff9c3e195c72340358022451c38186f706e200d404687610ea61d44080835705e603fa080c011228e1c0c37b837103321d740a183c3020108360828032833701340cd4101831a23dc8a381011c79050e01a870302e6050c1a8419b811a1d843a99232828700d40bf817301da063447b91470ea61bfc37b8701009e43448c6862509ce0dfc0a184790b2204047098e5f1b72470c7288e5b06b6134c5c341018a66040403c41438ec20cc419980cd059a07548b0410186b6381c32b8e1a81ff0aac01681a903aa48b40b980ab9b6a01e41ad8e0c80f308545a3407180c601946d74035831a23dc04680050ea235bc0cc8d770cae359c17982ab005a44bc0fa85868023004493980351ba6440c6e8845b079e01c407f92732306370c0ee8dd100ce37241748dcb01c202d43d788870f82208c3d588970faa0ed417e80051abe01b438186f7015608d403c827304ea0dac303820902d2104420b84f51ba902ae6e58dd100ce0bf49398dc923063714157831b23e501e66e8806705fa00146af806d046a09cc0b9816706aa47ba038c035002249cc88181431bb100d603880ab00f205e40b087030dee0dac12691ff006901e603880ab00f20c3a055c0ab071e01e4038801124e600143a9875f1ad204040cd820d14b22ecc1838acf1ad60b5411a8262841b001486d419b80221d741e082630036066a080c0050ea635dc8618100833749cc0cd80e5011600146b4806d0ea61d7c17e8263046a358c16a82af01422b3c10690e5217d098e0028d6d05fa01b43a986f70e0209cc1af91ff1aba42fc6b984eb0f65066e0028d690ebe0b5c1d98d5880f301c400892730e06)) (q (ReplayFast.packedGroup 6 0x1ddc6c34d8f89821c142fe4d8d892e13026c5c51d1aed362634187689b0f0e041e144038ee61da21fcc3f9003a100a6c2c6510d9b1e3c3664d8380ae36061e983fa97fb18ec5fe4d7f8e0e180a6bec75f0cb135ee3ba87689af315f42af85a29aef15b424b84c29aeb222c91245438b0a150a6acc6771ab135ce24b84c69ae3095c1a84d6f8c7a17f26b6c37f06a535ae12b85fe9ad3054439884ea9acf1cc41b54d6587e213226b1c7050bfe17f402e83d507f5358624a84c29abf0ce41a74d5d8e6205441b54d5b911a1ce26acc6930cbd355e3bc87689aab17541e8421f8efa087c1e14d5390b216826a8c3f121f115062be8540962b2c5442d4d4f8ebe224c39b4839907212c26a6c77b0ed11bbe42c885b106e223425886ef0e6d352e2ec85d7006534ce24b843c843b022404386770cbd083e10e820f01a5319e1248c5582720d425fec5d50bfd2fd690d8736975314842aa4ba7846e0a925cfc88d10e52d560fd83c2962b223439b4aef88d211fc06942658efa1da2004d1af00120992537c08908be1e0a308c6150eb6184240fc203103e025252ec05701452146079885093db06e404a49818bb60f421d7c2e3076a48640c983ae80ef036c021807692eb15cc0ea4915807a107420883a500e9244e4889041084240ea488c41d083e40f247ec1f30216068a47dc5db0d7d23de04a881f0409239608881a2915743848798224914f079c1ad813e914b17e41fe8401085615b426148a3893a15ac2c5843c914304140f681bf0345227e12e833b069920663428818913b068c8af81130879226e2dd8768842b178c10a48998116074a44bc5750ed1223e0e480a28fcb014c3f2488787ae0fea442c3bd0ed10b4616880a491030eec3b4483381ce20ca43fc339069521d607a920490e301d4437d26b012d21b6372876890d7014c0524869a2fe4592433c5d50bf9219617b832a90bf0bdc36a832e852b01ac14a485d8096028a374c6e709091b8637486e10ed12156068848290a703c424184850dc24322428c5b3044920ce02a8832908f0054051429b871e0ba401a87ed107e003414d484580a6028a41fc38f03c6065241dc2cf08e61c1c1a64833859a0292418c6c10d7e20be2ed8472905b0f2c207482b8d5a034a413c10302ad208e1028097103f47043eb481d87ae0ffa40cc5d508e5205e2ed8628902b1a0c23947f3806a065a08cc7f30231203e07d8118901b03bc86c480b806e01ca009c14121d6004a404c7ff01ca12123ffc6e30dba1da23fec2d30ed11fee07481cb01451fe601883fc8fef08e412e47f582821fce8bf87b68fdf1e0c8b247e7895a046a3f2c1c701ca028a3f1c68705a91f7e33e86548fbb015405247db81ca02923e9c0e901490f5e1eb83d50e151f2e02a82d301491f260d680a28f871dcc3a747c18cb21dac2d0436f81e6120a1b3c3670dfa0dba3dec7f325560eba03bc08300ed1eee09790cc8f67021c933410183b60402350c1db0d411ec604192428bd7001485f407380c201ca03ac06100e9110e38785ea832b02140ca40998106026204dc08301350a5e0438296832f02140cb441380ce104a208c067082102560418094882f0224221440f80ce103a135c067082d0196032826a84cb0194132414580c605120a0c063028104fe031813e8883022422040978106025a25ac711096912ce38884b289631c44258429b810e0a6a222c08908891ce638687388e7b1c3439e44af8e2212ba3d7caef13d91eb61cc909c8bdb1c3c2f645e78e1e179a2f4c70f0bd11eae447886a8f4f223c41f47a1911e219232ac89f0ca91e5e44f87f68f17227c3e94609910e18223c3c88710891e1644387ba8f07225c8774781912e20b23b6c81710291dae42f885c8ebf217c41d475b90fe21b237ac87f10551b1e43f88668c1b22ac30646a5915621ba34ec8ab10d11a5e40788548d2b203c40e467390ea2142338c875108d19be43a87da8b0f22642c3466d91322062335c8a70eb51966452875a8cab22743ad465391361d6a328c8a30eb5193e450875a8c23221437a460d91021bd2009c787002518263c280128b0f1e0c009455b871e078c17483ae8ab3018c8bb424d83b209322abc06d246915563b990fe889f024422740a9811602a2052c08b014909ce036827288a302442284455812211522a9c7510cd909ee036827a84ef01b413b427580da09d213cc06d04f10aae04782aa8547023c15142a5811e0a92153c08f054d14d604790b48553023c15445338ea61552239c7510ce1115e3a98556887f1d4c2ac443d8ea6154a0abc06b02ad028e04580a28143022c05040a78116029a21bc7510cdd10563a8867287a31d44335407f80d201fa0d2c08d0349068e04681a2835302340d443b38ea6156a1d4c43b00210e863939100873f013c868438d81de46321abc06d21450c6e0028d72861f00146b7430b800a35b214cc0051ac909a60028d5c84cf00146ad4263800a3562126c08501f606bc0ca42158bc200ca103c03901be49e48e241ab81be47120d3c5b321c5066e2de848883331a1c16b419390a6203207fc765078102d62bf8b148157056c1a64071901e20ca01ac8970f9100460388e3d0022451c03880b503da063438186f706d623dc01a92730ea602340d58021005a09cc17e80fe806b004438186f7228e01c41b5875d006a) (q (ReplayFast.packedGroup 6 0x466c4bb8e7902fa3a1426885b312d525de0348e8700d607ec0c185ab00d225dc743400b80d601a473b81db019602e4244806d1cf63a0c02f86e71cb239f47458dd501c2118c307800704d6002c0078dbc800f20948d590eb235e001c0a0519b8b3a3e428ccc5c90cf217a28cbc5d30bfd465638286f909cd3b267648ebca327192c32485d30c05464606480b90dbe192c346832ea31f1ffc244462b8ffe18aa8c6c5c70bcd18ae06580b90911189e31586f90c4d461e13f88caa30b41b420f9062a307416420e90629f23106447a4ef99df23e440d98efc9df306e40d78ef8a3031e4c8bf88a6a2f31c4c3b851778a9e165a8bac025002a1a241fe516d819600948b0516b879e11026f9c1e11be54596012801507f5458e2b68768a2c31a0c228515385de0b8476b86d51d81443e88784b4a29f1a242fe4e5f8d02397a80bc325078d25de06580c70b3124964bb863512490dee395837b1dfd3f4e34687689eeb123c2574ec786220eda48ac3cb1229262e491831112ed258e03680691d7223ee7e982831fed23c613e827f1d8d15561c188f100d223ec76988f111f601ac274806d20d641847ba9005083e134449585550e4e1cac492c97311de09844674555a0d641840358f7509a213a4064874b0e9a15543bb8977124621d44678311206923ee06580c700d616642cb8729093a139a47ac0cb0172120a478c52d0a3223c43a280cb018e01b42cc900511e223d406380cb0b321d1472c90610c1e41ca47ac8f10e8a032c063852d0a4a14642cc80cb0172009400a84890c6a18ec497896313160ffc1f1905691e30e0c28c85250a5a13b48a488fb124a23c447a492591f6031c06585190b32149429684ed20c24534492914f0e46102480b514f874e2462492c3a7124923ee06580c900da1c9c3a486290c561dcc47d514d9dfe1bf43bb83c302e2444280bc0c701961664036896b12e625542b285a110ae42a43b8860f202d4526036806b06cd3b2613e8ec8a28f15d41fd51458ade1da27edc28104fe3f6a8a1c68d04ae35fc1a551238d1a1812478c8e711e223bc89188eca283174c31451238aca123c89185a1107a215a72cc0cb0172396289ec0cb004a1524227513b8e0a1c241234fb38222041c0e74dcb8796106c20747d19f720a047d947b3817e02f4361454d87a6113a0cac54d2259003611f827280070e3c1598003032a00040068dca80071f443e7928b0f4a1ecc00180949b970b7c6e5513787b61c2a899c0b9016e0f4c02d8032a22f0b9c03251038386364a880c0e300fd43fe082912ca1f301ac0348223030543be398870aa1cb12641fe50e38b92179a86dc375224121ae3b381d110d6073a732c5d31cc936062ff85fd00ba360286cc5d5053a154a868c73109c1433619e812706a1431e2af857d0a79431634885cd0cb5430e1f683f500650b0e340839904960c1c16150bf8a3e35da85dc057015120be048808f105d42e61e090b786021b2a82dd05b1dae107483250b59d6a3ff420e8ffea15b14b432250a38d3e185284ecff12002195c804487b8f4221ea81ec261200d3cee3938eff8eee1d22734c7770a4a1d2a733d0231e360acc81b4e658c6617f2731c77b078139862ff87070695397e12585ec9cbb0244046856f08ad384e1bf87771c25396e39387489cb31b4c2444e578e120d32729cdc30b4539462888e069c9f1c5c2798bf49c9b222c39c4e4b84460f1a724c77d06fe368a259c6f106a6045c2594e478d121da220ac473082a1a0c3604e3f8d561baa71ec65511161cf2272c51709c938ee2b1893a9c37022c047868d1c3538e628d84c09c6f022c04783251c4138d6045808d0aea04e40e94e338e321ce2718c5710a12358270ac0c5018202440468e150b32115a715c70d2461250e048808f0cf61a044a14e29892212c232fc2930cbd389e048808d0ada125c21f4e258692074a711c63b0e8d388634582d69c3f194436385e69c3b0b5c06180b70661386e12b82d8906320c421b4943929620644a149058e0e0d42475c905075623aa70cc39f078d385e2be853e9c2b0244046849d087d1ec601b807524d61ec2709c21907853846045808d0ae6086c0e84e09825607323c8c7910961381e394874a9c0b030c05b832e9c071e3c32848399072193a6becd7d095d38063868bf49bff06cc77f4dfd85f208f413a4dfb85ea37da6fcc0570149090e12182450e1537de11a82748b5f16bc2cc4df581ea121a6f9c0fd1b7937c6044845d0f0537be07382c7014937b60788deb83e2034a6f4c2f3058a379e11b82a29bcb19f46d74de38b9242ca6f0c5ed1bbf42c439c494180d613a2493c92707c625026eecb9f0cb93766365878f1121375e90e853e9bab0b841728f3a9b9f14e42204dcb8566372a6e6c2b300ed372e04a924924bd371693580949b871dac32c4dc18b66120a3f3c0470fcd1ee621084ad00ea1ee408d4dbf822244b26dec063235136ee2ee872f0e1536e60f9810b02ad0cce17a832e865b0ccc05e832c9b6f1d646d6857f106a36d685487709b6714ac8794db18afe2d543ac84ef222d36be2e385e89b5b123c27784b09b57185434e88609b53171c8a94da78ed622ca6d2c3832429368e11183c29b431ddc3b44d9f8ae21da26cec57109813666395863b0ee61d226cbc49d0a65364e08281a29b231bf48884d8783f6) (ReplayFast.packedGroup 6 0x3a0a005c419001601a479a400b80d601a40be81771cee39e4269800a8ff7032c14c80b9083212240008e81046201b4035806900be00540a18e7f1d9a3ad47488ecb08c23b540f484d307963964373905b1d82183c13588291c5239b43fd87fe8bd71b443b44299800205bc1188069053226142f5817d1d4d17ae03485bd1d5616ec2f585b708323bb2714c08305c2036c3da4985853200040b780690b7a3a9214cc29900023a040b78231083201a40ef898502863b3476584611daa0f2c2db8e291dae3a247364ed7819602e4034805f010603643da9153090938a60348ecd00d63a44269846101960324414826b0c0e183c7968ed6930b00040b7841900d216dc4c28ee500d20c2c7144e898b76032c05c8f4d090926160b780010b6e3cf420c8069130a3cdc74449278832032c05c84850d1210644934f3d82de08c444d85eb8af2032c063806b00d2009401087010dee1d4c1348aad225e13ac26985eb12d13cd60bb8e889e5b1b4c3604ef1883201ac03482691d3a16dc2dd8eec853300040b7841900da01a475e85b70b7601a403682991ddb3cdc3b4400182de00047c885bb0b6e422a000c00108323bb44c28f371e9d3bb67408419019602e474391829d0b0adc04c46e38b7a23d2000c419046205bc740841d1d0a00040bb86e2800301ac79684d300011b8e3718e85083a3a041188419019602e4036806b1ee23ff424283bb0dce40ba371c16f0832032c05c8513090500062308005019602e4036806b00be3cb479a88f5090a1b8c0f485b70dce3d3479e8ef101060002745c5b70ffd3a1620e8e8102de460c0bb8f4a9d0305bc73ec4191cf7009400a83fb019602e428f8482931705f40ea498582ee05ba4b9c6990c25233e012801509760fea18dc7090dfa13aa0b7c419019602e4012801502de0c6c467897307f615c4241497380d225664ac8ecd084241424acc41f08363b2a467c31b02de10640348f431da2417c776841d20a90c6e0b782310af225047c8856b0ae224dc18d858512b10c6e1188579128205bc2ae8f910ae20c6c1c18937091e12c43af8893129e18ae38b873686370e0c8ce895509fe25e20b7c419019602e4035816f000a18ac20f831b130a3e1218dc41904620c6c0b780050c56107c4678579128225cc1dd904a92e7467c0b748cf819602e40368985202918ae0b780050832032c05c806d0c562614808462b82de001420c80cb017201ac31589851f0118ae18d816f000a106406580b90c56244c8ba8769208a1b8c242462b85c205bc14080df046207a48ad400181be0a0417087831b7a1e4c00080728777134c14088ce84cf133c467416f883201ac034816f02863b34768841b1daa3b2c8ba83bb083218aa0b7cf910462099c2bc859b0ef205bc2e14267863608c42bc8941083201ac03482671cfa3a0c73b8e8509a6106c7448e8122ea3d044b9898b119d25ce034806d1cf63a0c01280150da60ff4745862f12e5249620c80cb017212244b586c50a0225e41be89249e83032c05c8265231d0c6e20c80cb019202e403483a906363d047418e8508363a2474086e710ea45d413284889e830c6c1d4841901923d0420e841f1ea63d1c47a887522ea09927a0c0c900d601a47a08f4f03060ee443a49738c1e25ca18dc3a90832032c05c806b00d20c6c8418ecd1da2106c3708ecb20f61222841c3a90832032c05c806b00d2461437384892106417c210907b20a1420e20c806b00d2107420f905520f745d41ddd0c903110c6e118831b07760ea406480b90dc20cc27a8d07b084242326dac41d083e420218dc579083205bc2e188f4846310641188f911b6a0c6c841841d083e46847a846e9819602e43749080a3433bb42d4907e9ea30c6c8418f911b6a3d4420f841d000a106406580b90ed245d44c29080a10736d484191a12119420e18d84211f2208c46da90830b523d440028419234241ec8d1c76922eb032c05c91750909468618d8f91046236d484185a9233f166c00287fea33b13e42788964a3370c041408962a11700143b45083800a106406580b92116108483c908f1dda26127a8c7790b37106406580b909090c6e7c882311b6a0c6c7a880b90832032c24290830b36106405c80cb090a45d42d85083a10601a48b2cee508363b72841c5a90b361ffa7a8c0b90832032c242859b0b5201a43ff8eea9e9b00543e98f498d161da22cdc0cb018e01ac38086f70ea6139c2cd431b883201a47748ee308363b6c18d8eed804a005425f83fa863701a4776831b083238a606580b9130936d67c8823100d236d42d581771da50ea60658069004a2ab41d4830e924f249c4994dd58ac238a26dacf91046237546da4f37819602e4743c6dd0909375620e85ab1ba936d67c885ab1b6937560bb90609b6b10642db851f000a032c05c9165210626163ff848492ef1cdc6da888891a310648b2423180d208c47a6806b12ee466c1188f4f00d23a0c0368f370832032c05c84890dce234479f4231883208c447a48d185022342118c4190462107420f89851ea23d2401280150a3e0fea4c2c06900d625de2d585b3030508c60348e89233601a47438977130a39fc20c8230930b01ac03485b30a26060a118c4cb00d201b473d806b1cb2002c7458e790c1e05f44c2872d0c5a1c14273422f846208bc306497780d23a1c0358e771cfe)))) (q (q (ReplayFast.packedGroup 6 0x1334005459b8b363e422ddc1b90ff5166e00280450832166c20e85b70b7601ac0348269019602e43b491751d0e3df22cdc0051de104760a087bf22aa0472257c561092212ba2c9c67d0d910a6601f8298861f370c2d342318a62164a002c0051cfa08c2131c6ab0c4d00262a781a4800b001411882670002011420c80cb01720024187826309051016275852e84c705f41318405004a032c55680f90b56147c2cd8927040d166e0ed806d00d23adc7618edb05c2038426984611b79101620c80691d563cdc01280cb155a02e4103848287c3076c0708dbc861f08c40028419019602e424180110b6e16ec28f87690832032c05c8069090a249c3ff8edc84c7032c03480250112098c556830e84c7098c20c80cb01720f82131c0850112020c20c80cb017201a41318e6b1ce244f473a87ff1e6e226c24441ab8ef60f12004c0090461017e06c881e8013106406580b900be166c1d486e0800b0024022841d0462099c0be841900da001473d8fae800b0024022841d000a08c4133817d0832032c06480b9035639f47e287450dce21d48c884890b6e22020d5c2311cfa0024022841d000208c4133817d01f23ed48c081aa80bf16dc2414009808a107400082310832017c20280091f22037407c80c9004a00542ce851f0d420fec0ed80f9114e46243ec8205041206e41d88f1f10ea3c42350c59d03b6037405c80150d42229a202c1db01ba011420e8001000a08c407c841900da23d42d5851f080a1ba40b786e320191ba62ce80dd01720054350d1890fb21f241024405846216ac2ce81db000203e4022806d11a23c1c80681b910d205ba004c1db01ba03e40d5828105c21e4c8ee917f22e21a84204840500111706253870a8463000408b806b00d208c40c143bb837206bc77d42318b823e442d989410462011420e841f083201b4805907f0dd20eec48845c19f2216e42e08419046200148d146978832032c063806b004a005427483fb1aee165a118c0010d2e01142688267022e01b403582311f2216e42d990f91282248c1c1897909fe255426186fb0e120dc41d388ee8f9722349124231822e08c234bc001022e01ac03481830832032c05c8001008a120c07c80c7017201a401080150b3a16cc4a08ee903d21184269816f0f8e086c34b88bf0b1214c40d28ea30366028c73946e3a2ea032c05c8483090a1de4411876884cf1f2c20c80cb0172383c13344d9a0e6419c32b902084cf01a40008117045f01ac0c342078b7616dc3b4416f83d2134c0a04045883205bc371800100d601140348117030d01160b780450002045c20c80cb017201ac0128015040e08bc423880920823dac822848307f60ff42d98e310bf2410c26c82669013211c117816f0002011440480df022e106406580b900da017c44788c72022421c17081ab0f263704429908e918f009400a88bd8b2a35dc1fd488f840e1064012801507fa17e426c88ca90a707a46f8480981be00e4034830b083201b40358f65050201cc7c0879b1002202477a806b00da3d9417080cb0172009400a848507fa1b142fc8317056e3d82404c0cb017200544478808908f05f40b747fb856e025209fc1e9027d08be0b78045045e05f47a8422f82de106406580b91d0e106406580b9090601a418590c8840f01a418584190196214a0b7c045000201b41178fbb1f6205bc7db82070ff60b348c38faa87c30f8424147fb81720054052420780723bf406b82070ff61e8c04a82ad019202e442347fb80d63d6c07c806d0ff63ec2103c0c7004206b445e416f800208bc02280c70042081c0d6816f117b068c77c416f80020114117816f040f01ac7ad80f900da081c7d848b58ade44b2423c37f06551f2e00081170deb01ac0348180845f08bc0ed806b03be3dfc0008069022e3e442d58182845f106406580b9045e120a26cd19b12c6108e13f8fdc845f0004423822f00d20c2c08b841900d6060c1f0c5b71d1108be022800100721f5c8e0811700da01ac034805f12ea1f2c45a818309da147c289852b117a22fc4638711091e1c5c39b889111121bd441e842309b20f8407c87f50b0e08bc78448478b3a011406e82050f97031c0d68021000205bc77c81a50ad606e408b84190f963cdc79147cb80d601a418587690b76060a0b7c1ad0172211a022c0690616000420c806b1d9a3a5407c816f008a3b843e58ea703b605048c487d91f2216dc72c80d9130939662db859d00d201ac74a81db061608140dc89859d1239ba3fac1b901b2025a3e5c069008a05f477045b58e620dc2022c0690832009400a8045095212b41fd8ed8808b01a403584ed022e031c0108e290fea39bc0228ea1034a07040c1404580d2045c71487f51cde02e400a80a300d201ac74a80f903c205043df915522de1fd473784ed022e032c0d6811b032e011c0228ed91d5e153476f85391dc6060c05c87cb00d20c2c06580c703921da42da85968feb01a40358e9501f2396475081e10fea261272cc0c7004244b2714c4ed00d635dc4aa84e90af2162c2aa895b0a0225924c2c03f0366046a411c025002a15c41fd47fba312229a14cc1b9104505be0b780691dc905be2cd800100d23e4418581171d1605bc118c06900d6060a0b7c06900d63a542d985bd1dc6133c770400b89ea13e42aa8986800301a4118816f00020a643fd800b02ee) (q (ReplayFast.packedGroup 6 0x44f6654867b15ed1f6e0e787db03a516d60a885b4a26f1a4c364512f803600c41fd51279946157c6504e17998619ec57d4ddd8922385a690cccd0cf62bf2681cddd0e71223e44786770cf62c42678c309211d339e18482bc99272e8c27d8b60991705642714c419882140460c4c7796f213fc5ae4c7598ee322c63a8cf098ef31dc6908c9298ef339c68184f918ed348627984ff1905324e64984f11a4133c667884f518fd445e23690a09133023444c4217842e07540718182a203034405f832ea1f7157c5b350f985e60a9208dc11b22ae0812850c3d308a13a3e2bd8e8f214141ce839867b0cee2c1287bd0f71a6e19ec59150f78cee19fc59050d999c619ec58350d78cf619dc56050c58aea04b429184c8a16316148bc508f9bb24892845c6990d91421e2bf84f70dd1204629690de876f20441db43db87b617f2841c5c71bca218436390a90d3a224473f8973099a449a839d07319c141fe2b38a00a0f70f4c22a50738cfe2c0a833c55f1985416e27b8501190d3a562be8e94a0832e641d38c58a0431cbc2ef870aa02f16142be8d20a01b30c42af8c2ea017157c4cd49e593c6157c4f24d1b8b0a346a7eed0b10e6d21ce4398f1e9f8b1a242e9862f0bf93ed6396870a9f5f28142b38cd09f57148c2614f939992159c4fe4f919862159c4ee4f7f8ada125c02e8059098d33ce679855f0ac6282a679ccf30ace28227bdd0fb0e79377e33c8ddf21c53dc63408654944315a45104f658ac232fa7b0c2730c5928862b0856514413d6e34f871b0ee13d4612590b29e9f15842b28cbc9e9b1904296874e9e9715fc3b84f498d3a22227a3c5c70e2a42ca7a1c76b1e8315fc2d04e238e521dcc7114d7d8e2235f279ec6350e913cde38a87389e6b01540544f2d87b244da791c4f309fa346a77dc6791df53c7e2e6869f0cb53c4607a832a9dfb33543408b029df719ec57f4ef9891a12c277ac6030bfe18f41fd4ef19de227d42b38ca29de315942b489fa9ddb01540514ee986020b52772c0e901453b86858873c9dbb19e44fe4edb8c6e189a76bc5d30c5e17fa409c20110253b2e23384509d8734f42778d229d6f1cb43114e538afe394a751c3a716ed285e2798a169d3b13cc68e4e9b8b9219e411dc23b0bd13a6604890a50982130c1e9812500653a5e6d385a0962b2c542d1420d8122130426183d304193a562bf8d149d27140427c8d1c926300044984919800224625fac71717e93a4617982aa9d1f212c6a94e8d81de01fa409c8130e6d393639684e09107173438a88831c993a2e1ed83d30bf93a2612282370bfd23ee38a88fb1b551f2e3e588ae9d0f12840194e858e0a1be42704e8183e6042c0d248738e26356c4394e7b8c62174c73d4e7f8e361a643b84e7d9bca1b2c13e86149cf71c9c3114c7589ee140463a4e798922431a73bc4a10e15215e42488569ceb353c25a4e73804603241554de38cf2378a330c5cd0d3e1982738c3a317f539b61d18c0e9cd70f8c87b4e6989f613bc6434e5983da034a6bac6551ae90c3e100830e9ca30de41b3466b8cfa19aa71cc5c91ab138a63898e2a9b0b0c446c24d598e2642ca45bc001116d2e7e5cf8d58925300044944e0f89ea33b26ffc2fb0dd5376e21886269ba708f417c82aa991713ec27e84ef191537460f682249b9319dc33c8d3a97eb13dc5fa400385c6000a452c05d114923de06c88f68b7703842dd429981b20a624b9c71b12e5371e06e82049b6f1c746db43b981e20ee2020c0411d0936d66da8f508b5f07c42d749ed807e27b22a1c4930a8515062af85409b8b15c471c46b983ea1ae2004c1f500111fd601f87f49b871dec80b4dc18d0e43626d6c3851cd136ae33b90c4866703b41994d558aca36b2428c1f110a12ff63448bfc85a303a4168410180c604024b1c77521ad1e3604280891ba637440438dc924e6371c3c68ddb0dfe1bdc4b14d0f8d0a35520cac1f503292c3e3ba8e50930b04ac86d49778096440229ac2f90a6925ae23882fb01a5258e307862d1289237e4b188dd0d0a237a4b1c68d0d0e26324adc23504e5255628584c09283145c274492784961a046d7492585ea09e2491c41f20210ee61dc8224922308d413b48fb973e1cda47ac5d50d0a17fa1b6c70906d923461e58412918f03a405348bf845a445a453c393072e2782440c5611101226e44d88a70cfa3352453cce1113719dc33c8cd6911f2c3c33f8d0e910315a44fc43bb877637fc7c9487b8ae2130a434c67d1bca17a42e48cda90bb1cbc2e986228dc700dc371485390f61b2a0cac1130329211e02584352201208e071885c903f08dc12e4809892e14ca3fdc1f51b251f2638583d70e8b177c01946e98e2625da165c5f900ba0974165820709011b8e06b8dc500e51aee08985512259108e47d828108451ae623691768d431dcc34bc3830e91166e2b982698ef23d22133c6b901a21aea022c5c71bca1a646d5400b85ea09d2002c00512b613dc4aa400589fa13cc4b54001819602e420c84830b360014022800104ce01ac034811703061064005841f00d610747bd917500d209a4864400b80d601a41348117083201b474c8e8f08363a4c74e88c722ea3a5c00588230d2e250474d84cd0d4235ec4bc46a180d601a474c80c7004213fc7148969030614e410d81a51d191a5e035806904d216c2005c697124a) (ReplayFast.packedGroup 6 0x2fa41d18c3ea4cf1cc473b409d813a4902930c4730d5e0a8a928c5ff0e0e175c2ec8351249f048c019524d87462b22924c33b067a00ca903c01f240d49163868e3ca4770cfc91d52438da200443b4524180ae1f4a8ead1d515d917ae24e920c885717ac2155099a1321dbc84b523d88d6120a91dc341006548e62348482813b095c04e4a53874e0eac529523785fa09d2918c5910ade10fc0ce80f188d2166204ec057011603c404e8d8307a64284065923090db21b42ff4b57977e0eac5ab4d198afe3462908c57924190276344809d05aa48442ba923580221b82908c689013a0b5402b83fb0bae1b9c2ff4d6b9ad6209c9084c5d98ba1a7c62d409d81e2015c0458e73013a0344155803124620fea919c3ef246304b490e522d82ca0d9a00fc6e90746007a90ed0cd06a20cec019409d813a1a240088d570905484661d92078dd2451e90383ab228d481e5a9869f16a1451e5dd869f177135ae917814fa44a22241d183a721522d047ad8b3e81e3015c07886890baa343c2a98dc11b060f4c14f814f219a43a22f5c28304fa3ad20a7cd83013a015c045854d244e053a18ac13906a5053e24b857501a63a640ce84bd242214ca078c68901e2053c16a86d50db217fc37f85d7228e1da20a7c68905f60c54155846f00623a2400883fb0da2225a078c6890ea2175407885ff0ade17aa078c68701e217540a7863d1ad544a676a9037219f0a048034bfd8e6212841a0870a829f03c40a7825717f9366e4678770829f1d4434380f10baa053c2ba87690da235aa6b4c575214a00cc09284c2829f1a1c2ea814f1ad5355e2b98d56841713ec5e941f983aa074c105912c829f03c43569207053a175434387510da21b543b481f9029e324a39fc5790f95053e2b9808f0d1e027404f82c912ee072c0e486031dea0f7c01280d306a20ce40c1814f18ea1cfa0fcc68701e21b540fc8c9384ae0b6a467c3a707462cec2be8b388e871cc489441f98ea21a1c07886d10ed215cc27686ad240e0a74047868f0baa027416481c9038a180c1ef88cf01a607e42bc922d130a1d0a0fcc52f029e07e239fc7430e7d317e0958352988335a42974c1f99262e0245ac4fd1669209e4138c29188a13ec62f4827988213fc27e8c1e8e8748a4917473fa45a22d42dfd2230e7a222c41b84af1b3510be27f8bc481e3481c14f829d0baa1a1c3a882570c0617fc07886310c7e1b0405f847106620b6c04f842f21ea15d424d81250ed21d04261442f8c7e25dc06790e907aa0fbc21781cb038e1da43a1873f0e82138490e8827031110be1c1835288573fd47ed8ec081e3433c3439207053a095c2ea85ff0c061d4407885bf0c6610ac3608471085e040c08384e90e6510be903829d0d0e175412b85ff0ea2180c07885bf219e1a1c2ea85ff0c66180c3a8842f029604340878fb38e661c2a2dfc64921ea18742ba849b024a1da438584c30efe16fc7d9521d80b648741fd50cf84ae03c4091834106a110be3438751085610bc0c38183219e086c16d877f03921da2078c12b01e1488e5a483ab175d03c69038257011e0a7414f86870baa180c2ff92230d6a48c4078521d86720f5a45acc590afa317a078c29d011e1a1c3a882db066202e405d80f1243a22d40e6523184ae1a1c2ea85ff240e023c14e829f0c06488c31986b5013a1212917c3a716e548b63e58c3aa4531cf41d3888b074620dc59a84af1671489e0008919074623fa911c6c10c92032c8614107820e04243855221821a1c2a8fcc71323f148763b481d5041e1dfa90cc5751316130a909c1f10b3148460f881cea41f44b40e6520d8ade10f2903c5d50d0e35ac343825705aa1b549035209894a14ca903c2d905aa027417b8330a40b095c30147cb8f9645e23f6c7ed0fa9480e2b982648fbb15cc10d847f02560d443ee81d4a40300540128069080210e28ffc2f3065d47f68fe84ff09e6321a8fecc7b09f233b261ecc1909f230f2826cdb903051b8e15b86e29fdb1a4c6ec873c9e53413479482b71fd92126424865289af1c7426b8770a3f31c7438f8b8ca2571c9c3ba85272255375e38e85850926375c3b851f787c631ca8fac575098547ce2e6865ca3e313dc6744bf58e1a2fd28f7c77b11520f1a8f6c72d0e161d162ee8744a3d7408401951e98e323d42420c03104b9135e42084d68f931cb43e44f518b9219e47a84ee19dc217a2584c4f709fa2c227dac49f0bba3ed28f3c1bf077d1e7e3c0879ea3cb1e4439e51e3845219cc2c447a18f42379279ec7730e560ddc79e51e180b20a3a8edc3110d95476628a874c816b15f405a51d58d3e2baa8e9c5c90cb92ca634f8b28a3a3098430a4efd8062129a77dcefb1df93a6e3878e9aa39f0bf400651c9817e16628e3c12b06a147160678482a387127c85e51bf86222b72678c67f0d3233c28dec30d061229928ddc37f2429469631f91a4a36f0c2436551b5893e1c2a8d9c693211d46c68aa8820a3530ddc8904849909214fa8d3c13504b60d42887d10f0b414696296838521c1468e2bf8e7ea3430c4451f519f8fb6015c0e9519da18617f28cdc37d0e99464618686caa31f1954950518788da11428c2c8910eb618528c1c5d31d6d35be3448d6ea3033adc8bbc2fd04e545d611b90f8a2e3174c300515b8d123b5a893c6890c093d3e7a79126a2af2dbc8a9c67b156d))) (q (ReplayFast.packedGroup 6 0x44b432d92310b1e0dba22ac6891b02175c22a44478d122eec2ff42ff8256027400f82ff088e4a7c3178d9b1132074c0ea81ed130a094c12d92070af2457432d802f24d63d3c71e92908cb744b485e84a32419111e17f862f1b364a7c34491c70e121c1c19c8603240e0f7c5f942ff8c5e366c105929f003e0274344865b04b6094c1548455004a00bc4398703068e0d0c3b481d303aa1b4435c81ed20de44b429784471dea0bfa439c09d003e366c94f865b04b6094c22a83d9005e00942f880910c5e082c344898b10e61d4c22387690da231dc2bc86b9240e074432f921298ef14cc0ce82a918ee02f48554c778a660674792487398ee472c067846d1c49115622a84511c2e43a232dcbbb0d124a2c21d862f1cba469c384833910e6196a7edc0912529366e2ea86891b363ca62ff8d8116a53c960698ef5825644926cdc5d50d12007c3a887690da2154c0478d0f253e1cf4105809d1b36094c15180c901a23bd4227802f025607e277ace1724e642f2712d06f225a38926cdc6890c06397402d91a706a6074c0ea87090dfa1ae40be84e11b363c943b78f289b37224c9268d9a931704ac4c592149cbb1a249448ef498bb412c79382b705663fac1549028919f1d4c62e42ff9cba12746cb88cf033a244417f80d29e4b3fa479282b720913b5e1d383a31561366e5738ae31b363d0a62ed23b18b9366e570856515cd31062b285a68417007c94f820b1882366c91a4e79816e030c1954e098bfe181438391a707f5366e3448d9b1c11385e091819f03a5382622885d71b01366e34486e50ed21d4c8e54d75833e482262ec49d21dd310606892a0919f3104868420b803e082a3e4c2f305ee154a36cc5d50d123b5c3558de90aa5082e2ea87510d121da437286d91b02343a0a7c2f30545007e2ba8573003e4a7c105401f8aba15cc0a7801f130a07ec949414f8ae615d42b786890baa4a740a7825316a649e43698d80829f175434492830b2a180a00fd29f0ae615d4105929f24de233c12d814f0ae615d42b787610eca0274344801f1f8a18bc2e990f507f6358c91e802b004a02f405d8fdb225a1f240e6852f069241b200fc5731c124a7c39e8889215215bc2ae8713003e366c91486e8803f15cc2b7855d18ba1dbc00f4c5d8e7a224c3b5870d23aa31742d0857d1c2e35d45d94e09919e094c94f85730aea15bc04e86890baa4a745a9844f07b249e43338e79104e175491786b91c1139e6347843b1cf249c69388c3a9cf315cc39e88892152222c42585750ade1c4c73c8d9b930a366a93cc553090602f41514e79986230bc73c8c2a919f15d494f809d0d123b5c94288cf0aea15cc105c82704160e9c4c28b5a919f233c937c98516ad233e4c288cea45348a49468bb4a45315f461748cf8ae615bc90388cf24de30bc1d5857d1769471605d91c48f671ecc91e4e3f8d1218bc71f520f860e0a228aec91900020e9c473414f8ade4a7c04e8d6b029e4854095833d241d053e94f8d6b255215bc2ba92990ae602741a481cd225a43d47e2898504920c040a74d6b819a45720a7cd6b2452053c668857d24f14a36690928ca45330ec937922924ba09841d58bb8a553027494f92af065602ec95452af813a0334954c12b0ade07346df8350a5334a6495452ad803204a490752ab8f662192954c5d50d12180c2ff86d51a1e154c1e982f3089e4a8605f832a855308dc154529f84324a6a6bac3951ae94a4e93e873d11261dac949529d8d5a119c687529b8ef6482a71ec70d0afa385c5ec8afb072a38f294ccde90d1217545a985530daa360294ac3d300654a4e2d392919a424a345ed528f88ce113a622c37f18bd2f266228bc909fe2faa622c4fd18894a363868e3d072a2bf2945c4550bae4a261e98602a50b15bc34485d52506180c1e990f51dea113c09a9284a5074a0c6875285819e483a941c6890baa4984940c01b00623bd293ecbe507562dca93ccc0707562e6293ac0f90281490e19282da813b02743bd92430d1215d409c87690e06469c1a882570fa5490e04e92430432095c02a9274a4ef1c0c8dd52758ef6029407383c4a487027492181cb1ad9490e344877b0ed21bfc3018d8300214816018802d0ea644b40678aad955a00428e1c3d9089d31de15c924296b731dc2808b5a8cbf197c93391c2a2af3b4481982812005027604e8055240a1f4a8a3c4ed09d231d204ec09d0d12180c5ddc707238d2d4e2ea86891a1e11cc11b92608cbf0ce4877465ba40e15e4906843b228e489444591510cbe2b145dc8bbb0b9a19ec32d465fa44a222c8a883ab22ae2d4c32f8ab290e70e9c1d19157168221cc59f5273889a343a917cc7509da154c34790d1245d42ae06982ff130a24420a7c14f0ede42aa938c3a317c949be5a5857d169948be91790ab8e2648948558d9aa40b48143838257238d49ae2b7926aa40b1a2404e9204a4db052c0c1506fa0d61dbc837526b894a067c9359187087d49ae2b7920d0a6611440cf90e896c306742994b5b96b62d7427e8b60a47b48f4375522994ce15f45324fdb8dfa0ce40068628981742f49248c0a9d5b1cbc91d870a96af48bc5ab409d813a1a2476b82572481302e091834c97e715e490685be836f294c0db45bfa45216fa215c42b1d5a3f6c7e8420b904e0e8c5f9820b181531162808bc297e731141d18bf2a4d3) (q (ReplayFast.packedGroup 6 0x14fe1c4853e874b0e948ea52af88ce12123fad1c10fe94ab62ce848692f3079c93a4005800a25e2954c97703054a86343929d8bb6154a8e8c72323a13a2e8ec89250dd5366674584509ab70ddc6cc4d038b9a1a4468148079ab6201a94cc10500113ba61458ee8a52b08f43165293849646623fcc01b0ff13fee19d834a9faf1a3412b91969d931a342ff4d2f9a5e00ca6f6c4711bd93ace7eb8ec91d653f5e7eb828104fe3f827ebcfd705063fea948c06101be0b7c114511b8e62446a8b1c75322c54a362be9178a5171c5c2bd90fc823703e40ed811a81c7012c071528980aa1f4a943c05b0981262e2ed898a821304140848532a50b15d42634955892a2552938c6ab13013e6e04380851f352d465dc83ab16a13cc617d82aa9e5f1c442b486549ce339c462648178d7e205c3604ef39de63cbc0d88f30807700ec9384279807601d211fc27904ea0d8411f528386fe06220a0c0fd02814a0607e81968487090c151527988da1532939c51f0b8549c61418072a4df13442814411879e116c2085267806e01d2860c46721411ea600c87a89def021c0428ef68f5300bc1fe46958d2a1ea217cc1f7218108f611e82f904e54996147925f86720dcc02c834ca4a70bdc94390caa2331a1488c51d985fa09e2288c7750a211ca639491d8a47b4924019811f0699479624784f323c948d619c8d5ca46704cc29184c4a17304e489047718e2a1a7c3b8508f827235da427c589032e45bc4274dab8d3236bc4318c0990f242e25cdcc0907562e6a312c5db0c49220e23386ad07a11ef612f83688f6b113421e465d8942139a29bc37322410c4e12b896e860b158c119c3970ca908761b9887e80e31a4c389870d0b9a48943e5908f2092222c44881eb06220c1418991510eb608746d5865d0c26185422e8067079e09843da823300e2220c29b844084670e2c11987bd24bd06ae19281aaa46301747ed4d5d86ea357273ec4f31cfa1cf2307c60f20c548be879874f0ee61222914c03901f606bc06e81970b1e01d2913c1e9099e49d2904c4611b95481e04782f901a5475622d83cf081d21c607d81d9032d0a9e2108870848b0a9c151824507a1474e2cf81df1b8d46d608580088f7300e43dc515d886603bc8a3c5ab2471449607484670146007422751198baa154a404c56d101143be1d188e2a1c710ec1e850d1800224aa728c06d00d63942855c19124c93eae2ba812d1f55429e2918d7692d324f42bf857d12d1425e1f88d6ea127159427e8b14a11b134c80250818a4640a23c8c7910e6d41be345877b064a1baa73ec88b116320dc7ba47ab8b8e19f445688af1162218c3d5878f1cf94126184867f211d40a61f88d8c930f0fc47324965899600144b284ef130d3fae12182aa808b1c6c02245bb807e16ea288c7290a21262e341898a99e719e48e94a21944233ca7f4c67921c5010606d804093db03644f64d758ade35d2128c68d04a136362b68d8c9ee31cac85342cb884e0b2a3c4c0630f113ca63be8da2875f07741d7483b858a20ea003c063000d3c9e0ed92749be702146f94f25809e446277ac70f1ee13bae38786548a2314443a34e8f90c617b273bc05b07f539ce0ab833d0699397612485ec9c7b147c43d4ded85ee37b2712c2010ace168a70bc2db05b20c741554e09819a033c35f4d9b8aa614d43164d639b6a3baa697d23b24cd30960a890d10e12359a08ac6fb0dfa0452071c0e30149307e2eb83ef0bf9000e06d800296b718142ff85d707f521b6611869f184917be39884e68b7f1c1c37c836a8b1f45bc3ca431f8d12175479441638e5e18a204ecb5b183d007e04e8689003e095c16d82d91c360c7c0b1886d1ac639cc223c3f72465058e2ba85730d12007c12b809d05b6163c36a831f0bde111c3ee8d0f0ade153423682ff06a6397494f80cf255a469c19c8163228e49c41ef85be84a3176412885fe8d671aac35982aa9a33405c68c8d2e90db1a243a885d510d935a68e580109ac71a2416c831f1ac617fc74485d50fb9358e34482d9011e0b6c2f786e5088e494c3b44c0b8bb2111a496c49f07b90c7e34482d905b6180c18f85d90baa0aaa44cc73123691f7616c82db063e0aaa3e0c57f0f811c0612d8c0a84170ce46dd401f841613b400f86890fba04e46b084c30e02355c44c8931000224b427b892a979324a400084fd12591f76105929f0d122f243ee8827130a0e9c60f4bc98d122f243eecd570e061f725e4c20b253e209c1d18bc8987b30f427984ff183531de7f28f1b056a408a62ec07f0305082e62e86890416355c3a982b90d1200446ab4c5d84161a243a88d569233157c747420b84164a7c48c88998d12007c09c889918ba2fcc04e8c7703a93176263870518b931de1fb923304a6302c0be8d6898bb2fcc2638603093642f25f9c3ef0932131a48cc91900020e9c4c288e6977719ec5f0498b8d56154a439c67b186d196e3968e7684174a7c105926e8b1f38242eb85fe88ab32b42b28cd0888f1a2494042ff8d12180c02d8e5c8417027400f8d9b05fe111c129825b253e489c22a820b0e120cf41a3889903a6163c0ea420b82561a2417f8d63013a007c4c5820b1b36111c12d8253253e489c22a82a91132074c0ea858f21ea042c2fe91952462412c793908d18ba40a484b8f852126420416f806708b607a403b458f83da) (ReplayFast.packedGroup 6 0x4dc639684e6a453076491451d3807a474a89cc46722713d2e38e8f4aa523021c94848838d06220a90cc02d2431000e0f18002a2d7116c8b5451d8ae2147299cc52326e14bc607a92f08e9b1dec99c437d86fa1d326d0c7511b411e1e3448786a63f1cb498f5115859244529bbc04f051d4b7e31a92de90cb03d4432526781ae499a904c4cd241121c60d78870a40f01b490352438d16490a699c56d1a65219e3428866a4e31a0c9384ef781063bda8a5c1f3229549ae0748a5c859708dc1654f2580d23c92916c17d2459393e3888e4ea4c31a0c93047dd8d161f721d7c0e1075d486600c926aa04304b490c4e998aea3a626eec5611bb9323619f9020990332042bf8c8ca58b0364962414183c205023c4c27704ea0d5416e8788a6c7015c5d3c3d307f9199e17d8667174d0db637d836c9acb1ddc9b1489782663582392c5231ac918ae34588968c2f1c9420485c704c2185a245c1fb091618aa9bac7271cf645048cb82fd12b54dce38b84fd0aca43f279dc6391e753eae24b8faaa6e304c41f984c490731c4441c451d8a3a130a9b7c3eb098121262b18191109137666ec8738a053146c814531587be399281cc6990b8e4742812c51309d13fb61309010902318e44084f1d8ea6125c7bf87f69a931dec98a4ce78cfe339a6a3c6771fd931968128f1d056640e2595cb290d261a641868c6496532ca45954d459a8a351c34f8d489a8b1a4c34c8d44a5e311ac978536d86ea48f40979120a147173485148538612214a9b5c47307a20bec36053698b7a0dba645cc8b0b854d9e1c78ff0a6cb0ddc43f536387020d2c37e874a8cbf0ce432f5361874e2ad29afc12b03154be634292f8a3c3478443f51f38d3e47ca9aec5191c0d4d6e27b862a902b085440a5359885a0fe29abc3390e154d562188480a6a71dec6c45351891e1c5c3c851d983b608124e4c61f23b126864e489a3072626824e4c399072a27229a7c39d072e2b6a9a6c1a3035207d421e534b826a048c3a2534980b620729a3c69319e54d1631e88f48f0f18f42ff40b18a06210c3c391690fb2103c05980b104094d0e230859f099a103c9588502a68320843ca840f016201d28e9c42123a6477c979533f81f61ee26e7c45d1b9d4cf60e88053039d4cee02c805503a50b86030828105c245f26d0c6871b4147ae19c820b23d54ce63459162a66f352c12b930a834b04140d24ee580a63b9299ac25726231d9c9888d7f9afe0d42999c4a5094642f2998c7791b112ab69248aad0e15139e28b84e68dd318b434786e890af168c42b853ca65f11bc2a6486b8d1621aa996c02d00320972429c67f0d32214c493532b872e380280cd0191fde09fc7774d898ea23622994c7390622496a3a6c52d0e561d3292cc73924b20a1a415c6af10554c9e9248350a64b2414300525fa4be08721a7c33906ea04bc1a7532384aa04d41a8532186ea21fa98fc5dd0c453f66019811f21b516d619c85b49e1b408c1c78fa49e070e6c1c989d09bd702442368dea855f3f647898f03055e3c3298ec76307814c6e397836aa6331bec384836aa62f48dc2a95315864a0f02989c68b090935862868d60a6230fbc1fb84bf24394c3e19e81231ae14c361f884c50e0a35ba985c68d0c054c1e3479118a60b4c141d383ab260d4c2631b906ea60f1bf48dd8bb49cbb1bf437d8139250a0d441ef8e5ca16f1a1c95082d50d1e42da982c72f16d14c0e1cc8ef4a5f7006409187daa03b095409d83509fc3038497d4fd99fb2407415a8fe09fb30adc1598fd8a6031d940ea47d38fa6007476552ff84ce1b042378472a5fb02f413945af88d216ba492c21d12494bee17291aea5f31754301419b81e61b4c235819aa5ef1a1c16d4df183be37c28fdc0f523f54bd6236854f089d05160a290ed23a947ee17b91faa5e7037403a4007800e103a978c6db091100ee06f803a833710c40cd4bcb87462f2a977c1dd05c61e0a976c08705d246ba975c0bd017e1b02974c2fb08de199c36152e7859a49025a8cb51169e0eac5db4b51874e2cf61d18b3c967f2d441d38b3e9daf3b5c55983ab158922d65ab92e707462cec1d388b4a5cf488c27e92e5969a0eac5da4b618ade2d82971c0f90f114b8602e84008f63035c3d8430f87360c3a96fc7270c4b1aac312400f801e103a96ecfe5200e09fc76a4eab924a08f44c5454783ea151c8af47d18fa23aaa59dc3a3074e2cea96dc6830f921abc3754b31982e0e8c59883a7175506ee0dd82c294ab0e8c52a487d8e5621f259fc3a3167d4b66028807ea5af36041fc52798a8a49e296ac25311e9357e2b48ca692030e8c480496d86ea357a4aec091011e20524abc95709e613f44b6495792ae13dc4ae52d3891e13cc2584ef38ef2367a1ddc3bb1de524fe2b8851b1ac924ee49f855f12754b4628d887a8333022c04781988e530e0c39452cf8ea615ac3b452cd8d0e20ba965c6fd0e0e188a964c08b011e3882187c567061d4b1e2b5843e882b03140618091011e1052962c1b104094b0e015801707f94b0624e83b2a57f1a4c82452bd8dfa0d2a94ac5d325293fa634584029fbb3f747f44a0d8ace159450652b9a572158c2b089cca57327442b48be893cb27942b38563189d419e8338ccca56f023c048881881cf0b6407380a2a56b0e742b38654a56719f43654de18cfa3782958d1691085)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc6b686b32242442438487030dfa0cf4475805d148e23fc1e9825707be09242808b330e322f7439b888b10c637846ef844317c62f842e3927117bd291e0998d6d00ba0dfc89088eb22121bf419e87030e121acc5238aab11ff00cc00088fe95570fbc5ee48ff80663c9403588ff0a46061a523c1331ada1acc02e927e904f2ac41ce89b88f134ce491e83eb26d51ace19d91088a4318fc1f885210e8e1d8c3b28d8e8a9715d426443a18df21bec2908d50869f148c986434787562aea199c5d9046a17fa175cb09162e13cc5854273811a3962001c1b10005097e1e88e1683cf0d3c03f418f98ea41b20bccf1b03723f020abc09d074e209a003c235009e001c97e807f017a37dc529804f000e08d49d292fc821b043482382eb2035043616f82e5204d001e21a800680fb152c23691c280170234857931b0349001e0ab812b104644c4086815702da2ca40b9807d046a002c91b891104ea0b7409e811f019a04ac0d1818f1bfa3bdc0bc937710ce079c0618069009e00cc1e483471aba0efc20c8d4104be418c23182731556001c06c8f1284e70e84070846309a23cac3c4425f9f723f247e684d1155505e6156907504be3ee47e48f951e023f3406d846302f1097e02f83b5206d063e0ab8235226201f44888173021a04f42df812b1bfa002c0278e2080fb055c11a804f00d204ac12f828f031e1a2c03e80c1019a256c81686db0d660cca03ec04f04be0a3c0c7868b02ae04ac03e827308ea481c72a833390460b5a139c157009e097c1478173031e0d1c06192c91a4e256a0c7c10d027a294c0c7405f9f4a41647e08f1b03c2017a0c7c04f02ae08d40b98b2902da043409e806f00d209cc0618e87155e498c1df818e84bf055c11a913102e62ca40b6810d027a013c03780691cca3f1412b876306660f1c523827301863a1c7e28aaf031f092412f818e965305d40ab405f808606c402f4aab96562ca455583071899055e0ab8ea898931efc33683e6965b0c1c1888b2c977b1c3c3888d089773146c524c5710991291e086813d14a5188685284c682af055c11a9131086a043409e804f00d205fc1ba837f070609cc89a80c301a20bf4743936b0c4211e42cc88b521311886034804f046a055c1ba82730186043409e8e8707060dfc124825f00de063e8fc818f16ae188492c8a488c430e8c1d39329148d063e0c783a3074e2d0a1d0d04b09a241121c7c8991a5d055e21a815682f313446f94157846a3122086c235009e01a421a817902b6059c9d3834d021a0ce413988eb247a033417e931f02ad05e621a8235074205e400589111bfa09d491b80cd1d6e05b40b989851b263de41df8f691eb218841c78bb90d322ef275bc1791d53436c48846219ebe0ed47b64179886a1884754817902da3ea2754c235226210d4529926304e60b7411e86210c0e10647af81dd1eda3e340708f7d1f023da41e5808700ce118c8d6462185fa18847aa895a874310cc1d04c49869a436c8bb92ca874310d48988235009e01a41d09195229e0a3c6249235122131267438eb70db64b221d0c2351ede294c931827305fa0e82529c72f1ea90e868988f6f1f8a10d49658a53009e0a3c837868b046a0e8423a847900de01a4964902d26d608f413982d7019a208c2cc921518923aa27c1c4ad26853aa645a8ea89edf44c421a8235009e002c4888dfd06ea26142df8e219046453c710828e98933e247c18f871ede3e2c266859f076a31227c4c76f1f114e9e48893a582b6436a1f4c4ad008e0fa29b8c09104164db27aac3751ea94c6e3a9931aa6d74294919531b8e160f6625283d89d0f4dc424f8e8687b3128c019420b87b2082a8b9c9f5140a27dc4408e4ea1bf13cc27e8a90a05b1cbc11a86230bba4db27e7c37f077d294e0bc91729493294c5244aafa1be0df4488414583c20512538caaf148a0c345384fa9a5960d327aac33906d53cae07e8fa8828b13440a24d419a823d5483a81791f9e0dd40ee823d24c640b482783b501c63cac0dc803f0566017a6a0c34920e9349e6fd815b2635344e2ea938926d5340e38a8d029a0334046a08d2709de344a116c22d05ce0a5a2c7c8710b1e4a9a7abc6870bc60a7c2a941e783ce078c0ee8f56a747280c2b38cce92d7023c4b553a1899e05025aecb5d173a10245c2539f83be07a47af52fda5fa01fa9ced0750c1e401a2c6ccad0ad22812225c44b0b194e6e1ce8aca8b1b15ac2c68456a54f00e406e80728ff703d42444547a2d64a9c8ea42598d1a18f412c8251218506560ca87fb0a8e130a9ccccd90d022c1a9cbc6d522314e5614f8246a72707d48af5387a70e222a9c8c4fd1ba903ae07581fea32f18cc8cb538f88de113a12cc2590bf94e3633c8e28a71719f45ee53898d6e260212ccd4b04b218128cec25123393d769c487d888a73d742295389a31205027aec3a327113aa675481671eb94e261d589ba9017035c40551d788be475a6cec4951b394e1e41b8dd4a70b2f6c2b389ca8133036404c538397aa13f45ed5381995219dc6554d978e0e0d048ce44e394fa19f454042ed85da0ba47f84357893a365c47e84e284f70d5c13d82fd22314dfe21291949fd71bf438187091fd54d369a6843ea6fb124c2c284d4978b0e8c5e2537b96ce4de61d38c2e826304840988032a58b076496251918cfe4642851c71b2145) (ReplayFast.packedGroup 6 0x22dc11189291ae620ea000c015000a22dc0358069127a000426589650a5e4d6c494888b0aca123c41b84b1022e0dfc0c34001800a434400a8005116e000405c893d179222dc1bf873b11221d6c44588370e3224a42b280c709621234378806d0af243f2036c00100da01ac275872d125e09848e8876f2009031e49481170dea07ec849857906360d3200ac005116e000400a80b99ca2239a00ac8b7075623fa002c8b71ca223e4002851709da22dc1bf892b1a8224f400a890711c6242439d888b106e355408b857f0171005600285171a8224f4063857f0029031e1d588ee802b001428b88f903a613b400a855d1a8243f449e40b9800a23e427688b706fe00542ae8d41127a01ac034848b0301001645b837f1256350405c80050bde23e46a088b706fe24ac05c893d09fa24ca05cc8b71ca2253c45b837f045e045c034806b031207ec49580150aba350449e80b9128215e42d1885b111a1cec37788ec8173074c0fd806d00d6417c8018f73162a0d6c26988ee802b35cc495801480bf2d741a84025827231543849284804704e462a8709098500863bd8e46802b22dc00a8d410ef6032c05c8486802b22dc1bf8021122e0ea40368069002a008c012876900be44a42fb825d055a1ff420c806d0f623c3c1408f0480bf032405c83bd059e05c4699832e804b350401080b9116e032c03680690aae4b740128325090d009645b83a9019202e419786df1109008645b837f122e3504012883d04fe0f1c42b806d00d2008421891288043031c45b877b019202e4010923f065e0ab40d18431116e0ec40358f77084a017a1e3c8b70752032405c801500460f1c3b449698862401a13fc0cb018e01b401085990696068c384853312d2401413f8fe2878f0f1c1678d5d065d245e6d688b700d20dfc48b8ea49b5b00946a08dad107a032c0638069004205c40be834d03461c242cc853312d23b4a1dec8b70752032405c8015110a0ef4167832f1c8e227a6d6cd41004a001403488b706fe3b42002c9650009245e0fd88b700d601a448b837f0301245e0fd885702ee01a42188ed490af22dc035806925050096035802512810c6e035831a804b00942f7c8b700da01ac1bc836d0bdd00966a080cb018e165c24e883d00424d340128917116e0ea41bf888510ad245e6a0893d116e01b4034851706fe455c47c84fd120e0eac47648f9922e23e2012c8b7019202e43b1916d004a0cbc1bf83c0804b032c012868708a1363e08b8536922f0eac48b483d916e0dfc41e4d798d0e154a697cd2f06a135066a08d7386fe22da6aece4704b935062948d40907b22dc0358069043220f26a8c52b1a8322dc035806904460622699c6890dba4802697c70910f5349e18892b29a3315ac9984c4d8ada35ca5aec709098d2cae09c854a96531a1c3b4491d8e2a2ca245bc91d06ea22da594c6770d22376258bc7191c552c2e2918aafa2161c2462a4aa3815a01d2523d159028117be03585170bdd24ae2918133045d24768a488b7923a0e9c877485780d601a428b8188907b04ac0c0483b8dea045c000806b00d2062409584ed0a2622dc495856926a1205e09c8e5725091e262b48e7c8d671c9c3a5455780da01a421544c59e6e171c8c244bb85063aea238c133217d074e38b871911dd03fe1ca8397136d02fe05f878922120cf438486b3026635b41bf80ff098e01740198bf3113d03fe07f80bf098a1434276813322121c2471e88ff0dfa36b4383870306fe44843598d6d0ece15742ba856d097617f412e801d0b22074c77d91f908de380468c907088df0e541cb83ab133d074e121844f08de0344151855281ff02fc262850d0a4613b409991090e1238f447f86fd1b5a0cf4383837f22421acc6b680ff0aae11c421d9231098e1d942ae856d078607ec110885f0c5a47e41d581d316ba205c2be8857162a124c5c64817a3f22e645c1857f162911c6359813306fe44846b691090e121bf46d684c50a4603fc2ab8789067a1c1c238864b0c8e1b5431644718bf20f7485e40ff81fe0f04263877b0bf2192a0e9d1f916e61cf45b388930ed6222441e8d7926fa2e1205fc37f22121c2437e8dad098a148c0998d6d04ae291c05f906f1c7a120205fc13306fe44846b691090dfa36b426285230f12095c5238aab12222abc0e980bb017e08848f7881683a72abc099837f224235b488487090dfa36b426285230f12095c523833d0d660954019850d09da38f40ff8aab12221c2412487070dfa352440b8267019e11c42378687107634cc1ee847301fe44a41df8dbf07be44540e981fb15061cf4551888b0eaa3a3c7c94aa38e7a224c3b585a715222a8c54f908315412abe09987890d6635b412a837f017a0c7417d8aaf077e4c7416b862104322972555c7070dfa1c0c3848629239e4b2a523cd490c951e26099837f224223aa262c13306fe448411788eb098908be034822e898b04cc6b691090e12131402e84c306fe442c19e8d77035223fc37e8dad0d661e2401983ef148e2aaa584c05d113d2abe17b80fe84870f4423982fb04852aae3b2864b078237a47864a4780ba352412e48ff86fe3ca48848709026623fc263856d0aba131428684ed17b61bf46d68be517ae4a2c5ec48ffa2121bf46d68be506fe04cc6b686b32242442438487030dfa0cf4475805d11fe0fac5e08bdb06fe)) (q (ReplayFast.packedGroup 6 0x158c4e051858d2630228c0d083074e42e283fca010ac6330a7dcd07f19990fce1f983eb02620c6c9684a399f7226541ce8a38a2ef45dc4e9839d15a545de1ca8397135d3be68bb89d307362eda56ccef90e15276656c89d9072a26d256cc397073a2b628bbc393072e279a813c6931e95396672c8a76909304e4012928504b6409a249c4930b0a21225d0cfd913f92e162c58e4c96f32e845c28b78974313f427b8b7496ff2e8427e8b7ea28322048a091738ac632828acd159133145b62af89faa2b3158c53c4d5f9abe27fa8a4ca010ad232a28a0c75922e53f367e68caaa26b460c82582fd0d7d442e12891098ba64604825418b8316040c0c446bf88d61afa882c3f1224d3a5618d8e94a1df04cc1a84e958a46130c291936f0261346e74a8d1a99db13f427b8cec970b13cc5c250e584b2095c57590a7823e0d427b2cf6519493c8e7918e009f93429c6524f238e323bde38a8b6c99fb3c8c67e4b878e2a2e1a6b9c67b19b52bae383833b067a2ba62458d6e93ab35cc66449b19dee2ba44f34997932e26c41cb8ad4932f0e741ca89d493273f244cb8399132527a657589b1073227a2575c39b073a2baa5becb9d09fa2df286fcd930699434e1ca8bb4a1a30fcc1f586dea187486419750bf96d215945b1413586960d4c09a86de802b00541a850bd802a1b7c1a64b2f965e0e641c98ab0965f2cbc1ca8ab2a17726fc2b38b68a17330ac2b489dca15f29ec2b38998a14f15a44fe50a587562eb284cc133214d420e5b18569137d416e53b85691331412e3969140a08b080492a4b878e2e1c645c34c8b8b16322a792cf2505a9039607282d6a05b15c444b502784a60c6a011c57502722fcc01184c309360cba638ce611aed2bce579867b18e14096501856319893f8e0748eec9ac304c46b04fdb8ac62d9a574c39d15d13f662b18cbe96872b041ca8b429f9b15a45014fc9873a0e6c51d4fb9872e0e544c94fa989f213fc67443a98ef60f041e18211075112de2f984b69f2b040c2df42f59bfa0bd27c6c05500b207527c5c15120493e2618d84c09f0f19fc580443d87b210f27c0c68d04c9387e70f8cca9efb32ac2b28cce9ed30c6c7b44f79805e245a649c68d19253dce129825b063648ca495c68d12550bd613a82f505a92a2686f8a889edf09c435f4f6d88d621727b4c1311c793d7e2b18cc09eb318142ff8b5b0e0e016c6b84bfd8ea217545fe4cb189fa13cc6584f2b9bfa4c5a794c3f121891ab6356854c97d70de40a68366942f2f9c27b8bea9417285c50544b7896e1c2a792ceed05ad3c4e05f852e9e1f040c1a84f0184a6245a77ec5d9026108fe17a823e9def0e641cd89ae9d77001c21c4e1f8aca329a6cdc67919b52b162918d771b3636324d0c9a11c3e0e5c1ce8ac49d6f00c400e825c9a37346c6944ead901211b47304ea987864994752c15906cd3a6601882a29d1b06140c4804d1d193a3e82d8c909d0f0ce49254e61892e15b421fd34d020a10fa72cc56514f5395e05d91c89cab015c0ea493da03a24f2728c39b139d392e3a984970e1538c618d883c9c4311d423e80d2916322c44564cfda3e233f2544ca8509ee2a22568c39915a132168f0834c841b37cc1064c79990a13cc63c4e1f873626826f9d287098537b6389855f0afa43f26f5c105035136b61b990b89b3b15fc9b94d9b87d604c26cbc26f02c535ce2b28ca49abb0f6445b435b8672436c1ba835b0695239e1cd8f2e893f127c4734d5195ea27ba645c4950ae2322a284c5091b39322e71885091915352e3a9856b04c935061ca8ef4990711341e84c81990215f42c28c828c4f08f43134d338efa392a1abc56b0b160d5a679c37f043d325e119888a8d6f1ad435b80d298ff15cc10d8975039e25dc8a5818298d71c3c70f4bc98ace38aa556c05d063521861ba8aac8d4b21843528cf296bb0c6c2614af58ac631aa577c13312d92ab6099912092d7131c02f849b093209544b2c24f0065253e05e90d2844b147c112493d849e0c6a43dc5750272008c2a5887b00ba439249bc32d206d188638b8e2a800300043104933800225aa139c00104e5002e000800a9263000498d43d980020f621c7c001071d24be0009370817f000405f4131800204c212cc00104b124ae000919c925300046cb491780024db240ac001102924260009334920f000499348ff80024cca47cc001266d23be0008fd891db00046f5474580021d12473c00123d9238e000934a919f000498848cb80022ab245bc00123d520ae000882a915300048c5485b800248c242bc00123f520f60008eac907700046a547bb800248f23dac0011bd91cee00092508e0300047ed46f58002233a377c0010e01197e000865e8dbf000492444478002111a2f7c0012439155e000923a841b0004106455580023a62245c00121850f1e00092a2841f000410743bd80022bba1d4c00111510d6e00087ba865f000485e40d38002034a019c00100650c6e00090a4859f1a04579427f84924662117c6810cf22bd210ac5db1b35074e4458f36819700b477e40c9872a38aa054c0a92176015497c40c798fe47dc64b40b980020f643da803280db000410a406b85164c1a034c1331aed00560008135249d000645b8001070200046a88555127a15fc45b8001220a24da002c2570d1a3982000c8cb000a24c40008015000a) (q (ReplayFast.packedGroup 6 0x1b1e3638c8718f613bc64846c78d8e39a42788d1c8d8f383c67f46919da2107482f4651891e36c441c45e78e22194436383e30bce1bc46be461391f61a4430949b99e921ce24ceccaf0ac627da4bfd17313e9247662184f31895083e107933c921326942b18afa90f72f642b189ca8fbb30bc2b189dc8c4300bc0d145ad93be158c61f44b599d215a450c44af9c4e23142b1897e8887158c4fd4327933a158c54b42178eaa3c7c7ad843b2421027604e8fa916dd060e1248442813b12bc7d4809d096a085c19387350306420a257cfa90b5a12bc310871310f5188604e84b5064e1cd40c1cae7030516b604e8217064e3ea439a8b8521061cd404e8327170a3ea42d689bb21bd16b67d4809d064e1a2410b8bb904d21c4c12b8739111620dc5b18b671a9e2d6225ac4b5042e3ea48418620896b18842ae8327013a1c94276821b0a5204ac0ea81cf0e6a38442d687dd1f522d1c55b84b516e11f763108217064e02747d4873508f2007c84146219f520c9c10b87dd0c4226ec8a98b631c9e2d92310c909095e18845b2871718b918865ba89c10c41242612b915b170e2d8c39c888b106e35fc5b2487b937238aa3eec327013a3ea439a821b0ae604ac39281cf03aa38442768529003e16b486b8b2f248912d61868d46842f0c9c04e8fa9042e434c7b0847122a63f6c71444af8cee2dc210bd10d042d0c9e7d4809d214a0c9c8418fa916d604ac04e8fa9214a0c9c5a385c90eaa1c4c39c90b3111209241a8833509560e8c59a432788e23f6c816887a813b3ea47ee809d0aba42fc85d90cd127604b45f9409d9f5224248618fa91fba242404e8735248a1cf433a867722a6222c5b88b6304ae20dc25a8351181612bc38383270fba2d9c9858db914b902764848fdd1f521cd45a48b79013a43944dd868d04ae2ee48858b7f16fa247468150e5965e04ac8fb4b498e7a3ea487289b893832d241cd89c0a1cb222c41b89091fba3ea439a8b2f0d1a095c8728393166a12bc6dc8b38a1cb3ea45a3490992123f747d48f6121bf454c71449099fba3ea448490d39ec226ea484cfa9025a24245974fdd9f52429485f90bb221a04b45b28717219a35dc62684ed07be3f745b550cda1f62da2861cb6309fa2da24ddd17d137526e64dc8b46a14b430c7d490a51c51430e7d48b4707262cca852c67916d52fce2238bf321854136654856519993876047808b1c39353e27f84ae98bb13cc6a78c5c9b7f13f46204d7f89e6317263fc08f01160b6247cc9771d6912d608b812f023e23e425a44af9baa12bc08b83df1afd23962b490cc9147239486f47d38c6644220c1c513043615cc0958975039e038c0c1914b0fa6228a5c2c479003d2b9e12b8513025636fc39d91c723ee192463f870917092ace55984fd15a32b9c1c98ad09b73095c09583510e0647dc346856f0ed2007c3bf4725843604ac4ba81cf1b721c9495449a987360e648c184f313513d8609989089c131d548a04dbf84d204ac23c8c7e8b5b007c12b930f1ae2027c2d6873b10761bf419d8dbf0c9203347048f6098bb095c62e8f7490f715c428f81331c6a086c43d81d5039e0fcc071904c80bf2fcc02f83f70bdd24ee713893a945b34a42b18a2c9f530e9c8524be7978613e45f34c9f994613dc64f4c7d99de13e463e4c799f5231e2866c56113c534be12b8e1b22860d2c1f683f50dbd317696983df022e317498548f987be23e262ec7071ae124264848e1b04ae43346b88bf307ee1b7a5dcce1b21c916b63a98573003e1a3412b8d710ed2027c483873b23261c242d683d324191c96095857304360754294872487e72ee41f9824f1a5d1c960c191f701c5085e2b9821b025a147c39281cf0a9636e41fb821718b92b9e8698ae6a3ef386c12b930f1ae21c1c19d848b261547c69698c2c84d31d4c2b582689613205c58451ef8dbe0d2a8f6c253238d442e319910a902f205c71a83ef0ddd3a4616c8e9105b5428e13090a29fd70fbc36f4ee98c7a007a584c31502722c2440b43278d1602f41938feb05a92476774891ca3d70e4c1cc8ac8a3c32b7c8e8c3951759469e20e8ed48e77386c34685ff0e0e1cea8c1c39b0732269a39dd1a70e75184e2a3861284b3386c98782589fb73f6c4df49b987360e4c4dc517d87360e644cf516d8cf64ad2882d16d13f1433686688f926161c1c80e42a781ae0a9a681c6771a0501c633b8070888f111c424ce351091412e31991829ca318f48824bbd8c66412a011ce3500452b167138ac4874318fc1d04bb18e1a2ef2571c06122f90b8606f82e0854f010c153484f83ca213a570c63126e9282e07092ee9213386c48448f99c3623e2377c6ef0269281e50584fd09ee281a4ebc9d7072e4e6a4ebc9cd072a269a4d9c9b3073a0e544eb4acb872e267a4d9cad7072e26ca453c8a71ca22ec2559cab315c20e545d74ab387320e4c56549bb93760e7455949e195c60e744f04bb1914e2ec2223ce35088d2bb6570839d13bd27ae8e88aed073a27aa8e8c399073626ca8e4d1c9175a0e5c4ee51cf874e2cd28e4c39b0726272a756c68b1de5033e7308451019e364c75651ad80b6100225cc70b07ae12e473b4ed796a237163408ed68c1b0fcc6e244ab8e1a17246ef84ab0c1931866308d0711ce28d27c8d0bb074e3e428cec55f0ace288a8c5d18b0ad215844e1518b96ee) (ReplayFast.packedGroup 6 0x13ae0b584ea84fb108c75c827d1d892cb62ed862c95e32cb46348b2d15e13b0e08f812f0065353e33f82bf86120afa424c67f1a9d1a9635291988fb74cec3ed419f8ade067c97d4817867647b225bc56515ed00960528df900aa0092223c67f17c50d0e2238817004621241a184b696fb2df492240059a5e19240024b7d96fa38aa760d1ad25c20d42565cbe31de24cac5014827904e0e545654af186122bc275dc26118013ac633e8c3290270c1c4094a05940a158c6634e9d8c663f5a734c63315552b9e573839d072e2b220c7d1570686063a730c24b04751816192868b01d6095c23e863d192629743024dd584ee24447fd4d099cc2334264bcc97170133fe7618d08992f39a45c64b878cfa2dc25bcc67d17c5256680e834b049e2562309cef101d610645c38d6d022e184c2988c9694434adc1fb92f8911f3a7467f461394422e1c3098d0105d6285c33f80c88c271c3451087371116224444688370eb6223c7008b7913b2265c4d98dd525a6184a447d0f71baa223a64bc70d1d62285c5038c970e713ac639b88910eb638ac4ec89d7132e26cc9a886138b9a184a752c737111620dc9698e7595f21a046594e7384a62ba2199c68504ee27041994e6989de2e8a5dacbb515012a265448aa5152a13bc5464ae990762ba2731c09d16ad39862778cba9c9f10247f64e19956e0eac5644e11863638f2478d32d11e1353e1848dd88cc710e42338662960f353c5834a2da33a28b25dac67f147923960fc8bb5233d17062e086028f431e8432740c791ca031a707c3dd006536e638285e107fa131a6dac0cf1e5a39826b1c29f01cd353e33f8ce49a63041c019497f92fe1c546af497f9c0222044bf4c8987de04c22e0c3d70b81320e415855287bb0f641ee42cf9a620b3a40ac033089a205263ec437011e01b46418032970b049c09d803307ae358a576cb85026101163de804493c331f427984ff19110e6e39a8aed073613cc4f046ed8dda08ea5fbc53d213e12446744b17962e3bdc7154a17942e13cc27e8bf696fb1c5438c8b7c976b015c05d4baf976a15945d74b3b96764b92688c68115f932763408ade9937327434f8c9a91f7175412388fa96cb357c34c8fcc8f13114c4a18b650f122d5a56dcd1115b510fe0188d4e821304248c3843e9aff06842994d7d827618320e9cb511dae46040e946298bc618a26b1c13b1f110fde1fb8fea80f33ea403c462980da18a40478436817707e405280bb225934461ca8399177d2b6e56d839315e119963a991448cc703bc24342d59a220b546a1462984ce01b43328663018618a26a7c5e118f526de8f591e09353007401880911e5a24c48e6439b93520e641cd89b69a634e6427f8c6f994a1a0457b42cf859e31ba1eec44d07b934968c08b5712862cc46a387131ce90b5633e8ce481cf039c16a48e59a4a34c468445ad91ca16b20e9cb57167e3bac0e94d4796ae13fc4a1d2230746473a46dc94311b534c61f18cd89a4b0f8c6564d1da5f21a1438082428987149426187650e952bb68c18aec87673b2c1d94d118cfa3362306c31b0c19340e03686ab1f652d965b283a71859321e2b38cbc84771c3c11d4c7b8d0649841e84c43805e15b4226934c970b11347304b0592ae259c4c484ef12f512ee6f484ba93b70a8c45547fb9d4a0efa314c5e1086e43a436042b187ae3aec314418785623fca076c0ed0cfe19f457f40ed99ae1a0458240eb86fe061c07580ed030f061c1bf821f06fe1fec6a48480826b04d4127825521791fee3fd818706fe310a3fdc7fb253e061e724837f0286061a417c82f093d03fe07f934f13b5228e2fc86468ff744043fd472d8e5a13aa0c3c18709011cb60af84e087871cb4194c7450c59061e1e1832906fe061c8e28b85090648e423380bf0aee228c9604c5d9ae2095c3838ec8970b1b842404ae793fa28044d28a0523d226fa1ffc05d07fd196e5738d62893f1d442ed839f8cb6127c019411d81f2047202fc8cf00bd061e0c3812b06fe2e140c38353073e310e10c83be970b061c7098b85030e33cc7894b859886061a556cb8507f24b0c3fc8139155e2ab42614c4386fe08649af4b858aea0fe25a4c2192415061e05f81868c4f1aac313898a842b1aac10a49c9873a38a24e0c23d139244621e0cdfb0781256636f89c08d671ddc35946a18b221a82348c9590d2123ee97c8701103123c640f843691574bfc2a946a1990241aa17dc2fb054512ee21b90cb25fe178487444378aa610dc048806c84430e048a690e084230e0495e8efe831f063c4788eb105023f7a0c7cff909763f520c3c8fb06fe061c076837f0ef62d220c3c8fb170a063c1bf877b069a1bf43508186831f0dfc5c28c43044205c410888ab031d0f0e1bf8e62830f448472483c30a5e08440c34c43a53623ea61fd22b06cd0ad67e88f05056a3fc2605c37f1a912e1647d837f0ef62e141e04bf3a06240bc20e8ec0970b1b9c47d4841a3fa349468884f11939061e739818687ff21041ff4493872e124a56cd26307810d1608b834515b12de64eb864e81d70e7c0758fce831f088c0c74b75858a45d2076c353009a05b403f80ed1f9d2d663978368969303ac70c420981ba0822573cdb522c9286684d902b0cae42524efcd230b0a34c24e0c13106991a463489054906b1a7441a48fb9c92120235ec2f70d79)))) (q (q (ReplayFast.packedGroup 6 0x2fc1bf8d6d243e0cec7248323263a0c0422491b311551126778870d14050c8e2758e1684bf2c5c622825f0d1e39240e98b31043a1c4c05f8d0306460c046ec8be315960eac5bf43239ada0dfc97b87e5077d097e62281d31662392468e83231eae1a1c6b6921f18e21c1c16c825f011e3b0c22484869a3b074c7ab868725ee31c66b6921f023e04bc63e8c709407280c1198be29a072e1c33e83ab17c531c6383912507a12f9e1bf8d329663074c62292431dca35b258bc21d000a184a376c6ed1c55074e10e81d2962b218c58a8e1f160235045ef4b15924e3862542c50f14f929ce046809108ad074e47587351ada04ac0e9433181ea0cc2217cbe709e610ba380c7531c4e125c41e443d8e0210f24e0c15506d51e263c484f3270104a60948e54932f19fc56f496d8d1e438a455cfb9140208cc5f044eb80a613aa439ce931d1d205e4398ade8d5b175434284730d5a44623c4c7890cee32da13ec42304fa3aba3c4d38109e632e239fd2bf20b51c0e33b91b2819f31c46bb8d8d07a6033a0fcc575003204dc0fc46e9a58e445c29940b5816a2c52372c5bf0bfd15161bc8d3289c301c44cb426d84da22aa1fbc3f716e1101653984f915090fde33f8ab6867b18cc8b842ff8cfe2bf202bc201182d001602b8243000a261403c400585fe0ce402b8e1b0e0e4c2c1fb800515d603ac1ef833d022e1cd4692433d80ae0bfc38180051c362bac3838ec926160fdc19c80eb013a1b947e9873507be1c2437e8353067a15dc2a2840509c21e22202c16b080915162bc85450e7d1b9634686d10dca343c6c182da867b015c00282ff0672386c5758707261603ac04e83f70e121bf4998833d0dd213842bc92790e7f1f2c3478d0e8dd30f7c25cc7350f110cf61ef87350a261e2217fc057000a0d44374834b0c3a015c00283510696386c39a87510baa4be49a2833d09720bfc02d90f50df6343c990815d02ee1a3c681873f09d11ba6075924308fa211230ec375013913ae0738845017a0aaa19ed2f900b61a3470d8d631911001602b8e1b000a4c2c38385d70bb23b0c1a8400580ae0014121c0eb06fe34ba002c0572642027447a85d5000a18cc7b08735048a090c02b8ec9000a3d8439a83df013a270419e87090dfa1ba42bc872d0f110cf63a8811f00b63b2470d93951d861c041eb861d1a1d090e02b8ec9000a18cc7b0873512da090c122cd471661090e4b680571d9202744e083531ae21bf438480051ec20f7c39a86e90f1215e427584e0800b015c764868d1c361cd4324800507ea0fb41ba890701ce3b0c14f809c80af1cd412289850256317c1bf88eb06a2027440b8b170e121c0c37e833d25f223d4342848b19163474121864900ae368c2b785c10d6a15326d1c76903aa086c3bf4c8b8f0e007a58bc7070bae176400a4245a64209124f4c779259d1ebe4f489eb00e21eba167c6d30b2a343a122c8eb0e6a074e0e98245059d28863408ab68a1f1a0451e446f817e3f22167c079059e03ac287846f0fb72b241ce89ca8a1f184c912888b10c61c4c3ed8e2b0a1e0eac7ed908321761df4645450f90f64e14564849d0b161df42878c8b124e39346af47db8d023862167ca39059e02fc82d461397ba0d5e1d58b6a859f48944458a7d1dea28f2122c1d300f209141ab82cf08de38a41d59082859f03ac3ed82cf20e50d5e389873911221d6c44581d300f2091451086130e1a1f6c46783570caa209c4d990a3132d28860758e69243d0d5e0758ef12572143c1ab48cf97762b223edc0eb25f20fb41fa86df243d184e82d8a3901d638a45da82cf95d6487a122c133119e225a10ac6830429074e0e9927c829f053c9cb41d3859e368c6da8d6d03a6045c30987130dfa09143ed8a21162d36d67248ef0962f4894445870d1c52275c8f28bd713ef08cc4fb424581d61c4c1228db51de23f2423c8b169b6b489444588631c52275c8bb8a39132e47944938af8848b1d541228c6e9b47184c1678ed71342460471442cf8c26074c38480bf026638f41674a218cea085407642cf93423b5c1678e288c27074c19e833b0e0e28846da80eb06fe39a42458aeb25f2180c83986130ec6368a6dac1d31442027497c83df0f11288651080bf01392c5e39c88910eb62c5c7158d5f20b6420c81c8fcc962f209c51c89972072276247dc3ab156d0b3e85d83ab2709074e85381d2848b479473a41d383a6487c5ab41d3a1de0d440e9921f025e1d148c0921f013a045c0978245162e0b3c31b8626859f1c4c47d8c6f059e3a9258bc9a115cf03b471448fb934238a2122c75125f21a1447a9197138244bc25c88fb0e0218749c482448fb73bec7158ae71471170688c8d0f054603442a64447888e2b220e9d21f06a21ccc2e087db162e26840e94b17a43e2c5a62acd5f20b63f340389148962f398c39985c106a21d4c2ea92f909724be421388f48fb71d4c09d8e4b00da36d22e0d21f0b820d4439990ef162e04bc731875100da1f6a58bc0ed1342382458b8b568b83487c2e04af18c7a449a2e0c3510e6604cc73187510b811f6e38584a701963cb463d434398aa0d0c78e40bb8fb607e402a80ba94e32bc453845c18d0a17542e04a6d947619ec5364c698da6196a123c83b048e24c2120c2411076030c13a482f8d0e20ba0ccc0b701860cc40cc47e187ae3b02116c7e10459) (q (ReplayFast.packedGroup 6 0x320c96d82a11b82388c37a877b10b614d415184df24410a8e778865d022a045c4a18b3b116a443a11ec86724f21d4411e828b8dae391a11ec0cd11ea1754344855304ae379a11dc689071a44c4301421b80ce022422d91ae831b06344c281cc842b15d46bb91f50a96126c47241f98da21b3a0e6c3dd013906360c688ab039a176c397875126ad073639785db12ba1aac24b82150bb61d447ab89491c61063631385e50bb649c4355898b047a18dc0c6895d0aea04e46c481cd02fa2cb498086fb26c6131a0e6c1390aea2c2418a82550f2106362ba862d0df637cc26087f90aa902ee7678ed30a723a7a05ac21b04920a2c3d3881f0a6a18dc32088b1055202d42b78f7f26764d4c0c6898516a22d5c38980bb1566073440c88070721073638986f3103242cc19b8a2081772d5c05d88190de60cdc5108ee081771cf44458819100a21541c840b591620aa43d3821b0a6a190440f805500b2007400c823704920a8c05d81f9019a03442ae912d089e165c0e68c7b086217143838e85237607ec4c28b51016a4e6456d823a816b3d3c38990b30f421a0427f80b4916311e410d45358f4e207c02a8059009e37a429a86af0ef64c04458817d245a44a40db48b18f4e207c027805d0872086a42ac3ab165d206640c8bad1dae21544ea8f471c3d215642a8ad31e8e2b5242ac399116a3c8a40ccbbf074e2d123d3c21b011e08dc31e82a910ce122c5a9819f0b29086e10d823709af2a9c151421b89ae007c2b9881f04363e323d0cd111991135e3b984d70c761abe11b82a31bd20aa435786830dd5135e40f805900aa135c530823710aa0a8a26bc0bd1bcd135633e87a087a301b41e8440b891e29d219dc8190676379a080c48f0e3615942bf84ef1e9622c426b88ad115e22cc41b87a70ed6355426a85a3008e04042058c4894a3092c5284a61843625d2169d28905a616c216bc88b1112212c85482d684db37f41368f2a94ab03ac52a8a60990f13347df400fa2fe45a42698461001e05ba065c0cb04712c96796844f1a321142198c7c906612a9e05e8854852b0a5498c497180c2019c76646c188d61b024b0cfff08c2401249fc133127d23164b88961131e4794257c8c50ad212bc4b04a43a242016412989c10cbd0c36186830716490c36521830d154d31c612b887e98df2c5c8904c41840231024e0c5d70aad0dee31f837a8aaf1cc42ab89c1006503960728f24988713dc7bd4997932e30e21f7c5710a3e3da418d83ef098130463a8868524050d3e344863d212e0d3c60f8efc974f19fc34c8ba697cf18fc1be4ba79c0646da5c3c57f0b42369c73f48778d3221da5aac2351e552cc61338d45209d2ca66a492648c4b1cbc4c585350c49238e4718b27849e24c258bc72b0ee61d2c0af8f54962b4474576c52d01d50c3e5aa8e52826f19f41874125989a04dc092806d1c1d1c86387867d0e41179e33e85e6916322c47a547218e421a642bf918e896f12dc57e4213829a084c0c44ac59976102466f4a758e1e36a227fccb1193d110e8828443190d101620284f309fe29d250cc683190524a63a8892894071d4c6ae450f853e143a4e4c591143125b63a88b289293027c0fc49478ea21a1c105898091571d441059270913f374c1b4488f8ea62b123edd2a108e61ad48e147918d1636e46c486d11eae0f445d380008b4b011470f45838e120e3a271cced111d0f760e983dd09c606d2287c56f1aea02e2271c12b04322d2498082cd1f9d0f762f281b503a604ac1bf82191692227c3b28f8c864f30441ca8b2686331a0473042d7a51a25b4863418387be060a0fec3270ace402a0dac079036a1f9412481fd0eae2dfc3878713244a42cc44585c9115506d605f870f16fe07f4912888b0a1e1f9412487570e2642cc16b87591e8e2c5c96688630bda0f7c42586f10b8a0954127837f0f760f74598823317aa4e0c5ec8791036a377216bc7590eae27ec1198bda83fb1f94287824f04922dfc0fe86ed0aba110c778893b0fb64d4c38993a31bc20f7c5768c87166107f61d8850f055a17943f2824916fe1d5433c867d09c629fc44d87131292251c6668b6f14020b5c39c8d9b1122224c13085c70fd61d6c3b58615050a0a1c35386a901be0c642c181fd0b49138e075850f09c62f9c68144e38bca1f94488867d0a1e1cd4271837f1a923374321903d170d138e2f2850f1816138a287c7e504922dfc4e4850f134237147c886ec93931f9412485e51df61f6c50186ec8fb71f941248e391f71143e05f87e50bca143c5bf824913923bc437687db072a0e5c4d249c981d634440768c6f13161aac31b84fd047a0dfc6ed906c8a1f02fc5bf850f244a2c54445450f933242bc51e850f13912bb65768c4c85af0c94345824f01d618dc8378fe31e620b5a5f3c6ab26111ac63588eda96ff392403c4b31937e0eac4e54b1793fe08cc5ef4a038fca09243898a0321660e742e48b0295ef0c045f344eb89d63a42565d3870e792b1624b8c8d1589280e3898a0113323d444d247e5a6421f92494c5db10791f960e980788e772bdc2b489a48c43125c621433b8d0a0cea221c55f0885148612b873a87430e84290400b8e12002a18fc6d3063d112633e8daa867f18cc89a40b994e602e219dc0d11a250c8e19f892884bf188476541d3988a097c0028b311136489444581d30e1a) (ReplayFast.packedGroup 6 0x133e09984cf200631d407585b502ad133e2678749099e00dc703877321a9133e80284cf1c0e1dcc24044cf8e6a400c1ea8ffd099e141c7d644cf82da056475a8f630842133c131450787aa3ff42cf85071ffd0f5601b805b1ffe0f5439690030f224014266862c8f231cb41ea874988d203c490981f71d191cb609983d50a5e0fe4240863b200d0f5609980371cee0f5491c872d0dfa401c2aa834a8e3f05c47d6462d84c6107c31646cda5b2062234ac15b1d69199e0ac8fac8ca74ac4282462d80fe3ad22d2c41f0a1f0e9493343fd82da3eb21f3c69507cd0b7e0338ffe859723f47b141db876a08220d2c0fd02b63d8a07ac1b10a6206947cb40f382b23d8a074c1b11f2d03563b79008808305a47b1403781aa383407a80e901e603bc7fa8f051f5a3ad4041803700c2076c8048041007601d44058fd10832077426e90cf22ae1b4c7ff90b507fa17e416591c10c963fc431682df2002116c93d404183b6402407780f31f5a03a478280f51fea1e4c020850f1d6a018404189611415143e75a84dd200616ac80386d326a9137620f8ffe808303d47fa80e91e0a03bc75a81db20121e548e084dd0f62010415682b31fa2199c7f844dda0023ffc3c980ef1d6a01840748f05010603cc7d680f51fea116c50544b79b263e5a1e1c00f02be3d8a0edc0ef1d6a03a4782803701aa076c85a80750f2603d47fa80ef1d6a01840748f05010603cc7d68a0b08c63ffa0edc0f51fea03bc75a806101d23c1401b808301e63eb47ff846303b6400c20f92f314161e4a0edcfff08c603d47fa82e501de3ad403080e91e0a00dc04180f31f5a035421281db078649ec8e084b715c60ff602e90cf0bf20ff475b82ad13da3ccc25e8554896f020c75a803708562b8a1e1c0f31f5a077c80285ab1cad076e0798fad0786077c0ed900509ba3d8a1e1cfff08c603d47fa82e50d1e03bc75a80e91e0a00dc04180d515c610940778eb501ea3fd405b90cf085617e402e83fd005e0f0c28c864688ab1c3c33e865282471dcc72d40218a1e00847be81231cb20c2422a87350eaa1e4436688908043115439a8f4f0ea6048c2ae877b004227543c8888b10c6362472c92932099115622a8e131de1128e3aa9136842f0e0479d80ea8247143c25b85a5217e15747a787531de2048c3bb8fd313aa3fa47be8da1209a1d5470a871f0d2639641c080eb026a461479d84a322a2387c3d582168b4b15747a7875302461ddc7e989d51fd216947be412388aa1d247a78ef10aba1d5470a827b043a497c29b89d50492093c0918f471406387a3a4c3dd04f62752287c7490a1d1e4691284548e93261477845a58e56157470a8ef126ca0ce41bb8749049216923a4c72b26ca46a419c805911c5143e85f83ab074e2eba04fc68705b61f8c04f850e8e7b1cac1bb8749215a447a37dc1dd03c63e3a37ac2571d911b5e31f80ea8da315d409c896a8d5b18f435688668d9f095c7ac46059b1235a43b4425981d6096430246799ba614dc1b9821d16ea1fea1c2c385102118b62ca92af09021fe41fc87a92266362a2cbc0dd0fdd15562fc83f88a971c3431e922515e6486a17ec61f05fa37da283c4cd0a0d14d62bf8e971e95141e20d9209104a19c42834525879a373c3cf8096898b1c5426244df8a72213a26dc1b11e3502d605a8c8a898f004406891ca89874a5488c420d82660834261449b8eea347a1edc67f236d0ef60af915686c31c9c322427b84ae0012134c0eb184e0e8c5e8422f86de08bc0758bcb184108be1b082670d1e098c38e85c704f60ef43e59087216616141178679191e09a464843bd81d604421b0c64706c20dd483a436f81d6308c1d18bcc86c3098c38e8c9b0e72222c4318361192a0a2c64c436181d621b434f83a3179d0c5612481d284c72f1413142a386ee176c3a8872f22423d5c4a3936500b234c2145d19904f70924990426381d6306a106c709222104fe59183071535044661483a317a5042e07c813e80fb02443448467047a175443388f500fa15341e9810b08f21de423f92d725b6202445481a1065d042e344823d10ce0f4c048810b0222245a0a3cd091959044634492d50479042e04884670d1208f42ea88f510ce15341e9805d021623fc465410b822211f4344823d0baa219c47a84670a9a01f437d820d04a6098c37d842508ce1534048885b021614cc3b292db1c42051c27481150e660d243e1410b8342042c71084e925b61dcc399420da4c608d413d885b1c7e262c3b28d7f240d0446344823d10ce23d4233854d00fa17543a892d7154e0dbc2418497101203bc088820d046a216c082810b12b60d840c0420d8d1208f423388670a9a175496b87510ada08341459118841b0834344823d10ce02441e98e89122d0836344823d10ce119c3a885d511ea153496b849700fa202408882630ada0a8c399852504a60832151c689047a23d41298689047a175443384670a9a4b5c1e9856d01223582088c70b0472044442d423d9d9643041ed407d90ce23d402e846701220f4c2ea823d062a03c403e82a309b6232a18ac77925b60ef2151c46710ce153434485d505464b5c6bb88670d12175415192d70ea249e414588670122175434485531d123222151c23d08ce219c2a6854f11ea01741e983df0baa1d4403e857901221a24212909708f211f471080f11056))) (q (ReplayFast.packedGroup 6 0xf4c2ca90070aa22294373842a82833ffc0fd80091e663e5c07d81af03b2093475a803901ba05043ec87d723ba45bc03a819702ea42d20a0c1fb1ffe093475a80dd00123ccc01c8f9703b206bc2768467087600dc102859d09061064212807524523ff43c991dd123245a48bf81e5028220b47b181f712c109367cb8467001200dc219915d090640142db80f51e0a012c0e780a28363002479981af01f6400c0d887e71d6a08c60e38ffc83cb00dc23380091e661f3412681e51fea0f1c9b341e583b200dc45481d720123ffc0ec808500ce118c7f041d785ee05b47fa41c787a6014421488bc8363002479980dd267e3ff42ca8fff0a62107c91441758a6216520b8c1fb001213b40c2416d81c2182a06ac4670b3a00dc0b68fad0b7a07b413982dd03d6400c041809102e2036c7fa885701a905c6266846100ce46bc8f191ab0a6248242ca8ffc82db020c230806700123ccc01b81df01b206e43f7820505ba1f64454918903e63d8c269927481eb0024799803f01061184033859d01f607940d980e9200616f47d680d9258a23dc3f787d7055a0b748b78197049a14c4146928f1d323fc2074c0091e6603ec23084cd109e14c42ca8ffd00b748248d887e680af03e40b74041899a134c0209002801300247ff4049807a4bca004c0e92006016c7fe841b009200dc4228f050012400402b8f6302b63ad415392670b4a1e4c266878102b240148b58fad03ee03d202bc0092002116c024805b1ffa03a4801841b09a220b42a388250a6243ac0a08deb1f2d002601b8049108a3c14074900300ae16740b68f6309a200244b085b31f5a05c494c8f9682e33d74962416d81d2400c02d8ffd083601240ad8eb524ce1e4c8b49209200a46d41184009809203a4801805b1ffa106c02b859d09a220b441290eb0ce605047cb8105001240140f485890a6206a202dc0e92006012402b859d1ffe49ac782805b200205c40b68eb524ce16943cc84cd09a219bc8028f630b6607dc7d692c5096d05c67ff80e92006107c0df405b9ffe03a480191311d6a107c07491311d6a0f4c8608091009249ac7828fff00b6400c93387930f3245fc337867102e212a473b8401084e23d41978103020a3d8c7cb84d1028105c607490030092015c2ce926f0a063d8c266810302b240140048f97258a3eb2079c1b10a4903a60798fff00ae01242de85b70b563eb480281711ffa016c93584bd1e0a057c289852b1ec6134c73b90f5225e401c015843d0aaa1f940d480e9143d05c602b85bd1f5a16ac80281751d6a03747ff841d007a01d41e1879281e714a402b404982e23ff40798f05038e3eb40e18f9703b2015c0d6859d00923ad401e80dd040a1f640d2d1dd00a742d403a40499ffe05c47fe83cb02ea400c03380f31e0a071c7d681c31f2e07640428053035a015c01b8e0d014a166c0eb82d1059a37bc2d88fd11fe24014024822b241220840d2858683af167401b8ff501c208143ec91ab2412401423481d7090905c60798f05038e3eb40e18f9703b2014c0d6805702e206fe8988eb482e33ffc2ce8e0d01ba08143ec866f23ba05c47e882790076107c7fa900305a2081a0b8d2411c1a4b9c16482d31fea3fc44b0929081e703cc7d683fd1d6a05c47fe80571c1a06fc80184bd084a081c1fc85f5200d06fe06b81ad0b3a3ffc20f926705661e62079c1711ffa06b402b81bf1f2e03cc0f085b30b7a401480193a10f7e45bc94085310a72165480043fd82e23ff40b6c03702ea10a40ad816d0d990f5680482e51fe905c60b880d701b20ff475a417180ae05c480183d51ec605d41ef81ad0b3a3ad42de8fad23b21cb43ec43d582e20f52118cf9700ae167421092670f3219bc962866682e308c47b181ad1ffe106c02181710d290ace33781dd040908c63168057043e06b4159882504623ffa159c1ad00ae1674875866f028247647cb81bf1f5908c61e5841b008616749048413081e475480286070166118c80085b320123eb447b82ad10ca3fd415992e91fe105c693380d710dd015e0958037108a015c0b88eb503af10d480341719e0a020c0b884670e923ff402b8419006e018493380d70f2647748b490070862400c7ff9209200a121c37386d31fea40241728463235e372c0eb84cb01e105c60b8823107ab057c801423182e2056c75a87491ffa40041e6805708323ffc22d83d51e0a499c2878793099613343c09005088211a40fb823087ab400402b8fff08b61d247fe803702e2056c75a803d00c2022420c808b07aa06b40e381c31f5a3e5c06e92f323a607643c990050f0611a40fb82dd01a505c68008057083200dc7b19007086210d48018fff1d6a13443c8850f02e11e463a48ffd007a015c20c81ad054e3c140e381c31f5a3e5c52392f28e93015c38fc427200d18b62688ffe899f13347ff43d5806e21120e5c83325b905c64228f0480af133c38f84cf02ea0f5485a817101d631b402b89ee82e307ec0b884cf006e38340ba8eb501ba18b43a481cb090221ac201474987aa3ff426781751d6a00f40d68f05012e1e8c396d1dd216a499a316c3d51ffa133c0ba8eb5007a06b40e18f05012e1e8c8ee862d24cd05c626783d51ffa04cc297817102ea3eb475a872d099e05d4316472d807a0374265803700ea1e4c8b492391ffe2584416462d87aa42d2283c64b200d) (q (ReplayFast.packedGroup 6 0xec800808900123ccc01b80ad1d6a00e406e92f301c61e543cc82e305da47043378ff5126602c40fa8f051f2e0b1c0d7933f24823ff2056c093201201cc80281fb001200dc07482df015a0bb406a893281d3401403981fb001203640708f051fea022c42b80d583ee0612056c0932012077401d9001011249ec8e087830faa02b4058c1dd00123ccc0dc89ed02da080c1568ff507622192049c1dd0076400404480091e660bc40498ffd01623c1401f80d901aa06fc071c06101c50356039900301aa137475a40d581623c140048f33037203640498ffd05e2077401d900101123ffc033927b200e47041c6828d13d902c60498ffd200a00dc70680d5083211a4058924081ab0bc40ee803b200202240048f3301aa3ad4030803901ba038e89f92f281ab024c7fe9005006e38342349241085202c698985b10905024e16f803b20020224039900303ba0bc40248eb500123ccc04980b11e0a0364059c7f524f502c620c8976812700ec800808900e6400c0ee82f100923ad404980d9015b3c144239006812700ec800808903ba0bc41e680091e6612b402391af10360f92024c0610842037489f804880e740144b48037228d018e31a812280b7018c0308f6300ab05a475a403b80aa3eb40a0803a80ab09cc01d404b82de134c3e38829105900ee0398f050076012c01b80a300aa40148018fff00123ccc0498f9701f601cc78281ad00b604d47fe403b80aa40140498f9700e63c14801843b006e383475a803b01be03747fa8fad08ce20cc7ff841f015a06b40e480e90dc24ab2056c4cd00123ccc93587e51ffa12b4329920880ab11b40048f3301263e5c07d80731e0a400c01b80b11ffa015405380a501c606b400e8eb50fce4cfc22787b7015a14c43f9405580123ccc0588ffd008e11b40498f9701f602140398f05200600dc15680b3003a012c02a844f230e3ad47e885310c9a018421092291f5a23b416e829d1fe208ac14b87f10c120f2c7ff40b381623ff423680091e66024c7cb80fb00e63c148018037014606b43f387b7006a02cc7d681c901aa472c2988197015a07843dc8f6302c23ad2059c0091e66400c0498f9701f61f9c3c280b303ee05c206ac64d035a3e5c0048037039e23b414e829b1fe102c603981351e09024e0398f05087600dc70684670126401406a8549016206b441180a3118e3ad401d801d01be03742288ff51f5a1a1c44290c91ba102c606a855100e63c140499005200602c45b081ed104649ac7d68eb523a63ff2058c0d50a9200246bb8e0d006e01cc7828093200a119c801843b1e6622a405888230146231c9358eed1d6a00ec00e8ffd0fca037c22884ad14263fd43438d7b1fd237d2058c0d500e63c14049900508ce400c048843b038235d47d681df0162114408d8eb501ba00ea08dc64d05ba012c0718033055a0a741138f571fe20a5c3f681d68163167c0048f3307920f4c7fe8fff095a106c26680b081ab01cc7828093200a119c80180091e6644942a6844f03823ff47ff83c91f5a12b420d93428127153c0fa92f5005e44b2039d00300123ccc049803f00e63eb406c81b901aa40140ba8f970a9e16547fe84ad034e3d8c08d859d0d71069e8da89750d7105d60398fad01aa40140048f330372400c0b881f701661e140d840b38fb20792039d00300123ccc0598eb501ae3ffc20f926700e63e5c0d9933f04f205d47fe407381663ad48018fff083e499c3cc86710f2a19b43c99169087601cc80280091e66153c2ca81a71ffa132c25683cb1b96234428283e908c61312059c00904623ffc80181611ec6106c059411d8da64022059cfff0796002479984ad007e13440e38dcb016604720e3c4ad007e208433683e481eb489c876920881ab10ec03980091e66400c06c81df0372167c10281c70fb23ff48d582b680e73ad406b803ba00200247998eb5007200dc233803b0906106403a879322d21c7c07a90028077400c0048f331d6a00e406a80730f2645a401d80f5856e3ff201dc46700120f4c2ca90c11aee03d423c803b22c24b5c2ea83f881eb00dc89c900681ab119c75a8009006e0b2c2ca8d77056a44e489492dd10663ffc78280d501ea3e5a165d00300123ccc01c8ffd084201d43c982c9a2d20ade9048ffe856b0f4c23c803b22c24b5c1fc85f325b90ace1d2807480773ad41598fd1006e1b1437386d31fea10ac80480df05ca00ec3cd880123720c5c78282ad1bf10ace21380371c1a17e415a84770ef21b741598768856b17e402e8009084e0fe496187f906361474283428d9fa20adc7fa828d200e109c3738480851b3f4415b8ff501260ad401b828d05e60ab4075832a851b10a423c828c8567120c2b883f8854f203c7cb428d855a024c01b828d23fe0ad2146ceb51fa23fd421586e2826b00dc52e809107a604d46fc427980123ccc0d980fb0f2600d40f1819684e7119c4b49368849b3d8c08c81fb03b33d8c00481851ffe4574846411980123ccc07c81b9007e046479341419ffe119c01b8e0d0282076475a843322ba1214241900501aa3c1402580a50b36208a0ecc1411ffe0024799806f01ba07643c987990cde09340d681b91e0a4494935854f216a401400782ca849b119c01b824d12d2120a126c59d0b5608140ef900483b303740048f33007201bc2338037254e01d420c90b5090a) (ReplayFast.packedGroup 6 0x1c140a584e4807700143948a82801f00143948a8311ea0cfc007400d907a0032007c03b11ea1ca4007403b91ea00d401d8267007d00ee47a803b006a0cb488086bd124a406201fd04f1dde0a0c7f7403b8e52001401a825122463b2434683f50ba60bd401d803f0a42039a01fc2c71d662a0a01dc68d04a223d474840358e5200d4002803f0076023c04580410d1a0b62020c08b011e381415788e0807700d401d804107ea0fb40b98906808300d401d8173264900ee3948035000a01045de8cdf001200fc47a82670075010601a807b0852180419e85d9138209da01fc03515e21e1c1fa842d0e0e465401f8f0f107500fe01a8af1085a1e1c8ca8689000a1ca4047808b05b223840b38c76806b00fc01a804f1ce600fc28b91311ade1c1488d88ea807f001c020803f07da00d4197403f807e001c020c5b511d500fe4338517006a013c41d85fd0ec61d9c197892d0cc60ae42c584e902c2170a01ac429006900de1bf80368077183c83a4035806a013c01bc02f004e00b43dd40358a2e219c2508007177a1ca40b9814b223619748ca86fd229e35c41bf832d013a29c459840138776114a007c0051a8900260078fad002605840078fad00263ffc75a8009083e0594801400980123ccc01c8037035a00d401d90011ffe0f3c0078fad0a1e4d04782915503820a9a01bc035001e3eb4009803b20023ffc0048f33006e058475a81652006169420f8f0523aa49ac4128ffd0ce212b42828eed0fc900d60078fad002607bc7ff84cb006a400c266900501e23ffc01a9003099a401400785b31f5900d60078fad02ca004e7ff800f1f5a3d8c009803509a205ec801403580123ccc7b180f9007640047ff83cf08b6019c0078fad011201043df92a5238245ac20b85310c9a00d480285391f2e011c0d681c11e0a00fc04b80db0136161c7fa82ad044e0a4487c8ff0808f003c7d681ed22bd00d67ff803b20020f3c22d8f63006a09ac02087bf254a105c2e6916b0a621f140c991c122de003c7d6803703e2012c4998ff100a6011c02a93931f2d01561d8868f00764004705853b0ab61c8c1ac861080a7003c7d681f1006e24cc7f880091e6603e40d68053107e3e5a029c1ad001e3eb40048f33011a07043da8f051fea00fc06d809680973ffc01d9001079e116c7b1803504d601043df92a5082e1a7c8044047801e21447d640419ec600244bc8f32806b0024799882521d625e2009cf631ffe00ec80080091e663ad401c8047002601048ea4013808e00247998eb500723d8c07c803b20023ffc1e7845b00ce003c7d680890832107c80190070336402401a900503d205bc00987bf0f8e089c9528829082e09ac326909d0d4636f406f80d71fea3c1416390f8806b003c7d680370069011e7b18fff0996134c26890052006003c2d78fac8083209441490eb0f3a2a8c93a40358b6648e2007c07303be00ec80080091e66003c7fe8047006a0104025841908663ad47ff80dd00ea477410d404b806a0024799800f1ffa011c01d900100e611740ef808900a63c1402a804b1d6a01840d291ae80ab037447c4053808200d401d900100e611740ef808900123ccc06c805b0165012e02089771e0a05a41264041a006010442180091e6601cc0078ffd095a167c26780b10a0501060078ffd059201ca01ac04b006a3ad47ff804100e500d60258073006a3ffc2668969200500d6037800f216a003c7fe80731ffe02bc16e803b2002117448a860705c63fd401a86db0d8100d6804869b200e00d4134404b815e0024799800f1ffa011c01d900100963ad47ff90b50565012e01d9001001e3ff41e6807300123ccc025841908663ffc7c190028097012c7b1800f1ffa01cc2bc803b00123ccc02980fb1f2e452c47e8fff0bd6098c20d809280a70bb40258f6305c63fd4047805300a9024e0b4900280a700ec800807308ba0024799885725e207cc2ce8f97035e137a025c00f1ffa002479980731e4e014c75a81191e0a25dc0048f3301f200ec800845d0832012c7ff4053a1d61e6405780091e66003c7fe804700de014a01ac6e70da60f52007c1fb0012003c8988180801f44c401a8f97001e14c48a5400fa2623ad401a8f9700c2024c01d900100e611740ef80891ffe003c04a857f0b2d003e89880351f2e025401d9001079e003c8988eb5200e03740308419012601cc22e81df0112165c10d927b0b3a46ac952826b088a1a7c08e8480812b07cc046803705ba034c235805585e2402201aceb501ba0024799803900c2024c01d900100e611740ef80890a72163c43887cf006a1e9411487d505ba080c1d883031fea21d478881cb055a0254782400f812602b480180d51f2e023400781f300aa00ec800807308ba077c0048f33006e018401c80dd00ea1e4c3cc91690f0237c433782dd040a034c23590091ffe0f3c8ea84110af61a8c222400f80e600247998f6301c63ad401c80dd00ea1e4c0078ffe81c702b4801842503f60934782926b03b2098c28685130a324d6400f848081ab02b48018073007640040048f3301f614e491488711d6a1f348c481691ec605bc7ff40ad812601cc0ef80091e66167c0df803925e6477c6e3409380123ccc0d681b924d63c12039c03b200201cc22d8ffe80e701cc801809309ba02b475a40b188363ffa049c093201207740399003200a))))) (q (q (q (ReplayFast.packedGroup 6 0x184075809d01e23e2c009806108f203ac0028257002e036c02889a10a9600d438980f31c02102433d8af880a31de407880b309da170c2ae80170dce036c03080050bf2014400983c5013a095c4d0854b06ea1a42079c0170c5e2f7c071c3a31869036e00b80758c763ba2030c0170c7618bc01a847901e231cc56280eb18760e9c7c58b72806b005c0788013006a11648e586d300ed00d600b86d3002e18ec317803519be014423c80f10166004c15c86e700ea036c03080e3207e410c823808918e62a0c0f580f31bfa3fdc211826105de17e481891af122605ac8c481771ed6042c79f40f3a08e406c32b8ce281c7036c0598017002618ec01a862f19be2a0c141828101c61a7c67140e39fce404c832891106f203ec61d40db8166014400b86e700ea004c15c8035061618bc31d86891dce3b7c6718a830cae3afc6fe827d040e038a03ac0db1d4e03847624035802e03c4059803501e61b4c373807700ea036e06f80dd1f6d01de03b845d08ca422203bd08508be424203ac77900a20c2c00280f301b6005c373803500c203c4059859d00ea01dc7e3904303ba0ed450587d5041101d63bc80510616001407980db006a167405980f1002e17e436986e701fa00f4009807503d607747e340db810602240428f211f4e3f8c94481c50ff901d6170807505de411a03ac0610f060b843c987d51f6e01d4104903112260ec40bb816b013a3cfc7b5835525c501de2ce80b301e2001400b85f9006a03cc36986e701fa0144317863b00ee37f4488810d1dd23f8c1ba80da80ef00f4030900f1f623fdc809808903be0b94537859715c61f540d682091fc60c1c03b8f0881fb018483b907920763f0c83e80e103be0b9453787d503b503ce00982b8806b004c15c80170dce0144762800500a23b7c0598ea701c2038c185803481c702cc0288ea701e23b8c0ef80170bf23b643bc859d0b8611fc2b98eed1cde010c14c80f31d063a8474083490311036e78a905d12e23eec830901f2062414422e81df1b99035e00982b90d12004477940178d12035c00b851f08f23604008803481af005c37f80358d12081a00bc689006a007400b801b04b63b0c48285fe806b11e4344877901e202cc2e185710ae6004c11e805101fa17f489780d701c603ac367809d006a0dd4109915f01b5038e23c80eb16ae1a243bc80f10166170c2b8847901fa17f4897801300a215cc367803506ea084c8af80e281fb02cc23c80510ef203c42e185730ae21a245ad847f01461be42eb85d90e8e17cc32d80fd002631cc075861c81fb062c0c480331d02046c45c405188f203c405986890ef203f408c85ff224e1bfc38386f900a2221c2b89272823311e408c411b9f4a136c7e040fd88f203f408cc47f03fd03f6406823b009a241207dc3b51f9503c62d486890ef211dc30240e98cf638a2073c8171c51038e7868be481b73094786906920da41c47d2842f0a7224341f740d7870643ca06ac6f90d2d02ce34489e90ef211dc2dc86048027004c12d85d50d12180c2ff8d19059d004e059880d08f2004c057c0eb182e0e8c5e040ad95ba0e8c5634013802616dc99840138ef23624059863b015a11e43bc8e3f0026175444187510ad615c406980af2232343c6fe8595089e035c19c8b2501aa0d8c34840d78e6609140db818f135103561ba8366815f15c42b58573015a11e4634932f24d602ba069c47901d502ce056868908fe17542fe8479266215cc2b5857114ba1654057c3fb192610fa056c6e708f202b434485d50bfa1d443bc8d9f25ad02b62ea868908e6343c36a8de911e9004e23c80b304ae2d4c03e838d0ea202cc2ea92b70cbe03ac0db80af0d121d446ab80b304ae3cd42ea92b70cbe1de40568b5516a603ac03e85f904a6053c28988830a12034c1a48d192662113c01781a90b72091400940d3848a455a059d3210baa1e1c07580af016300145ab40af8c761442056c6d91c7d000e7d28fc1204640dc0018f1a813708dc01ac2a521f237fa007c00f04a600d42458438812b13bc38887c081271c3c873865918d609243af84b280f7146c1f9813b1afa00c412791ee80e7124416b405b84c2002202ac72b2335014e38a89b90c29013e3b98e0680970c4433e8eeb0fd21ef414240479baa0022020c6d7042100fe2e383188077003c01a8143148600ec0048355006a132c046808f0102022c0488f1b1daa408c8348fa501ae0b9c0a8803f1eee41d40f080fd23ad00fe95b80c5018600ec5de86c2807700d420c803b0c0e25c401f808d011e022c0488f1b1daa408c83490631f4a035c208845b2356078c976403f8076174c00782350fa600d40a1865e8077003c01a89111bee030c0a18a42801f00d40078af10f0e456c34483f5007600fc02092dd0dca05541204041807e00ec007878715e200d40208eb306be4dfa020c03b0e520014007915b19be1e1c37f870511ea00d411f8041018603144c886c30d3e4062020c00f22b61e1c38286ff047e00fc57883f50df21c1c41d815506e100fe0078475008200d401d800f0f0e17648ad82771d661c1c19288f511d643e4190847d15e20fd423c86f9007e034c9bf82f902a6091a020c0350076003c3c385d922b609dc75992dd15e20fd41f684790e0e471c28b8bb91cf235ac41d8ec3077249b201fc8eb0f0e2bc41fa883b0df2) (ReplayFast.packedGroup 6 0x4ce408a82390066052c2734115a21a142c0d8814b024204540ca89408363218447583eb092a4ce44b241a18ea21d4c3b0895520f600420c5c77b0c5505ce2a9938f08e50576045808f011a3c3473388d680b70e043bb874f00b61904075405b9c9206c46b2824903161ddc0d084490e9e03ac31f86b3223a3754703815d00b62a4a0aec1b11aca09240c58777034211243a780eb0c7e1acc88e8dd502ba02fc0e5817300b62a2a0e5c05b153d06c66b2824903161ddc0d084490e9e03ac31f911d16d5068605f81a102ba06c47248cce836305cc65541a183161ddc3598e07223a2e2c6ea805b1501063e32a8c08831739243bb874b0dfa0d340c5818f0266328a0c7c18f0eee1d3c075864103161d2c37e86b3034234346d28a0f006a2fba0d0c7770e961bf4883418f83161ddc3598e07017e33aa0c5c7770d66381c65a86b302ba05cc7248cca82e7355441b88590aca13bc2bf8d870b4505763bb874b0dfa485a096c4ef20d504065fc83a31895033e0da8b50804f040401384f31952033c3f28249004e1c5c6f140cf804e13cc00b8ca4804f32dc0968027019e0272096c0171965009e724812c802f009c09680130f12005c13d8e49073638a2013c027025b0404096873509c6255c63a8a8902ba02740e68cfd04f6001412d82eb006e4afc0bb8d0082bb26149909225140e0924445839d10c60bac8cc827b19f904b600b812d04f60404271938d19f904b6080801709c603a41754101826602fc86d809c8047261404e40178046005c034c98519e60272013c4ed031d005e00b80270e6a3822013c069002e008c27680270e2e41fc6ef83df02662922013c017004e01a42e481b50eaa2bbc1248d5880d3005c4ce8017004613cc27c80690ac6328457a893f1fb101a64fa8d51127e2e82013ca1b0ac6345a00bc4ed0e6a005c01380691081009e3aa80270b923564016c2490fc9009e00b802301d604042028c3d18f206c400989e0802f008c238801700461d4c01391491f92004c7e68693025a489401687cb1122357c266875b0b9a25ca096c0131f9a157404e90831f02062c82d402d8ba6157439787cb0af229cc096802d00320d0449840cfa44a222c431828a802f13b40678017096a009e3aa87e52292092471c401789da033c01187530026005c0ae8027003200bc252817320b645243498c550ba6399441e868d2106062e0d3873a82e728742b48cee82bb008c00984ed019e24e4096c12d0c663152096cfcd229204b42e98c54802f008c00984ed019e15743f291491f9a17e42f98693002e24e4096c92b0e7e1cea00bc4a5031606843e58579002d008e011844300420406276806880470084276908f0046008408080211e524314833871307be377c66441018abe140427b82631f5632ba011c443004215742768873025a1324011850102e5008e38983df1bbe00842768023199103ce52a8269061246fa071c26119a502561c1881080a33e14836815d1ea500d601a83a3012900d601a80510202038c1d5838516da14b488e40e380a2040401a83a300f230d431c837c80a30e5c2b380510746038a028c051042e00d2071cc33182e3ac438784f50f81025601a8567012a01440718c1709ea03cc29a40e3842e014204ac035020202548d280e2812b00d40ec83a107560e8c5b1837b185500d60eb80950396040466f81d9006a32b20ecc3970ace15fc2778d53106e3cbc7ba86752629072e0eb83a301d630ea04ac39703ae159c2bf86c519b20b543878721038a0eac2498cdf10b22dcc6638095195a223c0e58c7283af159c0e7c57f188500d608085672102073c0c890ab1bae2134349888d26b6337c01a8ce2839f15fc6218cc682030e5c2b384190d32468c39088ad115e212c44690ab26b604040e78cc719b2420465641cf88321a642b383970e42468c4568101109642ac0e781d7074630aa0e7c1cf03af0e8484c8cbe82030eac08041cfa34a3292028c051074603ac60b405180a20e8c0758c34839713d42d0405189ea01420e4ce350da1071e6d98361093506ee1cc86810f2e06ec775410b9e7a042a0e2c70f0fbd070612782da837f19dc0dcd2250d2622443c786c883630c4438140518e3a15fc02841af8e2e1cdc7a18892831f26140c741a98a360fca0b6c1dd02d9069e38c8848814f257450c4025804a029a0d2c5df1b2d066e49d8020832f19dc8c241938bba0ac2084c02f0211063e2b98724831715ac37441858ea60d0a0bbc25b1ce505d62ed862882e713dc1314171a44a22443c7908a82df0ddc63741678c5e189a0b2d2d31945055639c888b11221e5c3c781538f5a01ac8c8414f87da39920a0c0d1089d04ee341801f0baa02d433286ac826b14dc1b981278ef6048e5948c3e823b0dfc004411b9baa016a08cc25118ba23d4275410d8c623f5a085c7730c6a1a0c35592df1d561baa07ec383041903ee3448ae081e71a3c73d40f180261212073c127027639cc72840db9b5a0f7206bc5d5212d034e10e83dc806b0fc401a406185f61702028cb870eaa21da01ac63310cd005e12f889c80271a244f4801308f2035c030800501b6005c83f803501a6095c02891fd01ce4914059c3a3119d0146009806101a648d404e403581d6095c4f5401780a2036c00b8061000a035c317847901d6095c4d080350eaa25fa01ac01308f2)) (q (ReplayFast.packedGroup 6 0x5e430837506720d3439780a700aa390c8368017049e095c497934924e2416491a8027018d005e053837520da390c19c834d023e016443080550e5e000c19c80eb06d2189414781110d12174c00b85fd1f6a0232053c0a706ea0682053c0a706ea0ce41a6837502be0d9a053c0030e621cbc39586f9130a0dd419c80eb000e37ec6fe83651bee02f406680b70a5e0d346c980d1014e004c11740d194aa09a481b8f0d06222eaa05bc133044a0602055c86d0d3e49544f882011921021e001836e80a31cbc0b18f6f0c45000e1ba80510006021c348887f21b602ac09980bd01a2122458b92350a5d02ae0af836714a637da028d0db0006021c34885b7028602ac3ff805081573dc443f8059023e000c043869102be02dc0a18207015603bc2fb8f6d01e103be3258050816f021c0a180b708fe02ac98c88b68157021c001864900a1017632380130c91014682c91a720c5000e990800306ea03bc09e833900ba4e940a190db022e04cc0af881d0e561cbc3238050800703bc1ba8339015603bc1ba813d067203ac0a1815d00060f5c395834d2642045c0af88a300a3418c76a841f00a1000e075800301dd057619c872f07ae000a046c5f902ba0cba001c37518e20ce41a693211e0205642fc808d011e022c73c800282bb39e40ae40f181e2120a077c37506ce3d54397872b0dee261419c80eb06960d3443088a31bee37ec05e80cd01a2364c93580ef129e432498985fb07fd03be1ba83671bfa000a043c0ef010d070e5219364837b4a7466f41b38c2e20d473540fd81fa04cc6c84019803200da0bdc17704b600da0bcc7731e9904fe09f8c5680ff098403f416ba37a468457241698a5a016a0b0d01d063504d6127826f053e44ea091c26101eb0e0c02340d986fe011a03fc30924b638ca02bc381042e011a026c0ef001625dc78d807f03fe4b640268fe520b23d14091907120c6118402b87a30fb203d4836816902f63ddc9cf8fc102f203e426980d90b7627b41018dbd206e0ab41d882dd065503d61e584ad083603d49a18f7702c23f02091c07f009a07fc00c8977026a317c09141359e8a3c6c0d68179036607c40d18fa48247418c96c905908d207fc091915d20d9048e276841b245e1f944f94057a3564624904906d02d2015c7bb41059ece05ac80a4089962a49a202fc95302660fc47b9805e807f0e7401f408783fe079a042c5810d4e1f2a041c67b23e5002e0ed800a810319dc32a400b801648940e6400b923e0734445800b010225343bd810501060f741b981230439020e07591510f160224043890f075623cc1b98083131a19e433090230c6e2512041c537022e0dcc3bd808501061a0c9a98d1922c619942ae8983246a257c46181bd1b6225ba082c88b109607340e981cd020a04d41ee81e0826b0214041808706e614dc33c8f0b1f32070c6f54105839a02140449353026a243c48583dd0a82497c1b98537020a2f6a09ac1cd026a0f741d588f28247048c29b4105810a021c2b98deb1a92207c7cc4081839a222c0eb80eb24be09ec10e853704a62534040877b15d218f408286af1f35075e0e6827b100a240c0eb83ab11a9075e0428087072a0e4419b88e88017247c00581cd07ba075c0f0c8f30756243a0ebc1cd04f6236444587970cfe075c12481e31199075e0e981cc8017247c445886303c219f40f281d701020214044808324be0dcc19c821d0a6e093c1248daf0bd225142e2872f0e1607a47cf8f170386002a0ebc75103ad07a63978107041600ca0f2c5e5010a020c043925f06e6087429b881f1e163e6488181c31b2907864458797039a078413d821d0492236404180870cfe078c1608395119107863cb8083010e087446982491a9e07844c687510a6e045c10e833906e6497c04088dd11be093c0f28313071e17842ab41e5909620dc04280890a8625f46a589831aaa02fc4af41e38106021c15f41e1839a02240438b9f2449077e387866a839b073448f81db8746240a0ebc78d240a1d4c8bd84c7055507364a881b195da016a0d0cf55030b057c89041299c6e024205cc3dd00f1009601280bf036100960128861036100960c281a103620ab42f281cd03b6403424b857502722c240eb908f033e31343fc910d02fa408409480251cae02e20edc1850d022eb41ca8e2883af04e42918214830b0e8c0d087130e72222c43181b10d0239741cc8e2b055a0e9c0eb818506722cca0ebcbdb0abe261459c41a18d021c4c15689a11c5606844ee83a3270906c60d883dd043a14dc124811703ae00840d086810e26489471490b311160e543788837142e12c44c289cc83af0ab42f281d70362076619c821d06e649943a141b183620e648e841d783620e641ca83dd1759072e3408e2883631c4c01086811c5506860d681b50d0206841ce8249036238a20d0c1ad073a1a0415685e50dda072c01080bf0341072e0da839d0d021bb40d8caef004106861ce8681036a1bb47a38eb7244a159c010868111162254431876d0bd217140d881bb13ca068462d41bb837649520d8c02103fa2a840d0cf7f0e0106567c989b11c510246047809101860314418414b90c244340a540e58d160c940728dc28297033c5ab4115892a0454919412180621a1c2f1829f02e5045644b811507d6125499c8767097e31fc2f7411590c2068447583eb092a) (q (ReplayFast.packedGroup 6 0x9ec020813304f62ffc08e813184f604c2099cba11c51044e13d8113026306d45c883ab17fd04761d180e518a1044e4308113197a27e491288930ed60e8c1008dbf17d1044e0208861004238a40728c2e82232e5495f8ab8820f03ac00180f90026041c087ca65074e2932083c27b244a22543b6937913862d2c55c9045171d0416280922511221d6c389841d21fa1dbc30c40f998ae0e9c5cb40d7800a17540098d6f02ee035c1ef8443194239f46578bfd26f5015e1bf8c5880833c0c087839714b22ecc0208c07162a015c10b8ebb16710106087839700822ffc7818bb3020e04140da821d01f2300c34380f2821f041c78180410eb21d5c46089e31446043c5158713036a489419c8537043a497c44581170492093c43190b31e8e46642e28a25144e127c3978751142a1c2c8f281611411043e4cd8b1500ae085c4e1826114490106781810704f6095c087839713c60104515410f976601046034107820a26ac1cb8ace820b0e541ce89d081f728fc130811c81f348944458863049246645ff827b159d03a61ca80e881ef2c8458f8071147d039610e80f704ae039207bc67501e704a410e824f06e614dc92f8d4901e203cc13683670ff6040c18e84ba81e73e5403640f18ea214dc92f821d0bb61cbc0f48e8708e605646f48fce81cb0dcc33c80e51135037e65f868115f503161aa81b506aa2d4202fc70f0e222aa4546805f0005030667e8cfe81573b1c3b681de814703ac001809c80d70f6c0358ce6802f09ec00180eb0c4e005a01cc0a3007102661f38098810f13fc0a340858ac61952033c1d121fe075202ed38b1819014e05a86ac8073094412b8c5d0bfe175c761401780a61d94009807d003e005c3448713007201740338737112a1db4042925508a60e9c009820116d1021600b871326c21cdc449876b074e2aec078899e80cf001412d8253002e23ac2768157183e04c45ae405d8072005c077403994c6305c0028249002e02741998013244a22443f5805d18b62d347f68261080e0a1c491803880bb30d400b8501168e021401cc005002e02741998249207a0984727834924ba3ce480a8105060205f40bf80f90fa200e4354805c80a703cc06286890182175496d80ab0d1e219c89880171d16298c01cc017168e1c4c47a8249186a3cdc81e82610f9622241a4805324ba404475e8f3903d60eb440186f30b9e174403384610072037c1ae80f9010d03ce062801701de0e9c00b871300fa007c00989bb01e62d7c4e38abd173a140440940f3802e004c5b4807d1e6e22543b688930ed6007c0798ab5208a26f2079c45301e314042b382010b4d03be1d38a4a818b005c03e8b56818301f400b8e6280fb01f431d822080fb05bc06280c10ee618ec34480fb1d1601f49558383273a2cfa03ec63b00fa18ec47a80c116a5035603e8b52818b030431d87730d121bac43e80fb002603f41c18179063e1eca060c7730146035405186f48163030406285988147095c31e800304b218ec058401b9e4a3cc400d80a30381034611688be818f0f0461f40b786ee000c31c9036815b19f40b8405183ba0b8c0b6866f00a102ae78886ea814f000c1ba804c81430ce409a8160811b0c942a2408b86e63522024d159257e41fa005c00b0091021e005916680bb002c1f0405580160eba028c00b0451013643f80550c66174c0b19063009a106430380071daa11ac02890a120d21044414879d00ba022c9338f1a80bb18cc83184190c0e0134235805500a242848348411104a43ac1fa83ed0ba60694721848b00ba20f2028c5d3229e0142006c04d0ba618cc0b18271001a41b402a8425229e1afa02ec35501ee043c0898f770ab23e9202ac6330ba60694721872f0d0a4adc43383230916041c1a6400d8c66174c0b1803b000a001c1389063034a390c20c872f06aa13b401384390d0a4adc1f683f506460034245893101ee043c089928f1eee3e940a29068809b18cc42e400386ea0ce41a5800300b24482001c08d046a005c17e8003009a295407580550c92191c6fd82751bfa017400f82570bee17c405e85530222028491288950eda02b404380ab18c901563978339011a001c0a18003002e08d402a861b0e160c6c4988339246a013400180eb069a045c05b83a3014d02de6148c1d187a2b2c60c40a797a62f1c5e1842f159501560758054811b16d419c8017009a02345ac805c811b44840018263009a04cc63a802118e606bc636404d86721cac1b4804d10fe001c0a1801705fa093c19c834d00b231c4395800301d602343b1876521e21dcc3a08e1d170a191430d82a3071e24c40f4889f0d42164464084d90d8d0236395833906d61cac0c2874a809b01343958339190a0da2026c00301d6013402ac9011235013600180eb1ab603cc1968e2f038603ac6ad832d000603cc19c834b002e1cac001833904b6094c2f889311ee216446409034802f0ce41ba834b06ea0ce41a6811f00b2218405b8003002e09a40538055130a29540758e43009a41b476a808d055a093c06390370622246c6148745071e30f2063d23f0f623c6a05bc017014e01541ba800314aa0ce40759235009a023412a8257069a08bc08f819900da1a1c5aa83312251023619680f3206d005e0018017246a098c053805506ea2184026906d18ea004c109822f1a32418c94b84cd20e1) (ReplayFast.packedGroup 6 0xfc051801f002e219c475800504b6094c6448e110901007e01f80050492028c13d80eb244a222c44887970f1e012c00f8a6315be30e44db806a803f02bc075803f04f6012c91288910fd6001405182490e6a007c0b38013002e02a485c833311462d1c5318adf134230d46188e2904c2497401b8286809700fc91288950eda1cd413d80ef0082007c00983a7156e26fc8228b6880834894448878f11161e5c01f827b000a028c12483a7156e054c5b8403f817200760758b50802304740758011003a022428a805b185d00760088095011200442c8801d188e313c2bf80fd070614b40968c2a803b05a4008c0410106007401f809d01260ab4008807d0096014a049c0ab0126020c020827b17fd02ae1d1801d007e0eac5a540938106010400e803f013a01f4008804b1639020e020803f017101f6020807d003a00fc04e407d808200fc0498a4d0e320074532808300fa09ec0028a3f04920552049c041010601f401f801d01122d2c719888b11221e5c3c7827b000a2b94124806b072a2eca044c03f0225020e01f801d01f101f601f805301720102029c03f1722007403e404fa44a222c43183152331007600e8041007e0f7200ec041002232fc029804f0ea24adc2ea801d000a00c4041808914b22b3c19d904904b6094c29b869903d23002044cb6701d6004465f80891e523282044c0890106013c65f80410022304402980930156004458d8d2b260a069c34784c2815732fc02080eb000a094c0448d9d19821f4c6574093809e32fc02080eb000a00446088a971532094c6ce87d3151d022653c804f197e1a1402080050baa181c5aa80830d32014c389884901f5020e0088cbf00a6013c018801d180900c63bd813a803b03ac0278cbf008200140088053244a222c60892b700b200c4017801d15d23ca40108083072a2bea041c70d01ae195202cc5d50d0a05cc05a8de702820cea02bc17300c20a846f3404f997e015c0448041244a222c8a88053009e2c8c69b8293075603ac0418b9700b234d2044ccc300824894448878f00a61a4c1d58089147e128c074408980824894448878f00a60f6c08880f7000601661b9800c80af32fc029804100ae300c52c92bf159d015e65f8011180a243400f8aeb2375014e13d8040809f4a7c008404b8baa014c00f40418022301c1d58985173100fe4c2801080731a3c34c81bc806f0aec0828f068023013c01b8169006e03f402080110126015c01b804f007e44ac01c804b00424de45268ab916962e3c1838ef504020eda025c04b172100fe02b8039011201640498011015602dc62985ad007e2b9205bc0ab00b2015c0498011074e2ae45c9918b007d02ae02b810e80b303f401b4057802200dc01c816f06ee0cb402b8e2f01fa1cac9b291a900b248d4065825c8127004401b80391336288c4f189ab060e0e9c4e1816f065a28a442980b71449004601c8011197d012e10b807c802300dc0208093002202ac22180df162a0ddc39593650492331419c870f14f2012c26a8c5281bf29e40898093002202ac06f84430082115434e8037009e05a45a5903918a5037e06f8036815700dc02780958a4e1dd488f805b26f5004601b804f0c8200441c18962802300dc3b98011012a3622008c0370022025607e857680231a2c20182b90021024e01b804f0e4e18e4895809317521a2c08585770806004492b91ca812700dc027912b0886085c02089f914f230bc6628cbd040202aa01bc037198d018e125920e809f00dc08380af0072010407e8383012a13b408684f109f6018c0278d15161e34a2031ca8f161e2a5a027c3830006024c031804f196a03d41308b82812702bc1f18383038e0084696867d012504361c180fd01d6000c01c8041150e33d4615870f021a1c9c031849b19f2008433e8d84812b0e0c07e80eb000600e404a8cf518562824086870f0e4e018c24d8cf9026e328a086ca8716ee048c67b409594f203ac001809513c60e9c4e14095815e02541c180eb008215a408c83a7021a4d7462381b318a61c9c0318bb30936315c01a8c4e8233000c5b3410d8ee6179c62b409581d6000c01c8089972201f61d38c5080af05ac09f4039812a3d8404a8e1b0d1a00dc02b807d007234e203ec0890006015c04a807d021a037e5408d3502462e5a044c0951a5e0e0c02b8095006e2ee469c4057826200dc04a825701be015c04440df8cee331c661863f11e9022604a8257006e33ec044863f042230aa02bc0951d3a34bc09e803700821c4432a887901be18fc54e8cdf0d321b2c188805681bf1a3412b8118812b00dc663813101be05a404a8be701f1025609883a1027a01040a28ae514ca30ac3888ba7012a314a0a2c13107460e9c5f38b3881130224751413d91023282098c0eb185e000c089c3a72575041e00180eb2081037e01b807d198d00de01b888110f60e8c65080bf0fb900de01b80411c5100de08980d7006e2f6206bccc50cfe2bea01bc11301be1b14083811301be1f9412d88db04a62ba401b811301be236c06b83a3102d044e098811301ca04765ec83a3185d044e0208e290aba0474912888b10c6044c09e933102871f9413f907e827b0104714811d027a40940568f5f144904f609880411c520474912888b10c60ce400181130e6a1f941248255049e466483f8687012220bc3068e08823b)))) (q (q (ReplayFast.packedGroup 6 0xce401b403d8ea236ec49440378bca005491280651116218c00a8575004a1cd401686c50efe25b401b8085186d00de6339198805b00b400a8025006e443401e868b031a012c4908c2d186a4894445888910c642a40278ef3186215fc84387710d1e30dc7ab8063024a0f7c8c68755039d018e618900d039d013e3a88753186e00442c28770809749dc0c5403d802a00dc01680db187100de01b81b4805b0e8c0168751002a00945f18ead002a179439a80250762052c5eb8be3244a224c3b5888b10c62f6c2bf84f71c4a272c0c68bdf0b8e014c0e48183161500b604292251116218c016403790c20052016c02d233100a628d8052802b02e40258029006e005401e8339004a1a1c0488be3015a2f7c2ed8b79244a222c5d688e713961d44448878f1096013c00881210ac24c8c52b839f1a4e2f5c347858521c6427a027c75117c602b45ef85db0e5e1c2c0128bad16f21a1c048922511221e3c39a856f0cca1dfc031844b009e1a3c7ab8d7907b20a7410740638bb61d44397870b175a067435d89810d1e013e8ed8a56809700a42f2889b244a222c4318015009600b42f4404b8b922f8201bc1d3244a222c4318037002a09248cc8be0806f392401e8029002a2de4912888b10c600943a88687006e034c12485e90de220dc9c18d8f09610056012804b0ea21a1c00a8037007a48944458837004a1c3429b8985246a045c07292d313ed00de2ae826500410056014804b004a1a1c048803d244a222485488910f1e00dc3aa856100220e8c85c8c39015a30d439785db00c642dc027829f22f21a3c4c0844d06720052031c339049e0954498404f8af2009491288910f1e027c180876f256500de1d18751244a222c4258025187202b40e28c3523921cbc2ed833926461c2c2468135006e0f6461680110b0a14fa025c03d005248944459151111a1794386889b0096013c031864f072630e41c3934680c7489444587131112454425583a318720e2c9a3404f874630da025c029007a013c10e8537022e0094127837324be0ce42f2889b244a222c43182490bd2171441b870d19c2252c0568cdb0e5e24c40089391060a333410f8a00807b2f5401e8ca90746013c615403d804a1a1c0148cab17aa02b46538935074630ac0e9824f01e100a6014803d18560e8c5ea403d930a012c0418063007a4892041c04b0aca00a4912888b106e020a025c029264248944458985106e012c85c8083a1b648d408b91f0809748944458863049246640418a0113f64cc42ae804a810b0e8c5f040838ad2012e1d19225111620dc86d9235022e4b4c5eb403d91261dac27e8c408053022c012c03d004a1dec1ee85e5043a14dc1b98ea8804b00f41ee92251116218c0128083233100960428025007a0f74912888b10c60d542f28735043a497c1b9824924ca097440f8de5001200a406890230c861cbc044868f0095022691288910f1e164a042c025007a0f7429b8117130a26d405f8b110ad248d48f28b188107092410e4025804a392401ec085007a16740128ac9010a00f42ce83a3010502164c280b88107009456f406580a638d4041403d81460224029803d0a361f941248065012e489444588630e1a17b41ef8d8d010a004204bc681249a3272032c9dd00c70e8c4e5403d815e00f44d190b9015100f605785e5018a02244d29225112a1db444887eb11161e5c4318681016a092c72f892724aa0c1c03182c30bd20af4142803d01ba025c2e582e9248e019205ad2251116265482d8d40815f489444a876d111602bc05a81bb20b64c0a05ad24d015f30ac2b48adf015302240e540a3804a2bf2049d09900a5022604489851341022659783550171020e28d809280c30fb42ea92b70d0a094c197819f00c205ca023c0d511e900fe01f815106ea16d400185170fca001c0c4403fa46a020c01f8223019d00fe041803f036a2dac05f80c4807f020c0da8b9b03f6020c01f85170112028c1bf80a9036a011c055c3ab17d9011e38c90930af2011c2be8010808f06d424e8e4d008e038c53e40a9836a2daa051c1b5018a2d3a044c1b50762031459e40838432261405c8b50806b303c01a9235010500d67368c6301462e9429b8373006a277c0088c0f130a28dc6f581911f4639242c84035815200d40518ba4806b39b4631853706e6087405580350efa031a01ace6d18c614dc10e83731a46022401a8a36815739b4631925f043a0dcc29b8339011228dc4c780ab1a9615ac5ac823524ca0f645018687021102ae7368c63043a0dcc29b8d23006b303c69e8035024e350a054c0a3246a2e92051c3ab181d02561aa811b19bd02260448c0e812704e45958aaf23ea085455690d1127902264c2808387562e92040c64d0e1a19dc912888b11221e3c5ee870309460e8c180808104660e241c38c3313fa0dcc29b867923ce3e6203ec8611a0d01be0e78cce80b7415c82985391f39015e79480538006005a025d32d051e0ca2020c3790ff500de3828582803f1a142ea8056802f00fc0028253014609ec00b801f00261b4c26b9118803f00fc00f801701d602bc01b8041009609ec56f404b8e261ce444887eb04f60cb400288eb14c60c24025403791d6001413d832d0e262a0439c88910fd630e40258307006d012e2fc825304b60924144806f12262fcc1a48e1126a900de1d38ac0802f) (q (ReplayFast.packedGroup 6 0x4d400f8a0280472224854888b109600540088d1b0a7a10ec0118980804f4b342ed872f0ea2028438540238d1e45e200fc2550fc9006e009803e802f41b42169128802700043428053000a09ec0a78e65003e09ec0298001005a4adc342814f000a094c019819f0dbe029c24f8e6507be261c00c84b88003000405f801b04f6004c00d802311d60004024801700a6001412989b3004e39943b18b48804f006424540138036008c0248013002e1c4c029800500b2009c39c888b106e00849228675119e44f473283df07563dd45c440598fa608d45de4017802e003495f8ac9244a2224854800d257e004c024802300360eac55d8053000a094c81387d315f1005e01180130042005c71488cf0756454a00bc0490046004c00d805917b6005c5f88053000a094c6ce87d317f5005e00d801317b64894445804900460084000870d0d12005c3bd915b0c5e3f1423a809b07be3664032866513ae39f412987d3139e45b45664065a44a222485480110afa4a34347904b13910166011839511f5012601180130042000400d800d000a09244888049002e096431e82a900b248944458891111245443ad90a900ca01a4038867b16fa0e5434f8f1f0ee2428c9469087087615e459b88270bd60042038c02100e22eec5a08b7d04c2061c92e407187562dba034c069157e0eac56b4069a44a22443ad88fb21462ac2032cb01004235cc5be839517bd01663898bdb1a4203241a3404980421c34912888b0092195413d922511221d6c02c806500e233c45814065968601941d58c1480cb428c5a14059864e016460983ab1685016695f8b00809309ec8394023930a0004029801b06e6013413d8013004648944458021001a1c3402490730ca901264d984e113b1008e000801300361a243bd8053000a0ce41b985370c7a013401d8e430782009c3b48beb20da46ec00c8d9302be05dc1b68577005602c41d940018026006c000867500460014129802d00a638a40cd80248047012400d4001803609ec000855d004638a4024c27b136d008e05988168003008c00d800504a600b413d80530026012400089a100a60014129827b013a38a446d8f7902ed00060cd800080931cd43bf90730ed21d4c4d084431c51004e00d8013001a1c4c034805900ca027403a9073009238ac05387ae80932424024902480eb019402c8069003600340299029013a1c4c00980a700c641cc3d78e2a80cb1c4c006801b00d20164032801320e638ac4ec8713001a006c034805900ca004c8398e2b15ee1c0c4d94065800a094c0168053002601943068e271c7622ea032c73b1f9a4afc8a440638e762d948248fcc80b309ec00dc06300b2006c0278093002a3bec099406380b2006c0278015017e26c202cc01b009e00548bb80590036013c00680651c520034027801b00b2018c00a8569146626bc95f804b146901960318015161a341495f804b1a0d018e010801522ee38a202cc01b1df5012e23c8052803b014c0d4807b06921f9200dc01b002a335200dc01b003900de00a8bdc803b06fc00a8cd68037006c00a803708f2007201bc01b011a005401b8bdc80370054664804b002a006c2b38059003a018c01384fd022a02ac5bd4063813a4894449876b035607ec2d340598096006c91a802701164894449876b002a04042b38f408037012c345922511221d6c027800d002a016400e809d138a0c948518a310c6e41bc23e801a80b3013c76e8015009e012c4e980591c52022c77c4059802a283451683a30e9a279a025c01500960204027805900964894445801500ca12a4031889b18c1018e00a8a350ace4894445870d01ca018a032c01500fa012a031c2331819016600a8d3b1b9206e2027c985009700543094047969246ec10c8c450eba1d9438486fd1f1a1fda01bc015074630ca006c047006e09ec02b8a3900a600342ce8057215e09ec71488db069e2ed201bc037008f005453e403794ae00dc4cc827b008e0e5451e4047800a094c016827b00a600342ce80210e6a011c71488db02ee00bc0cf90bd00b20e8c40b83ab06e6454c53f404784f600342ce8021176a38a201bc015035a00dc51c839704f6296a01bca57035a00342ce8021002a29dc27e8037248a0e8c5348a8501ca0eac5274037806e2a0453b83a3001a13f42ce8021248a014c002827b005a18f412988db15d2035400c8a6c806f003400a86c5006e2a2c13d8713176a2f2201bc00d09fa1b142ce8021248a005453e827b176900a604e8075008d003600681b7001a014c00c8037000a09ec12d825311d62ba45408e49148219fc05f8021005238a201bc0151c922a7a006c00d0a6e045c05f9225111620dc91a8e49152200840b2400d86ea014c00a803714d2299c13d800d002628ec5358a810cfe05c201bc015006e0e8c52d4037930a014c13d899314f624fc0098bb520b638a2000c02101ce0fc4000402d84b60012014c39517b500962ae8e950041005601280bf00290096016867d002a009401b81b50fca4724912824911161bb443185e92332171401488690286252c3978339203a2c9a014c02d0cfa1f9412492251116218c2f485c5002a009434380290e12126424b81730242023c0b04029804a1a1c3a8802d0cfa00dc3f28249244a222c43185ed07be4724376855d0d8a005426087690e6a00a43bf40378172) (ReplayFast.packedGroup 6 0xda01ece4900fd00de19c803d026a127a016c02d00ae0164032803701d601fa016c01d0746018c605802c80c701fc12180628103161465a407f803a0e8c01640118a66004203ec45700210176254805c80f71a1c09440758aca1942039c70f09a9019e0b7873c80bb00842b08d4b002100de01b934480a3019c02e847100a101c64c0806a80df0eac00e40018002025201ac0010069017e000805e8073000401c406d8002325a035c00119bd01a60008a5080cf0004502406580022c1a031c00105a9018600080fe80bb00042c6405980024e6202bc00121b1014e000901680a300047d7404f80022622025c00112f5011e0008966808300045c64033800232b2018c00116e500be0008cba805b000461d402b80023392014c00119a1009e0008b80804b0004552402380022c4a00fc001174500760008be48037000456140158002297a009c001152900360008a4480130004546400599c60006000827b009e0022000c001003600545b58001001200541d583a7008e2eda000c00900ae007401187350012000400f8031000a092400d8025002600341ca8b3517e201fc5f7401d804600940048001003e30441ca8bdb09fa1cd4018800506764adc6f6801d00210096564801b11f5008e0048001003e304401087350012000400f80310036009c714401f8012007c2b980130002006c01480050baa1a1495b87510e6a014c016825300c2276c05e80cd014a008c377802f1c1e432403340238692368a00fc735003600240148001244a222c3bf86850cca004402b80210baa007c0398942803f006c3868ad1004e195200ec44d033e0cba00dc9850011005e07080508013000400b80130012006c34285d504f609b400e801f1342008c0008017256e00b43f2825300a60074306827b0036004c00680631c51008e4cb83a3088d007e1b985370efa30fa00ec0130002002400d80170d0a175413687e504a609ec00e853713b61f24020401d803a1f9400b8253005a000495b92251116014c386801f004a195200fc01704f6268200ec01b0002005c95b875100121f942ea865f04f609249128889215222443c7888b0f2e1d5400e806f197100763ab8013000200347c3806b05fe468c57c4017803600740068009244a22543b6802b002a000402c801f0d0e38743a887350efe1da43f2824f0026190c02980230ada0dd491a90db023e03040ba8c7d1c1e09b49298016804721842bb401d804600ac00d80130e6a190c00a8009244a222c02980010e1a3be432a867501da0174048801d246a0dd4294906d07462472011c02b0036004c39a86430fca014c00a8fc9095e30cc011801d061a0d2449b402b802a489444680010e1a00ac33a868722ee11bc327402b802a0024000925f00361f94912888d0e1a024401580ed265a3adc8bb881f00da193c0b98d4b1f2500ae00080f30011006e025801b0012007c13d80010d064894445884b0ea2005439a8f93005600441ba8861246a436c08f85771a36164408b8bf720e2231421d81f907a100ae00483750036002419c80010056188471389588057006c00491210fca093c19c801f04f6000434180130ea2003400a8735006600ac01785e11132205479580c1058a0d9c0ad83bc8067002489081170fca093c00f827b002a1cd403285bf020600cc91a88c480cb00240098001082a0d6a02cc01500b1006e0259225112a1db400680150036019402cc0590f422bfc4fe9045186501963f2800900a60194000401b8096000434187e50012014c3a8925f1a9a157400d8065a56e01261298043122d006e3f28009244a222c00080150e1a45dc47886550d1e48d43d090870035010e01781771d6d00fe10e85370ef63aa2013c3f70756111a004c07906fe003400080530026009c002827b00f200fc01b802d0086094c2ea92b709161a1470780bf00c60044199800904c20fdc7248b7d00920e7455b4049801a3cdc000804900e628bc67889ac8093284467889a68087006403c403f80f2009c0028001256e014c0bd803f004e001412480130e2600040068cdd13fe1ce41ce888b11221e5c3c7806a807f009c13d8013160100de31e80d4804f009c00a8013001a038c067801301b1009e00a8b6a80473f245d0851b1aed006e00a8cb280270054009801b06ae00da00dc3390046004c00d802701da00fc021804880b300540ca4049802a26144d88f9319662fd46644043807e004c011802701da006c00a8985017e36d48bb8cfd248900fe7248013004e005401180ed0002176c397922511161c344c289b1007e392c7e48654807f00544d88ba115cd009e01180010c4a18dc02940238046000496686870bb61cbc3a8870b007e010c2768053004e11ec4c0835b06ea4c8435b8193029a187c1b6403f8002004c96685db0e5e1d443858015014200fc7b2404380024b34343801b0bb61cbc3a8870b244a2224854888b106e004c00a80a1007e004401389810d1e010c43f8351068a42c467440438002176c39787510e161a1c01f87db0026445401389810d6a0a7496680a10fc2007c09a8023055a006c02484a70792014c20c801506ea11ec29490551e320a547de80430131012601788ee804f00042ed872f0ea21c2c09a892e80470004343801b0bb61cbc3a8870b091a489400980270042008c01fc5db0e5e1d4438584a5259a))) (q (ReplayFast.packedGroup 4 0x311410c812b16924c0441983be8013014403f8cf300410016019800100fe003410e8537022e093c92f800f000a01ec343805d0012004c724802d005200bc043848f1b6e20e2009c07f00f6087412b803504920ce41b980010e6200dc022806a801f000403f800d043a095c01a82490d261a940078021003a0e1c74d400f800201fc006821d04ae00d4124919910c60dcc3be819680131d4434c8009007201ac33481e8801b01bc01840098d1e1a64038400180fe00ac3bd802d00ae00f4007800d06a6045c0008009004a2a2403a8012800301fc0758c0b043a23ac1a58aeb006a0cd400791f900b200b40358001004e010400d8069081500360158057007a01fc0758c0b003223ac021800d04a6096c3dd400d8056015c01e803f001e008403f877b181600b45d8801f001a0094009830f072a005200fc02b00ae00f400c800f00760104023801e807701fc3bd801915b223ac01d80ea808f00ac03f8057007a00fc5d8877b0042302c016830f1692018201fc07f01d60064475877b15b2003c0368a890077000435883a8803301fc605803f00fe03ac605800f0a6e045c024807f0ef600b4023804f160a01d4025400f80fe03ac00c851700c618f4007803b11d5018e03f8c0b03b223ac07584750751016631b8aaa80af0dfc03f4037a4be) (q (ReplayFast.packedGroup 3 0x1f405d805b001a003c0088015001640cc7de8fa1002e064402a400b8016321a00ad05f00163eea008c40d00ed003e7388101114e01ca006c005196a020426c906b1a1613bc69f400980022f9c001400596fe3dc4000c07f017e01fc075800500021b140068373002a0134035869900121c4402f8e451c82008c975885f061238b2004c001001a01fc0758373002a013403586990e360ce429b8005001e0184004802d0caa463c0c788790af21d943be86cb06020efc0ac88a11ace4c64008401580fe0014006821d001e0ce41b9800100120924030803500e601ac9328b588023014c0084013819a444a007c07f06fe) (ReplayFast.packedGroup 2 0x41c180010362000403c80031022000403c83390e560dac004800502de0da400183551bfa05444c280fd06fa053429681490346008403393650ec61d743b28249000e37ec11a8df705fa46a406182dd129e004c0978ec321ba1bec21b8f2d12e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38289 : (runProg 6 (evenMask 217) (s38289,get4 s38289 0) p38289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38289 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7591 u28 28),(R u1 Z5 1)⟩,⟨Z774,(R (R Z5008 u38 38) u102 102),Z774,Z774⟩,⟨(R Z1763 u102 102),(R Z5561 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2610 u122 122),Z6392,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z194,Z3833,(R Z7813 u52 52),Z194⟩,⟨Z976,(R (R (R Z5145 u38 38) u84 84) u102 102),Z976,Z976⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5672,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u62 Z2790 62),Z6740,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4376 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R (R Z5263 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2259,Z5771,Z2259,Z2259⟩,⟨(R u121 Z2959 121),(R Z6944 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4630,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1433 90),Z5471,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2409 63),Z6048,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3318,(R (R Z7276 u52 52) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7649 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z5029,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1833,Z5592,Z1833,Z1833⟩,⟨Z2657,(R Z6468 u99 99),Z2657,Z2657⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨Z1062,(R Z5173 u84 84),Z1062,Z1062⟩,⟨(R u121 Z2125 121),(R (R Z5709 u38 38) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2837,(R Z6772 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4428 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1217,Z5288,Z1217,Z1217⟩,⟨Z2282,Z5800,Z2282,Z2282⟩,⟨(R u57 Z3032 57),(R Z7016 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z638,(R Z4923 u93 93),Z638,Z638⟩,⟨(R u31 Z1555 31),Z5491,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6144 u99 99),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3373,(R Z7358 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R Z7714 u99 99),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5066 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),Z5610,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2709,(R (R Z6561 u28 28) u52 52),Z2709,Z2709⟩⟩,⟨⟨(R u71 Z324 71),Z4092,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1101,Z5219,Z1101,Z1101⟩,⟨(R Z2183 u122 122),(R (R Z5727 u38 38) u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2876 u127 127),(R Z6829 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4530 u38 38) u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5427 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),Z5850,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3114,(R (R Z7130 u28 28) u99 99),Z3114,Z3114⟩⟩,⟨⟨Z680,Z4956,Z680,Z680⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u104 Z2500 104),Z6232,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3425,(R (R Z7451 u28 28) u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,(R Z5115 u84 84),Z926,Z926⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2745 u61 61),(R Z6696 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5237,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2236 u99 99),(R (R Z5747 u38 38) u102 102),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u104 Z2920 104),(R Z6865 u99 99),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z577 76),Z4568,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1376,Z5452,Z1376,Z1376⟩,⟨(R u62 Z2354 62),Z5972,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3198 126),(R Z7208 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4982,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1714,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1714,Z1714⟩,⟨(R u121 Z2550 121),Z6304,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,(R Z7520 u52 52),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),Z5013,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,(R Z5566 u93 93),Z1773,Z1773⟩,⟨Z2626,Z6408,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7822 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5150 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z2081 104),Z5677,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 Z2809 126),(R Z6746 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4386 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z5268,Z1195,Z1195⟩,⟨Z2269,Z5777,Z2269,Z2269⟩,⟨(R u121 Z2963 121),(R Z6964 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4668,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1450 31),Z5477,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2423,(R Z6076 u99 99),Z2423,Z2423⟩,⟨Z3324,(R Z7290 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7683 u52 52),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z5033,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1857 104),Z5596,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2663 u99 99),(R Z6488 u52 52),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1074 u93 93),(R Z5181 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2136,(R (R Z5713 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u63 Z2843 63),Z6789,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4474,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1228,Z5304,Z1228,Z1228⟩,⟨(R u76 Z2286 76),Z5817,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u121 Z3047 121),Z7033,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4928,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1564 31),Z5500,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u104 Z2482 104),Z6172,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3380,(R Z7393 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7727,(R u1 Z45 1)⟩,⟨Z864,(R Z5089 u84 84),Z864,Z864⟩,⟨Z1909,Z5618,Z1909,Z1909⟩,⟨(R Z2717 u84 84),Z6608,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4135 u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1108,Z1108⟩,⟨(R Z2188 u122 122),(R (R Z5732 u38 38) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z6837 u52 52),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4539 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 Z1328 90),Z5433,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2330,Z5869,Z2330,Z2330⟩,⟨(R Z3119 u122 122),Z7149,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z693,(R Z4966 u93 93),Z693,Z693⟩,⟨Z1659,(R Z5525 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6248,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,(R (R Z7472 u52 52) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z5121 u84 84),Z942,Z942⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5650,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2764,(R Z6712 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4327 u38 38) u102 102),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5241,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2240 u99 99),Z5755,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u104 Z2924 104),Z6878,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u76 Z581 76),Z4590,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1389 u95 95),(R (R Z5457 u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 Z2367 62),Z5988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7236 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5543 u93 93),Z1736,Z1736⟩,⟨(R Z2582 u52 52),(R Z6324 u99 99),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3509,Z7561,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R (R Z7616 u52 52) u99 99),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),Z5018,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1788,(R Z5577 u93 93),Z1788,Z1788⟩,⟨Z2633,(R Z6424 u99 99),Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R Z7831 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1030,(R Z5158 u84 84),Z1030,Z1030⟩,⟨(R u57 Z2089 57),Z5689,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,(R Z6754 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),(R Z4404 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1200,Z5274,Z1200,Z1200⟩,⟨Z2274,Z5784,Z2274,Z2274⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6984,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨(R Z1472 u61 61),Z5482,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2448 u127 127),Z6100,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3337,(R Z7300 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R (R Z7690 u28 28) u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z5042,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1861 104),(R (R Z5601 u38 38) u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2694,(R Z6508 u99 99),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1078,(R Z5208 u93 93),Z1078,Z1078⟩,⟨Z2159,(R (R Z5718 u38 38) u102 102),Z2159,Z2159⟩,⟨Z2857,Z6802,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z481 76),Z4506,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1233 u84 84),(R Z5419 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨(R u121 Z3060 121),Z7078,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1606,(R Z5512 u93 93),Z1606,Z1606⟩,⟨(R u104 Z2488 104),Z6188,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3386,(R Z7416 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R (R Z7741 u28 28) u99 99),(R u65 Z65 65)⟩,⟨Z897,(R Z5100 u84 84),Z897,Z897⟩,⟨(R Z1920 u102 102),Z5626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2723,(R Z6632 u99 99),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,(R Z5228 u93 93),Z1118,Z1118⟩,⟨Z2198,(R (R Z5736 u38 38) u102 102),Z2198,Z2198⟩,⟨Z2909,(R Z6844 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4547 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5438,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2339,Z5910,Z2339,Z2339⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7167,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4971 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5529 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),(R Z6268 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3447,(R Z7491 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z160,Z3803,(R (R Z7766 u28 28) u52 52),Z160⟩,⟨Z961,(R Z5125 u84 84),Z961,Z961⟩,⟨(R u71 Z2023 71),(R (R Z5659 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2770,Z6725,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5245,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4600,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1393 u95 95),(R (R Z5461 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2386 126),Z6016,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7249 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4998,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z5548 u93 93),Z1752,Z1752⟩,⟨Z2590,(R Z6344 u52 52),Z2590,Z2590⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7632 u52 52),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),Z5023,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨(R Z2638 u52 52),(R Z6444 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R Z7851 u52 52),(R Z270 u38 38)⟩,⟨Z1047,(R Z5167 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z5698,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2830 63),Z6760,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4422,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1206,Z5282,Z1206,Z1206⟩,⟨(R u76 Z2278 76),Z5794,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3022 57),(R Z6997 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z623,(R (R (R Z4910 u38 38) u84 84) u102 102),Z623,Z623⟩,⟨(R u62 Z1515 62),Z5486,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2452 u127 127),Z6116,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z5059 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u99 99),(R (R Z5605 u38 38) u102 102),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2700,(R Z6528 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1089,Z5214,Z1089,Z1089⟩,⟨Z2171,(R (R Z5722 u38 38) u102 102),Z2171,Z2171⟩,⟨(R Z2872 u127 127),(R Z6811 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4520 u38 38) u102 102),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5423 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2310,Z5835,Z2310,Z2310⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7105 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z663,(R Z4952 u93 93),Z663,Z663⟩,⟨Z1649,(R Z5516 u93 93),Z1649,Z1649⟩,⟨(R u104 Z2495 104),Z6212,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3413,(R Z7442 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R (R Z7746 u28 28) u52 52),(R u65 Z69 65)⟩,⟨Z909,(R (R Z5107 u84 84) u93 93),Z909,Z909⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨Z2738,Z6660,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4211 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),(R Z5232 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2213,(R (R Z5741 u38 38) u102 102),Z2213,Z2213⟩,⟨Z2913,(R Z6856 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z573 76),Z4558,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1353 31),(R (R Z5443 u38 38) u102 102),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2346,Z5956,Z2346,Z2346⟩,⟨(R u62 Z3193 62),(R Z7186 u52 52),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4976 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6288 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z7510 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3827,(R Z7800 u99 99),(R Z166 u12 12)⟩,⟨(R Z968 u84 84),(R (R (R Z5140 u38 38) u84 84) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z2073 104),Z5666,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u62 Z2777 62),Z6733,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R Z5259 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z5765,Z2250,Z2250⟩,⟨(R u121 Z2955 121),(R Z6925 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4614,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z5466,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨(R u126 Z3304 126),(R Z7256 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z5004 u38 38) u102 102),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1759 u102 102),(R Z5553 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2602,Z6360,Z2602,Z2602⟩,⟨Z3545,Z7584,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z7593 u28 28),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R (R Z5009 u38 38) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1764 u102 102),(R Z5562 u93 93),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2611 u122 122),(R Z6396 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R Z7815 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R (R (R Z5146 u38 38) u84 84) u102 102),Z982,Z982⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5673,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z2800 126),(R Z6741 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1187,(R (R Z5264 u38 38) u102 102),Z1187,Z1187⟩,⟨(R Z2264 u12 12),Z5772,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2960 121),(R Z6957 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4651,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5473,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 Z2411 63),Z6052,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3319,(R Z7277 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R (R Z7650 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),Z5030,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5593,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2660 u99 99),Z6472,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R Z295 u102 102),Z3877,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1070 u93 93),(R Z5175 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5710 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2838,Z6775,Z2838,Z2838⟩⟩,⟨⟨(R u90 Z472 90),Z4434,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1222,Z5289,Z1222,Z1222⟩,⟨(R u76 Z2283 76),Z5805,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u57 Z3033 57),(R (R Z7020 u52 52) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4924,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5492,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2477 u64 64),Z6148,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3375,(R Z7359 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z7715 u99 99),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5067 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),Z5611,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2714 u84 84),(R (R Z6564 u28 28) u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z325 71),Z4099,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1102,Z5220,Z1102,Z1102⟩,⟨(R Z2185 u122 122),(R (R Z5728 u38 38) u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2877 u127 127),Z6831,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4532 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1316 90),(R Z5428 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2321 u61 61),Z5860,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3115,(R Z7133 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z683,Z4958,Z683,Z683⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5522 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2503,Z6236,Z2503,Z2503⟩,⟨Z3427,(R Z7461 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R (R (R Z5116 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2746,Z6700,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z361 71),(R Z4314 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5238,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2237 u99 99),(R (R Z5748 u38 38) u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u104 Z2921 104),(R Z6866 u99 99),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u76 Z578 76),Z4570,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1377,(R (R Z5454 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u62 Z2358 62),Z5976,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4983,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1726,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6308,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z7528 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,Z7608,(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5014,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1779,(R Z5570 u93 93),Z1779,Z1779⟩,⟨Z2629,(R Z6409 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R Z7827 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5151 u84 84),Z1023,Z1023⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5678,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u126 Z2813 126),Z6747,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z5270,Z1196,Z1196⟩,⟨Z2270,Z5779,Z2270,Z2270⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6972 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z598 76),Z4674,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u31 Z1458 31),Z5478,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2428,Z6080,Z2428,Z2428⟩,⟨Z3325,Z7291,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R Z7685 u52 52),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1858,(R (R Z5598 u38 38) u102 102),Z1858,Z1858⟩,⟨(R Z2664 u99 99),Z6492,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z303 7),Z3881,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1075 u93 93),(R Z5184 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2141,(R (R Z5714 u38 38) u102 102),Z2141,Z2141⟩,⟨Z2852,(R Z6791 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4478,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1229 u84 84),Z5307,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2287 76),Z5818,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3048 121),(R Z7036 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4929,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5509 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u104 Z2485 104),Z6176,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3382,(R Z7404 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7728 u52 52),(R u65 Z62 65)⟩,⟨Z877,(R (R (R Z5091 u38 38) u84 84) u102 102),Z877,Z877⟩,⟨Z1911,Z5619,Z1911,Z1911⟩,⟨(R Z2718 u84 84),Z6616,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5225 u93 93),Z1109,Z1109⟩,⟨Z2189,(R (R Z5733 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6840 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4540 u38 38) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5435,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2332,Z5874,Z2332,Z2332⟩,⟨(R Z3120 u122 122),(R Z7150 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z696,(R (R (R Z4968 u38 38) u93 93) u102 102),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5526 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6252,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3443,(R Z7473 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R Z7763 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5122 u84 84),Z943,Z943⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5655 u38 38) u102 102),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2766,Z6715,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4328 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5242,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2241 u99 99),Z5756,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2926,(R Z6879 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z582 76),Z4594,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1390 u95 95),(R (R Z5458 u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2377 126),(R Z5992 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z7241 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4987,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1740,(R Z5544 u93 93),Z1740,Z1740⟩,⟨(R Z2584 u52 52),Z6328,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3512,(R Z7562 u52 52),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7617 u99 99),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),Z5019,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1789,(R Z5578 u93 93),Z1789,Z1789⟩,⟨(R Z2634 u52 52),Z6428,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,Z3863,(R Z7838 u52 52),Z247⟩,⟨Z1032,(R Z5159 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2827 63),Z6756,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4405 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1201,Z5275,Z1201,Z1201⟩,⟨(R u76 Z2275 76),Z5786,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6990 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z618,(R Z4904 u84 84),Z618,Z618⟩,⟨(R u62 Z1504 62),Z5483,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2449,Z6104,Z2449,Z2449⟩,⟨Z3351,Z7303,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7693 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),Z5043,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1862 104),(R (R Z5602 u38 38) u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2695,Z6512,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z315 7),Z3885,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨Z2161,(R (R Z5719 u38 38) u102 102),Z2161,Z2161⟩,⟨Z2858,(R Z6804 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4514 u38 38) u102 102),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1234 u84 84),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2297,Z5828,Z2297,Z2297⟩,⟨(R Z3069 u127 127),(R Z7097 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨(R u31 Z1608 31),(R Z5513 u93 93),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨(R u104 Z2489 104),Z6192,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3388,(R Z7421 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨(R u90 Z899 90),(R (R Z5102 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1921 u102 102),Z5627,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2729,(R Z6644 u99 99),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z5229 u93 93),Z1121,Z1121⟩,⟨Z2207,(R (R Z5738 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u104 Z2910 104),(R Z6845 u28 28),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z532,(R (R Z4548 u38 38) u102 102),Z532,Z532⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5439,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2342,Z5930,Z2342,Z2342⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7168 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4973 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5530 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3452,(R Z7494 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3805,(R Z7767 u28 28),(R Z162 u12 12)⟩,⟨(R Z964 u84 84),(R Z5128 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2061 104),(R (R Z5661 u38 38) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2771,Z6727,Z2771,Z2771⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4347,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1158 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z5761,Z2245,Z2245⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4602,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u90 Z1421 90),(R (R Z5462 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2390 126),Z6020,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3301 126),(R Z7253 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),Z5000,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z5549 u93 93),Z1753,Z1753⟩,⟨Z2596,Z6348,Z2596,Z2596⟩,⟨Z3522,(R Z7576 u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7636 u99 99),(R u65 Z22 65)⟩,⟨(R u76 Z797 76),Z5025,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1820,Z5589,Z1820,Z1820⟩,⟨Z2643,Z6448,Z2643,Z2643⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z7852 u52 52),(R Z272 u38 38)⟩,⟨Z1049,(R Z5169 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z5700,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2832,Z6761,Z2832,Z2832⟩⟩,⟨⟨(R Z462 u12 12),Z4424,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1207,Z5285,Z1207,Z1207⟩,⟨Z2279,Z5796,Z2279,Z2279⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6999 u28 28) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z625,(R Z4913 u84 84),Z625,Z625⟩,⟨(R u62 Z1516 62),Z5488,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2453 u127 127),Z6120,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3357,(R Z7341 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7705 u99 99),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5060 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5606 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2703,Z6532,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4080 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1092,Z5215,Z1092,Z1092⟩,⟨Z2173,(R (R Z5723 u38 38) u102 102),Z2173,Z2173⟩,⟨(R Z2873 u127 127),Z6814,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4524 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5424 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2313,Z5840,Z2313,Z2313⟩,⟨(R (R Z3094 u28 28) u64 64),Z7106,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z667,Z4953,Z667,Z667⟩,⟨Z1650,(R Z5517 u93 93),Z1650,Z1650⟩,⟨(R u104 Z2497 104),Z6220,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3415,(R (R Z7446 u28 28) u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R u90 Z910 90),(R (R Z5109 u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1990 7),Z5633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u61 61),Z6664,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4212 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),(R Z5233 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2221,(R (R Z5743 u38 38) u102 102),Z2221,Z2221⟩,⟨(R u104 Z2914 104),Z6860,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z574 76),Z4562,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1358 31),Z5444,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7195 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4977 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6292,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,(R Z7512 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3828,(R (R Z7801 u52 52) u99 99),(R u76 Z182 76)⟩,⟨Z969,(R (R (R Z5141 u38 38) u84 84) u102 102),Z969,Z969⟩,⟨(R u104 Z2074 104),Z5668,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 Z2781 62),Z6735,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4369 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5260 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4616,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨Z2402,Z6036,Z2402,Z2402⟩,⟨(R u126 Z3305 126),Z7268,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z758,(R (R Z5005 u38 38) u102 102),Z758,Z758⟩,⟨(R Z1760 u102 102),(R Z5556 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2605,(R Z6364 u28 28),Z2605,Z2605⟩,⟨Z3546,(R Z7586 u52 52),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7594 u28 28),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R Z5010 u38 38) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,(R Z5563 u93 93),Z1770,Z1770⟩,⟨(R Z2612 u122 122),Z6400,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R Z7820 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5148 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5674,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u126 Z2803 126),Z6744,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1189,(R (R Z5265 u38 38) u102 102),Z1189,Z1189⟩,⟨(R Z2266 u12 12),Z5775,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4654,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1439 76),Z5474,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 Z2413 63),Z6056,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3321,(R Z7288 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7651 u28 28),(R u65 Z27 65)⟩,⟨Z808,Z5031,Z808,Z808⟩,⟨(R u104 Z1855 104),Z5594,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2661,Z6480,Z2661,Z2661⟩⟩,⟨⟨(R Z296 u102 102),Z3878,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1072,(R Z5176 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2128 121),(R (R Z5711 u38 38) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z2839 63),(R Z6783 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z473,Z4450,Z473,Z473⟩,⟨Z1223,Z5300,Z1223,Z1223⟩,⟨(R u76 Z2284 76),Z5812,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u57 Z3034 57),Z7031,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R (R Z4926 u38 38) u102 102),Z647,Z647⟩,⟨(R u31 Z1558 31),Z5497,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6160,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3376,(R (R Z7360 u28 28) u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3727,(R (R Z7716 u52 52) u99 99),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5071 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5615,Z1897,Z1897⟩,⟨(R Z2715 u84 84),(R Z6565 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5222 u93 93),Z1103,Z1103⟩,⟨(R Z2186 u122 122),(R (R Z5729 u38 38) u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2878,(R Z6832 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z519,(R (R Z4535 u38 38) u102 102),Z519,Z519⟩,⟨(R u90 Z1317 90),(R Z5429 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2323,Z5864,Z2323,Z2323⟩,⟨Z3117,(R (R Z7135 u28 28) u52 52),Z3117,Z3117⟩⟩,⟨⟨Z687,Z4960,Z687,Z687⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5523 u93 93),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2507,Z6240,Z2507,Z2507⟩,⟨Z3428,(R Z7466 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5119 u84 84),Z940,Z940⟩,⟨(R u7 Z1997 7),Z5643,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2758,(R Z6704 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),Z4319,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5239,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,(R (R Z5750 u38 38) u102 102),Z2238,Z2238⟩,⟨Z2922,(R (R Z6867 u52 52) u99 99),Z2922,Z2922⟩⟩,⟨⟨(R u76 Z579 76),Z4582,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1387,(R (R Z5455 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u62 Z2360 62),Z5980,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3202 126),(R Z7220 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u38 38),(R (R (R Z5540 u38 38) u93 93) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2560,(R Z6312 u28 28),Z2560,Z2560⟩,⟨Z3503,(R (R Z7529 u28 28) u52 52),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,Z7609,(R u1 Z15 1)⟩,⟨Z787,Z5015,Z787,Z787⟩,⟨Z1782,(R Z5574 u93 93),Z1782,Z1782⟩,⟨Z2631,(R Z6412 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R (R Z7828 u52 52) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5155 u84 84),Z1025,Z1025⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z6748,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z5271,Z1197,Z1197⟩,⟨(R u76 Z2272 76),Z5780,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6980 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨(R u31 Z1459 31),Z5479,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2429,Z6092,Z2429,Z2429⟩,⟨Z3326,(R Z7292 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7687 u52 52),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5599 u38 38) u102 102),Z1859,Z1859⟩,⟨(R Z2665 u99 99),(R Z6493 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5187 u84 84),Z1076,Z1076⟩,⟨Z2151,(R (R Z5715 u38 38) u102 102),Z2151,Z2151⟩,⟨Z2854,(R Z6796 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z479 76),Z4486,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1230 u84 84),Z5310,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2288 76),Z5820,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u121 Z3058 121),Z7045,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2486,Z6180,Z2486,Z2486⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7729,(R u65 Z63 65)⟩,⟨(R Z885 u26 26),(R Z5094 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1914,Z5622,Z1914,Z1914⟩,⟨Z2719,Z6620,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R Z5226 u93 93),Z1114,Z1114⟩,⟨Z2194,(R (R Z5734 u38 38) u102 102),Z2194,Z2194⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z6841 u28 28) u99 99),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4543 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5436,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2334,Z5894,Z2334,Z2334⟩,⟨(R Z3121 u122 122),(R Z7155 u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4969 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5527 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3445,(R Z7484 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R (R Z7764 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R Z5123 u84 84),Z954,Z954⟩,⟨(R u71 Z2018 71),(R (R Z5656 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2767,(R Z6721 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z366 71),Z4330,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5243,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2242,Z5757,Z2242,Z2242⟩,⟨(R u57 Z2939 57),(R Z6881 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4596,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1391,(R (R Z5459 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6004 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z7246 u52 52),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z733 71),Z4988,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R Z5545 u93 93),Z1741,Z1741⟩,⟨(R Z2586 u52 52),Z6336,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3517,Z7563,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7628 u52 52),(R u65 Z19 65)⟩,⟨Z794,Z5021,Z794,Z794⟩,⟨Z1790,(R Z5581 u93 93),Z1790,Z1790⟩,⟨(R Z2635 u52 52),Z6436,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,Z3864,(R Z7840 u52 52),Z268⟩,⟨Z1044,(R Z5163 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z5693,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2828,(R Z6757 u99 99),Z2828,Z2828⟩⟩,⟨⟨Z436,(R Z4408 u93 93),Z436,Z436⟩,⟨Z1203,Z5277,Z1203,Z1203⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨(R u57 Z3020 57),(R (R Z6994 u28 28) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R (R Z4907 u84 84) u93 93),Z620,Z620⟩,⟨(R u62 Z1509 62),Z5484,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u127 127),Z6108,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3352,(R Z7305 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7694 u28 28),Z35⟩,⟨(R u65 Z840 65),Z5044,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1863 104),(R (R Z5603 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2697,Z6520,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z317 7),Z3899,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨Z2162,(R (R Z5720 u38 38) u102 102),Z2162,Z2162⟩,⟨Z2863,(R Z6808 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4516 u38 38) u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1235,(R Z5421 u93 93),Z1235,Z1235⟩,⟨Z2304,Z5829,Z2304,Z2304⟩,⟨Z3071,Z7099,Z3071,Z3071⟩⟩,⟨⟨Z658,Z4934,Z658,Z658⟩,⟨(R u31 Z1614 31),(R Z5514 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2490,(R Z6196 u28 28),Z2490,Z2490⟩,⟨Z3390,Z7436,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7744 u28 28),(R u65 Z67 65)⟩,⟨(R u90 Z907 90),(R (R Z5103 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1922 u102 102),Z5628,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2731,(R (R Z6648 u52 52) u99 99),Z2731,Z2731⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨(R Z1124 u94 94),(R Z5230 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,(R (R Z5739 u38 38) u102 102),Z2210,Z2210⟩,⟨Z2911,(R (R Z6846 u28 28) u52 52),Z2911,Z2911⟩⟩,⟨⟨Z535,Z4554,Z535,Z535⟩,⟨Z1341,Z5440,Z1341,Z1341⟩,⟨Z2344,Z5942,Z2344,Z2344⟩,⟨(R u62 Z3191 62),(R Z7172 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4974 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6280,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R (R Z7768 u28 28) u52 52),(R Z163 u12 12)⟩,⟨(R Z966 u84 84),(R Z5129 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2062 104),Z5663,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2772,(R Z6729 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4350,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1161 71),Z5254,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z5762,Z2247,Z2247⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6910 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4603,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5464,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2393 126),(R Z6024 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5002 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R Z5551 u93 93),Z1754,Z1754⟩,⟨Z2598,Z6352,Z2598,Z2598⟩,⟨Z3524,(R Z7578 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7641 u52 52),(R u65 Z23 65)⟩,⟨Z799,Z5026,Z799,Z799⟩,⟨Z1822,Z5590,Z1822,Z1822⟩,⟨Z2644,Z6452,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨Z1053,(R Z5170 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2121 121),Z5703,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2833 63),(R Z6762 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4426 u38 38) u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1210,Z5286,Z1210,Z1210⟩,⟨Z2280,Z5798,Z2280,Z2280⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7000 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z629,(R Z4914 u84 84),Z629,Z629⟩,⟨(R u62 Z1520 62),Z5489,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨Z3359,(R Z7354 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7708,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5608,Z1885,Z1885⟩,⟨Z2704,(R Z6548 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1098,Z5217,Z1098,Z1098⟩,⟨Z2177,(R (R Z5725 u38 38) u102 102),Z2177,Z2177⟩,⟨Z2874,(R Z6816 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z493,(R (R Z4526 u38 38) u102 102),Z493,Z493⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5425 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2316 u61 61),Z5841,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7120,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z677,Z4954,Z677,Z677⟩,⟨Z1652,(R Z5518 u93 93),Z1652,Z1652⟩,⟨(R u104 Z2498 104),Z6224,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R (R Z7748 u28 28) u99 99),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R (R Z5111 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z5634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),(R Z6668 u52 52),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4231,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5235,Z1129,Z1129⟩,⟨Z2222,(R (R Z5744 u38 38) u102 102),Z2222,Z2222⟩,⟨(R u104 Z2916 104),(R Z6861 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u76 Z575 76),Z4564,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),Z5447,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2348,Z5964,Z2348,Z2348⟩,⟨(R u126 Z3195 126),Z7198,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4980 u38 38) u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1706 u99 99),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3488,(R Z7515 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3829,(R Z7802 u99 99),(R u76 Z185 76)⟩,⟨Z971,(R (R (R Z5142 u38 38) u84 84) u102 102),Z971,Z971⟩,⟨(R u104 Z2075 104),Z5669,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u62 Z2783 62),Z6737,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4371 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5261 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨(R u121 Z2957 121),(R Z6939 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4627,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1430 76),Z5468,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2404 63),Z6040,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3306 126),(R Z7270 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z762,(R (R Z5006 u38 38) u102 102),Z762,Z762⟩,⟨(R Z1761 u102 102),(R Z5559 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2607 u122 122),(R Z6376 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R (R Z7595 u28 28) u52 52),(R u1 Z12 1)⟩,⟨Z782,Z5012,Z782,Z782⟩,⟨Z1771,(R Z5564 u93 93),Z1771,Z1771⟩,⟨Z2613,Z6404,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R (R Z7821 u52 52) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5149 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5676,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u126 Z2807 126),Z6745,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4382 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1193,(R (R Z5266 u38 38) u102 102),Z1193,Z1193⟩,⟨(R Z2267 u12 12),Z5776,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2962 121),Z6963,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4666,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u31 Z1449 31),Z5476,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2415 63),Z6060,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3323,Z7289,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7672 u99 99),(R u65 Z28 65)⟩,⟨Z811,Z5032,Z811,Z811⟩,⟨(R u104 Z1856 104),Z5595,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2662 u99 99),Z6484,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R Z297 u102 102),Z3879,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1073 u93 93),(R Z5180 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2131,(R (R Z5712 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u63 Z2842 63),(R Z6786 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4470 u38 38) u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1224,Z5303,Z1224,Z1224⟩,⟨Z2285,Z5814,Z2285,Z2285⟩,⟨(R u121 Z3046 121),(R Z7032 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4927,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5499,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6168,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3378,(R Z7377 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7717 u99 99),(R u1 Z44 1)⟩,⟨Z859,(R (R Z5088 u84 84) u93 93),Z859,Z859⟩,⟨Z1908,Z5617,Z1908,Z1908⟩,⟨(R Z2716 u84 84),(R Z6568 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5223 u93 93),Z1105,Z1105⟩,⟨(R Z2187 u122 122),(R (R Z5730 u38 38) u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2882,Z6835,Z2882,Z2882⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4537 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 Z1322 90),(R (R Z5432 u38 38) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2325,Z5866,Z2325,Z2325⟩,⟨(R Z3118 u122 122),Z7148,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z689,Z4961,Z689,Z689⟩,⟨(R Z1658 u94 94),(R Z5524 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),Z6244,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,(R Z7471 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R Z7756 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R Z5120 u84 84),Z941,Z941⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5647,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2761,Z6708,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2239 u99 99),Z5754,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u104 Z2923 104),(R Z6868 u99 99),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z580 76),Z4584,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1388 u95 95),(R (R Z5456 u38 38) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2364 62),Z5984,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3207 126),(R Z7225 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4985,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1735 u38 38),(R Z5542 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2581 u52 52),Z6320,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3505,(R Z7551 u99 99),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R Z7612 u99 99),(R u1 Z16 1)⟩,⟨Z788,Z5016,Z788,Z788⟩,⟨Z1787,(R Z5575 u93 93),Z1787,Z1787⟩,⟨Z2632,Z6420,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R (R Z7830 u52 52) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1027,(R Z5157 u84 84),Z1027,Z1027⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z6751,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1199,Z5273,Z1199,Z1199⟩,⟨Z2273,Z5783,Z2273,Z2273⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z606,Z4688,Z606,Z606⟩,⟨(R u31 Z1461 31),Z5481,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2438,(R Z6096 u52 52),Z2438,Z2438⟩,⟨Z3335,(R Z7297 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R Z7689 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z5039,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1860,(R (R Z5600 u38 38) u102 102),Z1860,Z1860⟩,⟨Z2693,(R Z6496 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5190 u84 84),Z1077,Z1077⟩,⟨Z2157,(R (R Z5717 u38 38) u102 102),Z2157,Z2157⟩,⟨Z2855,(R Z6799 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4494,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1231 u84 84),(R Z5418 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2289,Z5821,Z2289,Z2289⟩,⟨(R u121 Z3059 121),Z7064,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨(R u31 Z1574 31),(R Z5511 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2487,Z6184,Z2487,Z2487⟩,⟨Z3385,Z7415,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R Z7732 u52 52),(R u65 Z64 65)⟩,⟨(R u90 Z895 90),(R Z5096 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u102 102),Z5625,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2722,Z6628,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z331 71),(R Z4154 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1115,(R Z5227 u93 93),Z1115,Z1115⟩,⟨Z2196,(R (R Z5735 u38 38) u102 102),Z2196,Z2196⟩,⟨Z2905,(R Z6842 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4546 u38 38) u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5437,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2336,Z5906,Z2336,Z2336⟩,⟨(R Z3123 u122 122),(R (R Z7156 u52 52) u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4970 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5528 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6264,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3446,(R Z7488 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3801,(R Z7765 u28 28),Z141⟩,⟨Z958,(R Z5124 u84 84),Z958,Z958⟩,⟨(R u71 Z2019 71),(R (R Z5657 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2769,(R Z6724 u99 99),Z2769,Z2769⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4334,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1148 7),Z5244,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z5758,Z2243,Z2243⟩,⟨(R u57 Z2940 57),(R Z6883 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4599,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1392 u95 95),(R (R Z5460 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2384 126),Z6008,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7247,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4991 u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z5546 u93 93),Z1746,Z1746⟩,⟨Z2589,Z6340,Z2589,Z2589⟩,⟨Z3519,(R Z7566 u52 52),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7630 u52 52),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),Z5022,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1791,(R (R Z5587 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2637 u52 52),Z6440,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z3866,(R Z7849 u52 52),(R Z269 u38 38)⟩,⟨Z1046,(R Z5165 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z5696,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2829,Z6758,Z2829,Z2829⟩⟩,⟨⟨Z440,(R Z4414 u93 93),Z440,Z440⟩,⟨Z1205,Z5278,Z1205,Z1205⟩,⟨(R u76 Z2277 76),Z5792,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,(R Z4908 u84 84),Z621,Z621⟩,⟨(R u62 Z1510 62),Z5485,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2451 u127 127),Z6112,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R (R Z7695 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5045,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1864,(R (R Z5604 u38 38) u102 102),Z1864,Z1864⟩,⟨Z2698,Z6524,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z318 71),Z4074,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5211 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2164,(R (R Z5721 u38 38) u102 102),Z2164,Z2164⟩,⟨Z2864,Z6810,Z2864,Z2864⟩⟩,⟨⟨Z484,(R (R Z4518 u38 38) u102 102),Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z5832,Z2306,Z2306⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7100 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z661,Z4935,Z661,Z661⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5515 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u104 Z2491 104),(R Z6208 u99 99),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3412,(R Z7437 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨(R u90 Z908 90),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1923,Z5629,Z1923,Z1923⟩,⟨Z2735,(R Z6652 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),(R Z4200 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),(R Z5231 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,(R (R Z5740 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u104 Z2912 104),(R Z6847 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z545,Z4556,Z545,Z545⟩,⟨(R u31 Z1352 31),Z5441,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2345,Z5950,Z2345,Z2345⟩,⟨(R u62 Z3192 62),Z7173,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z705,(R Z4975 u93 93),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R Z7499 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z164,Z3826,(R Z7797 u99 99),Z164⟩,⟨(R Z967 u84 84),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z5665,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u62 Z2774 62),Z6731,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z5763,Z2248,Z2248⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4610,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u90 Z1424 90),Z5465,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2396 u102 102),Z6028,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u126 Z3303 126),(R (R Z7255 u28 28) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5003 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5552 u93 93),Z1758,Z1758⟩,⟨Z2599,Z6356,Z2599,Z2599⟩,⟨Z3528,(R Z7581 u99 99),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7645 u28 28) u99 99),(R u65 Z24 65)⟩,⟨Z800,Z5027,Z800,Z800⟩,⟨Z1827,Z5591,Z1827,Z1827⟩,⟨Z2646,(R Z6456 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1056,(R Z5172 u84 84),Z1056,Z1056⟩,⟨(R u121 Z2123 121),(R (R Z5708 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2836 63),(R Z6769 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4427 u38 38) u102 102),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1212,Z5287,Z1212,Z1212⟩,⟨(R u76 Z2281 76),Z5799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7014 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z632,Z4922,Z632,Z632⟩,⟨(R u31 Z1554 31),Z5490,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2461,Z6128,Z2461,Z2461⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7712 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5065 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z5609,Z1888,Z1888⟩,⟨Z2706,(R Z6560 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z4086,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1099,Z5218,Z1099,Z1099⟩,⟨Z2180,(R (R Z5726 u38 38) u102 102),Z2180,Z2180⟩,⟨(R Z2875 u127 127),(R Z6822 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4528 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),Z5843,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3102,(R Z7121 u99 99),Z3102,Z3102⟩⟩,⟨⟨Z679,(R (R Z4955 u38 38) u102 102),Z679,Z679⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5519 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2499,(R Z6228 u52 52),Z2499,Z2499⟩,⟨Z3424,(R Z7450 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R (R Z7750 u28 28) u99 99),Z88⟩,⟨Z917,(R (R Z5113 u84 84) u93 93),Z917,Z917⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2743 u61 61),Z6672,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4239,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2234,(R (R Z5745 u38 38) u102 102),Z2234,Z2234⟩,⟨Z2917,(R Z6863 u99 99),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z576 76),Z4567,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1375,Z5449,Z1375,Z1375⟩,⟨(R u62 Z2351 62),Z5968,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3197 126),(R Z7200 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4981,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3830,Z7812,(R Z190 u84 84)⟩,⟨Z973,(R (R (R Z5144 u38 38) u84 84) u102 102),Z973,Z973⟩,⟨(R u104 Z2076 104),Z5670,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u62 Z2787 62),(R Z6738 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4374 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1177 u95 95),(R (R Z5262 u38 38) u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2256,Z5770,Z2256,Z2256⟩,⟨(R u121 Z2958 121),Z6942,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4628,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5470,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2407 63),Z6044,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R Z3315 u127 127),(R Z7275 u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z772,(R (R Z5007 u38 38) u102 102),Z772,Z772⟩,⟨Z1762,(R Z5560 u93 93),Z1762,Z1762⟩,⟨(R Z2608 u122 122),Z6380,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3548,(R (R Z7590 u28 28) u99 99),Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38289 ok38289)
