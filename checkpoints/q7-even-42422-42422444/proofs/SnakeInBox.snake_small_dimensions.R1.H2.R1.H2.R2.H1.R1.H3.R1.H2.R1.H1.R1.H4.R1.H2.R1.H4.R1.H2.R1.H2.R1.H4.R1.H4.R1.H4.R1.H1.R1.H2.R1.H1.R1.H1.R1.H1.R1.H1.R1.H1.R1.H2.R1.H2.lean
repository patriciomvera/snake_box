import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16444 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8191102043237306908684) (lf 286725) (lf 286725)) (lf 1107989974220161174) (lf 66528037642343) (lf 116560447045686)) (node (node (lf 117110136348821) (lf 7969930296323065118788) (lf 117110136348821) (lf 117110136348821)) (lf 11953868503918561476612) (lf 1108019663920054450) (lf 98966515908636)) (node (lf 12013854883) (lf 1531270608053633044) (lf 3211569) (lf 119858310889516)) (node (lf 11068316684945203691532) (lf 53332690034775) (lf 3391869) (lf 126457528238156))) (node (node (node (lf 11074084997) (lf 8191102048734865047574) (lf 11074084997) (lf 11074084997)) (lf 11584834533905444192282) (lf 15906660523) (lf 136352327729216)) (node (lf 14698127515) (lf 126458200121538) (lf 16577781975) (lf 116558702215196)) (node (lf 99517413499013) (lf 119311441748167) (lf 3162439) (lf 8264979113515059462196)) (node (lf 1450033) (lf 1585320401457315872) (lf 105563585773596) (lf 131956428636256))) (node (node (node (lf 9887652997286160605188) (lf 7010510433512864399392) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4362592311) (lf 7584211047) (lf 136353669906516)) (node (lf 88521223348365) (lf 8707854107422429315212) (lf 210014640652382) (lf 102265856147496)) (node (lf 126456052375714) (lf 66526963769431) (lf 3408225) (lf 112162400469046)) (node (lf 3691421747) (lf 7047241797) (lf 116559507521576) (lf 9150621008329054142554))) (node (node (node (lf 5435957257) (lf 8191210143922015158310) (lf 5435957257) (lf 5435957257)) (lf 12953452704) (lf 1085498367650955440) (lf 6862945485923151052828)) (node (lf 1826967) (lf 6107603027) (lf 3162383) (lf 8855247897879028072492)) (node (lf 128104984289447) (lf 999920078253867162) (lf 3457393) (lf 126456320278586)) (node (lf 3557072917) (lf 131407277777063) (lf 131952938975276) (lf 7969849198544423469064)))) (node (node (node (node (lf 1204357) (lf 6051225691885624573972) (lf 1204357) (lf 1204357)) (lf 3691421737) (lf 8121032745) (lf 136351656640566)) (node (node (lf 954862087519248530) (lf 8191327260602071187536) (lf 954862087519248530) (lf 954862087519248530)) (lf 954875284410613892) (lf 2023543) (lf 8486313007608072929308)) (node (lf 1351717) (lf 121510330785989) (lf 3424565) (lf 9150503889449974857772)) (node (lf 130304007577765) (lf 6376087639) (lf 3506557) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 8191291199919214952470) (lf 11074183301) (lf 11074183301)) (lf 4362575931) (lf 16040681643) (lf 1785946)) (node (lf 14698373275) (lf 14698520779) (lf 2039929) (lf 131951865233436)) (node (lf 810742502000967812) (lf 135804250415303) (lf 3457357) (lf 8486367063997741006900)) (node (lf 62126769446953) (lf 1013431976714764496) (lf 117658213859356) (lf 136355548954736))) (node (node (node (lf 112711552966797) (lf 8191210140623480274976) (lf 112711552966797) (lf 112711552966797)) (lf 12953575607) (lf 16108085478) (lf 131955757547606)) (node (lf 990879889489084564) (lf 7449747535) (lf 3162371) (lf 117659019165736)) (node (lf 3288670247) (lf 136904298930391) (lf 3375461) (lf 123157516910646)) (node (lf 12550840499) (lf 195719646969892) (lf 126455112319016) (lf 5682263782215928414216))) (node (node (node (lf 1812127763) (lf 8560262118987189125158) (lf 1812127763) (lf 1812127763)) (lf 13356277955) (lf 811091) (lf 8264898035527627112476)) (node (lf 1297071879269613584) (lf 14698586323) (lf 3293463) (lf 102266124582956)) (node (lf 792726454291169416) (lf 15101305051) (lf 3424627) (lf 116561118134336)) (node (lf 134152566751380) (lf 131407143297191) (lf 105565196386356) (lf 8560289124092278980616)))) (node (node (node (node (lf 1597587) (lf 6125039689778361270292) (lf 1597587) (lf 1597587)) (lf 8120623145) (lf 136905372803241) (lf 117660227125306)) (node (lf 152837887811602) (lf 116561924366468) (lf 8121147447) (lf 7527109337371195686940)) (node (lf 3557138469) (lf 121510330671253) (lf 3277113) (lf 9150593961442522431532)) (node (lf 1062946280693907620) (lf 15101321431) (lf 3408255) (lf 119861129461846))) (node (node (node (lf 145136608681988) (lf 6125039693076896153626) (lf 145136608681988) (lf 145136608681988)) (lf 4362575925) (lf 130857051963562) (lf 2031736)) (node (lf 18143888236565) (lf 1495237412451287052) (lf 136905775456473) (lf 6641602578033813061672)) (node (lf 10846928735012546469922) (lf 8191327264458147414166) (lf 3424597) (lf 119858847760436)) (node (lf 132503030833321) (lf 1013430876934635680) (lf 136349911810076) (lf 9150548947436481200212))) (node (node (node (lf 112161730035853) (lf 8560289137286418513952) (lf 112161730035853) (lf 112161730035853)) (lf 4362592305) (lf 1657386792259289136) (lf 126458870415456)) (node (lf 1319067) (lf 62128917192781) (lf 3482023) (lf 8855446054063609479208)) (node (lf 3288670245) (lf 136354006221012) (lf 3506533) (lf 8486367067296275890234)) (node (lf 12282388643) (lf 61029808136231) (lf 102266124582956) (lf 7674584199774221926408))) (node (node (node (lf 14161191059) (lf 8560289146082511536176) (lf 14161191059) (lf 14161191059)) (lf 13624729795) (lf 2007267) (lf 7084324429206577840156)) (node (lf 123708011454621) (lf 14430134467) (lf 3244321) (lf 9150422824656682041388)) (node (lf 1044931881915941000) (lf 15101305045) (lf 3408249) (lf 9150503900445091135552)) (node (lf 4228309031) (lf 8781695141208057757862) (lf 117659824472116) (lf 8191029985643268849676)))) (node (node (node (node (lf 1409359877) (lf 8191291198819703324692) (lf 1409359877) (lf 1409359877)) (lf 8120705065) (lf 1117024664621465768) (lf 119859653066816)) (node (lf 1269787) (lf 127008023044291) (lf 7986667575) (lf 105563585773596)) (node (lf 99517413499043) (lf 9003002017000365523092) (lf 3408193) (lf 102266661453876)) (node (lf 4228259887) (lf 53332690018337) (lf 92369446043676) (lf 126458467762266))) (node (node (node (lf 11275411588) (lf 8560262112390119358490) (lf 11275411588) (lf 11275411588)) (lf 4094074909) (lf 16175177933) (lf 119860995244116)) (node (lf 10478020867438799912972) (lf 130305886822541) (lf 136905574121688) (lf 7527082322370501181480)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3359067) (lf 136351522422836)) (node (lf 1080969475564863656) (lf 15504007363) (lf 102265856147496) (lf 9150566962934502342742))) (node (node (node (lf 1140957193) (lf 7010555472807673069606) (lf 1140957193) (lf 1140957193)) (lf 106115691323553) (lf 132507057660081) (lf 136354877866086)) (node (lf 1269911) (lf 16107839692) (lf 3227913) (lf 7527082324569524437036)) (node (lf 7046766601) (lf 1558297154224275530) (lf 3285391) (lf 116560715481146)) (node (lf 1482805) (lf 128108608643271) (lf 116559775957036) (lf 7969741112153366380552))) (node (node (node (lf 117108525670547) (lf 8191291221909447508030) (lf 117108525670547) (lf 117108525670547)) (lf 15235375299) (lf 2023603) (lf 8855211860285916020764)) (node (lf 11476967587) (lf 8043744303020015894674) (lf 3309863) (lf 9150449846254446313516)) (node (lf 12550758563) (lf 14832803997) (lf 3506553) (lf 9150666030031676768320)) (node (lf 105015642841255) (lf 1908841) (lf 131953475846196) (lf 6051252709085342334988))))) (node (node (node (node (node (lf 548869) (lf 8191327223218675843084) (lf 548869) (lf 548869)) (lf 1107986125593821334) (lf 66527500754985) (lf 123157516910646)) (node (node (lf 117110136283269) (lf 8191327254005001420868) (lf 117110136283269) (lf 117110136283269)) (lf 117111747289283) (lf 2040053) (lf 7527082315773431414812)) (node (lf 15235080355) (lf 1531272257522401300) (lf 3244337) (lf 123156845821996)) (node (lf 11068316686594672459788) (lf 6510338139) (lf 3416479) (lf 131955086458956))) (node (node (node (lf 10000375941) (lf 7010555464011580047382) (lf 10000375941) (lf 10000375941)) (lf 104466155454634) (lf 15906463915) (lf 1671244)) (node (lf 102814874558611) (lf 1663051) (lf 16577781943) (lf 117658213859356)) (node (lf 810742502202319010) (lf 119311441748119) (lf 3293511) (lf 8855274923874838855732)) (node (lf 35737416605737) (lf 1585320401054597152) (lf 1277980) (lf 136354475212896))) (node (node (node (lf 95118293049477) (lf 7969786161343779700768) (lf 95118293049477) (lf 95118293049477)) (lf 4228341815) (lf 7584211023) (lf 119861129461846)) (node (lf 121506840682645) (lf 8707854109071898083468) (lf 210014640652350) (lf 105564391079976)) (node (lf 1384489) (lf 66526963769429) (lf 3440993) (lf 116560447045686)) (node (lf 3959857203) (lf 6644342821) (lf 117659019165736) (lf 5460866824533992112136))) (node (node (node (lf 3288604689) (lf 8191291208715307974694) (lf 3288604689) (lf 3288604689)) (lf 1597507) (lf 1085497268139327664) (lf 92369446043676)) (node (lf 1827007) (lf 6107619411) (lf 3162391) (lf 9150395803058917769260)) (node (lf 128104984289445) (lf 999920078253801626) (lf 3482023) (lf 131953878499386)) (node (lf 11363464594523139899412) (lf 128108608413863) (lf 136350985551916) (lf 8191291192222633558024)))) (node (node (node (node (lf 1335429) (lf 6125012668180596998164) (lf 1335429) (lf 1335429)) (lf 8120623157) (lf 136905372803303) (lf 105565599039546)) (node (node (lf 954862087519248516) (lf 8560289168072744091736) (lf 954862087519248516) (lf 954862087519248516)) (lf 112163408068740) (lf 991351) (lf 8855247889082935050268)) (node (lf 3557072931) (lf 121510599237829) (lf 3522869) (lf 8486457131592242069548)) (node (lf 130304007577741) (lf 12913153249393756520526) (lf 3539325) (lf 126458065109076))) (node (node (node (lf 13221666949) (lf 8191327228716233981974) (lf 13221666949) (lf 13221666949)) (lf 4094124085) (lf 130857723248842) (lf 1835104)) (node (lf 120409073868947) (lf 14698504387) (lf 8121147481) (lf 136349911810076)) (node (lf 810742502202318980) (lf 135804250415255) (lf 3490125) (lf 8855301945472603127860)) (node (lf 91880723694654925561987088) (lf 1013431976714764448) (lf 123155772080156) (lf 9150621000632472748108))) (node (node (node (lf 94568470126724) (lf 8560145022098342395936) (lf 94568470126724) (lf 94568470126724)) (lf 12819325111) (lf 1974385) (lf 136353804124246)) (node (lf 990879889489084556) (lf 7449731143) (lf 3187075) (lf 126455112319016)) (node (lf 2751782921) (lf 136904298930389) (lf 3391845) (lf 131953610063926)) (node (lf 12148170915) (lf 195720049623076) (lf 131952670539816) (lf 5903624711100845686792))) (node (node (node (lf 10134659219) (lf 8560262121186212380714) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 811059) (lf 6641602571436743295004)) (node (lf 12953329821) (lf 14295916739) (lf 3522845) (lf 8264979109117012951084)) (node (lf 1044931881915957412) (lf 14832853205) (lf 3473779) (lf 126456722931776)) (node (lf 1098977826827436180) (lf 135805189808295) (lf 1474612) (lf 6051198665889813790732)))) (node (node (node (node (lf 1597603) (lf 7010483405318030360596) (lf 1597603) (lf 1597603)) (lf 4362510377) (lf 136355549880550) (lf 1572928)) (node (lf 118209782145171) (lf 56630687883331) (lf 974951) (lf 8264979100320919928860)) (node (lf 3557072901) (lf 9003002018649834406084) (lf 3359035) (lf 9150620983040286703660)) (node (lf 1062946280693907596) (lf 14967070935) (lf 3441023) (lf 123159664394326))) (node (node (node (lf 1188972292932182020) (lf 7010483408616565243930) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 4362575917) (lf 1974509) (lf 131955086458956)) (node (lf 18143888236557) (lf 1495239061920055308) (lf 136905708437736) (lf 6862963506918730334248)) (node (lf 10847144907794660253730) (lf 9076798002144061571222) (lf 3490133) (lf 123157382692916)) (node (lf 132504104607917) (lf 1859683) (lf 94569274638376) (lf 9150593983432754987092))) (node (node (node (lf 918828892453707908) (lf 7674593222366639472676) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362592289) (lf 132507192074417) (lf 131956428636256)) (node (lf 1319063) (lf 62128917192721) (lf 3514795) (lf 6862999537914772619308)) (node (lf 2751766537) (lf 136354476007638) (lf 3359079) (lf 8855301948771138011194)) (node (lf 12282388627) (lf 108203214782563847118798918) (lf 105564659515436) (lf 8191093033839028895752))) (node (node (node (lf 1220629) (lf 7969876249829001691198) (lf 1220629) (lf 1220629)) (lf 14161600707) (lf 2007219) (lf 94568469331996)) (node (lf 123158188531868) (lf 14430134419) (lf 3162407) (lf 105564659515436)) (node (lf 1400875) (lf 15101305037) (lf 3424633) (lf 8486457142587358347328)) (node (lf 4228309015) (lf 9076843046387410583718) (lf 119858847760436) (lf 6051225687487578062860)))) (node (node (node (node (lf 4630585349) (lf 8560262109091584475156) (lf 4630585349) (lf 4630585349)) (lf 1405158271735988264) (lf 136355549880488) (lf 123158187999296)) (node (lf 32437539397651) (lf 14362927298) (lf 16712130791) (lf 8486367050803601473564)) (node (lf 99517413531813) (lf 9003002018649834291348) (lf 3547567) (lf 7527109350565335220276)) (node (lf 7449485359) (lf 53332689952801) (lf 94568469331996) (lf 131956025983066))) (node (node (node (lf 1376393) (lf 8560289133987883630618) (lf 1376393) (lf 1376393)) (lf 4094009373) (lf 16175177901) (lf 123159530176596)) (node (lf 88521223397525) (lf 8707854109071898132676) (lf 3113020) (lf 7822230227550390878248)) (node (lf 100066833784994) (lf 1777753) (lf 3391835) (lf 8486484157588052852788)) (node (lf 131953275011240) (lf 15504007331) (lf 105564391079976) (lf 9150593984532266614870))) (node (node (node (lf 2214731789) (lf 7969786164642314584102) (lf 2214731789) (lf 2214731789)) (lf 106115624206496) (lf 132506789224625) (lf 136355548954736)) (node (lf 1564827) (lf 16107962577) (lf 3260681) (lf 7822230229749414133804)) (node (lf 97318121824421) (lf 1558297154224275482) (lf 3375473) (lf 117660227125306)) (node (lf 3557187621) (lf 128108608643239) (lf 117659287601196) (lf 8560036922513145774088))) (node (node (node (lf 117110136283283) (lf 8781587032269226901566) (lf 117110136283283) (lf 117110136283283)) (lf 8338874188302428700867) (lf 1859795) (lf 9150359765465805717532)) (node (lf 12013838499) (lf 48933972254741) (lf 3457325) (lf 112161729380396)) (node (lf 102266125508770) (lf 14832738461) (lf 3187075) (lf 116561923440716)) (node (lf 135802505322663) (lf 7584161895) (lf 136351522422836) (lf 6125039685380314759180))))) (node (node (node (node (node (lf 548899) (lf 8560262104693537964044) (lf 548899) (lf 548899)) (lf 1107989974220062870) (lf 8121098345) (lf 126456051843126)) (node (node (lf 810733704834072708) (lf 8560262135479863541828) (lf 810733704834072708) (lf 810733704834072708)) (lf 117111747289221) (lf 2007253) (lf 7822230220953321111580)) (node (lf 12013887651) (lf 121510599237843) (lf 3309873) (lf 131952938975276)) (node (lf 97318390292645) (lf 6510338135) (lf 3441021) (lf 136353133035596))) (node (node (node (lf 11074117765) (lf 7969849206241004863510) (lf 11074117765) (lf 11074117765)) (lf 104466155454618) (lf 16040878283) (lf 1736788)) (node (lf 120407060603027) (lf 1486237360290619458) (lf 16577650871) (lf 119857237147676)) (node (lf 774711505958748292) (lf 122610110881991) (lf 3195211) (lf 9150422829054728552500)) (node (lf 62125695672361) (lf 123709890961617) (lf 112160655638556) (lf 131956831289446))) (node (node (node (lf 112710479093893) (lf 7674701306558673305632) (lf 112710479093893) (lf 112710479093893)) (lf 106115691405495) (lf 7584210991) (lf 123159664394326)) (node (lf 121506572181645) (lf 5436465223) (lf 210014640521278) (lf 112161460944936)) (node (lf 2751782949) (lf 123709622509781) (lf 3490145) (lf 117659958689846)) (node (lf 3959873587) (lf 195720049868868) (lf 119858042454056) (lf 5682227753418909384712))) (node (node (node (lf 5436219409) (lf 8560226090190170095654) (lf 5436219409) (lf 5436219409)) (lf 4765294659) (lf 974947) (lf 7527028272577902870556)) (node (lf 1318945) (lf 5839151123) (lf 3227927) (lf 100067101294636)) (node (lf 128104447385737) (lf 990912328639266970) (lf 3359091) (lf 136351925076026)) (node (lf 99517816152213) (lf 127008828350631) (lf 100067638165556) (lf 8191327221019652587528)))) (node (node (node (node (lf 1597573) (lf 7010456383720266088468) (lf 1597573) (lf 1597573)) (lf 4362526761) (lf 132506789404841) (lf 1523770)) (node (node (lf 1237015) (lf 8781650096957661364312) (lf 1237015) (lf 1237015)) (lf 116561454579844) (lf 8121147495) (lf 9150395794262824747036)) (node (lf 3020234789) (lf 121510599237781) (lf 3408183) (lf 9150539918246993887276)) (node (lf 130303739076749) (lf 123710025195735) (lf 3359103) (lf 131955623329876))) (node (node (node (lf 13221798021) (lf 8560262110191096102934) (lf 13221798021) (lf 13221798021)) (lf 4094124077) (lf 130857723248810) (lf 1884262)) (node (lf 981886983818403986) (lf 119860459299010) (lf 8121032793) (lf 8265105201110486532124)) (node (lf 56628540153895) (lf 118211661586583) (lf 3375445) (lf 112162266251316)) (node (lf 91882494649641645491159056) (lf 1013431976714698912) (lf 126454307012636) (lf 9150666036628746534988))) (node (node (node (lf 112160656171140) (lf 8191327234213792120864) (lf 112160656171140) (lf 112160656171140)) (lf 105565935583414) (lf 1657386792662138960) (lf 123159932829786)) (node (lf 990878240020267148) (lf 7449862223) (lf 3318163) (lf 131952670539816)) (node (lf 7046766631) (lf 123159866687700) (lf 3424613) (lf 136351656640566)) (node (lf 12148170899) (lf 1892455) (lf 136350717116456) (lf 5903651732698609958920))) (node (node (node (lf 10403094675) (lf 7969849220534656024624) (lf 10403094675) (lf 10403094675)) (lf 14161584323) (lf 679987) (lf 6715389547731715719196)) (node (lf 15100813469) (lf 14295916691) (lf 3178785) (lf 8486340038001930223660)) (node (lf 1044928033423917192) (lf 14832853197) (lf 3252619) (lf 131954281152576)) (node (lf 134152566636692) (lf 9076870068535266394310) (lf 112162266251316) (lf 6124985642184786214924)))) (node (node (node (node (lf 106663500726404) (lf 6493992585651732906004) (lf 106663500726404) (lf 106663500726404)) (lf 8120705077) (lf 131957033582760) (lf 116561118134336)) (node (lf 14429905047) (lf 1468220762757849154) (lf 974935) (lf 8855274910680699322396)) (node (lf 95119098552483) (lf 9003002018649834406036) (lf 3391803) (lf 9150666019036560490540)) (node (lf 1062944631225090188) (lf 123160269373654) (lf 3473791) (lf 131955757547606))) (node (node (node (lf 11275411588) (lf 8191093043734633545754) (lf 11275411588) (lf 11275411588)) (lf 4362575901) (lf 1941709) (lf 136353133035596)) (node (lf 15944730714125) (lf 130305886871749) (lf 136905708437720) (lf 6862999535715749363752)) (node (lf 10847144912193109426215) (lf 9076770979996205891734) (lf 3359063) (lf 126455917625396)) (node (lf 132504104607913) (lf 843875) (lf 98967321215016) (lf 9150621005030519259220))) (node (node (node (lf 385041) (lf 8191102056431446442020) (lf 385041) (lf 385041)) (lf 4362477601) (lf 132507191877809) (lf 136354475212896)) (node (lf 1564833) (lf 131956429430988) (lf 3383707) (lf 7084360466799689891884)) (node (lf 3288670217) (lf 136354476007636) (lf 3424615) (lf 9150449853951027707962)) (node (lf 12550824099) (lf 108203214782563847118798886) (lf 1409068) (lf 6494001586253917896712))) (node (node (node (lf 46732801187861) (lf 7969885257028256448574) (lf 46732801187861) (lf 46732801187861)) (lf 15235342531) (lf 2023651) (lf 7527046286976412385308)) (node (lf 2886000675) (lf 14698569923) (lf 3227943) (lf 8486367059599694495788)) (node (lf 11611234467) (lf 15101304989) (lf 3449251) (lf 9150539929242110165056)) (node (lf 3691307031) (lf 9076870068535266164902) (lf 123157382692916) (lf 6125012663782550487052)))) (node (node (node (node (lf 9463472261) (lf 7010483406417541988374) (lf 9463472261) (lf 9463472261)) (lf 11584834534455804051498) (lf 16040960203) (lf 126456722931776)) (node (lf 50031738724379) (lf 15436669122) (lf 16712130775) (lf 8855301932278463594524)) (node (lf 95119098552453) (lf 1761367) (lf 3178821) (lf 7822257255745224917044)) (node (lf 3154468903) (lf 53332287299617) (lf 98966515908636) (lf 136354072559706))) (node (node (node (lf 1155085) (lf 6125057710773940551712) (lf 1155085) (lf 1155085)) (lf 1564735) (lf 15906480301) (lf 126458065109076)) (node (lf 86322065875085) (lf 8117504253868195217548) (lf 1941725) (lf 8264952085320225423400)) (node (lf 126455112851618) (lf 53332287348821) (lf 3440987) (lf 8855419039062914973748)) (node (lf 131954281685164) (lf 1859779) (lf 1376296) (lf 9150621006130030886998))) (node (node (node (lf 2214731785) (lf 8560081975002093977638) (lf 2214731785) (lf 2214731785)) (lf 12953567408) (lf 1085498367919587536) (lf 6346436651858344083484)) (node (lf 1826971) (lf 1728595) (lf 3195149) (lf 8043591158634331406380)) (node (lf 92919941079177) (lf 1558295504352788506) (lf 3408241) (lf 119859250413626)) (node (lf 4094074917) (lf 135805726957799) (lf 119858310889516) (lf 7969786148149640167432))) (node (node (node (lf 99516339626117) (lf 8191327250706466537534) (lf 99516339626117) (lf 99516339626117)) (lf 1613893) (lf 1859763) (lf 6862999529118679597084)) (node (lf 15235063971) (lf 1531272257522516036) (lf 3522861) (lf 116559775957036)) (node (lf 1417261) (lf 8265136760400524181660) (lf 3219847) (lf 117661435084876)) (node (lf 855784546461073558) (lf 8121032807) (lf 105565330604086) (lf 7010483400919983849484))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8560289126291302236172) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4362526773) (lf 7584161833) (lf 131953610063926)) (node (node (lf 954848892909928580) (lf 8191327255104513048646) (lf 954848892909928580) (lf 954848892909928580)) (lf 116561924366530) (lf 2007221) (lf 8264952078723155656732)) (node (lf 15235113123) (lf 119311307530389) (lf 3391797) (lf 136350985551916)) (node (lf 97318390243469) (lf 6510338127) (lf 3473789) (lf 119860995244116))) (node (node (node (lf 13221601413) (lf 8191210135125922136086) (lf 13221601413) (lf 13221601413)) (lf 102816283967642) (lf 16040878251) (lf 1753174)) (node (lf 120409073885339) (lf 13758980291) (lf 1117028512710705334) (lf 123155772080156)) (node (lf 810740302977712260) (lf 122610110881943) (lf 3391821) (lf 105565196386356)) (node (lf 62126769446957) (lf 123709890961569) (lf 116558702215196) (lf 136354877866086))) (node (node (node (lf 112711552835717) (lf 7969849211738563002400) (lf 112711552835717) (lf 112711552835717)) (lf 12953575611) (lf 16175194343) (lf 126458199326806)) (node (lf 720662262378037388) (lf 6376005711) (lf 210014103650366) (lf 116559507521576)) (node (lf 22542605918217) (lf 136903762043093) (lf 3514795) (lf 119858981978166)) (node (lf 12282405043) (lf 195720049868836) (lf 123156577386536) (lf 5903588682303826657288))) (node (node (node (lf 1543675923) (lf 8191327237512327004198) (lf 1543675923) (lf 1543675923)) (lf 5033730115) (lf 974931) (lf 7822176177757792567324)) (node (lf 53330676293661) (lf 14430150867) (lf 3277079) (lf 7084387488397454164012)) (node (lf 128104984289417) (lf 999919527894007962) (lf 3391859) (lf 112163071557696)) (node (lf 134152566751396) (lf 135805726941383) (lf 102266661453876) (lf 8560262102494514708488)))) (node (node (node (node (lf 1335443) (lf 6051252713483388846100) (lf 1335443) (lf 1335443)) (lf 8120705079) (lf 136904835915945) (lf 116560715481146)) (node (lf 152835740327954) (lf 954875284410613892) (lf 8121147479) (lf 7084387479601361141788)) (node (lf 3557105701) (lf 119311307415701) (lf 3178809) (lf 9150566939844758159404)) (node (lf 792728653582860428) (lf 15101321435) (lf 3383707) (lf 136353669906516))) (node (node (node (lf 1188972292932182020) (lf 6051252716781923729434) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 4094124061) (lf 129757540335786) (lf 1966192)) (node (lf 1286173) (lf 1495239061920104460) (lf 1693419988264484952) (lf 8265123215508996046876)) (node (lf 56628540203047) (lf 9076798002144061571270) (lf 3391829) (lf 116560312827956)) (node (lf 106114751766697) (lf 1013431976446263456) (lf 131951865233436) (lf 8486466160781729382484))) (node (node (node (lf 112161729912964) (lf 8560262115688654241824) (lf 112161729912964) (lf 112161729912964)) (lf 1581121) (lf 1657386792662138928) (lf 136354072559706)) (node (lf 990879889489035404) (lf 1712209) (lf 3416479) (lf 136350717116456)) (node (lf 57727112241161) (lf 1117015867454570708) (lf 3457381) (lf 105565599039546)) (node (lf 12550856883) (lf 61029942616135) (lf 98967589650476) (lf 6051252706886319079432))) (node (node (node (lf 12013707411) (lf 8560262124484747264048) (lf 12013707411) (lf 12013707411)) (lf 15235326147) (lf 1666396739890462770) (lf 6862963500321660567580)) (node (lf 15101075617) (lf 14698602707) (lf 3211553) (lf 8855274919476792344620)) (node (lf 1044931881915957384) (lf 14832853149) (lf 3375481) (lf 136352327729216)) (node (lf 1499191) (lf 9076870068535266394278) (lf 116560312827956) (lf 7010429357724455305228)))) (node (node (node (node (lf 872488965) (lf 8191093040436098662420) (lf 872488965) (lf 872488965)) (lf 8120606761) (lf 136355080093864) (lf 117660629778496)) (node (lf 117659959222418) (lf 1468229558850871362) (lf 974903) (lf 9150422815860589019164)) (node (lf 99517145063587) (lf 9002984002601856041108) (lf 3522875) (lf 100067638165556)) (node (lf 1062946280693858444) (lf 53332690018385) (lf 3506559) (lf 136353804124246))) (node (node (node (lf 1122436) (lf 8191327230915257237530) (lf 1122436) (lf 1122436)) (lf 4094074925) (lf 1941677) (lf 117661971955796)) (node (lf 18143888187405) (lf 130306155323533) (lf 1121531563521933528) (lf 98967321215016)) (node (lf 100616656707747) (lf 9076798002144061472918) (lf 3408215) (lf 131953475846196)) (node (lf 105564995944616) (lf 1892579) (lf 100066832859176) (lf 9150666041026793046100))) (node (node (node (lf 148439304618000) (lf 8560226089090658467876) (lf 148439304618000) (lf 148439304618000)) (lf 11806208975238779502624) (lf 132507057856689) (lf 131956831289446)) (node (lf 1826977) (lf 15034097868) (lf 3178761) (lf 98967589650476)) (node (lf 7046832169) (lf 1794139) (lf 3457383) (lf 112162668904506)) (node (lf 12550824083) (lf 131407277777123) (lf 112161729380396) (lf 7674593206973476683784))) (node (node (node (lf 99516339626131) (lf 7969930293024530235454) (lf 99516339626131) (lf 99516339626131)) (lf 14161633475) (lf 2023635) (lf 8486276978811053899804)) (node (lf 11208532131) (lf 14698569875) (lf 3260711) (lf 8855301941074556616748)) (node (lf 12550774955) (lf 14832804045) (lf 3473785) (lf 9150620994035402981440)) (node (lf 93696104730988573316399126) (lf 9076870067985174806694) (lf 126455917625396) (lf 7010456379322219577356)))) (node (node (node (node (lf 10000343173) (lf 7969741119849947774998) (lf 10000343173) (lf 10000343173)) (lf 11584834534455804051482) (lf 16040960171) (lf 131954281152576)) (node (lf 12550643867) (lf 15436792007) (lf 16712130743) (lf 9150449837458353291292)) (node (lf 99517145063557) (lf 103367511432038939215151126) (lf 3293509) (lf 8043618184630142189620)) (node (lf 7449468967) (lf 1585320401457315920) (lf 102265050841116) (lf 126458870415456))) (node (node (node (lf 42334217805837) (lf 8191093047033168429088) (lf 42334217805837) (lf 42334217805837)) (lf 4362592315) (lf 1957999) (lf 131955623329876)) (node (lf 121506572230805) (lf 8707800064226900869260) (lf 16376496348) (lf 100066832859176)) (node (lf 1035927981128999074) (lf 66526426882133) (lf 3244383) (lf 102266795671606)) (node (lf 1466419) (lf 1859747) (lf 112161460944936) (lf 9150593986731289870426))) (node (node (node (lf 3288473609) (lf 7969849215037097885734) (lf 3288473609) (lf 3288473609)) (lf 12953567392) (lf 1085498367919587504) (lf 6641584557038233780252)) (node (lf 1564823) (lf 5839167571) (lf 3244301) (lf 8264952087519248678956)) (node (lf 128104447402149) (lf 999920078253867210) (lf 3441009) (lf 123157785346106)) (node (lf 4094074901) (lf 131407277777095) (lf 123156845821996) (lf 8560081958509419560968))) (node (node (node (lf 117108525670533) (lf 8560289153779092930622) (lf 117108525670533) (lf 117108525670533)) (lf 5704884293) (lf 1728691) (lf 7084360458003596869660)) (node (lf 11476983971) (lf 1531272257522515988) (lf 3178801) (lf 117659287601196)) (node (lf 11068316686594672508964) (lf 1826911) (lf 3375485) (lf 119860458373196)) (node (lf 1107989974220161190) (lf 7047274537) (lf 1490998) (lf 8560027917512914272268))))))
set_option maxRecDepth 524288 in
private def p16444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff23fbc7f71065259e177836489a7134c17f491d923a1612406c94105f91fde40680b70fed1fbe05880b30fdd259607f813c92c7056c270410781ee056c09e4105820a041c24049618926130a4afc373056a12fa42ec18501f205ea3efc01112ae225404347db8fb61f7c0a5885c8fb7055c0a481550fb51e9620287a48a47148c2b744dd86ea0d1417384dc92bb13442bb495b886210d415648bb917610d42164959805a00524abc3b9094612020c5c18b009d255612281cf0445254e06d80c8875f0eac1d7837305b1163611e858c903f07cc40f4951876a0f1a475c3b511d5253e23c81e8929b0dc425f494b86e20c4a045c2ef06c102260458009011125261748312928f10cc25f494584e20a72148c02b05150a1e143800d0521250e2b284d108a12506299856a927f1274464493d87060e8249dc36b05d20c5249cc10903d924de297854b078a11a417e493585d20c62499c1c903d524c60e481e8925f129419c48a185ce0c5a0c0c8a1030124b617383149257071c0f54929890e12fa493c177044d2496078825e92430dbc49049238a820e7a490c0a706c1247e170853d8a7a247629882fe89af121c26b491b836a098248cc4eb0975245e08d88be80ff01fc18c4915810207aa489c1b304c124460bb842c921f05dc111490d8392088a485c08103d924260d7825c920f0b4415744dd81020c5226bc437097d11be1b6836481d30f542ab846e808303a426e8040852f0a5c26b8032920b0edc215490386ea033a00ec01d0099240621e82c091fb048c09281cb03d123961df88fc91b30ddc46c48c186f212fa139c27504e6120245fc1c703cd226621a842e912f114c0dd445988b212fa447c377097d049e0c4842f08fa03f40f4812689df021c045806f03cd137626e84ee80bb005c059805c89ef10cc217413189ee04c22c7c0130515162e45981248b13120c25f458780ee045c00a4583916604a227bc4f70a22086a26fc2690519136602084d909bd0ae6137826d09010636012818d0572013a2bac02f11ca01a2102c545073d07f60fe84790409133626681348ad30dec460456386f222fa2acc899112d1556119888e8a9b15d42b445478aea1552293c5750a99146e2c185268a2f146c28b450b8a36142a27ec51b09f913ae28d84ea8a8b151c2a245338a8e14ca295c5470a55155e2b185568a53158c294454f8ac6153a278c58f09e1154e2c785528a23156428844bb8b1612ea2b5c589097515962c384ba88df15ac23744f18aca11ba02ec05d09e1040e24e8102915f120c45741eb890e07aa18ac48506290c6e242831a862f121418b4313890a0c4a18cc485063107a624381e883db121c0f644b3890612ca25bc483096d22e624388b891ff09c414d44f189e200ba47ec3bd002923ee21a84be89f7158c27d457d81a60802270c0f7024904ce006829c8007000c0994295852a135e27084d68263067409845258afa149226cc4d90065159e2c1856708dd140e26c850291f3097c0db43e987d20a7a278c4f101d100c602c80410062136426f406980d2023a47bc0d1019d14562c185148097061c025458d81ca097a269c4d30a6514ee2c1853a8ae715d42b9452f8b0614ba2bdc495070a13122b6c57b04c1144e0e28243043d135626a85128a47163c2c688d68043008401b44f988360fba27ac56d09e913c627884d98ada1362266c4f9099a148c14b48f58b1e144a26ec57d09b9229e23784bb114e1592479c8ef098923c646b88ef8976229c2c648ed91361522475c3c711c711bc471854891d322d41e345858b0a12ea025c025009513ce07882608997009c027400389e613e426584cd09ae148c001803281eb03d409948e7803e00da01cc021007100d600f803489cb15b42724505899a1412001c003052d15ee06088dc89c715ec271452181aa0982276c05d005d13862bd852080af018c074805709c213b2472c4e30af6135a471c58f0ac9238603184fe91bf007401b412b899a13e2091c123001604aa098c0f5026113fe0d5805709fe13862bd84e091bb008c02548db81ee04ea44ec0f70279158622784d189a2158225ac48b09862274257434787060e7a081c485068e12d2080c10102061202269c4d30af1236624284be91a706d446948d78916131246ac4af099e15c2283c5830a0d234624388d091a7039413044d589aa15fe2bf84ba91a3071c0f448cf893e23222c0c3a10a82133e26785810975233645980149197125c26248c9890612d22b4c56908dd14c62ba85308a73120c205849b096514d62c785388a3b03c41d845098b1e14d2264c5750a11001e14080070a3a15ec26448c7886a0db415482ba918b130422688c38b1a163c2ad4543873e15cc2ba854285130024008828881f703ec07c8226917f0dc445f48c186e622fe07988bd81aa097245dc2710559079e24381e689cf156427348b98392079a45bc3cb116b12ec2a685750b0922ce07d80fd090122c624e8394915f126c25b48ad80d6021a25cc48309710cde20d8415093612d2198c33708ee0cc2455c37b097d22a61ac84bb0a72229e2c7857e914b03fc0bd48a38ae2152e2c1854a82ff05fc450c4bb09f6158c2c3489f86e612fa44ec56f1137163c2c64899846a08ec37b48978d3a08cc33c489585d60bb400a489381fe0502448c38105c60d62447c1a702fd) (ReplayFast.packedGroup 6 0x297e20484050d99288e0788a2294bb123c46a4a5b948a079a4cbc2f1132e09ea52cc27f0f09295e13f862294ab043445b4a2d945a15fa4b9c52f12e523be12088ef12c1294e13f877e94a3153c3fe4a4f894212044d3c3b9134d29363dd801494970a0c18c4a47805a0a2c236c01302490d6e236835a91af01cc52344ff8ae215bc29d889b11ae0d6a032c19900ca13fa524c24b0449291e13e831a948b045c08f80149487101431f4a41887222aa51fc23d13d528f61bf88f294430dec5104567876a159a51dc15f096528e6233835a92e305a44b881708c870e0c1c28642946f04342da412d825a2192394c2370ba50bf613f82fd0e520f2a51ac2110bf928ce17884809463094c4794a2f834e204a516c53506b528ae1c289d894530b443c64a27804e03324c8c1a7089d2576200895d1321262e02780cc8f270d0c31546418e66262c39745e9936218c210ac2150bd107560ea8222867b1e4c19e86408f271e243d1833f0f25100e2de862d0c62100c25a4923813e27fa448c2d10e5921e636b82330e4d21260e4808103d121162fa83410be10e0616883808c130d4c189439d83aa08921ccc3410c4d075e0eb8879073a21220ebc399072e21120eac1d503ae005210ac891049e085410386089123085431043818702248c448440188821004226435d81320d72457c40f115d28960888237116d0abe168803f055d288e122825e944310e42c444c98992287e23581e2943b08dc33d47bb89460eec24042c387120e0c3dd404586ee011414282c2842b085410585fc9147228c257488f890a10e4447429186d60ba41484a1b89421202148c313127609ac1484a1984fa01cc18c497b86d60ba401680290631235e4bd88d692db120c0e7849f0901150e2a189848aa325b42a846d585c20b7c3dc467f8daa19ac119867e914f08c411c82370ce10f061e088a6942f09fc49b4135848a04e409a4a15893a1202509c03f0fe10c0e181855094230e142604a0f848a28360da825c9417128c1014a09893e2802503c23b0dad28160128052940711e4259499584ee2652500c41109651b5611d82350da919b6105866c93ff073c1228224826b128c09a4181807e0602158c03f0ad614ac15841938322064c012804c860714cc18149fd82e200740cb49fb848e09724fcc1b3117a244a4a0c9410605131613f84c493ef0b7c13f880c8b030e142c049f5870623ca4f9c0db044527c624d83f693df08bc34049ed880a1cda4f5c495071223ca4dcc9eb13721c6203fc377050a01fa068c0d1075527ae118822b0e9d248e29d892293d306bc0cb49e785e200524f2c09901991ca629985508d131a2411a8728932310044c849e386861e824f0c441080212d24efc0d904012776202844e92f708f404c82249233246405c491f923e25ea4edc94106012766249844109810fb624d83ec8d3b08e4118869c93af12cc25c849d069925ee170897a85e70bcc24049d580ea16824e9c5330af226124e8c29b07ed273e046831e939b0cec46449cb80ea2472395c68b046a1caa4b0c44112c11a4e11582390d25272626785711309271e345822f0e45271635584050d51179610885e4938715c425749c18416085c2db49bf846a1a024dec1b304b90cf61a1833d0f2d263e19e86268c8319041a086368bf701d42d145e98bf617a410785e493170d0c2fd4587823e161a0cec49303391f1e21b87c693030db44c0495b890a263a3d2c3fd0f4900c600b803086c70dbc1b147fd87f62542238c3db08e100061e8800086c7029c1b144e985a20e7a273c0f1131504d60e781fe8257103c413408f87fe1ff2033c0f7027d015623e83f2805f256c216401983ea019c0478019029613a4273812b09b604d402a802e93770724112400382b6236a000c001000526e611485e8936f08e411d86e2936b01d42f549b386e20c52319c63304fe18fa4d8c613135f08542f546c584fe1b123d5c7b504fe1eaa4d6c3fb080a1e9a26cc01709b126ae2af844e81f303e409249a985d20d824d3c3bb002926961ef829c89b3016426c47cd886a0ef4153842a8f971f2c086810f0cd51f2e32e81110cbd1f2607b81408f8f05dc0c8447188ea11c423d81610203040409e43a586ee0c6217ec2e105f9016e1d284be8083016c02043d386aa0d4c1bb82e70631067622083d281eb067407a47c588f611d419a43f5890e22aa1f8c3f508ea0fc23e1c37712590a5e14b87cb0f8602cc3e44297852e1f1c05a87cc852f02dc05887c4800b04441e54001800a000414b49a386da24a24d0c49d0965131616f82fc840b13141028596933f127c259499d86de12fa0b3c08703d900ee0b3803a93370dbc0674999820204ea4cbc2f1132b09e4240499381da262a4c8c48d095d263e173898d894a12024c5c37507592626177835f128a0ce24c3c3c708d20bfa4c2c48b095d25fe11d897e9307032c0648023009d260615482c092ff00fc4bec5650a520aca4bdc38306b125e612e89778342113a2afc5270abd25d645a895092e701cc17f486184fe22da413c49b0965200641381f510c11fc63f881f5100125c6207814086930d2449f496f84fe0f124b6c53305f925ae1b8834512591fae40780b30fd525a617082fe87af0f5c24048338aca134422648138ac215923fec10d12a11fde47784c28fdf1fdc3f78813016a)) (q (ReplayFast.packedGroup 6 0x28b228ec3750a390946128856095b72be41454acb86ea2b6a4d5c49b1191133611d858487530b641d443d182222542165c2cb07a213324c0c1a51355155e1548acb05ee021c0158023130106761da89d90aae0672584c44908552c1e312833f0c4d1f563ea862a95eb0ddc1894a63839e091457a89fe820304041014a1f94c6079a455c34b09711b1621a88aa872f0e5c4ec45078222152c2838a1f078d1a3e062847b0885131e47284f686b708f4227855b1136131a10fc5910a2a14ec1ad821e8ce31a3c33882290cdd1a3e119822d0d1d0d7e1af80ac89db17fc10686128017002c0078086858b01f403b89a6852b1b1436341ad881e267a02fc05f09da09540d6403380660b1414a4b058052009406649e780e2279a526c4370b11255e0e3895714992c0e21d882092cf0d7c4b34b01802605ea57fc3bf018900260078009024926ae20384411356023a57ec43702ee0652226c2d10899227e21c889e874b0a141d245a98b5222fa57dc43d032d258e0e388bf11a209740ff802912c52be6008800d01092bde23b847f04012bd624f89de95e7058412e42b184760ac20c0c23b03012a7e23c847701020c640f5827d153d18261bc860895e306bc13049ad845a1c824acc233099d182e21b8177085d090600a83bf02f20316154889880df048404181ea809b079c0f6806f004603140268377010d08fe11f82410486182a063c0db018d1e963d289ad0f51115621a8904836f09640db43dd87ca0fac24042b988aa0b6a030c2b912b100ce030803287af0f741eb4aef908618c2576c5a70b560d0c2d84aeb83ce23444b2c029010d0ca621d81b112c90c861948321090120be04a84a5066520062ec859b00ea173a29ec37b05750b1e22382c683e707cc400423f847e17f21acc2e10a7a0d62407c233046a19ca404c2e714350e8e16883a28ff304e40b747eb893e12da231c7eb101102d63fc882f016a203a02dc05b08c51fee05a87fa80ab11e402a494f929e12ca574c2ef06cd2b9e21d858895cb05dc026819492cb046c0c8447192ca11c42164ae387ee23fc2154ae18caa0b4431a4abd957a17fa281c139082506b628181ac8db7043436d4adf814e27fa56ec2170b7907860ef81e112e92b6e07883aa92ab05dc4aa4ad9936a17ba56bc14102d12b56202862e95a7125c121822f0fed2b4621b83b708592b3e0bb817902492b361bb89dc9183121446041f987ee26640fc8480959711bc1afc0dd06bd2b2649b89c28b1f002c2c74847908e00521b1c2a906c52a4606e8a90819712f40654821890a2082563c96b06e20d14562c02b062528e612181c5043924061db890086330de418c48c587f6110424988c49023111c48247f5816e02c43fa40018596000229ac059006505ae09c816a89830e0c44d853514721302405c41109711fb63f6880b01662042561c48512990416082817a9583071410f4abf841617e255ec20b0bd52aee21b8a7a81ff03fc09d40c981a60322150c2710541185e09184e10b53071c01481e8873f185c07385a885930b34164839e91bf237c0b44443855211ba1c3c443070e130255cc06b012d280e50181e6956f072424049d385be0cfc4e982fe956b1014559c8d508ca23a2558c08111a12abe08488be955b11fc23c833294db29b42f14957890e255a4eec4350b1125e6220895111da152c11e855d12f1157e22087fd0abe27721f7c1f111d90b1e1db83ee80cb0b1c032425b8492096a2abc5570b292aae0d787c695530aac1af48ed92c223b43fe4a95805a2a3a4d4c36b135124461db89108aeb016400b8574952709640b7482186d612fa0f9c1f303e2208245ac7fd047622d24bbc4d112ed134e26984ae94e710ec0d9845e922310dc488490188662a4a453c049120119fe453867e930310d44c0494986d22a523efc36f14e50afe1b58948830b004c3ef4127830a049a15ec2bf097a0af2553c22912812a960d8811b02e12a8e08d81e6954307340f44a9f82120f2a54ec22f099d2a6e08d88b88a47148c4c245c18bde085c2e048cb8706232a53fc0930f8921b6049829d0669211e1958a7e8c8b19144368255108d2a6623e847504011ef624587bc950703c448147bf89460fca3dcc1b515050b0e16187b90f7d031e06a80c6873b0054051839c946712945194a97946a16ea4abc1c712ad2a561c6808a9527111c21642f389420bca3c8c2df0f212a460718224931b0cac4c64a6b87e229ac47f4a73814a29ca4c6c2ef13192a3e1358014951b1d7c1a187588dd708dc11586ea951711fc0f44a898406037c0ff4a87845a144a542c7430e920d0c3a64a8385ae118a540c4a30656120211fc23f0e7d0e661cc862a94ff12941794a7d82f610ba537c0770029263e0e581cd00290cae0e8898e86470cac1918480931f074c00a48438f2618923dcc3850f711f6e537862080f30de444a801500f20c52322c25104a6210a321c6430c9a0e2432247d5931e18920acc20f043216da0abc095125d05363ed815902ae05343ea4a7b86ea162253cc06f00e21202480c37b120100c63f38031100929de121880094eb08fc4b04a7385ee0d82538c391012a0ce2537c769067e185a536c6fd067e1bfa535c4a107dd29a610585fe865f0cd4070832e94cf10143824a6586ea12fa3dec49509261ef2531c479119129860b7802102d5) (ReplayFast.packedGroup 6 0x1e2c1db84310d1e2b4421682a30ef61bf425e82af07521e2204dc21d044205d44e4836306760cfc1e0809113c603443ca409189aa090c0e2833f0686122c1ab85131472026428a84cf15a6026c479850d059a1104108838b0a7e139427a809101ea07da28ac6a312921a9a1e0c33b150a1d14068c36901a10d8e19d8759151a0cfc1b480d10eb5088656a822115960a02110c9c902eb0d7410e81750eca08b4383836f09ad05d60ba83f90f8a15545a0822d1242299a0bac21d0c1a05d419d8a2d168d05d6116836f130a15c428a82210e861e3437e81c50486278425a852302ea1e2a110c48b138608b41b7848712522cdc21b86fa82eb10fc1bf8ad102ea1f7c0b983630442010c03e89e4843b0f0410e860d0a7713c42ff44c3813a130a278c2430afe23d45608629013a168a261c4d50a250f0610e835d8c1a08bc2d1421d850208743e285551552090c5658ad50f1e1e741e082e1045a1c1c29d863f12e6164210ec28106ba1b943c7874d0eca1e7424b81c504860b842bf88f309e2226c47a83830766130c10e87a3087e05cc078842d086a2032372c35d05022b2c4e44491892223521aec28115961b943a687650f3a090c11687070a760d742c84acb867628b639f8aee8e8f0cec542873f945a2b2a372c6e5092212bc2b8856f11361d1c0c78afb0e7d1b964c286e50ae114ee4658b4b0f450d763c782e10a5e14ec49b896904fa24cc039835c95f71b9412187478eb2285c1fa875686bb0dec1ae473f845a1cfc3c38701126e06bc08d8afb14a51cfe39f86fd119606bc27987888e7f14bc50b896900e618fc37d83f5886a0fd2372c53b0a5e1d0c39f8747168a24dc11682e112d20dec13e86e500e60d725a5c43716930dd449443c18f1e1d343ce81c5092e0b841e04b478c2608a43064b458e861d2c5a1c3c50e811a8e35186a096831554114876c960b0c340f446e98dd22c1438c491981ce00fc48c4b3f842617aa59ccb390c2529761038612944f00b444a48a3890a0de44a341bf84fa228a0c7ca270bfd02e60d7811b03ce242431f8261037e08f403980e5043a02e40b9818e944f08442de4a0785ce293a4edc379019b23dc066431b86f20c5418d82eb0516276c01388f68dd308ac11b86e893b7289c145474f806e05b220fc41f0e9e08cc37440c981b203222aac5550ec9264e2818170856f036c06a8a5d13260adc06549b5936a168a0f5c00b03d51b2e20483fd0d951a8e355833f0d4525f611c8a06840f17fc10385ea841b08342de490386ea251a406c78512660dd44ed880d00e60cec48183b1007a0b3c4be49db9266276a4dfc231137d22063d48785126622043d146f3901e1a6411d86f28edf1dbc11887388e5308c43944b3d869a233a564c487128d297616c8992891f123c16f81c5078229721e2c40504fe0f144e14551887a1622233c27f15920f1623284670aa20f12440c2d11101270e50b89c2967317ac10985bc914f2ce439f435d8092229c06682a306b92ca6243889e93bb0dec4ee4b05845a08ac36b49ef845627ba27dc43509f51556202876289f713ec2a78555078e05cc1d9842c95531d2c202874c8edb1db4202876e945328a43c44921823606bc0f688e702e1107e11682290de50a1620f84be81570a0c14280aa84830dbc0538241124201f4594493394b21e3a1b1c2f715520052120c9330392029c1b18b05124e262a055c28b088602ac1204b3b91ca120259cc20b0e312cde1b688fa94df0a0c57a497980fa29ba140c6130c62083c2ff419f87f625e2000c19f000109961328280966b10d41b989289147228c1e54b3384fa22da48ac081122a11fc18a485582a6052c42a4561845e1582598c439125126ce23f89b2926b0dac49a4b2f8102161a57dc04915f50f061e0880c965b0204545831890b307d442c4b2b876a0fec1e24b2988fe0bdc0bc8226944f00ac51346798cf208e43704a5f889210b21ffc6cf07fe1e9a1f9c47d08f211fc4cc83f28fe7041421746af847622da2c3c3790635118e00888d10b0e22fa05ac0b508c51ab635783890d5902d605a80b701621fca519c24904bd1f1652f87a9080e1b3a0aec15d00710cd625283350f8a11fc423497d84fe25f2423ca33108d2c9e0e382009047094c12a8822964b120417bc2f705ea0052591c4bd07590efe117822b0d1905d621b83bf02ea10b231fc11b03d9016619f863e80030164000466f845619ba590c2ef06652c7e10585ee963b1c54476871291f3037c06988f896370e64318445588fe0bac1768a4512290c0e13f830312dd0aa6154845496330a7419c49ed93da15c258bc2d108a1063e01e818e962b12a43204b13865600541df895a905f0e44417411d82e6240208ac115023a00524f6c52f12d1271e4f687388c3f187c2e582130bf11c861ee82028ca7194c30f80e70b5d1a5619380d9011503464a4838d01a11a4e4e3822b04721a52343c6930e421a1a1afc35f06c91c86349822f0e4106761fd819c942312545084809890a20224d1c43d1345292e1bb8a4a8a6b005c29a481188662042563c2e7158d29f62198a7c93a3126c4e84a71894a29c2588cb070c611eee0e887ba919b00a44664b0f810a022401582be8597067c1654ac984fe0d0c5644b0d89a211324f0c24313c1273e16e89cf15ed2c2e21c8820945b038c4924561813a))) (q (q (ReplayFast.packedGroup 6 0x2743cd472383ce07a401488ac8e2f0f941014703893e1c061248962860f0c1c24046ed8dda07b2228c1bb04c10c0e1fd83b506050b26234830080af0b4422683a308a20b240cd80568dff0e940f4458784fa01cc2c346cb86aa0cba351c47906aa1a8a233c9d50c2906c608d8197887606c40c8c191032e224c46f43a588fe0e921c7c369071d0d0e1a1846687ff1b2c1ff4507846e141a29dc22d0a751bf61bc89148df70bac525455786da155a37bc48712ad1bd60e38aea80bf055402f4659886e2b92238c16108e1139627286588ddf09240ff46ed805613ba308cab91542025a19fc60f067e18422b9c4a108fa1bb44c743bb877615ca376c29907ed1a6e2518139151105d6254817481ff020407f43a583960b341d2898e826321ac098886885db11fc176868985d6296a33ec22d046e1c8a335c1af02e1192611585d0819f033c0c3c187009d016602c86488c6718cc335822d0cf918063a483430c0111ce344823904621a6a054c0a906c90fce23983f289bb137411982290dd91ac63f687f50ff620c233bc6b10cee08cc34d46b1846a08ec37a465d8d6208e411b865c8d63197c11d86b08dcf05c43e4816e8dcb038c12f46d38d32047c08b868a8d6723e412f86a781c60ce2351c47f065d1a660f381ed00fa263a347c0e301be0cc2230c46100060fc2345c98f12f207a21c7c0ef071d19e613f897e8ce7079c0f48671801225920f5c1cb03d51906123890c8c6708ec11786d28b77148412e440986fe12a420481748b6f12d449d440986fe12a414080d1081116b655f86068b071214503420f8b76083c2db4575931e15ce16681e88ac30b9c1b589668aab155411482330ddd155637b822d0ea514fe4be8673046e1a02289c6790a2608ec345453b847608dc33e45298476160228bca79010d033e0128029019d145623e81008a27076411b8678871f0e3c1d6450d85ce0d1441744f990061f944158575106d13d612484c289e3129443640e78b5a039c32844eb81aa26f2272c63d067e191a26ec6f5045a1d4226bc239139513561a086468743094c1d044d386d212fa22ac67108aa08bc11d86e6899b004c0068124898b03640fe437f86fe0ff431640a181d60dbc05089828923124411b822b0d65130e075825e896b0ba41b5835f00da0d92248c6b5045a1ac21bfc37f081310242de448f890a22545404185801a0612166c0830599115611a8670878308642de438b958a0c52196c47b065a1efa1bfcad506fe26c41b1c13909460d8a1bfc3f9036a05ac01087f8856b0ba415a4363838e2a221aec06d01590d5e17183890ac10c6e0e7824513be27fa18ccaeb0016024c19a42cd80f6005215ac48512f6160a154c695067105660ac8a96852326fc34c82390e4d090e394887882eb2b540ba41f7926207240f38117023e121c1db89e7143505d655e862f012222e44988029021207240fb848b02ea090c257833b052201ec0c785d50b46239408b823b112a0aa41cc8809056325d431642a99666252a148c8431172042459a85d50c4a168c11d88610c45090e2b985d5099a168a0bac0911262122c14080810c4a05d4257833b0e7e1e4a0bac091050224c40408625031e22e403b8a450212122c2b8854b078e11a445c81090a961ff4498807309a61e4c4988077010222e401481c9090e1cfc362833b06a205d4110c2f1149d087e0368086843b28a43bd41f781222af454d818e838b09f4039831882eb1e2c1e2878081ff115418a409d845e090c4658383013a087a048c63101220a040c780d1941a035448d40c5845e130a05cc38d1641026e11684ce812318c455e8ad50bfe02e4306809b0122124419d84f105d20dac49d82bf00f60d7c14882b5125102e656a85ff012202041bc809b0172124204dc35d0136031411585ea818b229c04dc09106f217fc040860d045a026c05cc33b122a161c18d831513b600b422a804911f9026e040809b0e0a18fc0c7409b8486020420289e1130a12d429185710ade10fc2a5889b153e02e404d8701018a1e6205cc08111960e2405c87030f3e031656883b70c7e03fc27c40b986f2137426b86fe81370ba418c827d12720f2a048c631013603d404d85ff02ea026c2ff8abf018a02e406885ff038a02444e441c5818a02e4068853a81eb2c7c3a140d1813603d406881758416271a068c09b018a03d44e4820b01a2085207ac09b018a2aa44e487470429031604d89b90dd202e44f7822b0e5e1cdc38b848b138e090c06889c313c212d4062872d0e6a10fc154873081a30cec39f8640818b0b8424589c30a46134c396838300e6012454187328173229c04dc21d02ea026c3c787a90e9a1d9425d85170a2628e404c817301721aac569843f08821e9c1db868f08622b4452c878505460ac438340b98f1e125c12184bb0a2e144c04c836f01722c4451e808a8173090c24b8513147202640b988f30ad60dfc299808b06c21e5c23d84c5018a1e1204dc21d01361e9452184050172278c19d833f0f2a12844a4838d01b22c8205cc09b1486088410e81750aaa122c4e2840515521f14107876d091e1e54121857f097623cc47a84eb06fe144c04c808b15d20db415180b90c661e0c1588704813708840ba821d13920cec245836301361d0c26a86a1147205cc289809904861e344798ad30aca0dfc21f84410a52) (ReplayFast.packedGroup 6 0x79c0f68a1f08fe11f40e5808306760d2c2ba829f04f60a8c155819282631d1c00cc01f090e006445f81e703da11fc23c847d026210cc4a38ac30eda0c341888a1f030a105c27c41858866111c5714131803222fc45c87a30836007c0f6808303ce072c23e847908fe22e445f8a1f0eda0c3c1868a4d0b1210542ba813111fe0f7c2dc413188fa11fc13d841d13e1006600f8487003210cc4a3813106120c4449881e908f211f40e681cb152a27e43f941318032007c2198ac3090e251c0c282c106a6100c09884471202020c53980f8858312cc16084b8830b006400f843315860c141a981310106061420b80f9120106162438185128d0c16243801f0032223c2198ac31042251c29c870300ce18440c284cd060a04c4464856d1162190c0d04305886620844478487128e12c4182830d126207a423e82ad0fe506160d985631225027625984b908f20c3c0f44019830a0e3c00c801f096612e4413847903d20c34526848e8033061400f8019083610544d5809d0616293200cc41b030a006404e8414834317542ff86231426168a0c9c62f0c4618ac31383810c51027646d83b7099a274422880d5112e097200cc3f9003e06143088487086e0464090894d083610545668589079a0edc24d89ab060e208446d83050aea0c34571843f07be09ec214819303420e5416a8643013a00641ad8643072a0f9c0f982d10e91061600f88d10b521c0c20d8185061e1df42d487c5148e049407c8b3515fe13aa3bec01f061e01ec2438437023225343e28a9511ca182c25a84ea830b007c381841b030a185c377848f8c5e16f431689810ba9100e1a984f8830b071c2d488d1003e121c21b8119129a100c27c83b7030a123a381c8d1119e0c3452687028edb121c4cc476581de246a3adc1390ddd1d0607782608c97192c1c4864e8adb012c2b647278836104c0af86ee8ce302442538ab68b9b0d4c58d81ef053e0b2e1ca8643110e1f94446886702960b2a1ddc3bb04b913e625c83ff057e13ae58d8643072a222a201c35309661624160c479160904c65458316806b0ddc160401990c620643f180191051007e24380350262079c00f81ec8263008401ac0350262100c45e891a880704c401a840309d622fc0f5817112e2104a275c403006a042408d862d0c5e168c45a85d488eb10dc4f44403806a04ac1db8727071d04c601a81b5026222fc12cc8b9053604ac0484131806a096409881b5071f05d43184259806a04c40b1811f036a04ac259847903d2021c036838f04b226ec14d43e78e821d5c1f38a76853718bc316844105350e3e01a816313ae12cc23c81e9023e021c12f81b5035e045c0958475166a0044123838e87cf1dfc1c4877c871f05ec16c8449071e00ba098c03502c6056c08b81af036a050c12781d903de267c3c186ef06a22c443d2817b02610cde25e890485730a1c5478898820f0b5415c87cc8083190c415886703ea13e201ac035066e010450180b7917e172a020c3e7117a0f9c19b80b7008213ac3b2825910ba1e24480810703fa02421f3c261008206cc19b825f047a0f9c21f84470f122c4420143e7808206cc21985cc866f0cdc45e83370ce207ac020843303660f9c45c8a1f02f61db219bc67103d60104219891304c2079c45c845302f60cda338c75b117a19c4498875b008210cc0d9885d07ce1e143b646718eb6010445e81b30ce11d6e3ad80408edb240420b475b8866244c13084530b9b19c449881e910ba0cde23e842c8083010445f83370b9722e404845b982f610c209dc13b13e10cde0208a03082a07b4277800d143e079c23e847f096222e445f84870eb610fc14dc60d0bfe2b4c2d14041808202de0e489310052021c0368acf044d02ce14d829e80830cdc3e48b110eca01041a881090f8a1f9c0598155029621bc43482590006041c54c8726816717342dc85990b9608bc55a40418fba1d9419b87c916221f143f3884f04c2093c0ec804b10ba201400b804100121bd4001876d029621a2020c17d0242010405980b71072087c40d47df88921f623eec3370f920d423ecc8e508591f2625c84b3104e11e423a81e900521f241a68087074e293400447c984c2114442e843714bd0cde19b88bd10ba106c20a849b0eca232412c834d09620e9c5938a4d0006225c20a83b713e223fc2184337890e0cdc1a68451166a0cec1fc8109090e10dc25f83690f311efe47381ec8f47280c048479f926202423ccc6250c460bf431447858f0a23221f3c351069a0e9c2c442118b7a18c410885fe85370a6c1f382728f2b079c0e58ad68b1700a42c546c98d921b1c4e986ce82931e540a4814b0fb91e563ec815510b51e4e3c981f503e220923c9c81f10bd1e26259878588f219ca236c46d0519007e23c847d003e145a3c1c8d10b52087c4ff478180220034043477b8c86222a3b6c82d10d207d409847658c22071c39145358fce14d440246ef838e128c37745298f2e1aac38385290f451c9e24387268eb726644e8409d8f42027435447538b46189c2ea8629047627aa3a8c14102dd00ae015802d03d91d1e0b185ba8e8b008401b808303d91ca618786ff85061bfa1d2c37705da2bd418a828300f600e61d28a5a806b00d401c81ec860f121c0e4893107720c1a1ddc0d508a10ee623e83b907751c9e46886f5094629e204ec7630e96)) (q (ReplayFast.packedGroup 6 0x54c0a5885282670a5436386c10cc608bc4a0402f806e033c01781330b76002424e8103127e04ec0c481210b120df4177818507260ce20c2c2ef01b20c9c39183670556263a09dc009093a12cc20a88db093a12cc081867308fa225c1fb4133805e042401b80cf02560612017c0370012127425980cf005e10540f3847d020607ac09d85bb03da040c277802303ce11fc24e8167149a10dc1be8195072610a40994167893a225c259402f820607b4277800d03ce11f423f81eb117224fc0958971035e05ec24e8449005d04ce19c80d906cd00be52f802f097a0e4c1544055826613ba01bc1670b7600dc06782d50826067c08480030f4a05d402a87a90f4e1d341f78864833f079c0b681cb0281059e0c58036828b1f440a287d6806f00dc0b3412d825a07b20c6c12d0f29062e00481f70121059e067813f86aa2bbc04e412d822e104c3a840378f3e04b40e580cf00120b340b3813f006d059e14c841b07e5019e033814d829a00b2096c1e700f6020c00480cf0b06019c01b40cf819e002424e8a010a72040c2dd81b30ce611fc0e6812d001a13340b3412d83660a7406d40cf801216ec0da81b3019e22fc46881c7025a19ca0a3c1c7090e0d5418c412d894a121c173858a81ff034c1aa833081ef12844d383f681e3038c1aa8aac81b723e435980d70671033e2dd81b50421032e252820301ee0cd44f3827307ba0a72061c37508b20e4427340c1844a02fe05f8ac8817b08b452a401f803e0a5a05bc3d9064102d61db8068813b0a1c05a406985e6088400a403787fe105c16a8175005a1d3402a812d0f4d00b60ba86ce803300843df40098032002401081ec8033002400c807d006d002600c802d13ba0022018c0e3056d002600c8009006213cc1ba80f103da033c5414031803201f40168009124a13cc0788a7b0316036c0654009803200241a6837901022cb44858929031a0332016c00900320d4c0788375124a0d44040895280130064016873f119211e40f480810faa11dc4678611143e26ac25c8009082a050c0af816304c2097406180bb0182038c1b08040805b006404e814702aa1cfc58d80b7005a03fc004828d002209b4135819f0dee1e9401880d901c211bc3bd403181fe006439f8b1b033e2344004809d016e00b40a38155051a004413686f70f4a07bc12781d9006220b40a1821b0a1e144427184db00d214d405e8838833f00241c74031813a02dc0168019028e055439f8b1b01fe002405787c508da05f4024803082ab020437f4147813a006409882870b1e020437e8a27062903fe07f8019013a00ac004841b08261d6c1d286d30b96046c137826d0022004c24387cd05720f5c0e48b0081ff006404e80090262106c07f8286816b05d40a7409d80320fd400c8009013a0b6428e409d890e00645978b11013a12fc0048147029e05d41bf88d10b5213ac4428077016a1b4c3ad82f511ca0aac14f827a816b1f9c45f8295016a05540c4886e829f0b5444041478012106c209875b071d02760048019165e2c4400c837505aa0dbc3218395111201540ba837f117e1c9c275405595c21ea2004c009003201540a3809d14420a1a04ec131013a242c394841115ce291a0a3c01906a20de45644055801200640a3814f01021bf402a8314829f00245988286828f002400c813186f20dec14340b591a201cc25c8b110c2e1bbc1ff87e710d2052c3644009890e251c00c837906ea0d3400c837506f612f40a387b9028e27e425c80b500320de41ba837b06de121c0988009099a0be40a785a912ad053e1ca87d509d6190c44187e511b60a540a78866828f00640a3891b1016030c468879e828f051c468893103d211e44648090828f02d400c84bd00ee01f406182611226114c07c87d882630ffc27540b5943e02da02ac2eb005a223c14540358c5e188c168862a803f02d40a386b08033007c3a2801f090e006401a8947123606d42b14035833e02dc00c801f006a045c09880550b7504c6015826b0ae9015600c815b022e00d4015819f0262007c24382ed0aea00441348055050a07242538060850b067c176809080ab121c02a83f103d20c4404882850c810bb600c815b006a00ac00f88d10dde0c1c03d885d11ca02ce2248430806b067c05b81310032007c08f8117006a02cc3a8816f11a201ec0e3848705da239424081fb04b902ce00c8131006a05bc08b811f060a067c00f87f905da15d405982a3055605d438386ab0f2e1e7411d82e3071222a2059c3b7090e09ec1ee83eb07d207240828430806b006408b811f0262067c00f848702b600d41768575077a02cc3388035003e006408b811f0aea04c415382d9033e056c1de80b308920aac1318011060e092442e81fd0fbe173406980e1164502ce3ad8a6b012210a432040358032012c08b811f02620c140cf801f006a0bb42ba83bd04f60a7c1de827b05b202cc25e831306a603bc37283ac8167121c482842f016607240bd430793fe09142624035886a00d2182c11b0cd5067e0988a03104e064a098c19f016e04c400c811b033e1c9c084827d07f205d435586af0e0d067e098801f033e07b41878a1e833f0064095819382120616317819f0c5904c609880b70262006400f811b02c61c9c176818512962c6c13080e502ea14a20c2c01902c61d041a941318032007c0958acd0262) (ReplayFast.packedGroup 6 0x56c0fe402589ca0092024c2a71131011e1ca8643100e1fa4428805d107500be1de8430805309fc3db40258f8225a43da40038032000a004c2491249000e00185a9038e00240148487117e009408c8047005b0ef44234025800600242528700800700a40048003124a13cc2438a65018600c2001c029000600940758912804b00a4004802f00062684023802505e2105414c80eb093a00b2017c00302fa00a40578009008e004400680910392212445c8a9b005e2bbc1aa813f0f8a236c3f388690092052c26c8804808f1a6408c81210d15009601480090da6046c55181af1242004c178890b08f20092017c4870836104c11086d28007000c01480eb04c100964b881690d960f8c2094003805200240178003036a133401281e912f2011c4d08091017e03ea023c02f000606d42668029004a07a44bc80fd00fa03e42298457085900960148003005e07940da84cd131e009406384c2800700bc023800300520024243804d03d201dc03e8055024a03f4108893f13420c8420a889701ed015601481e900fa01dc00181090012121c3698163044226843d28aef06aa21a40ba87a70e9a0fbc3d4404d805e000c23c847d0392217402a84cd00c2013404884b3134a10c2026c47903920134017800308f211f40e481e5008e01540e58125004a0184266885d021200a400483f90836269449f88bb06760c941b7899b0116039404c89dd0c4a019c311862b079624dc2a4854111ea0e8c382874b150e1d8a033ca570c490186026841b082a225c4f84055839211e40b1804d89660242023c02906f20204596802b02aa061c066402f8052002445c81e70d3211fc23c847d039605ec017804704e213da023c1b501b500be01481e708f211fc0f6807d117200242438091096600bc4cc841502ce15ca017c02903ce22e434c8091039605ec23e812b005e09c4059402f8052079c23c800908fe03ac016c25f01be1a9a014c02901de28cc0178247005200b4004402f805203bc12f402d86920242014c009090e00a424e8103096600b445f88d10b52071c099402d805200bc0168b31008e06cc2b48912808f002424e8103140219cc0e4847d08fe14e421c84870fe6251406d85ba805b0024014849d127e00bc016804706da1a541c98988808f00a40048103005a1274259802f082a013402387470dd901362a8811b087a01344f44047801200a424e84b3005a10540178009093a12cc02388b902c627ea023c009093a12cc08182db00aa0354224825d02c6035c06981ed03ce07ac46e804680ab1274259810304c2097c0b1844901be07b40f381eb11ba038c023c47f08fa05ec15e88bb067100b600480290206121c016804703d2079c00581210169011e0178029001200b44d1893f0676040c0e48055024200ac02381ed00e60b6c15e82a300c218ac033891f0c51019e3a186a1018a1e1a030c75f0eba247c3ac40558012127423e802d0206121c28b898f03da04ac15381270b7500b609581bb077500a601689f9005222fc0168119122e002425281c70b522344243805513ce0184391810080c312940a2814680ab00a445f802d122e00bc00484a5038e234424382e706ee01ec16d8060805b002401481c70b52234445f802f090e00b44478355115a032a025c847006f0ef423d88e506aa13c2016c02d006e00a2016c02900121294017802d111e012c0e386728097071c48d840d0272033a016c029038e16a445f8009090e1d6c27081250836282c19687ba805300a40168261005e15a4598402d805203fc0da81b3005a012c02a81ec809700b401481b3036a03fc0258055899a0a72025c02d01fe02dc02a402d805206cc0da80b70012128447c802d03d203c423f825f06aa035c199402d805206d40d980b70326002425081b3090e22e40f3847f020a2402014c0ff016e012c014802d03da04b420c8066805b063420c806700a900a63cf800901fe012c05b85cb03ca00a40a98487029a04644f3835515de0f740a4802c829b106c270814c82a7121c0a9802903ca045c03483d907ca05ba0a9c17107c605a2025c79f005e02dc07f82db02a6251402a804b0052137c15e4153816e0024243818b0b9600a40f28193023202d207fc0b70012054c07f826082a702dc00481530309036e0d980da82a702dc1c781890366054c0c9c1e50ce50626004891b01ff035c07f41858d4607a20a9c0090d46079a05bc0b704210186459858b00c21204466843d04f20aea05bc02f06ee2cc41d2872907a601ec0c585cb022e2914209875100960b6c15382bc805f0024243802f117e23442d481c7094a02dc081899f0267145c391820302be0f6c44e40b7801200bc25281c7090e02dc139829d001200bc45f88d10b5202dc09984a5028b071c24385170e461c5a099c1c7094a121c13982e700f6233205bc02f0b5223440048147005e02dc0048133094a071c24382e7012a0402099c009005e16a44688147038e0ee44ad40b7805e1d6c05b40cf952607fa05bc02f019e00de0c988be805f033c0048037093a12cc0178133028a1054004893f093a12cc24380b705320f7c0e4815301aa097442e8ad10375054e2288121131d05160678037005e04cc004849d0e8e12ca099c009093a12cc08181ed09de003414e812b07c600240f6810300e622e449f833b02660b5401a813b828a)))) (q (q (q (ReplayFast.packedGroup 6 0x440008349005f02fc369800d0396104c017404f83ca046c066805d009d00be0a0874e805708b4119875480370184000c011090e006c0e48849117224c43698073077a00bc3e6809d000210cc21582a3132a1224034802b094e104440580c108ba0cec11e82cf0c86081431d83590c9901a6138840d05ae1182000c01b03922a8c45c811700060004048814100d10276053836f05ea0aac1b240918056004400d8849012222bc19e86d3005e1f3404e40918056006c0088849069901a60de8a608057121c00d81c900221b4c1de800301220a02000c01b0022072455186d3005e1f341de8931019e098c45c811f022e212400184870286058c0b2815f016600ac048834d0faa01a4027829f01c609041ca82cb0c861fc44438867111a00043f2409185e22852034c0cf044a02ec056402f8022006c36981c9077a22e408f81171092121c05980ff089200ae45780690699006e008801b0da5008637882290df1006e001801100360084140401b80561f34008801b005603ec13a8013005d006e009802b077a006c017c42b005e10dc0bd401b803602cc008826b165a024419d84b7093a1f52048c01b00560ef40598107002209ac00c8033965a004c00180910236107c0658073129d006e059826b055609dc13180b70036059450f401b85aa00445968003049a050c11f801b024a1f5200dc8770fc221d4439801b00660c7406240b7816600ac1de810704d6004459682ab0546000c126833b003202dc31f8073047e032406580db01ba1d5c114876681bb0c0c13f876b154e1d8206dc2d50f160874220887a8197032c2b5853301b503263cd87a1123e1e3205bc487077a02cc25889950056041c008826b165a09dc0068003069a02dc0f280f1097a262c06480dc816f004c05b4107881e0fb2078c3bd00260152015c0110da6004401580fb002609d40788811036229f207dc2710da503e636980d5877a01265808048805700441fa802a8043202c500847903d20204010402b8166004401580d5050e02044a740d5965a275a015c0d5002200ac551811b01f2242c143402b802203ec01582870262132c04088f7131503ee1fc800301aa10fc00880f903ce042411f841f11d211943fb40f988fe11f413d86d281ef0ef453e40dd81ba0ce206ac0d508520ca4078c0bf0891035600886d304d62cb400180d5069a03da06ac487084a004436980f100060a0413580d481e303c400180f78502202c457844881e30044369826b165a0d3423c80110da609ac59682770026109420e86cb004204ac02a40df846a19ea06dc3bd123a25044b482dd04f60aac52940d5893a265a065c78b0f1a1da44778742818f069c2af40c3923a25a43c84091828205b2029c2ab05ea09ea023c23b04661a7a01cc04710a209544384011803200440018039039222e44988aa3023e02cc029880b0122021c0368225152203541d74091919211dc25c83f9117204241b8831304fa03da029c011016600e40e489311172047c0848aa3090e0d2c043806d044e05cc029889f0b4617540c0862280a700e40e48003126222e408f801101660d2c043806d044a08f4551822702560d2424381bd0dce12c453c842109a61d4a020c60711da181201cc039016622bc405829a807300e402980c280730044243803906e623ea01cc0b300220d240018455067600e4312862313ee189a01cc011008200e44d981e8807301040088371090e01ec04883130072031c06b89470751031e0088371008201ec04883130072121c4a3809785b20ec2048c47f0d1101860018349050100e61418038808300441a580b28023004455181c90032014c020806101f60242030c35502560a6a029c11b032e1034552404180222a8c0e4847f039618fc041857501e2046c23c8003049a073423e843701e601040298097072a037c45784b7047e190c0c880c5020e05840eb81f30c05014e197827105322c22020c0110c7e10dc18689288023014c0088021101602ca010c34d06aa12745004011818e047c065805d03d2014c043807100da110c0088723022e121c0a180f9071e22bc06d822502822a4446e806100421f5402040db915e047c04380710022000c126829d024a1f5406d4125893a0cba07cc08700e200441a68355093a02d407c829a80bb07244c78b0100b9032e02980b3019603fe20889d681f722bc14d40cb80a6032a07cca911631032e31280350baa188c33c85a280c30a74347405380a610cc059858908220b02029c0c7022e047c2ba83bd112a121c0658053039224c4240889500c202a61b582ab015103de37988b6815b19143c985fc80c3004404b839511ba0e3c24d8643028211243e681a080a7047c00180f10022018437d8053015903c6008836b01cf0aac1af406188aa0ef424381e500c21204244823f0c8623ca06fc24d16360d4c06dc23f0189032e00180c7022e047c06581c9090e22542ba83bd090212741c740cf81b2037c11240cb8aea004406586fb00a602b41558560815b08fc12680f3015a1fbc2d140cb8aea0ef444a8109090e079405a8481093a1e94209824d01e608fc425865311da039c30e40c78006079c23c825914020a02062c3950c8621f2061c29b017f000c0958280816f06f456b40b380060a02045c6d51239018615584b480bb11f4024898e80ab05ec52f404d84ba) (ReplayFast.packedGroup 6 0x2d241a7833d072a0b0c4998287110500ce019804b14da196c272823314a21592025c0290466012c38a4029811615943da8a510f6d006e0058487003600040e388d1117e01f403b811711ca211a00dc00b002e000c02c80290002245c0e388d1117e01cc08481170da6016c50480f700360cf41a782a10556133c2b283950586022c2c8854f110e1ed43d987b112a20f3c508405b850e1f541a6814f093e016c3f5402980b2002c00b8003090e0dd44a38001122e071c46888bf00e60424034801b005101a624f84b300b7057c544405980162ac4000400b801622e40368931022e047c02c80b30001016603d889511ca25b4000400b8002016c00580bb00b202a202dc001122e002c04080bb00e6005c03482ef0006115405f805b003229c2040c0170006000448b845500d22c4449980bb00e625043c74069801602ec02cc07b01060dac0008069117d00de00081c70e46080a005c00b00020204252809114760162005c0b7017601cc00080810006245c22a800b017e024408f8059010e056c0af8036817f005c0008aaf005102de040810300020204001891708aa005c46880730a1a016a054c0b3117d017e24f81c7151228ec04840298aca153c02f87ab0ffa00a2040c0810002024405480b3893e071c3918a3b040502a605d80910212020400089170006115400b80a9002e000448b8117000611540e387810e4602cc54c8797147e1e72059c2ad14f902a63d28565116e153c4a887aa810302ec041800100f623940e384870122045c44a84810002127c036c0170c61015609b8054805300a43d6405f8ad61594299854f079211a41da83010f69016e02d8620806700cc3bc405b8bc618d42d889190ca9012e384871306061c32019c7db0eee1dc41818774802f005c48b8000804719640118afc802f00cc00b840d0002128c09c82c6802f005c0278033002e2ca4048811f022e00040e384a9090e012c2548033002e2ca4000837f09160cf425785710006121c52086f3099d00c602c815f02b603e408f811711a200dc04340178002071c00b8031049600e626282248063024401880011562005c02c803308660dfc001845515860e644e4403189520004048801700b22c4401c893100e6122c084837f000600c202cc11f022e071c24384a5108e080c1de8093148900e6254800106fe2c44001841f1391005e048811f022e00cc219800106fe071c2258003090e056c0af815d00b62ac444a8a0500722b0c2ba80f3077a256c24081fb01520e54321880710e2214443f87e9002e066402f40398122045c08f805b00020dfc0e38033090e00e442383bd059a234201cc8a5156228140ae815f02b6047c08b843311a22b0c0018ab101e6050c03d805906ba0e54321803880b702440af8001023e045c019843306fe071c254848700b624c4040884711ca01b411384270165020614380be80b7121c048811f0002071c08b80b7108e057c0ad80330952239401bc8d1090e071c42383bd0866020402d8036816f00cc0488117023e02dc0af800106fe12a405fcb1106a2019c44240bb91a2000205bc289051e2a5407b40b382b6057c22f404981c203644d4401591ca012400a4059802a0aac26340338002071c34d800100660164468805d80f6020c0e388e512b50166048811f022e042402e8003000200cc55886f306fe2254599833b129623a41da84d50ca100ce00081c70d36017419d8001038e000c2438033117224c40848117023e016442389e7077a13c4472405989521f6c5368059018e1392056c09d0da500ce02e800106fe071c00184870066024408b811f108e0ef43698487000600041bf805d0066071c0488117023e211c1d9800308aa0424000837f11d1020603884f0806712a419f87db14da01642728a75088200ca034c11705ee039c522405d8002071c34d8069010222e4084800115620dfc001805c814f24ac0418049059a04dc04bc4130e9d024645f8000810300040e3869b0002071c0f3810911a201cc001837f091600c625785710a960f1c4a884690a5e0bfc0184069800600040e381e702120dfc0348465091a13744744069895e23542b8854b0aaa1ff426e405d80ba123433b89c880c30ed41ea405d895e15c42a588d50ab21ff433b405386fe2722027c43511b1011e4fa864e8083011c37c804701bd00ce461899080631c2c4ac8772805f0b244b7402b846628ba010c1a70cb5006e01580208033251414e801301ed00464a2829d04ea2c22000c00100220dd42438947017e00bc0e488b9022e050400880cf0006000407681091546006c0598a7b003200c402086130066058c027882304aa2162027c81d03ea210200dc011005e24c403b88b9023e2394369809d017e0724001800102122a8c4248487047a088c00d80b314f61b1400c842300660fe414f828700b900ce0de86e6805f00443698011005e07a40408001016629ec21a8287069202fc1de829f00a6004401781e90102000405981e714f610d41438349017e0a7c00c8487009e12e419d8032809f0ef421a828702120fe4027805d84f611dc464833b0f31013e21a8375132a12c40768096805f0044369800106ea00340278061002202fc369800d0002000c0f6890b005e2aec50f805d053e0cec55d8073050e107c065402f805e0042030c0110da600340008375009e)) (q (ReplayFast.packedGroup 6 0x121421a84d305b6005a011c04b1391008633f843f08822444239401b82f2075200bc2e90156231a00ac1af0a422422009c9ed1309003600688bf002500364d7800d0c25004e0068159001a12a40008214801b006c0108023117e003400982170bd9004e35c82390cc9003601188bf004214fc4aa80230042003445f821700510036011837f117e008400d8015004a19741a180270472005c0068012804f22fc32e865f0d7608bc00686b4804b1af411c86688043006c00a8023117e009c012837f042e1cdc10b84a908360b54010894302a2215a012c027042e008c45f89f90e5a008c45f8027042e009436b8681021a04740c04027803616f2012c01b002a009401188bf13f20dfc0be824f005a009c10b837f099e272439b802f0e69009e0be837f099e093c01386cc805f16442ae83970801009e2c8855d004d00b6267855d0b2200b410b85f4805b1b44013c0270b91009600d8023117e0dfc2c285270176085c2d983d10b91008e00d818e803b01a4014401b803612b401680250952008c0d7838f027200740b4402d804a12a401184130059009e220840112c227640328812804b000429f8623002a009c000802300360094267855d0ad614ac19d80350c5e0e642d185d51066100415782e7087e18b41518337010d009e00a862a804727e4000853f0baa00542b2854f0976142c00d833b004a008c0da8111000a23a413e846b057e078c03988a104ba08f432188f08047008c0128433091600045068821047a27d43984023802a0004399401b8812017c0128015049e006c1158239046e16ac011802f004e00343484027849e08e411b81430d5226142bc85450ade226c2bb84d109160e1c1d18b17004e1132017c9850af215142bb84d10002144c02b86748047005402f801b047216ac4c285790a8a0094011803f16061a92011c05f003608e411b8001015a19b200dc9850ae2017c0128001005e006c0068022805f029c4c285790a8a15bc44d857709a215c428d848b00be00040a18015049e02440be81af005e1f1c23a868700da00f41d184e9162e0b441c38445120e0acc03183830356099c15285250a01029e4fc805f0123000429f405f88122722029c111156500fe469893c805b06bc21b89fc804b00fc0128015095200b411c8aed0b5e16941e285a6805b12a400a802d06fe2bbc4e4403f802a12a4577803f005a283c0348024807f014c016402f80020242016c02d01a20054000820b0b5a18045a180f4805b034400080a700020054017853f035e2c5424587c7005900be00a8b15139100b62578571005a285c0114015802a22fc05480b3007e0dfc05f82170b7e166411c856b0b0a14cc293805f0b8209fc03a802e807f2b742fc853f0b9e16d42f6859d09760694086803f09fa060a059c0a9002a12a40598015117e02fc29f80b700a20dc4054837f01822722063c3570bb9031632b83d10bc1030619d837f0952168c31185d5010e00fc088847708fe1ffc2818a88817f005445f85ea816f005445f837f0a7e02da054c015117e00dc00a80bf06fe22fc05480ad0bd6175408882b0817f03bc48940bb8b6a17dc04785ce816f17ac2c285d50a4e019c00240b3835e00744c98168803b007423a40ad941e012a054c1b5081a05aa053c4050b5902462898aab0d25005600a8174804b00042f54015802a1d94012408b8a7e2722043c31507162b6c18940318dd600c2041c2eb14dd02061fe81e080db15c42bb8b0d00471a0c54e871a802f08e41158660801b05dc32c80170046003449a806d08fa27cc493406d855a182a034c2390456167a02fc485086e253202ec69d0e55002e42282170015016e23d851480b303bc12d405581a607f2027c491042e173a025c6330a7608e4337404185ce24b41c58040808f25ac56382e7068a010657c84f1010900de56e85ea80671b64116871a806326b436f402d8d0a2a7438e402993de1c62013c19b11c100964e085e50d6d0086448873280371a0c11d82390db1005e32c802715f900560018015043228d200ac001041d004e334866706861992003c2e5000d004603781e7023215d2005c5c70682170a000c00b06c60002005c00100be121c00881c9000222fc08b811f0026211c005846311c9002e0088001117e047c0e488d10016013c10f8a488027002c243801314820004009800b00222ca448b88bf11a2013c00180170082047c0e48087043e01c41128443047a1ef402386548027002c24386c50022000400b8917117e047c08488d10392002c001804f008201cc043821f00e2089c112844302e608f458e802902fe00843ed401180160044000891711a222fc03e8077022e0052008c0010036004c0088917001600c445f401b8026004400089170016005c00184870176227c19e84550aae03cc1a783950586213431082530f7a23ca009c001122e002c0e380bb00f6020c00a801314b5004600081c7122e002c21a801b094a02ec02e803700aa11ec048811f094a10d4043806b0402038c00881568037002c0018001122e005c05d801b00e611542ab865b0b0a15fc298889b004a192c4ec401b8016000448b807b0106239400a8117014d002e00d81c91172002c03480008017002c00d88b9023e045c0e486d3090e0004016800b0036212445c801703922a8c49880730212000c05680330866) (ReplayFast.packedGroup 6 0xb400f400d8d8600342e140318b8e186c10985f4805f1684109859c805b2cfc309401b821222fc00d4023827a2a22010c493092a1eba00cc0030031007e00485bc8037002400d4019919e267c1fc8483004210cc00c89dd133a2304004833b005d00660108433133e14e400f801908a611c4124809503f90066130801f004214e45318019001201940db8030803f008429c843314c6267c0048123119e127c241834d006e00f4229845b007611c40168105085a251c41088d900b60c341ca805101b200e409d801f0f96008c01f839b0d5900fe42a87d280730e5401c403d804200dc13040398246190c00d8599107e205c0588834806f14e40048249093e00dc09e8054806f07442be402f80361e62011c83d02961f3a00dc02f0035008603280090375006e2d9810f0b9d004e4cf8415001300040048013003628243b78a090002283c48d80eb0045006e000801b0bd200dc00d8013000210dc01c81cf121e249c0bb823d035a297c01e805d08e6008401f83fb12c204242ca89770f8d00fe0bb84370002297c01e88ed08e500f61de80a311ca04540218afc8073006c0098001137100de00d80130002090a00dc009002600dc0008039003606bc4aa84f30045006e4db801b048a249450e868c8073000446784f514c6012c57883a7149900de01e8013006e000400489b7003627fc09a8039013e1a3201cc9ff0132002411b81dd0e2219ec38a871315be1ff4220870f0982152201bc0130002298c3744031812a035c57b892e8027004c12480330026267c12f80d3006100ce004863080632bcc0fe402d893e11fc5444013807e28240d6862d0c5e0fec24984410026184a011c3bf0e4a08e434b401b80361b8c1168724803708dc11586f0802f0b7c26b4015870a0672009c56504a21fda007c385074215ea006c495070a28c42c0400b84a615ea004c071000617ac005807100120cec39f800d001e005429f84ab06fe15ac2c285330026177440085d905c2009c18081db07861532009c37f0222289401382fb0c49003e006800900160cec5838369094a0e3405c80d30755002600d80710012002a006c07100160054011800f06761cfc091800d06e2121447d400f80e2002c00a802306761cfc023802d001e012c1b8837f0026005c2e885db018e166a007c73f005a0dc424282e9057e24ec2db838b161e003c094895f001900b61b88485039e091401c825d11f6056c0064023801601c400a837f005a01044e480530a7e288c011402f822228da016c00b06e21214038802d097e09144ff892501b210d4026800c8027179c2f8859d06ae17ca005c0710006002c421801506fe022c00985f50016004c049801506fe17bc2f98023130a0b841c18078805b0dfc00a8090804700c42e74013801600541bf802300a617642ee89c903be004a011c071002a0dfc56f80530c92272200bc111144a235c013400b8bd6008c00b80150a7e175410b833b06fe0444512802704fa01cc0408317114211dc23f8a89005a194409c800a805b0d0426a81390b85008e00b801b802a0dfc0454017802e00542ea4017802e17ac19d837f046e04445128587004d005e038801506fe005c02089850ae2248c029802e802f005c00a837f004600b436b85dd0bbe0e0c4e485230a86192411e82cf003500b6011801700e20dfc4c285790a8a00b401981351146091400d82cf006e0d1c39940378e76257439e4033802e008c016837f006326140178570805b0dfc4c2856f0a1215c42a5848b0952044401b806d12a2190c23b847f0a462a2411e8139139e191a011c071002e00541bf8023130a27242b885770af2152c2688545005a1b7c36e86d9127a0e0c27480e512361b82016c0af00e2093c00a837f0c92177c2eb8057026a228c062402380e2248c00b837f002a014c0388985139215e4018822d0066151438f8383127a13a4072891b0cf9005e174836b090a005c19d893b0716008c00584a5005a2be4587832b131a01ac53f8721020100b600a80230082005c19d82bf04fa01c41bf8adf005901062e782170b6500b651285e7017a16d2011c2e906d6005c19d838b1276008c57c8b0f065601ac1cc80410272282a011c01700e2005405082e906d60cec1c5848509522c2c041802d0732263409b87bb01fa025a00bc01506fe008c091804f002e0032027c37f004626142b882e900e2005456f807f009e272203fc06d005f026c2f34023802a0dfc042802f002f005c011402f810a0054017808506fe26142b8854b05d201fc1b5848506fe12a41a98609005a09f409b87bb079604244a38096810b00541bf8093001a042415a897b091204a40078085037e24d2049c071002a0dfc56f80918dd22722043c1dd03be261a03cc1cf09fd01c630989b100020f02023c4a5158e25ac04281d30126080c09c8046800b152c2838a19000901b62a58507038a0012029c23700a500be173807f088600bc0528b12806f152c283800500e609f41e987c2802b0054001801500020f043094015806e00544d8406584920972031c4a3038e121c37a872300e2282c10083e107c60f6c0fc405f894a071c022c1e70e462274101403f800217a201ec2491211006e21a8045003610d414182a70a7900be04e80d4805b020c03c40278b0a1324474402584ca06ac282851e8037006c1ce4017911e))) (q (q (ReplayFast.packedGroup 5 0x249445585a3002e189200dc00d0033000c2f5400d8012003452e40118882125c44d855300222582009c441092e1534074859303e22582008c1f100c1003e0048206801b0024006800109da1afa006c001041a002400084ed0d85002e313862f145618b2004c033093e120c004800b11920d2c0068011038e003c00c4011806e002c24f88c90966007c1fc834b14c613d431285eb021e01a42d18075004d003e00788d1002201f445f82c502322c92006c49f001612cc464834b09060024006840b0032007c009801b005a10ec48983a7097d006e1a48009093e23241a584b30816006419d84830036298c481867f0051006e01585eb0baa18b430683b5011e124c0e188e28027002424f800b069223241a584b3001a102c00c801f07f200bc31c8a63002606cc02c401380261cbc00d82e30c6d006e31e860f038600844754019838e00640118119117d003624f800b0966002420a801f001a006c4688abb0021006e0058349003e003400d849f11920cec00e8abb052200a200ec00b003e006c27a801c80570b843c8401d94c6127c464833b06920074014401b8016127c464834b069200bc53184f50035003624f88c900120d2c006800f838e003a006c49f09660fe4464834b0676120c004802b09ea00ec006810d005e0bf43628622805f17bc109861480570024091849f11920d2c044802b0076187c0dc802f021a069440a8ad90426119a015c49f11920d2c19d834914c6012c00d80298ad614cc4da80c2803718e430785a706ae18da009c10f0db5004624f88c90696018c259400f801e19ca006c5c50be6084c30c400b8012002c006801111a222fc08c8121038e127c2418b3d13ce004c4cf840b00be01dc59d4013801600440068b3d0026120c45f81190242071c05a401180122ce40068009133e0fe453185bd0bd6043c01588b7004e189403389dd0bf50036006800b0906071c037801105d6127c468807b16750036005801b001200c4016849f139a0024081800d0d6e08c4361401b8c56233c19d849f0636006c015802906f22932015c22b0c19006e0818627070a12542c0858d11e500660e38045001f071c45f88d100fa1384544400b8c5600e4004800b093e23241a681c70ce6071c24f8483117e2344266807d12f2138407e83230405002e00c801b007200ac00f849f1192267c20583f91562040c309880f099e16442a0833b001e068c01a800b073d00d60e384cf0a6e146419d8257047a0804474808d0092119423483b50c860c7c323400f801e176a015c01b0032007c309862f0352101c2ea82330056250c2b2843f09f600d201dc5d30426173a01cc019006f) (ReplayFast.packedGroup 3 0x8240e08385145611040088015002623142c985490ab60b7c16882d30a8e2cac3fe844f00c20444089812f0049001e00d862f000a005c0e0831d07f218b4220800b0b2216542a584d1076a005459587fd089a004c149810b02260b7c003401b919211dc3178005002e0fe400d862d0c56252c13e80110a922caa00dc6250c5e001400b81c107f20b7c31683b50025005e00485fe800b0024317801b002e16442cb854509661274313848908ee12e419d88270bfe18b40e0801d115618ac1c284e90c460ddc2a883fb000a175200ec62505be159a00bc01b001a12cc24e862709720cec413862f0c5a002c4b0862b047a)) (q (ReplayFast.packedGroup 2 0x1c0048a690c61001e002800d000600240ba8738800b003400c800507f2002431780070c4e24fc081833b001604ac2ff86250c5a00442a4852d010e15fa003c0070256002e00485ff041216f2003c62f001a00141fc80170382001c005862d0c560d2c31283b505be004a005c0170c5a093c1fc83b50932) (ReplayFast.packedGroup 0 0x20034001800b0bd500060008005001e03443094005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16444 : (runProg 6 (evenMask 217) (s16444,get4 s16444 0) p16444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h79 h87 h94 h100 h114 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4001 u12 12) u36 36) u76 76) u100 100)
  have u5 := (R (R (R (R Z4003 u12 12) u36 36) u76 76) u100 100)
  have u50 := (R (R (R (R (R Z4843 u12 12) u36 36) u76 76) u100 100) u114 114)
  have u63 := (R (R (R (R (R Z4848 u12 12) u36 36) u76 76) u100 100) u127 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s16444 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6968,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1390 u92 92),Z2671,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z485,Z7808,Z485,Z485⟩,(R Z1734 u36 36),(R (R u121 Z2964 121) u125 125),(R (R Z4940 u36 36) u100 100)⟩,⟨(R u65 Z851 65),(R (R Z2161 u46 46) u58 58),Z3546,(R (R Z5250 u36 36) u100 100)⟩,⟨(R Z1101 u54 54),Z2402,Z3874,(R (R Z5658 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7224,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1473 u61 61),(R u117 Z2752 117),(R (R Z4836 u12 12) u76 76)⟩,⟨(R u79 Z629 79),(R (R Z1817 u67 67) u103 103),(R u121 Z3058 121),(R (R Z4992 u36 36) u100 100)⟩,⟨Z907,Z2217,Z3642,Z5333⟩,⟨Z1182,(R (R Z2477 u46 46) u64 64),(R (R Z4738 u12 12) u76 76),(R (R Z5690 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z7414,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u63 Z1560 63),(R u63 Z2830 63),(R (R Z4866 u12 12) u76 76)⟩,⟨Z689,Z1975,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5103 u36 36) u100 100)⟩,⟨(R (R Z969 u67 67) u87 87),Z2248,Z3759,(R (R Z5443 u36 36) u100 100)⟩,⟨(R u57 Z1239 57),(R u50 Z2563 50),(R (R Z4758 u12 12) u76 76),Z5830⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7602,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2929 u128 128),Z4907⟩,⟨(R u79 (R u71 Z749 71) 79),(R u57 Z2089 57),Z3382,Z5205⟩,⟨Z1003,(R Z2344 u125 125),Z3829,(R (R Z5527 u36 36) u100 100)⟩,⟨(R u28 Z1302 28),Z2646,(R (R Z4781 u12 12) u76 76),Z6852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1396 28),(R u50 Z2681 50),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z7843,(R Z489 u76 76),(R Z489 u76 76)⟩,(R Z1760 u100 100),Z3018,Z4947⟩,⟨Z864,Z2167,Z3566,Z5266⟩,⟨Z1115,(R u63 Z2413 63),Z3878,(R (R Z5665 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7284,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u62 Z1504 62),(R u117 Z2761 117),(R (R (R (R Z4841 u12 12) u36 36) u76 76) u100 100)⟩,⟨(R u79 Z641 79),(R u117 Z1905 117),Z3071,(R (R Z4999 u36 36) u100 100)⟩,⟨(R Z915 u114 114),Z2223,Z3675,Z5347⟩,⟨Z1200,(R Z2501 u128 128),(R (R Z4742 u12 12) u76 76),(R (R Z5705 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,Z7458,Z293,Z293⟩,(R u79 Z1585 79),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4873 u12 12) u76 76)⟩,⟨(R Z701 u94 94),(R u7 Z1987 7),Z3317,(R (R Z5129 u36 36) u100 100)⟩,⟨(R u28 Z975 28),Z2274,Z3775,(R (R Z5447 u36 36) u100 100)⟩,⟨(R u121 Z1268 121),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R Z4763 u12 12) u76 76),Z6732⟩⟩,⟨⟨⟨(R u1 Z398 1),Z7628,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1689 65),(R u57 Z2945 57),Z4914⟩,⟨(R (R Z779 u12 12) u15 15),(R u121 Z2115 121),Z3428,(R (R Z5223 u36 36) u100 100)⟩,⟨(R Z1017 u92 92),(R u126 Z2377 126),Z3837,(R (R Z5588 u36 36) u100 100)⟩,⟨(R (R Z1337 u92 92) u94 94),Z2658,(R (R Z4786 u12 12) u76 76),Z6881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1403 28),Z2710,(R (R Z4817 u12 12) u76 76)⟩,⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z1764 u100 100) u114 114),(R u57 Z3022 57),Z4968⟩,⟨(R u50 Z882 50),Z2180,Z3585,Z5296⟩,⟨(R Z1124 u94 94),(R u79 Z2434 79),Z3882,(R (R Z5672 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z7294,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,(R u62 Z1513 62),(R (R u117 Z2771 117) u125 125),(R (R (R (R Z4847 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z653,(R (R Z1949 u46 46) u54 54),Z3105,Z5057⟩,⟨(R Z938 u3 3),Z2237,Z3710,(R (R Z5355 u36 36) u100 100)⟩,⟨Z1221,(R Z2506 u128 128),(R (R Z4749 u12 12) u76 76),Z5759⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z7486,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u28 Z1611 28),(R (R Z2904 u54 54) u64 64),(R (R Z4884 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z733 71) 79),Z2044,Z3335,Z5175⟩,⟨(R u28 Z981 28),(R (R Z2292 u76 76) u100 100),Z3782,Z5516⟩,⟨(R u121 Z1276 121),Z2632,(R (R Z4770 u12 12) u76 76),Z6801⟩⟩,⟨⟨⟨(R u65 Z422 65),Z7730,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1698 65),(R u121 Z2951 121),Z4924⟩,⟨Z800,(R u121 Z2123 121),Z3471,Z5233⟩,⟨(R Z1022 u92 92),(R u126 Z2386 126),Z3859,Z5606⟩,⟨(R u28 Z1346 28),Z2662,(R (R Z4790 u12 12) u76 76),Z6914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7164,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z1412 28),(R Z2717 u100 100),(R (R Z4830 u12 12) u76 76)⟩,⟨Z599,Z1805,(R u57 Z3034 57),(R (R Z4979 u36 36) u100 100)⟩,⟨Z895,Z2187,Z3615,(R (R Z5328 u36 36) u100 100)⟩,⟨(R u7 Z1137 7),Z2461,(R (R Z4733 u12 12) u76 76),(R (R Z5682 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z7393,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,(R u62 Z1519 62),(R u126 Z2812 126),(R (R Z4860 u12 12) u76 76)⟩,⟨(R Z678 u46 46),Z1969,(R (R Z3123 u92 92) u128 128),Z5077⟩,⟨Z952,Z2241,Z3733,(R (R Z5361 u36 36) u100 100)⟩,⟨(R Z1230 u87 87),(R u121 Z2547 121),(R (R Z4754 u12 12) u76 76),Z5794⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7579,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1640,Z2920,(R (R Z4896 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z742 71) 79),(R (R (R Z2079 u72 72) u100 100) u103 103),Z3353,Z5197⟩,⟨(R u28 Z990 28),(R (R Z2316 u46 46) u61 61),Z3823,(R (R Z5522 u36 36) u100 100)⟩,⟨Z1288,Z2642,(R (R Z4774 u12 12) u76 76),Z6814⟩⟩,⟨⟨⟨Z473,Z7788,Z473,Z473⟩,(R u65 Z1704 65),(R u121 Z2957 121),Z4934⟩,⟨(R u65 Z843 65),Z2131,Z3505,Z5245⟩,⟨(R u117 Z1067 117),(R u126 Z2393 126),Z3863,Z5650⟩,⟨Z1378,Z2666,(R (R Z4796 u12 12) u76 76),Z6932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7031,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1391 u92 92),Z2675,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z486,Z7812,Z486,Z486⟩,Z1743,(R u126 (R u121 Z2992 121) 126),Z4941⟩,⟨(R u65 Z853 65),(R (R Z2162 u46 46) u58 58),Z3547,(R (R Z5251 u36 36) u100 100)⟩,⟨(R Z1102 u54 54),(R u63 Z2404 63),Z3875,(R (R Z5660 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7239,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1495 u94 94) u125 125),(R u117 Z2755 117),(R (R (R (R Z4838 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z631,Z1871,(R u121 Z3059 121),(R (R Z4993 u36 36) u100 100)⟩,⟨(R Z912 u114 114),Z2219,Z3649,Z5337⟩,⟨Z1193,(R (R Z2480 u46 46) u64 64),(R (R (R (R Z4739 u12 12) u36 36) u76 76) u100 100),(R (R Z5691 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,Z7440,Z290,Z290⟩,(R u63 Z1566 63),(R u63 Z2833 63),(R (R Z4868 u12 12) u76 76)⟩,⟨Z691,Z1976,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5115 u36 36) u100 100)⟩,⟨Z970,Z2254,Z3760,(R (R Z5444 u36 36) u100 100)⟩,⟨(R u57 Z1242 57),(R u50 Z2570 50),(R (R Z4759 u12 12) u76 76),Z6713⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7624,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1659,(R Z2930 u128 128),(R (R Z4909 u36 36) u100 100)⟩,⟨(R u79 (R u71 Z751 71) 79),(R u57 Z2095 57),Z3422,Z5206⟩,⟨Z1009,(R Z2345 u125 125),Z3830,(R (R Z5529 u36 36) u100 100)⟩,⟨(R Z1313 u58 58),Z2649,(R (R Z4782 u12 12) u76 76),Z6875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7055,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z1398 28),Z2697,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z7849,(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R Z1761 u100 100) u114 114),(R u63 (R u57 Z3019 57) 63),Z4949⟩,⟨(R u50 Z873 50),Z2173,Z3570,Z5272⟩,⟨Z1118,(R Z2423 u15 15),Z3879,(R (R Z5667 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7287,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u62 Z1507 62),(R (R u117 Z2766 117) u125 125),(R (R (R (R Z4842 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z644,(R u117 Z1914 117),(R u28 Z3081 28),(R (R Z5000 u36 36) u100 100)⟩,⟨(R Z916 u114 114),Z2225,Z3677,Z5349⟩,⟨Z1203,(R Z2503 u128 128),(R (R Z4744 u12 12) u76 76),Z5745⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z7459,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u79 Z1591 79),Z2878,(R (R Z4874 u12 12) u76 76)⟩,⟨(R Z702 u94 94),(R u7 Z1996 7),Z3318,(R (R Z5133 u36 36) u100 100)⟩,⟨(R u28 Z978 28),Z2280,Z3776,(R (R Z5451 u36 36) u100 100)⟩,⟨(R u121 Z1270 121),(R (R (R u50 Z2586 50) u54 54) u58 58),(R (R Z4765 u12 12) u76 76),Z6733⟩⟩,⟨⟨⟨(R u65 Z415 65),Z7683,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),(R u57 Z2946 57),Z4921⟩,⟨(R u79 Z787 79),(R u121 Z2117 121),Z3458,Z5228⟩,⟨(R Z1018 u92 92),(R u126 Z2380 126),Z3839,(R (R Z5593 u36 36) u100 100)⟩,⟨(R Z1339 u94 94),Z2659,(R (R (R (R Z4787 u12 12) u36 36) u76 76) u100 100),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7073,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 Z1405 28),(R (R Z2713 u100 100) u114 114),(R (R (R (R Z4826 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z535,Z1779,(R u63 (R u57 Z3029 57) 63),Z4972⟩,⟨(R u50 Z884 50),Z2183,Z3589,Z5305⟩,⟨(R Z1126 u94 94),(R u79 Z2440 79),Z3883,(R (R Z5673 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z7298,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R u62 Z1515 62),(R u126 (R u117 Z2800 117) 126),(R (R Z4856 u12 12) u76 76)⟩,⟨Z654,(R (R Z1950 u46 46) u54 54),(R (R Z3119 u92 92) u128 128),Z5059⟩,⟨(R Z940 u3 3),Z2238,Z3713,(R (R Z5356 u36 36) u100 100)⟩,⟨Z1223,Z2507,(R (R Z4751 u12 12) u76 76),Z5772⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7496,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1612 28),Z2911,(R (R Z4886 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z736 71) 79),Z2050,Z3337,Z5194⟩,⟨(R u28 Z984 28),(R (R Z2293 u76 76) u100 100),Z3784,Z5518⟩,⟨(R u121 Z1277 121),Z2634,(R (R Z4771 u12 12) u76 76),Z6803⟩⟩,⟨⟨⟨Z440,Z7772,Z440,Z440⟩,(R u65 Z1700 65),(R u121 Z2953 121),(R (R Z4925 u36 36) u100 100)⟩,⟨(R (R Z810 u72 72) u76 76),(R u121 Z2125 121),Z3498,(R (R Z5235 u36 36) u100 100)⟩,⟨Z1023,(R u126 Z2388 126),Z3860,Z5612⟩,⟨(R u28 Z1347 28),Z2663,(R (R Z4791 u12 12) u76 76),Z6918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7168,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 (R Z1415 u12 12) 28),(R (R Z2718 u100 100) u114 114),(R (R Z4831 u12 12) u76 76)⟩,⟨Z605,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u121 Z3046 121),Z4986⟩,⟨Z901,Z2188,Z3620,Z5329⟩,⟨(R u7 Z1139 7),Z2463,(R (R Z4734 u12 12) u76 76),(R (R Z5684 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z7395,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,(R u62 Z1520 62),(R u126 Z2813 126),(R (R Z4861 u12 12) u76 76)⟩,⟨Z679,Z1971,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),Z5078⟩,⟨(R (R Z964 u67 67) u87 87),Z2242,Z3735,Z5392⟩,⟨(R (R Z1231 u72 72) u87 87),(R u121 Z2548 121),(R (R Z4755 u12 12) u76 76),Z5800⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7584,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1653 u92 92) u94 94),Z2923,(R (R Z4901 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z2081 u72 72) u100 100) u103 103),Z3355,Z5198⟩,⟨Z997,(R (R Z2318 u46 46) u61 61),Z3826,(R (R Z5523 u36 36) u100 100)⟩,⟨(R u28 Z1290 28),Z2643,(R (R Z4775 u12 12) u76 76),Z6816⟩⟩,⟨⟨⟨Z476,Z7790,Z476,Z476⟩,Z1706,(R u121 Z2961 121),Z4935⟩,⟨(R u65 Z845 65),Z2151,Z3531,(R (R Z5247 u36 36) u100 100)⟩,⟨(R (R Z1070 u69 69) u87 87),(R u126 Z2394 126),Z3866,(R (R Z5653 u36 36) u100 100)⟩,⟨Z1385,(R u50 Z2667 50),(R (R Z4797 u12 12) u76 76),Z6933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z7032,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1392 u92 92),(R u50 Z2677 50),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z7813,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1756,(R u126 (R u121 Z2997 121) 126),Z4942⟩,⟨(R u65 Z854 65),Z2163,Z3550,(R (R Z5255 u36 36) u100 100)⟩,⟨Z1103,(R u63 Z2407 63),Z3876,(R (R Z5661 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7261,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1496 u94 94) u125 125),(R u117 Z2757 117),(R (R (R (R Z4839 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z632,(R (R Z1897 u5 5) u53 53),(R u121 Z3060 121),(R (R Z4994 u36 36) u100 100)⟩,⟨(R Z913 u114 114),Z2220,Z3663,Z5338⟩,⟨Z1195,Z2491,(R (R Z4740 u12 12) u76 76),(R (R Z5699 u36 36) u100 100)⟩⟩,⟨⟨⟨Z291,Z7456,Z291,Z291⟩,Z1580,(R u63 Z2834 63),(R (R Z4869 u12 12) u76 76)⟩,⟨Z696,(R u7 Z1984 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5127 u36 36) u100 100)⟩,⟨(R u28 Z972 28),Z2269,Z3762,(R (R Z5445 u36 36) u100 100)⟩,⟨(R u57 Z1248 57),(R (R (R u50 Z2581 50) u54 54) u58 58),(R (R Z4760 u12 12) u76 76),Z6715⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7625,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1663 1),(R u57 Z2939 57),Z4910⟩,⟨Z758,(R u57 Z2099 57),Z3425,(R (R Z5210 u36 36) u100 100)⟩,⟨Z1012,(R Z2346 u125 125),Z3833,(R (R Z5530 u36 36) u100 100)⟩,⟨Z1322,Z2655,(R (R Z4784 u12 12) u76 76),Z6878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1399 28),Z2699,(R (R (R (R Z4814 u12 12) u36 36) u76 76) u100 100)⟩,⟨⟨Z493,Z7850,Z493,Z493⟩,(R (R Z1762 u100 100) u114 114),(R u57 Z3020 57),Z4950⟩,⟨(R u50 Z877 50),Z2175,Z3574,Z5275⟩,⟨Z1121,Z2428,Z3880,(R (R Z5669 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7288,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u62 Z1509 62),(R (R u117 Z2767 117) u125 125),(R (R (R (R Z4844 u12 12) u36 36) u76 76) u100 100)⟩,⟨(R Z650 u69 69),(R (R Z1919 u69 69) u103 103),(R u28 Z3091 28),Z5022⟩,⟨Z926,Z2230,Z3707,(R (R Z5352 u36 36) u100 100)⟩,⟨Z1207,(R Z2504 u128 128),(R (R Z4746 u12 12) u76 76),Z5750⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z7483,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R (R Z1601 u87 87) u127 127),(R (R Z2899 u54 54) u64 64),(R (R Z4876 u12 12) u76 76)⟩,⟨(R Z703 u94 94),(R u7 Z1997 7),Z3326,(R (R Z5135 u36 36) u100 100)⟩,⟨(R u28 Z979 28),(R (R Z2290 u76 76) u100 100),Z3778,(R (R Z5452 u36 36) u100 100)⟩,⟨(R u121 Z1271 121),Z2613,(R (R Z4766 u12 12) u76 76),Z6764⟩⟩,⟨⟨⟨(R u65 Z418 65),Z7701,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1694 65),(R u57 Z2947 57),Z4922⟩,⟨(R u79 Z788 79),(R u121 Z2119 121),Z3469,Z5230⟩,⟨(R Z1020 u92 92),(R u126 Z2382 126),Z3854,(R (R Z5595 u36 36) u100 100)⟩,⟨(R (R Z1340 u92 92) u94 94),Z2660,(R (R Z4788 u12 12) u76 76),Z6888⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7084,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u28 Z1407 28),(R (R Z2715 u100 100) u114 114),(R (R Z4828 u12 12) u76 76)⟩,⟨(R u79 Z538 79),(R (R Z1787 u3 3) u36 36),(R u63 (R u57 Z3030 57) 63),Z4976⟩,⟨Z891,Z2185,Z3591,Z5310⟩,⟨(R Z1127 u94 94),(R (R Z2448 u103 103) u127 127),Z3884,(R (R Z5677 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z7317,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,(R u62 Z1516 62),(R u126 (R u117 Z2806 117) 126),(R (R Z4857 u12 12) u76 76)⟩,⟨Z657,Z1956,(R (R Z3120 u92 92) u128 128),Z5074⟩,⟨(R Z942 u3 3),Z2239,Z3716,(R (R Z5358 u36 36) u100 100)⟩,⟨Z1226,(R u57 (R u50 Z2509 50) 57),(R (R Z4752 u12 12) u76 76),Z5781⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7498,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1623 28),Z2914,(R (R Z4887 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z739 71) 79),(R (R Z2077 u100 100) u103 103),Z3341,Z5195⟩,⟨(R u28 Z987 28),(R (R Z2294 u76 76) u100 100),Z3787,Z5519⟩,⟨(R u121 Z1279 121),Z2635,(R (R (R (R Z4772 u12 12) u36 36) u76 76) u100 100),Z6807⟩⟩,⟨⟨⟨Z459,Z7778,Z459,Z459⟩,(R u65 Z1701 65),(R u121 Z2955 121),Z4926⟩,⟨(R u1 Z823 1),(R u121 Z2126 121),Z3501,Z5242⟩,⟨(R u117 Z1056 117),(R u126 Z2390 126),Z3861,Z5615⟩,⟨(R u28 Z1349 28),Z2664,(R (R Z4792 u12 12) u76 76),Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7193,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1469 u61 61),(R u117 Z2748 117),(R (R Z4833 u12 12) u76 76)⟩,⟨Z609,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u121 Z3047 121),Z4988⟩,⟨Z902,Z2189,Z3632,Z5330⟩,⟨(R u7 Z1141 7),Z2472,(R (R Z4735 u12 12) u76 76),(R (R Z5685 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z7398,Z247,Z247⟩,Z1553,(R u126 Z2818 126),(R (R Z4863 u12 12) u76 76)⟩,⟨Z683,Z1972,(R u126 Z3207 126),Z5081⟩,⟨(R (R Z966 u67 67) u87 87),Z2243,Z3737,Z5394⟩,⟨(R (R Z1232 u72 72) u87 87),(R u121 (R u117 Z2550 117) 121),(R (R (R (R Z4756 u12 12) u36 36) u76 76) u100 100),Z5809⟩⟩,⟨⟨⟨(R u7 Z339 7),Z7586,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2925 u128 128),Z4904⟩,⟨(R u79 (R u71 Z746 71) 79),Z2083,Z3373,Z5200⟩,⟨Z999,(R (R Z2320 u46 46) u61 61),Z3827,(R (R Z5524 u36 36) u100 100)⟩,⟨(R u28 Z1299 28),Z2644,(R (R Z4776 u12 12) u76 76),Z6835⟩⟩,⟨⟨⟨Z483,Z7791,Z483,Z483⟩,Z1712,(R u121 Z2962 121),Z4938⟩,⟨(R u65 Z847 65),(R (R Z2157 u46 46) u58 58),Z3534,(R (R Z5248 u36 36) u100 100)⟩,⟨Z1076,Z2396,Z3868,(R (R Z5654 u36 36) u100 100)⟩,⟨(R Z1388 u92 92),(R u50 Z2668 50),(R (R Z4800 u12 12) u76 76),Z6937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7034,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u28 Z1395 28),(R u50 Z2679 50),(R (R Z4810 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z7827,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1759 u100 100) u114 114),(R u126 (R u121 Z2998 121) 126),Z4945⟩,⟨(R u65 Z856 65),Z2166,Z3564,(R (R Z5256 u36 36) u100 100)⟩,⟨Z1114,(R u63 Z2409 63),Z3877,(R (R Z5664 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7262,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1498 u94 94) u125 125),(R u117 Z2758 117),(R (R (R (R Z4840 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z635,(R u117 Z1903 117),(R Z3069 u127 127),(R (R Z4995 u36 36) u100 100)⟩,⟨(R Z914 u114 114),Z2222,Z3672,(R (R Z5340 u36 36) u100 100)⟩,⟨Z1197,Z2493,(R (R Z4741 u12 12) u76 76),(R (R Z5700 u36 36) u100 100)⟩⟩,⟨⟨⟨Z292,Z7457,Z292,Z292⟩,(R u79 Z1582 79),(R u117 Z2852 117),(R (R Z4871 u12 12) u76 76)⟩,⟨(R Z699 u94 94),(R u7 Z1986 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5128 u36 36) u100 100)⟩,⟨Z973,Z2271,Z3763,(R (R Z5446 u36 36) u100 100)⟩,⟨(R u121 Z1265 121),(R (R (R u50 Z2582 50) u54 54) u58 58),(R (R Z4761 u12 12) u76 76),Z6716⟩⟩,⟨⟨⟨(R u1 Z389 1),Z7627,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1666 1),(R u57 Z2940 57),Z4911⟩,⟨Z774,(R u121 Z2112 121),Z3427,Z5222⟩,⟨Z1015,(R Z2347 u125 125),Z3835,(R (R Z5587 u36 36) u100 100)⟩,⟨(R (R Z1336 u92 92) u94 94),Z2656,(R (R Z4785 u12 12) u76 76),Z6879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1401 28),Z2701,(R (R Z4816 u12 12) u76 76)⟩,⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z1763 u114 114),(R u57 Z3021 57),Z4966⟩,⟨(R u50 Z879 50),Z2177,Z3581,Z5290⟩,⟨(R Z1123 u94 94),(R u79 Z2431 79),Z3881,(R (R Z5670 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z7293,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,(R u62 Z1510 62),(R (R u117 Z2770 117) u125 125),(R (R (R (R Z4846 u12 12) u36 36) u76 76) u100 100)⟩,⟨Z652,(R (R Z1948 u46 46) u54 54),(R (R Z3092 u58 58) u64 64),Z5029⟩,⟨Z935,Z2236,Z3708,(R (R Z5353 u36 36) u100 100)⟩,⟨Z1219,(R Z2505 u128 128),(R (R Z4748 u12 12) u76 76),Z5756⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z7484,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1606,(R (R Z2900 u54 54) u64 64),(R (R Z4881 u12 12) u76 76)⟩,⟨(R Z704 u94 94),Z2030,Z3331,(R (R Z5136 u36 36) u100 100)⟩,⟨Z980,(R Z2291 u76 76),Z3780,(R (R Z5509 u36 36) u100 100)⟩,⟨(R u121 Z1274 121),Z2619,(R (R Z4768 u12 12) u76 76),Z6779⟩⟩,⟨⟨⟨(R u65 Z421 65),Z7728,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1695 65),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4923⟩,⟨(R u79 Z794 79),(R u121 Z2121 121),Z3470,Z5232⟩,⟨(R Z1021 u92 92),(R u126 Z2384 126),Z3858,(R (R Z5596 u36 36) u100 100)⟩,⟨Z1341,Z2661,(R (R Z4789 u12 12) u76 76),Z6892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7092,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1409 28),(R (R Z2716 u100 100) u114 114),(R (R Z4829 u12 12) u76 76)⟩,⟨(R (R Z543 u67 67) u76 76),(R (R Z1788 u3 3) u36 36),(R u63 (R u57 Z3031 57) 63),Z4977⟩,⟨Z892,Z2186,Z3596,(R (R Z5315 u36 36) u100 100)⟩,⟨(R Z1128 u94 94),Z2459,Z3885,(R (R Z5678 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z7392,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,(R u62 Z1518 62),(R u126 (R u117 Z2807 117) 126),(R (R Z4859 u12 12) u76 76)⟩,⟨Z663,Z1966,(R Z3121 u92 92),(R (R Z5076 u36 36) u100 100)⟩,⟨Z945,Z2240,Z3718,(R (R Z5360 u36 36) u100 100)⟩,⟨(R (R Z1229 u72 72) u87 87),(R u121 (R u117 Z2544 117) 121),(R (R Z4753 u12 12) u76 76),Z5786⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),Z7559,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,(R Z1630 u64 64),Z2917,(R (R Z4895 u12 12) u76 76)⟩,⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z2078 u72 72) u100 100) u103 103),Z3351,(R (R Z5196 u36 36) u100 100)⟩,⟨(R u28 Z988 28),Z2295,Z3789,(R (R Z5521 u36 36) u100 100)⟩,⟨(R u121 Z1280 121),Z2640,(R (R Z4773 u12 12) u76 76),Z6813⟩⟩,⟨⟨⟨Z472,Z7787,Z472,Z472⟩,(R u65 Z1703 65),(R u121 Z2956 121),Z4932⟩,⟨(R u65 Z840 65),(R u121 Z2128 121),Z3503,Z5244⟩,⟨(R u117 Z1058 117),(R u126 Z2391 126),Z3862,Z5645⟩,⟨Z1367,Z2665,(R (R Z4794 u12 12) u76 76),Z6923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7223,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1470 u61 61),(R u117 Z2749 117),(R (R Z4835 u12 12) u76 76)⟩,⟨(R u79 Z628 79),(R (R (R Z1816 u67 67) u100 100) u103 103),(R u121 Z3048 121),Z4989⟩,⟨Z904,Z2212,Z3639,Z5332⟩,⟨(R u7 Z1148 7),(R (R Z2475 u46 46) u64 64),(R (R Z4737 u12 12) u76 76),(R (R Z5688 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z7408,Z267,Z267⟩,(R u63 Z1557 63),Z2825,(R (R Z4865 u12 12) u76 76)⟩,⟨Z685,Z1973,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z5090 u36 36) u100 100)⟩,⟨(R Z967 u67 67),Z2245,Z3753,(R (R Z5419 u36 36) u100 100)⟩,⟨Z1235,(R u121 (R u117 Z2551 117) 121),(R (R Z4757 u12 12) u76 76),Z5821⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7601,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2926 u128 128),Z4905⟩,⟨(R u79 (R u71 Z748 71) 79),(R u57 Z2086 57),Z3375,Z5201⟩,⟨Z1000,(R Z2342 u125 125),Z3828,(R (R Z5525 u36 36) u100 100)⟩,⟨(R u28 Z1300 28),Z2645,(R (R Z4777 u12 12) u76 76),Z6837⟩⟩,⟨⟨⟨Z484,Z7794,Z484,Z484⟩,(R u50 Z1729 50),(R u121 Z2963 121),Z4939⟩,⟨(R u65 Z849 65),(R (R Z2159 u46 46) u58 58),Z3545,(R (R Z5249 u36 36) u100 100)⟩,⟨(R Z1098 u54 54),Z2401,Z3873,(R (R Z5655 u36 36) u100 100)⟩,⟨(R Z1389 u92 92),(R u50 Z2670 50),(R (R (R (R Z4801 u12 12) u36 36) u76 76) u100 100),Z6957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16444 ok16444)
