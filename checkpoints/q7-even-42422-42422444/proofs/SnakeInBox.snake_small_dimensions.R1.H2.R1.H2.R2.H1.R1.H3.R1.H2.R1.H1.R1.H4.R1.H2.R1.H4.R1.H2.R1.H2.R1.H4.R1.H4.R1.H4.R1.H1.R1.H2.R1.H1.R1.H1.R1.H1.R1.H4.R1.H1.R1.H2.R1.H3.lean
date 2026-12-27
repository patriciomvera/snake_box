import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s27225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819211) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 7453277321781414592534) (lf 55530505183301) (lf 55530505183301)) (lf 7986667575)) (node (node (lf 756683911430455428) (lf 9060515924) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 1053962166686400584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 7453376408669798318116) (lf 121509793800333) (lf 121509793800333)) (lf 3326241)) (node (node (lf 3288604689) (lf 918820091662532636) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 7231799291609604079624) (lf 132503030849709) (lf 132503030849709)) (lf 1794139) (lf 3375445)) (node (node (lf 102814874558611) (lf 864785691287486508) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 7674539165976971395084) (lf 104466155454618) (lf 104466155454618)) (lf 15504007335) (lf 756690508633669660))) (node (node (node (lf 1138823) (lf 1080963975187660854) (lf 1138823) (lf 1138823)) (node (lf 92370051022980) (lf 100062269603894) (lf 92370051022980) (lf 92370051022980)) (node (lf 56630687899719) (lf 7453205266386399789082) (lf 56630687899719) (lf 56630687899719)) (lf 3260675)) (node (node (lf 81000834017446539126980612) (lf 119853210615819) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1080976068271964236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 7674737338654227218470) (lf 14027448519) (lf 14027448519)) (lf 3375405)) (node (node (lf 1812111379) (lf 11275075624) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 6494001586253917896712) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 999920078253867210) (lf 3342687)) (node (node (lf 10478020867438799912972) (lf 128655075131446) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11732417495893667069982) (lf 7305703363693911605260) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772246187) (lf 92368305455144))) (node (node (node (lf 1409392645) (lf 9328836680) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447494) (lf 102261292957754) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535120437257) (lf 7453376403172240179226) (lf 44535120437257) (lf 44535120437257)) (lf 3293453)) (node (node (lf 647185) (lf 1080992562758418538) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 131948912345184) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 7674737344151785357360) (lf 53331750395977) (lf 53331750395977)) (lf 3522875)) (node (node (lf 10537312389) (lf 864783494143279144) (lf 10537312389) (lf 10537312389)) (node (lf 3691307031) (lf 8191237149027105013768) (lf 3691307031) (lf 3691307031)) (lf 14967070927) (lf 3424615)) (node (node (lf 4228112411) (lf 12885721152) (lf 4228112411) (lf 4228112411)) (node (lf 4362592289) (lf 6051252713483388846100) (lf 4362592289) (lf 4362592289)) (lf 1925327) (lf 94567060373548))) (node (node (node (lf 73735) (lf 981896874993221643) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 1053954470104891464) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 7674728328156437577760) (lf 1679437) (lf 1679437)) (lf 3326231)) (node (node (lf 1695883) (lf 10469572636) (lf 1695883) (lf 1695883)) (node (lf 1433767) (lf 909818392046288934) (lf 1433767) (lf 1433767)) (lf 6107603027) (lf 3293511)) (node (node (lf 1237129) (lf 1080956277062549544) (lf 1237129) (lf 1237129)) (node (lf 20938407976) (lf 7305577262904345001996) (lf 20938407976) (lf 20938407976)) (lf 1603345245797105732) (lf 3473779)) (node (node (lf 53330676293661) (lf 126457528238156) (lf 53330676293661) (lf 53330676293661)) (node (lf 97322144410151951708749891) (lf 7674755343157132083220) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16174948529) (lf 12886007872)))) (node (node (node (node (lf 155659) (lf 15704580202) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 15704342624) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 7305793441184017317910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1007677)) (node (node (lf 352267) (lf 128652189450324) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 131948912312392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 7453250308979743342630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3309861)) (node (node (lf 10805715085) (lf 85768618557468) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 8191029983444245594120) (lf 132503030833321) (lf 132503030833321)) (lf 12765696389844703002698) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 94564443029548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362575931) (lf 7305631306099873546252) (lf 4362575931) (lf 4362575931)) (lf 1892521) (lf 10470121500))) (node (node (node (lf 1204363) (lf 105562176667712) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 918834386253217846) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 7453232287984164061210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3482023)) (node (node (lf 112711552868493) (lf 1080983766665396314) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316686594672459788) (lf 128649974693972) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972619) (lf 7453277332776530870314) (lf 14966972619) (lf 14966972619)) (lf 3211569)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (node (lf 3959840803) (lf 7674593206973476683784) (lf 3959840803) (lf 3959840803)) (lf 999919527894007962) (lf 3473761)) (node (node (lf 121506572181645) (lf 12482936890) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372703) (lf 7453367388276404027404) (lf 106115691372703) (lf 106115691372703)) (lf 15906726093) (lf 92368037134376))) (node (node (node (lf 4630683653) (lf 6443040779) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 981890277923422272) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 7453223284083444187168) (lf 1663051) (lf 1663051)) (lf 3260687)) (node (node (lf 385031) (lf 7084306414808068325404) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 909801899774525448) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 7453376422963449479230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277119)) (node (node (lf 10256632915856606773254) (lf 92364748685352) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161703) (lf 7674755336560062316552) (lf 65425170161703) (lf 65425170161703)) (lf 193520556818512) (lf 3441003)) (node (node (lf 10805829787) (lf 13690830920) (lf 10805829787) (lf 10805829787)) (node (lf 35738221944865) (lf 7453205263087864905748) (lf 35738221944865) (lf 35738221944865)) (lf 1080992568866095278) (lf 94564442800139))) (node (node (node (lf 1122439) (lf 112159514984524) (lf 1122439) (lf 1122439)) (node (lf 11879653541) (lf 6711574600) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 8191264183819008819232) (lf 44535388872717) (lf 44535388872717)) (lf 3277083)) (node (node (lf 1433759) (lf 10469802012) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 909831586185822270) (lf 35737416622121) (lf 35737416622121)) (lf 14698569923) (lf 3490121)) (node (node (lf 1319049) (lf 105564659515436) (lf 1319049) (lf 1319049)) (node (lf 33539064422427) (lf 5682272791614206427148) (lf 33539064422427) (lf 33539064422427)) (lf 1892455) (lf 3449251)) (node (node (lf 10805829789) (lf 14630469716) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 7674539171474529533974) (lf 15235326147) (lf 15235326147)) (lf 1007699) (lf 589835)))) (node (node (node (node (lf 548883) (lf 16107044875) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 16107044964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13222035588) (lf 7674737329858134196246) (lf 13222035588) (lf 13222035588)) (lf 1827007)) (node (node (lf 1400971) (lf 9060483158) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1053968763756265544) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7453277330577507614758) (lf 1695823) (lf 1695823)) (lf 3260711)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 7453205256490795139080) (lf 106114751733905) (lf 106114751733905)) (lf 122610379350219) (lf 3391835)) (node (node (lf 18143888236557) (lf 1080958476085690412) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575901) (lf 7453223273088327909388) (lf 4362575901) (lf 4362575901)) (lf 58830516477995) (lf 85771235885084))) (node (node (node (lf 1597587) (lf 105562176782400) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 981886979388538938) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263053914246) (lf 7010528444612839030810) (lf 113263053914246) (lf 113263053914246)) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 128651921014880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 6711672916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 7453376411968333201450) (lf 1827023) (lf 1827023)) (lf 3211577)) (node (node (lf 14161207443) (lf 819747496929968168) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 7305703361494888349704) (lf 12282388627) (lf 12282388627)) (lf 121510666272924) (lf 3375461)) (node (node (lf 990878240020267148) (lf 128655343566906) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325111) (lf 6272568606372032331796) (lf 12819325111) (lf 12819325111)) (lf 15906480301) (lf 1035920282332479528))) (node (node (node (lf 11074084997) (lf 126452897726536) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 1080969471201968192) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233316286277107722) (lf 7305676353091263610912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3195157)) (node (node (lf 81605370723245044590002182) (lf 756690506016423964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 909804098395127820) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 7674755369545411149892) (lf 132505178579089) (lf 132505178579089)) (lf 3522881)) (node (node (lf 12282159251) (lf 1035920280117641256) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 5682263784414951669772) (lf 105015642742935) (lf 105015642742935)) (lf 1859683) (lf 3375473)) (node (node (lf 10671579287) (lf 786504) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 7453250299084138692628) (lf 106115624206496) (lf 106115624206496)) (lf 202317723467824) (lf 1080958477629521964))) (node (node (node (lf 1122313) (lf 1080976070084001868) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 119852807929928) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 7231889378995314442276) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3473693)) (node (node (lf 1187857) (lf 819740898920677404) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 909835984634986566) (lf 62126769446957) (lf 62126769446957)) (lf 1531287650685304900) (lf 3342667)) (node (node (lf 32437539397651) (lf 11543429164) (lf 32437539397651) (lf 32437539397651)) (node (lf 94905178124558541550665770) (lf 7674521151578461880332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1612353544697692198) (lf 3391869)) (node (node (lf 106113677893777) (lf 15704342612) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 8191075027137100775446) (lf 14161633475) (lf 14161633475)) (lf 1859795) (lf 1106004)))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 100061195862070) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47833655337027) (lf 6125039693076896153626) (lf 47833655337027) (lf 47833655337027)) (lf 3195139)) (node (node (lf 42334217674757) (lf 126452897726550) (lf 42334217674757) (lf 42334217674757)) (node (lf 33538124898341) (lf 1080976068271833164) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 7305793449980110340134) (lf 5302214727) (lf 5302214727)) (lf 3195179)) (node (node (lf 14027202705) (lf 112161460944936) (lf 14027202705) (lf 14027202705)) (node (lf 7084346957107568115856) (lf 7231862342004387381256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 122610245066955) (lf 3539291)) (node (node (lf 18143888187405) (lf 119858981978166) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 8191102043237306908684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906726091) (lf 11275427880))) (node (node (node (lf 872488965) (lf 112159514787912) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 1053944574500208698) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 7453277323980437848090) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3178765)) (node (node (lf 7527046286980775231620) (lf 126452897726564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 6711672918) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 7305793455477668479024) (lf 62127843434573) (lf 62127843434573)) (lf 3359035)) (node (node (lf 1243008891726479364) (lf 864783492264230952) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1499191) (lf 7674701293364533772296) (lf 1499191) (lf 1499191)) (lf 53332690001999) (lf 3506533)) (node (node (lf 2214846487) (lf 12885590080) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 7231817312605183361044) (lf 12819292319) (lf 12819292319)) (lf 1974503) (lf 11543863340))) (node (node (node (lf 13221601413) (lf 131948912115723) (lf 13221601413) (lf 13221601413)) (node (lf 3288670217) (lf 8634112159970596012096) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 7453277327278972731424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211543)) (node (node (lf 1433745) (lf 774704902646890524) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 909811795379175450) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 8191291226307494019142) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162439)) (node (node (lf 10134659209) (lf 92365419872296) (lf 10134659209) (lf 10134659209)) (node (lf 104465886920854) (lf 6272559594774731063308) (lf 104465886920854) (lf 104465886920854)) (lf 6913024067) (lf 3482023)) (node (node (lf 14966579351) (lf 16107044936) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 7453367392674450538516) (lf 1597507) (lf 1597507)) (lf 16174948529) (lf 12214951990))) (node (node (node (lf 9740205152082650513412) (lf 119852807913483) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90067113590792198824411146) (lf 128649974693960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 7453340379872779288612) (lf 130305886871693) (lf 130305886871693)) (lf 3211553)) (node (node (lf 5435957261) (lf 85768618442780) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 7231790284410349322248) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 52232641470535) (lf 3490125)) (node (node (lf 85232590831888008332066826) (lf 126455380754476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 6272586616372495335436) (lf 105015911276715) (lf 105015911276715)) (lf 15504007335) (lf 3506557)) (node (node (lf 2617548835) (lf 15435874390) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 7674593214670058078230) (lf 55530236715075) (lf 55530236715075)) (lf 958565) (lf 704523))))) (node (node (node (node (node (lf 155653) (lf 1138788) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 131956025983066) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8191147084731138834454) (lf 55531042054213) (lf 55531042054213)) (lf 1007723)) (node (node (lf 1138699) (lf 9328951380) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 6711672904) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 7674737337554715590692) (lf 130305886822541) (lf 130305886822541)) (lf 3178789)) (node (node (lf 5436088337) (lf 918820092602056732) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 7305586267904576503816) (lf 132504104607919) (lf 132504104607919)) (lf 52232909905995) (lf 3391829)) (node (node (lf 120409073885339) (lf 864785692092792876) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155389082) (lf 6051252709085342334988) (lf 104466155389082) (lf 104466155389082)) (lf 15503777959) (lf 774704907143184412))) (node (node (node (lf 1204359) (lf 918839882200645643) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 1035927976699035702) (lf 94569074278532) (lf 94569074278532)) (node (lf 47834057990211) (lf 7674566195271317061658) (lf 47834057990211) (lf 47834057990211)) (lf 3293443)) (node (node (lf 81000834017453136196747268) (lf 119856096346202) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068316686594672508964) (lf 6443155540) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966989007) (lf 7674755353052736733222) (lf 14966989007) (lf 14966989007)) (lf 3457325)) (node (node (lf 1812127763) (lf 11275108392) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 7231871349203642138632) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 999920078253867162) (lf 3375457)) (node (node (lf 121506572230797) (lf 131953610063926) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732412989545260630046) (lf 7453277316283856453644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 129207851638955) (lf 918826692289069096))) (node (node (node (lf 2483134469) (lf 119852807815179) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1035930175722520634) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142154308) (lf 7674755346455666966554) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3162383)) (node (node (lf 253963) (lf 92369446043676) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1080990361923141732) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 7674755358550294872112) (lf 62127843418185) (lf 62127843418185)) (lf 3162431)) (node (node (lf 85771907383428) (lf 8486367057400671240232) (lf 85771907383428) (lf 85771907383428)) (node (lf 7986405415) (lf 7453376393276635529224) (lf 7986405415) (lf 7986405415)) (lf 14967070879) (lf 3457383)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 6125039689778361270292) (lf 35738356162593) (lf 35738356162593)) (lf 1925295) (lf 94567328809004))) (node (node (node (lf 188423) (lf 981896878281670732) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 5772050504) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 7453376406470775062560) (lf 44535388921925) (lf 44535388921925)) (lf 3162395)) (node (node (lf 1302663) (lf 112160655638556) (lf 1302663) (lf 1302663)) (node (lf 1564847) (lf 909818392448942118) (lf 1564847) (lf 1564847)) (lf 5704933443) (lf 3342663)) (node (node (lf 10805747849) (lf 1035920280117837864) (lf 10805747849) (lf 10805747849)) (node (lf 20938489896) (lf 7453151215494289850380) (lf 20938489896) (lf 20938489896)) (lf 1603345245797105700) (lf 3506547)) (node (node (lf 10625612834976808796176) (lf 128656551526476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 8191264177221939052564) (lf 13356277955) (lf 13356277955)) (lf 974947) (lf 12885426187)))) (node (node (node (node (lf 286731) (lf 15704342539) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 16107044960) (lf 15235080355) (lf 15235080355)) (node (lf 13691822274) (lf 7453367393773962166294) (lf 13691822274) (lf 13691822274)) (lf 208915397509180)) (node (node (lf 614411) (lf 131950455947348) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 126450683117640) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132620) (lf 7674611237864660615206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162407)) (node (node (lf 11879456909) (lf 774711499716657192) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7453178234893030866952) (lf 106114751766673) (lf 106114751766673)) (lf 12765696389844703002650) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 94564711465004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124077) (lf 7453205258689818394636) (lf 4094124077) (lf 4094124077)) (lf 1974441) (lf 85771235688476))) (node (node (node (lf 1335435) (lf 981890277923356683) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1035927976699134006) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 7674593216869081333786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3383707)) (node (node (lf 95118293049477) (lf 9060515936) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 119853479051348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 7453340383171314171946) (lf 1695947) (lf 1695947)) (lf 3244337)) (node (node (lf 14161191059) (lf 7084369471799921393704) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 7453250292487068925960) (lf 3959840787) (lf 3959840787)) (lf 14832853197) (lf 3490145)) (node (node (lf 720662262378037388) (lf 12482953274) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 7674728317161321299980) (lf 12953575607) (lf 12953575607)) (lf 15906726061) (lf 92368305569832))) (node (node (node (lf 4630814725) (lf 9328918600) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 105559827742784) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 7305658338692754096160) (lf 58829979623499) (lf 58829979623499)) (lf 3293455)) (node (node (lf 385055) (lf 756690504137375772) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 666609718516678668) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 7674755366246876266558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3309887)) (node (node (lf 10256777031044682629126) (lf 981877083783888936) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 8191264170624869285896) (lf 105015642841255) (lf 105015642841255)) (lf 193520556818464) (lf 3457387)) (node (node (lf 10805829783) (lf 688200) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 7674566191972782178324) (lf 4362477601) (lf 4362477601)) (lf 1974385) (lf 94567328907308))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 1237127) (lf 1237127)) (node (lf 11342749833) (lf 126450682986568) (lf 11342749833) (lf 11342749833)) (node (lf 1495239061920104516) (lf 6494001601647080685604) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293467)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 909831586588475454) (lf 35737416605737) (lf 35737416605737)) (lf 14698569875) (lf 3162443)) (node (node (lf 87970997764232) (lf 11543314476) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638576115755) (lf 6272568601973985820684) (lf 34638576115755) (lf 34638576115755)) (lf 56631493189671) (lf 3187075)) (node (node (lf 12953329823) (lf 786516) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 8191048005539336503318) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 1138760)))) (node (node (node (node (lf 548899) (lf 100064618414134) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (node (lf 112163408068740) (lf 7674755344256643710998) (lf 112163408068740) (lf 112163408068740)) (lf 1818814)) (node (node (lf 1663115) (lf 9328918614) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1080990361923141704) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8191147093527231856678) (lf 5436465227) (lf 5436465227)) (lf 3309863)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 7674566185375712411656) (lf 132504104607913) (lf 132504104607913)) (lf 122610379350171) (lf 3440987)) (node (node (lf 33537319477275) (lf 12214403126) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094009373) (lf 7231871351402665394188) (lf 4094009373) (lf 4094009373)) (lf 1630370142498865226) (lf 1053928084040663068))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 102261024423994) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 7453250302382673575962) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 128652189450336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 126450683084884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 7674755355251759988778) (lf 1712209) (lf 1712209)) (lf 3227961)) (node (node (lf 12013756563) (lf 819747497869492264) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 7453277314084833198088) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 3391845)) (node (node (lf 990879889489035404) (lf 131953878499386) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325103) (lf 7453160227091591118868) (lf 12819325103) (lf 12819325103)) (lf 1080994218401956012) (lf 1035920282600914984))) (node (node (node (lf 13221568645) (lf 128652189450312) (lf 13221568645) (lf 13221568645)) (node (lf 3288670245) (lf 1080969471202066496) (lf 3288670245) (lf 3288670245)) (node (lf 99740291233317385788735498) (lf 7453250305681208459296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227925)) (node (node (lf 1187979) (lf 8486258964412544385052) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 909804098797781004) (lf 11879702695) (lf 11879702695)) (node (lf 131955422773452) (lf 8191291225207982391364) (lf 131955422773452) (lf 131955422773452)) (lf 3547567)) (node (node (lf 12282224791) (lf 1053934678895558696) (lf 12282224791) (lf 12282224791)) (node (lf 104465887019174) (lf 5903624713299868942348) (lf 104465887019174) (lf 104465887019174)) (lf 6913040483) (lf 3408241)) (node (node (lf 12819095707) (lf 819272) (lf 12819095707) (lf 12819095707)) (node (lf 12953567408) (lf 7453277320681902964756) (lf 12953567408) (lf 12953567408)) (lf 1974509) (lf 1080958477897957420))) (node (node (node (lf 9740061023700435124228) (lf 9060401236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438613270563) (lf 6443155528) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724082885) (lf 7453250307880231714852) (lf 114912724082885) (lf 114912724082885)) (lf 3490077)) (node (node (lf 1140957193) (lf 7527091322972686172188) (lf 1140957193) (lf 1140957193)) (node (lf 35737416572945) (lf 936857582399258694) (lf 35737416572945) (lf 35737416572945)) (lf 1531287650685304852) (lf 3375437)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 8191029985643268849676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13208400238163494748198) (lf 3416479)) (node (node (lf 12953329809) (lf 16107044948) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 7453223278585886048278) (lf 15235375299) (lf 15235375299)) (lf 1859763) (lf 688139)))) (node (node (node (node (lf 1204357) (lf 100064618610742) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 100061330079798) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56629748359235) (lf 6272613645666841002010) (lf 56629748359235) (lf 56629748359235)) (lf 3219847)) (node (node (lf 42334217805837) (lf 126453166162006) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 112156897624140) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 7453367402570055188518) (lf 6375989323) (lf 6375989323)) (lf 3244331)) (node (node (lf 7674638256168252833928) (lf 11274977320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855301943827497320616) (lf 7305649318299359805448) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 122610245066907) (lf 3162463)) (node (node (lf 33537319477269) (lf 12214599734) (lf 33537319477269) (lf 33537319477269)) (node (lf 11732417495893935570990) (lf 7231889365801174908940) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15906726059) (lf 819747500218302504))) (node (node (node (lf 1409359877) (lf 9060384840) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 918836584202731578) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 7453340374375221149722) (lf 44535120453701) (lf 44535120453701)) (lf 3195149)) (node (node (lf 139275) (lf 131950455947364) (lf 139275) (lf 139275)) (node (lf 1062946280693907620) (lf 131948912345174) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412361) (lf 7453367408067613327408) (lf 53331750412361) (lf 53331750412361)) (lf 3440955)) (node (node (lf 10182981046450943836164) (lf 7527136365566029725736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405351) (lf 7305793433487435923464) (lf 3691405351) (lf 3691405351)) (lf 53332690001951) (lf 3539301)) (node (node (lf 4228128799) (lf 12885606464) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 7305604288900155785236) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1974479) (lf 94567060275244))) (node (node (node (lf 11074183301) (lf 131950724382792) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 112155958018120) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 7453340377673756033056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3227927)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 909815093511405600) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773392) (lf 8191291228506517274698) (lf 131955422773392) (lf 131955422773392)) (lf 3211591)) (node (node (lf 1237141) (lf 92365688307752) (lf 1237141) (lf 1237141)) (node (lf 855784546461073558) (lf 6493920523659648335884) (lf 855784546461073558) (lf 855784546461073558)) (lf 15504007363) (lf 3506545)) (node (node (lf 14966841503) (lf 13690896460) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 7674728321559367811092) (lf 4765294659) (lf 4765294659)) (lf 16175177937) (lf 12483354682))) (node (node (node (lf 9740205152083120300038) (lf 119856096297044) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 131948912230472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 7305793448880598712356) (lf 114912724033677) (lf 114912724033677)) (lf 3244321)) (node (node (lf 2214731785) (lf 1053928081825792028) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 7305577260705321746440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 65427317907527) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 128654404042796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 7231817308207136849932) (lf 105015911276699) (lf 105015911276699)) (lf 1892551) (lf 3539325)) (node (node (lf 2885984291) (lf 15704342614) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 7453250300183650320406) (lf 46734412128323) (lf 46734412128323)) (lf 958549) (lf 14630469643))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 819296) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7453340372176197894166) (lf 55531042086981) (lf 55531042086981)) (lf 1007707)) (node (node (lf 106507) (lf 126452897726548) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 126450683084872) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 7674755351953225105444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195173)) (node (node (lf 5436219409) (lf 8486421093999130017820) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766697) (lf 7453160220494521352200) (lf 106114751766697) (lf 106114751766697)) (lf 52232909840411) (lf 3424597)) (node (node (lf 120409073868947) (lf 864785692227010604) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 6125039685380314759180) (lf 102816283967642) (lf 102816283967642)) (lf 1974503) (lf 10470088732))) (node (node (node (lf 1335431) (lf 105562176651328) (lf 1335431) (lf 1335431)) (node (lf 94569275629700) (lf 1053942375476953142) (lf 94569275629700) (lf 94569275629700)) (node (lf 56630151012419) (lf 7453223280784909303834) (lf 56630151012419) (lf 56630151012419)) (lf 3318163)) (node (node (lf 95118293082253) (lf 1053962166686400523) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068316686594672508940) (lf 6711590996) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712335) (lf 8191264187117543702566) (lf 1712335) (lf 1712335)) (lf 3522861)) (node (node (lf 5570256915) (lf 126455112319016) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 7305658325498614562824) (lf 1466419) (lf 1466419)) (lf 999920078253801626) (lf 3408225)) (node (node (lf 88521223348365) (lf 105565599039546) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 7674638245168773726220) (lf 106115691405495) (lf 106115691405495)) (lf 1062978719843958954) (lf 92368037117992))) (node (node (node (lf 4630618117) (lf 119856096297032) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 1053944574500438074) (lf 1384489) (lf 1384489)) (node (lf 1477220814650114056) (lf 8191264180520473935898) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3211535)) (node (node (lf 385035) (lf 6715371533333206204444) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 882780302010253320) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 8191264192615101841456) (lf 62128917192781) (lf 62128917192781)) (lf 3211583)) (node (node (lf 1237015) (lf 918826688061177896) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 7674737322161552801800) (lf 34638307680295) (lf 34638307680295)) (lf 122610177917086) (lf 3359083)) (node (node (lf 4228112407) (lf 128655746220096) (lf 4228112407) (lf 4228112407)) (node (lf 4362575921) (lf 7231844334202947633172) (lf 4362575921) (lf 4362575921)) (lf 1892559) (lf 94567328825388))) (node (node (node (lf 319495) (lf 112156629106699) (lf 319495) (lf 319495)) (node (lf 11342766217) (lf 119852807913544) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921869) (lf 7674737335355692335136) (lf 44535388921869) (lf 44535388921869)) (lf 3195163)) (node (node (lf 1433735) (lf 10469670940) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 909820591069544490) (lf 1450033) (lf 1450033)) (lf 6107619411) (lf 3408201)) (node (node (lf 1319061) (lf 100067101294636) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 7674512144379207122956) (lf 1531963) (lf 1531963)) (lf 13134604253569890156580) (lf 3539315)) (node (node (lf 10625756950164884652048) (lf 131955086458956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 6272586621870053474326) (lf 13624713411) (lf 13624713411)) (lf 974931) (lf 589831)))) (node (node (node (node (lf 548875) (lf 15704612970) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 15435874404) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 7674728322658879438870) (lf 112163408068740) (lf 112163408068740)) (lf 1941725)) (node (node (lf 1155211) (lf 119852807929867) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 128649974808648) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 8191120071929467584550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211559)) (node (node (lf 14026940557) (lf 774711500521963560) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 7231844327605877866504) (lf 132504104607917) (lf 132504104607917)) (lf 12765696388194831515674) (lf 3490135)) (node (node (lf 1286173) (lf 1035922479140896812) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7674566187574735667212) (lf 4094124061) (lf 4094124061)) (lf 16108011688) (lf 85771235786780))) (node (node (node (lf 1597579) (lf 105562176749632) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 102260219117626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 8191102050933888303130) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3178761)) (node (node (lf 112711552835717) (lf 9328951392) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1035947767908483156) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 7453367404769078444074) (lf 14966972615) (lf 14966972615)) (lf 3260721)) (node (node (lf 10403111059) (lf 819747495990444072) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 7674611221371986198536) (lf 12550856883) (lf 12550856883)) (lf 14832853149) (lf 3514795)) (node (node (lf 990879889489084564) (lf 12483067962) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575599) (lf 7453376395475658784780) (lf 12953575599) (lf 12953575599)) (lf 16175177933) (lf 92368037216296))) (node (node (node (lf 9463472261) (lf 9060515912) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 1035933474257174592) (lf 3288670247) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 7453232291282698944544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326223)) (node (node (lf 647199) (lf 7527028272577902870556) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 666609718919331852) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 7674737355146901635140) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 92365419773992) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 8191291192222633558024) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457250336) (lf 3506539)) (node (node (lf 12819112095) (lf 704584) (lf 12819112095) (lf 12819112095)) (node (lf 11806208975238779502624) (lf 7453223277486374420500) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 24696987728) (lf 94567328940076))) (node (node (node (lf 1368199) (lf 1053954472319729740) (lf 1368199) (lf 1368199)) (node (lf 11879653513) (lf 128649974677576) (lf 11879653513) (lf 11879653513)) (node (lf 1495239061920104460) (lf 7453232293481722200100) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3326235)) (node (node (lf 1695919) (lf 128653330300956) (lf 1695919) (lf 1695919)) (node (lf 62125695672361) (lf 891820486613844036) (lf 62125695672361) (lf 62125695672361)) (lf 119860928987282) (lf 3195211)) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 7231799293808627335180) (lf 34638576050203) (lf 34638576050203)) (lf 65427854647335) (lf 3219847)) (node (node (lf 10805813393) (lf 819284) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 6272613643467817746454) (lf 14161600707) (lf 14161600707)) (lf 811059) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834388602028086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691822212) (lf 8191264178321450680342) (lf 13691822212) (lf 13691822212)) (lf 3162371)) (node (node (lf 1155085) (lf 9060515926) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 1080992560946430024) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465223) (lf 7453340380972290916390) (lf 5436465223) (lf 5436465223)) (lf 3326247)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (node (lf 132503030800529) (lf 6125057697579801018376) (lf 132503030800529) (lf 132503030800529)) (lf 121510733439179) (lf 3473755)) (node (node (lf 15944730714125) (lf 12214501430) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 7305658327697637818380) (lf 1564735) (lf 1564735)) (lf 1630370142498865194) (lf 774711504212951080))) (node (node (node (lf 7158066364012550996100) (lf 1053947873035026443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196643) (lf 102261292859450) (lf 96218610196643) (lf 96218610196643)) (node (lf 126457193447558) (lf 7674611231267590848538) (lf 126457193447558) (lf 126457193447558)) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 131950455947360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 131948912345172) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 8191264189316566958122) (lf 44535523156041) (lf 44535523156041)) (lf 3277113)) (node (node (lf 14161240211) (lf 8633895973994342301736) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 7674638242969750470664) (lf 12550824083) (lf 12550824083)) (lf 53332690034775) (lf 3424613)) (node (node (lf 1302559) (lf 12885491776) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 6051225691885624573972) (lf 12819325087) (lf 12819325087)) (lf 1974507) (lf 1080956278606266408))) (node (node (node (lf 10000375941) (lf 131948912115719) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 105559827857472) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 8191120068630932701216) (lf 120410416455883) (lf 120410416455883)) (lf 3293461)) (node (node (lf 1187975) (lf 8633832917002489233436) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 765696606900404250) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 7674755370644922777670) (lf 114912791199888) (lf 114912791199888)) (lf 3457347)) (node (node (lf 819742003734659206) (lf 918826688598081576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465887019158) (lf 6051198665889813790732) (lf 104465887019158) (lf 104465887019158)) (lf 7181475939) (lf 3441009)) (node (node (lf 14966579355) (lf 15435874376) (lf 14966579355) (lf 14966579355)) (node (lf 12953567392) (lf 7453340371076686266388) (lf 12953567392) (lf 12953567392)) (lf 1974481) (lf 12214919222))) (node (node (node (lf 9740205138888510980100) (lf 5772050443) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 6711590984) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 7305703376888051138596) (lf 114912724082829) (lf 114912724082829)) (lf 3522845)) (node (node (lf 2214731789) (lf 837755297430192156) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 5460866824533992112136) (lf 62126769446953) (lf 62126769446953)) (lf 12544308434414017740820) (lf 3440973)) (node (node (lf 32437673615379) (lf 11543511084) (lf 32437673615379) (lf 32437673615379)) (node (lf 94905178124558541550600218) (lf 6051225687487578062860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892579) (lf 3441021)) (node (node (lf 864779649745649808) (lf 786518) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 8191093041535610290198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1728691) (lf 1138772)))) (node (node (node (node (lf 1335429) (lf 100064618643510) (lf 1335429) (lf 1335429)) (node (lf 94569275629730) (lf 981884780365283382) (lf 94569275629730) (lf 94569275629730)) (node (lf 47834058006599) (lf 7231844337501482516506) (lf 47834058006599) (lf 47834058006599)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 128652189450326) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 1080976068271849548) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989319) (lf 7674728331454972461094) (lf 6375989319) (lf 6375989319)) (lf 3260715)) (node (node (lf 1204243) (lf 11274993704) (lf 1204243) (lf 1204243)) (node (lf 8855234388183685070992) (lf 7453223270889304653832) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122610245001371) (lf 3277151)) (node (node (lf 10478020867438799962124) (lf 12214632502) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11732417495893935570974) (lf 7305676342096147333132) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 15772442827) (lf 864783491727163403))) (node (node (node (lf 2483101701) (lf 9328820296) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 102260353433658) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 7453367395972985421850) (lf 40136939708425) (lf 40136939708425)) (lf 3244301)) (node (node (lf 253969) (lf 1053968765702455398) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 1080983764853358682) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434569) (lf 7674728336952530599984) (lf 62127843434569) (lf 62127843434569)) (lf 3473723)) (node (node (lf 1243039678052057092) (lf 864783493069537320) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309031) (lf 7453367386077380771848) (lf 4228309031) (lf 4228309031)) (lf 12913153249393756454942) (lf 3359079)) (node (node (lf 6375612447) (lf 119859653066816) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7453178241490100633620) (lf 1581121) (lf 1581121)) (lf 1974447) (lf 94567328710700))) (node (node (node (lf 13221666949) (lf 112159514853452) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 981896874993221704) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226456714) (lf 7305793446681575456800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3277079)) (node (node (lf 1302667) (lf 102265050841116) (lf 1302667) (lf 1302667)) (node (lf 1433771) (lf 909815093914058784) (lf 1433771) (lf 1433771)) (lf 131955422757008) (lf 3227975)) (node (node (lf 10805764233) (lf 1080956277062533160) (lf 10805764233) (lf 10805764233)) (node (lf 4362526761) (lf 7010429357724455305228) (lf 4362526761) (lf 4362526761)) (lf 15772442787) (lf 3359091)) (node (node (lf 1318945) (lf 13690994764) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 7453376399873705295892) (lf 5033730115) (lf 5033730115)) (lf 16175177905) (lf 12482723851))) (node (node (node (lf 11342520453) (lf 9060483156) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532267570048622602) (lf 119853479051336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 7453367401470543560740) (lf 121510062301325) (lf 121510062301325)) (lf 3277089)) (node (node (lf 3288473609) (lf 1080949679992668188) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 7453151213295266594824) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 52232641372183) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 131952938975276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 7305604284502109274124) (lf 105015911211163) (lf 105015911211163)) (lf 1892519) (lf 3383707)) (node (node (lf 2886000675) (lf 16107044950) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 7674611229068567592982) (lf 55531042021443) (lf 55531042021443)) (lf 7986798679) (lf 1106016))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 15435874400) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 7674701301061115166742) (lf 55531042021381) (lf 55531042021381)) (lf 1007675)) (node (node (lf 221195) (lf 128649974677515) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 128649974775880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 8191264186018032074788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227941)) (node (node (lf 9731940489) (lf 85768618541084) (lf 9731940489) (lf 9731940489)) (node (lf 97318390276241) (lf 7674521149379438624776) (lf 97318390276241) (lf 97318390276241)) (lf 50033349713947) (lf 3473749)) (node (node (lf 6862900449933387776138) (lf 981879282807144492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 7231844329804901122060) (lf 855786745484361882) (lf 855786745484361882)) (lf 16175128745) (lf 10469212171))) (node (node (node (lf 1597575) (lf 105558753935371) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 918834385179476022) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 6272640667264605274138) (lf 56630687948871) (lf 56630687948871)) (lf 3416479)) (node (node (lf 112710479126669) (lf 1053962168901124186) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068316684945203691532) (lf 126450683002964) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13893198023) (lf 7305703380186586021930) (lf 13893198023) (lf 13893198023)) (lf 3178801)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 7453232278088559411208) (lf 3959873587) (lf 3959873587)) (lf 990912328639266970) (lf 3440993)) (node (node (lf 121506840682637) (lf 12482838586) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575611) (lf 7453340366678639755276) (lf 12953575611) (lf 12953575611)) (lf 16175177963) (lf 92368305553448))) (node (node (node (lf 2483200005) (lf 9060483144) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 105558888218688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1477224663142137864) (lf 7305649331493499338784) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3244303)) (node (node (lf 647179) (lf 6862945485923151052828) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 909801899371872264) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 7453367415764194721854) (lf 62128917192777) (lf 62128917192777)) (lf 3244351)) (node (node (lf 47832447049751) (lf 92364614467624) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 8191246156226359771144) (lf 34638307581975) (lf 34638307581975)) (lf 53332689952801) (lf 3391851)) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (node (lf 4362575905) (lf 7305631310497920057364) (lf 4362575905) (lf 4362575905)) (lf 1892527) (lf 981879286095626284))) (node (node (node (lf 581639) (lf 112159514951756) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 6443139144) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 7674755349754201849888) (lf 42336231399437) (lf 42336231399437)) (lf 3244315)) (node (node (lf 1695879) (lf 10469687324) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 909820591472197674) (lf 35737416622125) (lf 35737416622125)) (lf 6107586627) (lf 3457353)) (node (node (lf 1220745) (lf 102266124582956) (lf 1220745) (lf 1220745)) (node (lf 34638710399003) (lf 8191020978444014092300) (lf 34638710399003) (lf 34638710399003)) (lf 1603345245796859940) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 704596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 7453178242589612261398) (lf 14161584323) (lf 14161584323)) (lf 1007715) (lf 1105992)))) (node (node (node (node (lf 286739) (lf 16107233392) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 15704342628) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 7453376400973216923670) (lf 112163408068740) (lf 112163408068740)) (lf 1933532)) (node (node (lf 1269899) (lf 119856096297046) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 131948912345160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898083468) (lf 7305703377987562766374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3227943)) (node (node (lf 10805715081) (lf 774711501595705384) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 7305631303900850290696) (lf 132503030833297) (lf 132503030833297)) (lf 122610379350227) (lf 3359067)) (node (node (lf 18143888236565) (lf 1053936877918814252) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575917) (lf 7231862344203410636812) (lf 4362575917) (lf 4362575917)) (lf 1925227) (lf 85771235803164))) (node (node (node (lf 1335443) (lf 105559559241739) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 102260353335354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 6494019610548032061466) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3211529)) (node (node (lf 112711552966797) (lf 126452897726560) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125901) (lf 1053962166686400596) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 7674728333653995716650) (lf 1695943) (lf 1695943)) (lf 3309873)) (node (node (lf 12013723795) (lf 819747496795750440) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 7231916385199915925512) (lf 12282388643) (lf 12282388643)) (lf 14832738461) (lf 3539297)) (node (node (lf 990879889489084556) (lf 126456320278586) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575583) (lf 7674755338759085572108) (lf 12953575583) (lf 12953575583)) (lf 16175177901) (lf 92368037249064))) (node (node (node (lf 10000343173) (lf 9328951368) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1053947873035092032) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 8191102054232423186464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178773)) (node (node (lf 647215) (lf 756690505747988508) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 765688910319009804) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 8191246189211708604484) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 92365688209448) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 5534689831825006821388) (lf 100617327796375) (lf 100617327796375)) (lf 193520556703776) (lf 3285391)) (node (node (lf 14966595743) (lf 14630469704) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 7453232284685629177876) (lf 106115691323553) (lf 106115691323553)) (lf 24696987696) (lf 1035922481624170540))) (node (node (node (lf 1630343) (lf 1080976069815566412) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 131948912214088) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495237412451287052) (lf 8191102056431446442020) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3375389)) (node (node (lf 7600842271574581133446) (lf 131951865233436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605713) (lf 936856482887630916) (lf 35737416605713) (lf 35737416605713)) (lf 46734814781461) (lf 3244363)) (node (node (lf 32437673631771) (lf 11543412780) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 7453160222693544607756) (lf 32439015923739) (lf 32439015923739)) (lf 1612353544697692230) (lf 3375485)) (node (node (lf 12953329821) (lf 15435874388) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 7453205264187376533526) (lf 15235342531) (lf 15235342531)) (lf 111830139851395718072385586) (lf 13691347020)))) (node (node (node (node (lf 1106053) (lf 100064618512438) (lf 1106053) (lf 1106053)) (node (lf 10773096719422698307588) (lf 131957099724906) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 6051252716781923729434) (lf 1630279) (lf 1630279)) (lf 3187075)) (node (node (lf 42334217707533) (lf 9328951382) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 112156629172300) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 7674701309857208188966) (lf 6376005711) (lf 6376005711)) (lf 3162411)) (node (node (lf 14027071633) (lf 11274879016) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607889) (lf 6493992579054663139336) (lf 132504104607889) (lf 132504104607889)) (lf 121510733373595) (lf 3490139)) (node (node (lf 33537051025429) (lf 12214517814) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148511) (lf 7453232280287582666764) (lf 34638576148511) (lf 34638576148511)) (lf 13355992207350703931434) (lf 11274616843))) (node (node (node (lf 1089541) (lf 1080969472745799744) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 1035930175722291258) (lf 100616656707747) (lf 100616656707747)) (node (lf 126457663250566) (lf 8191120065332397817882) (lf 126457663250566) (lf 126457663250566)) (lf 3326217)) (node (node (lf 7527046286980976582794) (lf 131948912312331) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1080990361923141716) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 7453340386469849055280) (lf 53331750412365) (lf 53331750412365)) (lf 3309881)) (node (node (lf 1220629) (lf 7084387486198430908456) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 7453340364479616499720) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332690034767) (lf 3457381)) (node (node (lf 2214846491) (lf 112163071557696) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 6125012668180596998164) (lf 12819292335) (lf 12819292335)) (lf 16175161551) (lf 11543085067))) (node (node (node (lf 11074117765) (lf 131950455947336) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 1035933474257403968) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 7305703374689027883040) (lf 129207314784459) (lf 129207314784459)) (lf 3162391)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 909811794976522266) (lf 1450159) (lf 1450159)) (node (lf 1080978823360118928) (lf 8191264204709729747014) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227973)) (node (node (lf 10805764245) (lf 918826689671823400) (lf 10805764245) (lf 10805764245)) (node (lf 100617260679318) (lf 6124985642184786214924) (lf 100617260679318) (lf 100617260679318)) (lf 7181492323) (lf 3457393)) (node (node (lf 12819095703) (lf 15704342600) (lf 12819095703) (lf 12819095703)) (node (lf 12953452704) (lf 7305793440084505690132) (lf 12953452704) (lf 12953452704)) (lf 1974449) (lf 12214255627))) (node (node (node (lf 79791760605864921497911300) (lf 9328836692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 126450683002952) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849485) (lf 7453277329477995986980) (lf 121509793849485) (lf 121509793849485)) (lf 3178785)) (node (node (lf 3288473613) (lf 864776895194464284) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 7453115184498247565320) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1531287650685190164) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 11543543852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178115550791936065562) (lf 6125012663782550487052) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15504007367) (lf 3473789)) (node (node (lf 1335331) (lf 819286) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7453232285785140805654) (lf 1613893) (lf 1613893)) (lf 15168323762) (lf 1106006)))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 100062001168438) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630151028807) (lf 7305631313796454940698) (lf 56630151028807) (lf 56630151028807)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 131950455947350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350181) (lf 112156897706060) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448523) (lf 7453376409769309945894) (lf 14027448523) (lf 14027448523)) (lf 3309867)) (node (node (lf 1543675923) (lf 119858042454056) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 7674584199774221926408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410684874907) (lf 3318163)) (node (node (lf 10478020865789331144716) (lf 126456051843126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11732417495893935505438) (lf 7453250294686092181516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15772442795) (lf 92368037019688))) (node (node (node (lf 4630585349) (lf 9060401224) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 981886979388637242) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 7674728324857902694426) (lf 44535120453641) (lf 44535120453641)) (lf 3260685)) (node (node (lf 385041) (lf 1080990363466727526) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 126450683117664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 7453376415266868084784) (lf 62128917192783) (lf 62128917192783)) (lf 3506491)) (node (node (lf 10537312403) (lf 864783493203755048) (lf 10537312403) (lf 10537312403)) (node (lf 4228309015) (lf 7674728314962298044424) (lf 4228309015) (lf 4228309015)) (lf 12913148743045081579550) (lf 3408231)) (node (node (lf 2080595991) (lf 12885688384) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 7674539170375017906196) (lf 4362592305) (lf 4362592305)) (lf 1925351) (lf 918828891312324652))) (node (node (node (lf 13221798021) (lf 112159514869836) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 1035940071326974024) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 7453367399271520305184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293463)) (node (node (lf 1433739) (lf 105563585773596) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 792723702625468452) (lf 12819226791) (lf 12819226791)) (lf 5839167571) (lf 3260743)) (node (node (lf 1319063) (lf 92365419888680) (lf 1319063) (lf 1319063)) (node (lf 171528109342760) (lf 7231790286609372577804) (lf 171528109342760) (lf 171528109342760)) (lf 1053968771877191842) (lf 3424627)) (node (node (lf 35736342732817) (lf 13691027532) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033746499) (lf 7674737328758622568468) (lf 5033746499) (lf 5033746499)) (lf 132507057660081) (lf 12483387450))) (node (node (node (lf 11342585993) (lf 9328918612) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532266470469812234) (lf 1035947767908483144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323533) (lf 7674728330355460833316) (lf 130306155323533) (lf 130306155323533)) (lf 3293473)) (node (node (lf 5435957257) (lf 918820091528314908) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 7674512142180183867400) (lf 97318524526761) (lf 97318524526761)) (lf 12618104422856248672326) (lf 3342673)) (node (node (lf 102815008792731) (lf 819749695013699628) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454634) (lf 7453178237092054122508) (lf 104466155454634) (lf 104466155454634)) (lf 15503777959) (lf 9060286475)) (node (node (lf 11208532131) (lf 14630551642) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 8191120063133374562326) (lf 46734412161093) (lf 46734412161093)) (lf 7986798647) (lf 1106020))))))
set_option maxRecDepth 524288 in
private def p27225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x395e0ff821e9cab1784088826105a60f541904dbd9b7a0a02145c0910515141e2838cea9ca7041424b80d08c9319240684df780ca37da728c119094203ba727c1191c9b128c0774e4b848a02026b9c26d0101191e03080d100c2190c323876b0ece18b432d8d7300e5392636c862c8db735ac36d4d1d80c23472723cdd903cd01ee030807a9c8b01841288073000a08aa6c4cd8901a1390e1658d4a9c83151c0f34e3f823238f2376c76d0dd938f604882d101dd1176049845c9c77094403080d10c861dac3168077000a089271cc30f01dd38de0308e369b1703446c5814a8dbb034432186470ed61d9c31686dd1c6f01d4003842888bf024c22f4e3580da0b4c0774e2d8382021c7164e33867a352a718c00500e538be1a38d589c5b048c1a38db29c570a4410f4e298502003c0bb4e278072028268ec24f05fa34746a54e23892601841ef8e229c4b0184711c43f0855387e70f80d09c431bec2654e1f8c8e36d403b4dcb80c200f40fd8dcb0501193632680d09c3b151c29e4e1b80c2052a70ccdb50df9385e1e0839e9c2b0a4c17b4e138c860342708c4fb1c1f13e46754225844a08b2706c0fd1ab1382e2f083209c130184125803d00e5381e1b683989c0b36d43554d459a8a01ea701c0fb049e0b1c6ac4e0187860bf26ffc547099d37f61de83209ab301846cc871f0d2608ac00780051ab1366603086350cbe36626c2cd851a9536266c482308d931d3c3644dfb8562178418e4df9877a0a4418c4df7824606fc044836d068e05dc6f08df59b1a199a6b3c01501a2359c30c4df38e3e1a7a6f8c0ed09b537a60e080871bd11b5e3b386d69bdf08846f6c20105791b8e36686e29bd7175c1904de9873205dc365871f0cd5379e100821a8c8b19140684d6986da03446b481769bcb36dc0f14de380c203cc04e80751b6a18f26f0c123029109e61b682789bbf139429a850a8ee701b43b94ddd811209e26edc06101f606e40f181491bb3363433d4dd78e9e1a726eac27b1ba702746e8c69f0e3e19026e7c10b05620c626e6c08d02160ac46d44dcb8d3e005438f86229a830b4c11e477385a63502388c7730e2137266c6869a9b8f192c06847038ee61c0a68dc6971a360bda6e2c1091b011ae61b9862b8c561ae26e1c4a501dd370608386249a87035c06e8d429b7f09ec6dec0d11ace1a626ddc76b0d2d36e63b3868e9b6f19ec6dac7670c6135be032824f1add36ce03180d11b16053a6d8c77d0d7136be3b6863a9a8f351c17c4ceb8bde182c675875c9aa317bc6a887309b5b343c2b147758eea182a6d5c10d1b53015c0584da7811201940fe8d9d04f61a346d2c76d0d3136266c4868e9b4701946ce4d83836e0644068809f0c861dac31c4625811a013405846178d161a4c30b86250c5a1b846c14da18c8e03426c1cd8300ed367e3b386dc9b3b07f41164d859b0a1a426cdc3df09fa10ba6c3c0631b0d187e03180fd04b2034432186470c2e187c316865b1b3301cc00181489b2f014467f4d95813a0bdc31d8d938eda1aa26c8c093093e03ba6c7cd8b01a1361e6c380d09b1b1d9c32d4d8b8cb636263b386469b0f19246c2cd1302911abe31286ae9b07001c2154d81811a06946a14d7f8ed6195a30dc0630c3535f6031803d01f635ee0398d4581a235143164d798e9e19a26bbc1ef07ad35d61de81e29ae7091411e8339029135566aa868a9ae306fc0a44d6f807601ca6b6c76b0d1535ae3b686648db31dac36c4d698cca359e3b686449acb19dc0f24d6381120b141e581011ab93586032824d079608ac0f1868b0ed619da6afc4911abb078c0688d450ced186e09180d10c86191432386170c36187c33b86650cb607940bc85350295356e32e874f0d2135660a480731aaf195c6aac76b0c59354e3b686509aa31df43ae4d09812634226a7c0630291353631286928e8f1dcc3a342258d260344312864a843b087400e82249a9707f41154d4985ee351e06886a71a8b1dac3214d4380aa02c26a0c1ff04791d5e2e786298c521d5a67cc05319f1062e047818a8417082410585f69a4f14bc693470b8e1618ae315876f8ede182a69fc7710a9134f62fe842109fd34ee2a587718e4a189e31387710c151c9e2a585fb09be1c9c38284f29a7314ac307475f8ebe17ba382c7690e0934de380870f8efa1c3a69ac50b0bde1c4c3b4875e9a6713fc698c7011a5f1df43854d2d87020e0c199828886070c5c18180ee9a5700bc018855e9a53083c16e82889a4f07c405381ae9a4b0b6c14344dd8b5214ac22b848489a7134c06d84dc9a4717ec26f84f09a43080c10083849a3f0e041c2809104020b6c1444d1d8d16346e3b586a69a3312b40ec85449a2f1dac3614d158dbe344e3a7865c886710cc2bbc5770bed344607080e70069343e30587350ed21dd2686c203040a17da685c06f094e10c2684c4a908bd341e25880ee8e371dac38d4d058b62183a681c4a309b53406034811104ce020267fc06904d6020267ec06f07c610ca67dc4a109b533e60348113010133de03484a1086533d6250843099e716c4678c52f0c1d33be2848ced8c161c3c675c77d0edd166e2cd828b85ba0a2a674c207050d1cce3b987328d471814151860b0d461d643bb4ce78b063382672c1350311338e17885d099c3081c16c824299bf181429a84e50a11337626084210885) (q (ReplayFast.packedGroup 6 0x9ec2ac85ff06760a44149829518f2015c058818d097304ec2718cea873f17fc67540d188461aa41cf8e870592034425c8c2916162dfc6198c21049e021414b81fd04f6197470644b9838212e4032863116562e7c62980fd049e00e41e181910c7737940394631810e0b241b681fd050218c41278e288c630b245888e7715ed12e604382c919122c9c6268b9706da03f40c88039052e196a068ce7918662e7c0ab8bd1032a3224595824f01fa01940e0808700760b246b7862d0c5e18c43b5876d0ece190c31d86ab01a2027c25c8e7105f912e623084910b9612e473d8cb29cf3055c16480891cf22ef46148b0b16fe07f414b827b0d361d9c3188dd29cf302240ab82c903820db474481fd05021a6c3b38e789d172bf40ca8af69d1302245cb8bcf052e04840ca827d0cd205da1cfc6a9073e3a1e61c8c910d1f32a4043836d059e07f4347492b810e04840c78176873f1aa4211839f1866322459581c11256314c1e18e011d07056c5e84e7f88f6135a700c0fd031e37946b7492b991203f40e082c902ae39c45e8833d1ade1b0e316876b0d860e8234cc5a90c1d0e7e354842312560e7c34c8b0b184236ac0ad8bbc8d3307f404482c906da1a3e140869b0ece1a3a1cfcb271852313412c82c901fa07041b683c300c2022434c8281000a01cc316876b0d860e7a34cc3c305921a643b68e7e9b570f0c0dd824f01fa07f40328089059202346b7862d0c621dac3b386430d2e19ec35580d104f6079c0f18e0105220a4c25f818d184a36ac6214e7f8d8a0e7a703c18f1b2524ae04482c90d52108c49581fd02ae39e43b3869b05020db45858bbd1ba635547034e7985921a3e3478e0780ca0cf47358d4a9ba703f46b7492b8212022416486a908462c9c614806101fa07041b68157179e096401d812100e618b43b586630d2e05dc0c68da88d53108c3548c39192232a4167808703fa0db414086990eda1b140e0815d067a39a470346a98846374c354815d125539960ac81aa9257314c1e181011866070416483d1067a0934495815917a2063c6b081f91c6709ac63946a9859202240fe815d1cca38cc5bf8c21052e09ec34c876d0d5209347064e7781ee0a5c0c8869e9cdb39b40c8818f16c539b65c5819517911a7e044836d05021a7c38f86411bae000c04e4e0d85923832732c1fd00ca0b247198c21037604041e1833d1cfd394e34787671b0138ce0fe808900ca0b241b682810d361d9c347833d1ca538a634d87670d1e01941648e329c1b04041e182f69bb30cf473c4dd7811207041b68dd702ed374e1648c89185202240e0836d02ba31340808693172e0a5c0c8827d0d3e1c7c320866b1d0d1a4e1e1810106da070416481070d260a44312818d1b2719940f14d858a8e3292332c0890cfa19e43a7876d0d3a1994714469385920db408083c30382022413e86990eda19e40ac81e3031e2f3a32ecd930d31196e6e9827c884738342118c95196e32ac6028c3b024606fc1638065068209346c24423884630e46488ca91802021c1b682cf03fa0a0434d87670cb63782211ce6d1d0639946198bfb173e03dc2118c5307860644325c1c11bc237640f14423821e0d1c32e40a181ee019403481f9048e0a84021822b0d261a2c38f876b0c96188c320865f0d4e034400a80a1029e0be41ec8423097232c467a8cb29ccb0b2404481fd1cee39945f34e87813a000c0bb4e7783fa022403282c9068e3a1c1a381fd01120194164836d1cee0a02743cb7f052e09ec73bce770d353a0e1648c8918522fdc5cb808903820db4091829704fa1a7c38f866b02ee06440ca8c4d02c62f3a736ce311cda30cc7418bfa9d0b16c42424e83868e041c32ecde10cba1d3c34880650592093411581f91b2e31ca740c2f7052209ac10d4e6d859239b45f381c5068e0524740810118413a061a381c503fa0194164814918420f0c73fcd811cef1d9c3478e529b030224083867b0d36078c13d818d052218920a4c1fd01120194083824d1a961a4c347871f0ece197c34d814904f6047c1488d81177939b60fe8089059239961b682810d361d9c34780650592399c729c24d1a9537860e08065068e3782718cc2917ee018c0e08c8906da041c1648e53031a36a4718869a9ca72fdc091806303820db404481770cce38c63b3865b1cce3782706ce0d1cee30ea37dc0330445133672984970a8e190c3b586770df6079c17884cc9c1b38346488c89164e30a45fb8e670cad36a6044808d050209f40fd82911b5231b232bc1c101fa01841b680890592378432b865d0cb61dac3a787670c5a38c434e86c704fa0bac7034e3180c202246cc871f0d3e38c41404e0d9cce0b3c7068b0b18722f9c07e824f1cc938361678065010e0704706836d03fa0a0434d86990ece1db434786c51a9639b47034e0d9c1a32a221cc06f0871383616781c117f62cac1278e0c9cfb36343634dd7850219a66eb86689cf7045c26b46cb8e3e1b2a73cc2cf00ca07047038e6f1a9539ae1268e6a9cef325465b8b37180a0b1c07e824f1ceb06fc739c3411ab139c61df8ca89cdf1a3c3b386c69cdb0efc735c251166539a61df83c118b1399e19e833f17ed39960e28d588de31b343784e638ed6198a730c341049a24aa72fc11f02913976018801b0821020603480809a0301446804e5b839603ba72cc4b11c69) (ReplayFast.packedGroup 6 0x1a4e211865701a20ce43498c3319562cac37d8c5307861d7c6d5cddf1d062fea37dccab03820b1c19c835902ae39c45e886c31ba51a4e32b842301a20ce434986fb166e2ba45758c3b18b61d7c1cf865b8cb6301237dc1fd058e0ce437d824f16222c2c1e1836d1bca0a046d286c48df707f416383391baa1a346d2828106da2c2c6108dab0ebe2ef40ad8be68d2707f416383390d262cdc1278dd50d1a35346d2863504f60a446e28dd317a91a4e19c8e6b03fa0b1c6ea868d1a9a369431a828104f60db41488b0b1b8a374c5de44238cae034419c8693084632dc61c8ca9059a0db40e081fd05021a743648e690731108e349865701a20ce421186fb18a632ac1268101186606dc1e182c7009a05645e8818f1ac2078c0fb81f90cfe31cc3578e808df70b1c0fe86fb187630841e181bb020209347298dd48df7093437d4da782421df237dc1fd058e37543468da5050209ec1b6829118b637040db818d1ac11a4e068815d06b1195e0688339185232546448c9106da0b3432b8b97052e09f434e86c9077e379232bcc29192a070464482cd06da32440688339011a1a4c59380fd0cae2fdc0358dd7189a0f0c1cc8da70d8a2f3c6d28055024e0a0413e81f703f60a4401a86fb18d9375e614865717ee03f40e082cd06da055c5e783bf04b200ec1cc80731b6a1b1a6e5c69d0d920e62349cc29192a32246488e310d260574626464780da191a266c1050999369e0db8e069ac304046b0461b8386186a328c2c50ca11a7e166869e8df7007c37d4d95810a3652112c065044936260328d889b0703d46c1443380de10ca6cdc0fb1c8935f60448dca9a3b0b1c68e461780ce185a6b9c1b91af91df61668dd684f3022413c477b892e37fa3bcc2cf1c591dde24d8d9a8edb02146f1476b8372397a3b4c06f1ae51d9e0378e508ecb06e470d475f8372380a3acc4951c491d3e0428e268e970b2c6d3407780c201da039c06100e501e6030807880eb018403a45978c06165a2cac6030b29164e30185928a13181428445658bf215920bbc08702ed08ae032822a81470214051427f811209fa13dc08904f505e6043817882fb021c0be442b80ce10aa04ec0850139113e045844e8853019c214442f80ce10ba216c067085905ee043817a845f0194117423380ca08ca116c065045908c60328230829f018c0a7414b80c6052a0a6c06302991136045844c88a3022c228409f810a027a3a2c4c508d513d62fd84f489ef17ec27b44f38bf613ca140c0890501114e045845286e3181c1b8450d8c0a1432285c6050a150dde303837686eb181c1ba43738c0e0dca278c5fb09e109f6044827c8acf17e42b345618bf215822b1c5f90ac51d063b4875e8e6b1da43a0472d8ed21cd230ec7670c391ace3b386b28d0f1d9c34346538ece194a375c76b1c2518563b586148da71dac37546d18da61b42360c6d30d811a9636986a48ceb1b4c33a472b8e5a1caa38bc72d0e2d1c36396870c8e131cb438446f98e5a1be2374c72d0dd119ce396867287c31d641f047438eb21d2a39ec7590e851bde3ac86f68dcf1d6437347378eb21cda311c77d0c451c863be87448e3f1df439e46cd8d9a1c8237fc6cd0dfd1ade38f86b68d131c7c344471d8e9e1c7235ac74f0d6919f63a7867c8c331db430c46858eda1a12305c77b0c151d8e3bc860a8ec31ddc30545ef8eca17ba3aec7630bdd1b563b085ee8c471d742f743e18daa0f8200ac6230029188631080148c3b187400a46198c32005230ac615002918ee07d80610c7537961b681c1059a0e626efc061036e03f4127803b031e18ea6eac0651c8535c609180631ae124ae0db892a9a8301b46a04d9d8c0a377a694c0911a5134960488d2499ff017c67f4cf580de33d267dc11319f535be08b8d0288b3024c22c40b9811a02e205ac08d0169339e0368ce6847b01b411e445b8126116a121c06d048508fe036823e848301b4120428f81220a3a143c091050d0a26048828899d30244674428d81220a322cdc0910b35055603581548167023405940b1811a02c205bc08d016d33960478ce48313023c0c44187811e061a21ac06f086910de0378436886301bc2184d0b87d6342a670c1131b2d1a5e0368ce08cbb013408380691c960344614804d020e3244644865d05261aa2331c47f0c1d19760e6804d020e324416280890cba0ef434b818d0cc609f46a5c3651a370b8c1dd46638d361d9c33180470d5333fc6364697839a041c0fa465d820e01a40468c91058a022432e468b85c6370a331c1230ca604e232ec1cd037e018c6a486318922189617180ee81a3108c0688c95196e30ec65582c7010e07f43188c5b020218945d38297049a0f2c3284625996e18c462d8c3b19562bac5748625166e0e7c32dc15b17a9194668d827a873f093c08081b703fa021c16380650242063c700803b1ade0f24316876b0c2a198c3458015125605e46ce8d4b0ab2139c1b7839e8c4b023465b863118b6040461d81b7195607f404382c7020e01340ac8bd50796063c0f1867d0e9e1a7413d82910c4a02d4321c52f035918c665581fd1876021c65b82c702ae2f543188ba701ee0a5c02081951ba918c661d815717aa048465581fd010e32dc163806515d62ba4046810902ba2cdc07e824f007635bc316862f0ed61db430a868b0d2e194400a8d9d1a96))) (q (q (ReplayFast.packedGroup 6 0xb140448e8f1d5e0a5414b8ad115a62d8c090803b1ba618b43178db51ada36ec30a8d530456368c140855906860cec56e8da102de12e256ec56907b212442128adc9d5f07f4162827b0d3636d47574d4b8ad22b7621c8bac95b7352c32e8adb1d1e056c5f7466982ee19a41404adb9a9600546ff8c4900ae2b7456d80fd0cba07f403282c5011203445e481211ba600ec316862f1ada36ec30a8d530456368c13d82810ab217fc148829506de3acc25c46438c8602c2759c18d02de02c4375810d1d63319c24b8ead8c2231a26a5c0150cba352c0684eab9b6a01da70dc4af19f9352e0b28d4b1a9a18d46e98e8f1d59352e7558057039a03f40fe82c504560ce47478eaf0c5a18d46dd86af0502386c6a54eaf9ba63ab60af8bb29d5737fc747815f17e53a8e07e8dd300e600fc5ec42b78d261a6a00ac65d002a03dc15b8b8b15ee3a4e0ae8ea48d87055c5b142b7802a041432e82b71622319c361874b99c23122361ce8f0d862fbc0ac8bc8856f0414078865d0e962d247498057056e0a4405880b5034e198a15bc0d10cba1d2c74981fd058a09ec34d869d1b7235e411583391d1e2c140ab8afd024204145a481cd017a03c415b818d03de352c0bb42b780ae02c405982b70cad3a4e7498d1915f93a4e3618b1c98bf03b41dd474b82c6013408280f10cba1d2c0ae8b3d18be069c30782b708ff11fc05a4c5f82ba2cf402680b3168711f47478e92967b3a3c609474b82ba3a3c5f986c31765005632e81fd058a317c00a8b8b16220a5c13d8df30c823a7c5c58e6d1d362f2200ac1fd00ca0b140448ea315ee0a5c3a5827b0ad21a6c6f98d8d0c823aac0ab8b05037e048c0a58dc7084e12445a1843907b20f8c00a804516793aae57b8e8b1d362bf2368c6d10c153a8e0b18ea29d531a44753c6b506bd3a8e0ae8ea5052e3a8a752ce8f16dd3a8e0fe82c504f637cc3208e8f17662dbc750c041032a027274dc0410139317e32e8c5f1d362c4474fc1591d393a6e0b18d1982ae3a3c5824c5f8cba034474d8b11009a041c7288bc90d8631240fe8121009a041c03282c501120a4415b827b0d3637cc3298e9f1a3202cc0c68139009233fc62f4d198242041c034808d0c62371c0e181bf18d22fbc307852b0902346462f8c6300920f6c30e4e9f83ae3a767478bee9d3719740b48e999d1e3a5e0af8b049d2b07340fa4e938cc6304a748cbb31d1f0d04746cdd51ab635c2716c15d17651aa60c681f48cbb197462686a91d1a38b2386c70d0eb93a36122825318da01441e58101036e0b1473b8b970322078c33c8daf1b4a0a5c740c09d000a09ea73bc1070101375e09181b70c7a18e431f8d8d1cc619f46a7817703c60ce41b283bd0775365638785370a111aa632e8c4d02021aa45938d9500c204040db82c501120f2c7188c6d00ae375c1488e81007e326c73b818d016204346518e7b00f63a2631686330c6a1bac33e86af1d0f079c25f82fc9cef0f2c0308101058a358c0f184910cf619fc35782fd0b9639dc741cdb500f539de02b8e7b1ced3a060308101058a0224039863b0c5a18cc31a818d0dd619f435780b103ce0bf408684bf1945375e162808905ee194435580051bad39fe0db818f007618ea73dc43f193e39e61f184109cef328c0868e7e9ce337cc13d4e6983f600f46f146a98cba313408086a91b2b2e5c0c883cb052e0b140448d95000a194272fc5ab0579374602181fb013a374413d46a9989a0404083804d079638c43544e53852239466e086438c8602d2725c291031a3702718c089052607ec328465d8cba38c2722c09d1c8718f432981389c632e5c14b8165172e2f3c02080f7032a027431e8e138ca6381e0908138996f125c3088ca48cbb03441628089011a042432e8e0704a631b412c8b27196e384a716c259164d381e32e833901a2381c5e786c318da38b408280fd194633845934e2d8672042404682c50112384c593803b00e618b46bf8e299ae2057c5fb43e99c4e183a1f3c3e907ce17da713c057056e120c05a4e25856e183a70dc109077a07bc17b82910161384e19c81cd00d205745fb8063037e35c4689864909220edc0774e07858a37140b18291164e055c07e8bf7037e36646b88df31a2609ec319800500e538060398d571ae1197632e8b2704b2197459380d11bfe3804701c165179d380663680fd024200ec039862f1aa638040c681389c0318d435780570212073416280b105220bdc1de81f49bff03f4162803d052607ec6f1c27b0d36375e6da80728cbb058c5e78dd704a619726ebc163179e1b0c32ecc6d02ba2fdc32e8cb7820a338465146c3858a0a4c347c047048d195e23e860e848f07ec13d82170d0e1a6a068c0d10672195c1238cb7187232a4166836d038207f4140869d0d920e8a211c1951b4d091e211865701a21b0c3478c3319562e7c62981c1078606441ac83d1049a091c59580390c75091e1268b9f18a60f0c6198191048e31cc0ac81ab04d62322123c2c7048e03dc02182a11b291b0e32b824d01a2195c3478c3308460d640ae86c28df7353431a80728d8732ac5cf8b2b1ce20ce401c80f7058e070436180728d1f195c163842301a20ce40fe868f16fe0a5c37d827a8d1f07f4163868f0df71a6c6dc824d04551a4e6dc8dd48d1f0a0413d836d052e2e9a211c65708461a4c65b868f1871) (ReplayFast.packedGroup 6 0x37145e9468b83ae01ac345465d802a324465482cb1872034432e8c591ac6092463b8ce1198636ac08181b7010e01946d08d8d1ba235826d5c4970c2233126b1c0151952324461c8e8f1ac30584600465d802a3244087865d048a092463b80510101197600a8ca9192230e4747815d1801052614d824681ef011c09c40a187ce104200ac65d002a30cc06880a118a603dc0a48b2a9a0f00e40c8863a82930b1c1268101079639d46d540f798a630cc0a48c3318a60404163824d079603dc6e88bfb036e06440f1867b0ca606440ac8bd10082381a658c62b06e105265cf8107011a0b1c12683cb01ee37445fd81d700d206dc080808700ca05645e8818f03c6052433b40f7836e040432f8d7f0d5e19dc17b81e3052206340c88dc1173d028632e8015049a30cc16380a1020a03f46598b2b01ee02e46b8865f1a9a08ac0fc82a199c231ca050c65d002a30cc05082a1173e0934595803900e618bc6a982c71cea2fec0ab8bd10242065409c42a1802a19741638c33049a02845958e7517f601ac06881cd011a042415081c30aba32d2328c3e10da915761718d068973021c032803700aa015c02c807317a231cc656862f024207e46a986850c3204f41fe82188543042404682c7049a39d45fd806b039a021c032815717a2374c31681498c621baa050c015186605245cf82a109720282150c037009e01445e88c73024206541508e44814300540a48b9f0cba09346198087058e05740b18bfb17a2048c1a08d71032a01042ae80a10cb2197c6398daf1a9a02741158625852207dc10d455d8242021c1638341014238ca0a4c0d10cba00541268c33058e03dc0a484b9837e02e20a4c16317a20484046810f010e019425c822b03f231cc2ae8da11b1a05222aeccb119c232ca25cc6911a2605266a780b881ef0d0405cc15d17f5005632e81fd058e02e414b827b0d3636e46da80f7012a022400a824d0ca237541e5834118422f9c0ab8de302ba2c2a00ac65d03fa0b1c05c829704f61a7433e80f7002a06dc0c883cb03c502e632e80b916fe034425c8148897b386426444b9897a06f425c44bd820209341e58e31184a015c0fe80890ca20a443128b0b1ac22ef425e80d901ae0434621855d00e601ec01f843f187a39e46204d6182020b1c032803b1ba618ec31686330c6a0634375867d0d5e02c40f382fd021a12fc6214625849a07f4080808907961944148808d058e019403481071b8206346b18d6109220d045f381d70c49052632e80b9049a2dfc0fe82c7184205246e2829102ae09ec5f38be38d360d04349414981722dfc610865d049a03440a48b0b177a374c3168d6d1baa0d045ecc15f17cd05260a4839f15a7071c25cc6111889052612682c70292058c585815701fa39cc5f34149897203f40a48b0a89732ef408481cd049a023404482c700ca05245858dd30c5a35b43758dd509220d045f3806b0c4905260a4839f82ba2f9a0a4c2c70682052205cc65d01a2005405c824d15a62b4475284b915ee0e7c321c15b16c512e61268ea503ae06dc0ee84b9099b056473644b9849a04041e581dd058e078c33b82e307ae3ad205cc0150cba034425c80b9049e06dc08081fd0112133402a86430796194414884bd01b2035c0868bd90aba01cc03d803f087e056c5eecc0b1cf2303a5ecc15b182512f61e58055049e04041638065016202d40c681a91ac6078c31d84910cf619fc01f8db51b721abc03d8da305fa107c2b484bd0cc6334467e8cd48c87093c747455d8202022416380651d0d13361278dff036e04040fe8089058e01941e58e8f1bbe19445d98bcd052201ac02b84cd021a2f847448bdc899b0f2c04680b1016a06346b1863b17c600fc23d8bd88173040412683cb1c622c7402b81fd0112194414881b7058e01947478b0500d6075c321818d016202e40868461169213342ae4eb79d523752321c08d00ca358c24882e301de18440868b4b092e2d2225cc0150cba034476286431d8e09340268107036e04040fe82c700ca3adc0ac829105262fcc05a83cb1ac636040f184911b7219fc6d186af0ad20bf42e582e309721722763c65d049a3a3c32e4ec5802a19740c68dc10522093475b4ec39b1a37461a08d708c87041c32e824d0c85352e14d8dd0884f07f403280730c5a35fc6b686eb0c2a1d946d1849107b2109c6a54ebd88d2027a32ecc290cba322275cc03b01f606dc04382cb1cfe01cc1de862d1d72036475a4cbf9d7a12540378cbe9d7303fc165806500e618b475a86eb01ca3af2658ceb9092a01bc6584ec1821a06a423e80b29ce30a447384e878c5a18cc31a86eb1d6a19f435783bd1d0d3a8e1de8eb50c592f7607880db00f63a8c21f8bdd1d7f0f8c21844b98b5212e275ec4970c62076c6624ebb89fa053a75cc4970c62076c65a4e218dd638822f7c6c10bdd190e00a865d03fa07740268eb90522190a75bc10103fa3ada75cc1011d6f02241e586509beb14e429b814b1bea05e25f1c49117c2125c5f181db0c492b6e24b855d8c222d2a25cc5a50aba088a00ac65d049a005219dcce11721005632e81fd058a005407e8adb067612e45c54eb583fa35b46dd8eb384560a04757c33906ca0eea6f1c0fd1ba601cc01c8b6286772b6c00a80fd0cba07f4162833b02ae3a9425cc2970072378a19dcadb002a03f432e81fd00ca)) (q (ReplayFast.packedGroup 6 0x46465144b588c2124425a8ca30232135e2f084d684fb00546148c8900862c9c13f8b970c4a18c416a80f3007204541e78c0104fa032c65b862d0c5e398c6d7809d04e205dc0918bf684fb0054644804304fe2e5c13e862497ef055c5fb4d618566183a600c3cf022a30a4593863105aa03cc01c8bcf024209f40658c01196f01cc3a7c2451bd509f66148b27079e045431882d501e600e46a58c6d0e9e09f264ac087196e1baa13ec63101e607341e7811505aa00e4039824506320a4404e863d0c7236346dd827d06ca0eec19c8e28980318b43178e631b5e05dc138809c8e9f18bc6d7809d05222f4a318c191032a380c626462580862c9c13f8b9701e600e46448c29002a3254166836d0c4a352c31f871b18da18e43168245013a027c03a829108c21d3c5e78ca5194618c408c8c4d18020ef418c80ed09a918c60218b2719123254166827f172e03cc3128d4b18da00e4614863f0c5a01d438d82450c72027c04e82910e9e2f3c6528ca308c207040308087002a04546b080ed09220c6432486c90c61358608a84d4994b016c2208e7b19351d3e31f864f0242108c09d81f707fe086c02f8c9a8c4b30a464a81c119120db41668043164e09fc5cb80f30072018404380150322313408a8ca500e601d4122825718da0b5c3128319052209f46d28df30c8a1904248874f08c212d4362c4d5194518966148b97032a2f3c02d8245032231346448c9506da0b3431886c51b4a0a04312827c994b06446268115032a2f3c64a836d059a18b46dd8d17050209f40fd829118da0b5c3188bd384d20c62318c3bd1bca055c733427f80862c9c00a810b04fe091431882d504ae31b46e680571ac118c66148c8917a6313464a863100862c9c07d8dd297a718c413f8245002a042c6448c29194a06940d38bcf1b0a325416a83cf17a60c626c2c1210efa07dc0fd8dab18d918c613f801500862c9c0c68630994b010c593827f002a18c66e6825718d909fe00a810b011a010c5938c29191218c462680fb04fe1c6c64a82d5194a00f401f803b18da326c5e78dcd1b03389c0d4860e994b03ec0db863b00e60ef431686331afe398c33e81e51b022fdc09187651ae205dc0bc853506720d9465281db0775360603581d70d1615746c28ca28e3718fc3168073000600143be463f86da0b347318dbb1b52003c140427f81f606dc085818d031e37345e78c6d00aa07ec01e80b1016601cc14882b50c5a39a46dd871b019e0b3413f8c9502e6183c308847d194a38746514631802a042c0218b27191230a46c0863f192a0b541e78b3318da00f431880bf01fe328c1238de98522178418f4b33879e0b540858dcd00ae0ac45994de38cba0c7a318c0730c5e354c31881a51c0e2f3a31fc63f034a2f3c090877d03ee07ec6368057056209a410d4dab80ae03426d4c36d038205da6c0c0150216010c6448c29031a18fc64a8d7d879e3a52318c03d03f601840398e030c5e1a146a9862d010e048430a8217043204f414883fd0c6118fe5938dcd18da00f408582cd06da36a434d8db500e601e407f8ca30c7e2f3c6e280551d822f4e15a860e8c7f36a434d8687007a07ec09082471afa086414883f90c6302c402c8c9a8087005464481110c6236045cb8c291b5631340db819101ea374c64a82d517a603d412280430536027431f867d1bbf175c6fe81e29ba70b341b683c1180136ae5cb8245022232240b18bcf008206546d58c9505aa0f3c18c83210522384c31e809d01f217646514dab832a0484166836d0382108c0bb81f703f619ac6368df300a238ac13e4d938b5e0afa6c0c631048a0054648c111009a0202102c2b30b4a08141104631985232240b48c4d0c622e5c00a8c9117a532fe0158220992303d40c881fb00860a6c04e863d0d0e085a318c015185232240b48c4d0c62325464880bf02ce358c636804d02222f3c0238e53048d32a616a81db1c9d32466b18c6d195232fc64881fb0242011c07b864f0caa398c344892b04e2085a6b1c04d05aa04441338dcd1ac30ac418e80b5198716b46784cbf99520b5464881fb036e0444090804701ee091c32982911b020ef413683189953063c648c167179d31660ed855c8c630b341b683c10c622e5c0c880f5180118c61e0836d059a044462c8631179e05645fb8e67024637a2318c04d024218c43be8c6d03ee099c0684c5987820db4166818d031e36a45e7869d02b21b247338de4980306dc6c94149808205225e9cd0118d92e8e1338dce966702d418f81a70cbb16b4307463183f60b3409080470efa392c12340d18562086a00ac0151872021c6548c9105960194068865d166639ac7478c0103ae18c462c81b701f62f4c5d18039032201cc31d862d0c5e18cc1de86eb1b5e19f475a8491013e079406c8461096e13546614bd383ae023465f810d19863ae40ad8bd2997f023465f868b198532fe07d81b703ae021c16580651d7232fc5e98dc7024e35346ea8cbb8672055263bc12702a918c66548e8f180218c407880ff01e6330c5d1808d0d1518c60fe8087059601943188ba3007201cc316862f1b7636bc6a9827b0536055c63b8bd30242065430a813b013e0f6423083fb1976331602f840c8c63075c03581fd0596019404681090c62157466246318212023404381c30c6219143758da50c5a09ec03982910076) (ReplayFast.packedGroup 6 0x9146ca81b70c7e371c324818d1be619f40f18df904f536a603481d7011a36a40db81c30aba31a26d4c06903ae0b5404680ef0922013416581fd0112019431f8dc7031a37cc3b6827b052202d42978e9f0359195e32b8ea518db09246808b908caf1dac32b8c6d1b52358c6074da99b2a023403482d50596022467d81db1b52186c0918df503ca3b0c33d4da98492358c6434d959ac636161248c4899f70b2c044806501de12447618da098db0b2c0fe818d096a3734148827b0d3636346e88c0f84922fca32bc08d0ed601a416a82cb03fa022403286571d1e2fbc3b681db182a303c6e386491be619f413d81e303ca0a441de8547063e176459e4c0f83b6305424e8497181e2cf42ec8cfa8edb0b2c044806501de124434f83bd1ab9195e026876b05aa0b2c0fe808900ca063425a80b30c7e0a4415a81db04f636943228e8f182a125c32b8b3c8ed706dc0df8bee8d1f0574347469f859607f404480651b42371c6dc8df31d651a3e0e683cf05aa0b2c347818d0cfe2dbc0d28b3317662fcc090824901ee3ad4327467f839a0f3c16a82cb03fa06fc091866906ca0eec19c8e8d0cfe35c2347c1cd079e0b5416581630d3e2dbc5d98dcd1b822fcc14882490d1d1a7e16581fd00ca06fc31f8ea51ba219fe122865906323694332c29104f518fe0348089011a3704077829d852212446df412580860b2c0fe808900ca005409281110216045408c8b0b166e2c4457b862516920db40c886650cd20a0431f81e50006369431c8645096e027a092c043059600540928c3b16161a7c61081bb0eda2dfc14e8be70cfe06641f0c15917790a763b68b7f0d3e30840dd8ad915ae0b2c0fe808900ca0d1c0b38bbd008206643b5811f0cb2197c68986211b5e354c6d28d4d0c923a0404f813b04660a741fd84e30ab210941f08760989b0b2c0fe829b04f61a6c6dc8bf71ba91db634f8c2103760b2c0bd818d0cff0f0419e81e30cfe1b2c1d0469f8eda1a7c564c39f009a0cf40d28bbd034e063416581fd038a047c6a786590cbe354c6d28d4d01ee09ec6ea8c250522091405a8ac783de33fc67083230b5a12123b6c17b0d3f2dfc1cf8347038a14de29b861982c62ef229bc2cb03fa02240328041023e353c32c865f1a2618646a6864907b208cc24884250ad210e4620417b859607f46e68dc1184a0a44124827b067a0ada092c043059607f40448065002a14dc3b6862515c231345638ac9166e2c441b6877d0d3e19941408125053a079434e8da51af219143b78d9502f531361658d4b189a340463c4c4d83fa108c6fb8c6c95c3025416581fd032239b45888c5b06da0a0434d8d8d1bc205645f7476d83fa327c3b68b37084637dc570476d8596352c3b68c7900a23132677c2d7196f175c18e476d83fa108c6fb876c993f025416581fd032a2d2c59b8e8b06da0a0434d8d8d1bc2055c5824b4b9696058c5ea4b4b859607f41b682810d3636346f0876d82ba058c5d946319cce375229bc043059607f40448065002a18c43b68625193e2cdc57b8b1106da37dc046866505022c140f2869d1b4a01ac6bc864502f6124429b8b4b03b2329616b80ee993f327c5d38dd31715327e00a804d193709b40404c9585ae373a636cc6d02b2374c5e44c6d9ba62fba3b6c631008607f43b68b370efa37dc0908ae1960a055c57e476d8c62010c3b68ba71bee2b823b6c63100860b2c0fe801504fe1db40d28ae3172e1a6c13d82911852023403482cb011201940df8e8f1b420914248831903d603ba626cc01185305746024c019d1e2fde1228080972f36340ae86c495c707f43be8df7024238b2318c043059607f457186250c622cdc588836d05021a743648e168c630b2c0fe8631031a0b2c0fe8dc1052209ec34d8d8d172e316c0c78bd5179f05643624b97831a3704148804d010207f4165827b0d3636e41228b27867a3752571c27f031a010c16581fd011201943b68b3715ee0db40e0808d05021a6c6d28d8d0c8a37842488b0500d6396a3b6c043059607f400a876d174e0db4140869b1b1a3784570c15d16dd1db616581fd1b9a3704148827b0d3636346dc815d0d8a37847338bf304923752362cdd1180918c65d38e6d06da0a0434d8d8d1bc205645b74625838206dc62d44b5831a37040588b1100aa063c57e427f85ae005213ec36d03820cf46e58280808700545708c2915c632240218b2704fe2e5c01c80f30c4a0b54318827d189a06dc25a86c5179e036c08c8ca317ee01d43b6862d0c660a741388e630cfa05dc0bd81e5024a151c6774bf7888210fc64d8ebf193d2f3e0db80f300722b8c5708cb70c5a18bc3198e631b5e19f404e81e505220a74138831f02ee05ec3b785d9024a1c3c65185470a111b1600a8c291912010c593827f172e189413e8c4d036e18c4079803900c2021c6a58c6d0d8a04646518bcf00ea18b431786330dd636bc33e809f096e07925e7c0f300720184220843f1936327c02f83e3192a103c31c8461013d1b1664480151852010c593827f172e189431880f304fa31340db803900c2021c5e7862d0c5e18cc3758daf0cfa124404f81e508c212dc3624bcf896a0b540798039196d12d60db863105aa03cc01c8061010e0ef431d81e3048a19ec33c867d04ae36d46d78d6b18da01d404e809f052212d432482711256175c5e7831d194a)))) (q (q (ReplayFast.packedGroup 6 0x1db4248818d1b8e39c4058442384d2042c04682d51b2a312403581d701de1db4248818d0d3e0c14058439785aa0b2c1e781cd084618b41cb8eb4884707341e7810b011a0b5470483970d3e1244077806b07c32ccc6ca439782161d3a04fc125013e00540218397187609445bf803900e618b46b68b26872f30ec1f08251037630841cb862d1c1201cc612803b1b9a06945de4397859607f46b68dbb1baa0e5c14043e198760f84610825102160b2c0fe83c1067a375434686911a9a369433e863504f6078c0398291031a00dc05843e198760b2c0fe8251067a37543468d4d1b4a18d413d8073052200ec6e28bbc813f04940218015013e042c08a83e118b60944747861b0cb50f8631282cb03fa0db41408251083d027e092804304a2027a14ecb6f08462eca04fc12500860b2c0fe808900ca0054241829d038218941f08ba7007201cc316862f1b7636bc6a9828104f605bc0ba829b02ae027c30a8c7917aa11841ec813b07f6331466343e183822bac5748625059607f4044806505ca02541f08dc517aa048401d80730c5a18bc6b68dbb0c2a354c6ea8da3050209ec2ac85ff06de0da40b7813b09c6188c35080f7055110960d3860e853b0054021812509060b2c0fe808900ca0a7420f82810c0e0db41b78ae9174e00e4039862d0c5e18cc6b686eb1b5e354c33e8dd51b4612442ff842517aa055c62d8191013e079423084b709ae332a212ce630849107e165808900ca1a6c6d28db51b721914039807b1b46124401f8039083e15a45d48cfd17590a7600a8043024a120c14e82cb0a6e0f8429c8c5b0c362f5402a80b1016a06a431cc2d71bc5186e090803b031e01cc3178d53027114e6046806b0596022403281cb1b8a2f5401d80730c5a1bac2488ca4853b0ef40af829d1bb22e9c6838c5a853b0ef4165853718b639fc5ea83e1053914de16581fd011201941b6871b0502063434d8da51b9a36d46dc86451c1201cc03d8da3092200fc20f856918fa33f464044258242065430a8179013e04ec2ac842509ce0fec32844cd83de3732241c2cb03fa1334602836d0e360a040c6869b1b6a38240398bf30072120a266c2cb1ce9120e6e68b6e87c30a441588e6918f10a7602a80b1016a06340d4863b0c1e00fc2418cc6824b010c00a8125053a2c2c29b84cd17ce075c088806905aa0b2c0fe83e10c3609b40ac831906420a442d7827b0d3636e46ea833902ba16ec29c461b83ae044403483cf184206f4622826d02b218e42ae43e18222075c03482d50596186c34f849101de02345bf83e1184a099c0ae81590c71186e0eb811100d20b5416581fd00ca0f3c610861b02b22ef431c876d031a066431f8b7e8c732ef4610808d16fe06ac0cc87808c370f3c610811103ae01a416a82cb03fa02240328267184a186c077876d09220634322863f1b4a2dfc14d827a8c3702345bf83e182920f82266c537099914e65de8c2101de0eec046838516fe06ac2f981990b4a1e4a29bc2491a023092266cad3022201a416a82cb03fa022403284cd0c3614dc61083411baa1a343488d4d1b4a344c33e8dc704f605340f282910a720c64622826703b630943b6829b011a2dfa29bc61b022201a416a81cd0d3e1244077808d16fe0d0429b461b877a0f3c61081e306821a4c33d44cd82220b5416581fd031a13345bf86390cae07346108199177a013c30d46578c7206342668b7f022201a416a82cb03fa1a7c24880ef0032186e1a08dd5189a1a346128da504ce186a31cc18d099a2dfc1e78c210332059c5de44cd859607f46e0829117c609ea14ec2d5059607f40448065053a035c088810b022a046457b8b11169206440db8639048a133456d86451b4a09ec14885d70635133608881191692045458882cb011201941de84cc8c7306dc31c83bd15b61a7a31cc1b70596022403284cd83c619dc56d86ea853b0b5416581fd011201942668657160a01ac0eb8665162206dc14e824504922c746008af70322377c31c8678980302346e78dcd01de0ef40c68d5e853b13343328b11036e0b2c32b8b0503ae01ac16a829d15ee06446a5876d163a00641348cbe853b06dc16581fd01120194046876d01de0a7425a4665899a3a5c32bc2d5059607f46e88e8f0cb2091431ccda5182a09ea30dc6650631133616a82cb0cae025431c861b099a352c60081590596352c6808245179a04840208e43013a30561488cb69803075c16a85b7189206dc60045b780d2099c0288159197e06ac07788d5040a16dc18e4c0183ae01a416a8da91891133604a84cc8c3718e4165808900ca1dac6008d4b19f6076c30d8bef17e6305467f8ce11816304c0228469092e360a30dcd0102460b2c0448c49190e374430d8df51afe359267dc639059630046a58dab048a01a467d8d758032020267dc76b05aa0b2c0fe808900ca03bc24886eb0c8a19dc6d2827b052233ec18c8d7517dd36ae6808d959d1e2fca600c095032239b45f7804f180118e60ae83cf05aa0b2c0fe8639048a058c18c829104f61a6c6f98d8d0c823a84636cdd1176518e60e683cf05aa0b2c75a86390d1e352c33f8bf304ce058c18c8bb305223a6a347c19502c63a4232bc68f0cae3654636868f1b2a2e2c0db81d700d20b542668da98eda05640d5826d0f0136560eb806905aa0b2c0fe808900ca023407784911b52) (q (ReplayFast.packedGroup 6 0x327c5a58af702720d9c15b409f808607f404e80bb017e03c400a809f08460a74266853917aa316c09081031996340463c8249009a07f40328047048e03dc148864f016a35b430a847b1b460f64663856919ee0f6c664453983fa0db43be828102421a745e484e38d920f0419e8de4899b120c090877d09732e9c07a8c5a89072f2407a8b62853b010c0fe8015013a03c405f809f0846120c0ae829c87d307f413f429d87d20a7407c8c0519963a3c1248ce118f1120e0fe804d15c62e5c34d827b0522370405a81a709063a3c6144483848a09245638c7888472cdc6d38afc853b07f46fb829c87d32e9c6fb8b6e813f063404f83e91cda3734211818f1b09108e1248bcc87d3027c0c68c9f024e0d9c0ae8af686cf37340ae82491639049e0fe8139024e07f46e68dc1052209ec34d8d8d0d8a37846074127974e049c5b7413983fa2cdc582812786da37846e48280813f063415b8127193e027c6e68e92824f07f413f8138813f0adc0c68c9f013e057409342b783fa2cdc13fc36d067a0adc14041279b2a049c75280471b8205c6148824682732f540c78c5a824f2cdc58283471d19027e5a58afc813b027c00a804302e2027409c8bd1186609440938b9f007201cc3168d7f1ba2056c5fd41a98bae0c7a093c27f02722f441288c33011a042c09381a50352314c1b38e0900e631cc01f83e919590d9e0db862d0c6635fc33e8dd103ca2fec03581d70d1615746598547196909fe09c8bd104a230cc0c68127173e00e40c8807318a618b46bf815709c5049e09c8bd104a230cc25c8dcd18e638243168d7f1ba22fec0938142827309446198121007601cc3178d530272094401d80730c5e1a140c68195173e042c25c8dcd016231cc14880d183f2085a04ec171013e30cc5728043002a0b9465582cf0382094419e8e75040a2fec639826904fe0b3c128833d040a31cc0e08ae505ca048401d80730c5a18bc7318d6d1b5e08ac0fb80d1173e065404e40d184a212e4068427f97a209fc5cf803900e618b43178e631ada36bc115800f0846027604e817702f20d9c35144238322055c629427f859e094419e820518e60ac46e68dc5031a314c1e0863b03c6001433d8db9045508160fc8e091aaa08aa0b8c09f00860054595817104fe0b545958111084609b42418319064216bc15f816700a230cc5cf84cd05222f44102804111aa02740d5863d02ba3634271cdd117f513360ca819117a2058c629448398662e7c16a8111077a0f3c62981b70322078c33d86531b1a37445fd81d702b216dc5e8817518e5108e2118c911655108e1368b2a82e3005404f8b2b008605c413fc249084d05c604f8cab002a2cac0888c3300860cf40b88b9f04fe1334639826708460c6424184d780a2099c0ae8359040a24d2211c015013e010c6198cab04fe13346398267173e0cf408883bd0846314c0c8864b17f605642db81ab02a62312266c33d059e07e411586911a2637845fd816f07820574629448398a606441e0864b119239945fd442383de05740b1835917a206544624171965632ac0888c3302e2108c2418ba318e5120e046833d03820b3c034808700ca07e40b7822b07821a446a68c531a26371c6f084911cb62fea211cb2b0846109e6808c7288472cac026833d059e04440fc822b0d1a1a446a98d131bc22fec040815d02b20bfc5e884b502eb048407b417199560ef40b78c73099a0f520b7c33d059e04960fc8ea90455027e0218015024a027c0b7817116fe09440ba441f8232382a0bac03915b22b5c1ca82cb03fa01cc3168d6d1b763754140827b07160c9c35c417184a2042c0b7817102ea18b47048073184a00fc01d8dcd187a36045de4175836a042c04682d5059635b475a8dd5079e0d046108be7037a12dc2588c4482e3042c04682d502e218b433b8e09184a2ccc6e68c21031a078c1de82691b9d05c6165808900ca35b43758dd509220d0425b8be682df09440b881c3036e3ab42418171037e070c0da82d5059602340b78175079e3ad4316807300f600dc01f83e100d6108c654841f072d108e5998c86883f042c04682d5087e2f7425b8b33190e12b46404397966632120bac10b011a070c0db81b50ed631a4035855c82df06dc0da82d5059607f4704862d0c5e35b46dd8eb51aa6375414083cf067205bc0ba876b01ee31dc5e4417184a20e5c16a84e30846035c08c84d7084e07f4165841f0502022403280730c5a18cc6b686eb1d6a19f46d183bd1d62341c0f1817115ba185226bc2cb1d4a135c01c8d071d4601ca213c0390076190a211c2d503fa0b2c20f827b0522108c3168d6d1baa0ce421381d700ca02243758491096e00a40aa442785960a4475284d7084e341c6ca83bd17a5108e0398423006e00fc01c8ba904d2087c29bc0330821138e1cb848385aa0b2c1e781cd1d6a18b4039803900761b0c75244278596022401e829b16de2e2c091842688473824039803917210e5e1cb825105aa023408582cb00ca0224211862d0dd6124425b81fd1b7609ec148828106ca18cc33e8d6d1afe375419c84d70906186c636448385aa042c02a80b1031a078c1de831f09060eea26bce7517dd12de03581d701dd120e02a8d430352197405a442384a2382408582d500e600dc211848305620872241c08d059607f404480651b2a312403581d701de) (ReplayFast.packedGroup 6 0x27c24b849d19a9027e66d849519ad02762af85f6808f0fbc1f685f6808702241668d6880830224166836d1b79005600a8043013a03c405f80bd0082011c59580fb01fe03cc6298cb3173e028c619809f024e31ca04fcbd10496027c16a83cf039a1aa409c409f849607e4655833d04561a4403cc6b506c1011e020809d017602f405f8043002a01e46298047020632cc07a8b9f01e2013415a404798a630cc5728ae700ca2f446808121031e31cc0fc804702ea193c32a8e631ada1854344892b02f2139c12481f9045608b42ac8217064e0e2c19e83430bde0dc203cc163008602740208079173e03e465980b9186602f405f801517a2065404f82d5079e07342138139824207e40ba864f1cc635b40bb8eaf045502e612482a0813f0104619809d017e010c00a80b919560d1c6f0865f1a9a08ac0fb81f918e6099c02884d7043501e60b1801500860274078804100f230cc05f8bd1013e358c6398047027206340ba864f1afe374405c413983f205746e08bfb052204e46e84079809a09141248c731b9a0ac403c8cff034e07bc19180b50bba121204fccab067a2f4404f813b031a04f463981f902ea08ac6b6864e827b099c64a413b82ba37346e08bfb18e60a446f081f9008e04e610b86890cbd027e0f783bd1b9a05bc6394079809a077c09c4041813a02f405f80f10086005402080fb01fe03cc04f8c2118862dfc03c8bbd0147015415a407984a2023401d80a305aa0f3c0e687671d6a31043168079087a30f42f0847b09a5028e61d80a317b1049e6e68057034e09f2051c347023e37546ad8d4e813f027402080f301fe03ec05f8043002a027c5c580a3175d03de1288dd48147028c5d382d5079e05240af8ea4814709441f4409f813a010407f80fb01e2010c00a809f00aa094405182b518cd028e02a81a502ae02cc5a18b3c813f02740208043002a027c128808d01fe03ec07880a318ce1a2c74e40a385aa023407f81fd017e03c41e781cd1d6a18b43278683014600ec03c812701ee1a2c1f040f785aa073405f83cf1d6a0484327813b031a03da09dc1cd079e03c40fa412782420e5c0ba8247031a04f410c8291080602c402c8cd0814702345f08e8f0d162eca04fc09d008203fc07d804303fa02ec05e80bf00ca005404f8c5b1792319c1b6812100760a04334869b031a36d46dc861d1b9a0f64624824b00f2368c20d85690146318a04fc0410086094404e804101fe02ec05f80f10086005404f8127024200ec1f4813b02b2015c63c8247052205ec21285df03de0c8a0acc0bf01e2077c2128dcd016205c463c413b807607f4032815900ae016463c8cc7048e0a440bd818d027603da0bdc0b708fa198a0acc03b03fa01941348c79048e0a4405880b5031a11ec07b8cc70277193c32a8d530c2a1a24317821907f201e209cc4251b99049e0fe827f17a9028e2508438813f07f413f8cca8083027405e8043002a0104585809f18760b540938b7f01f203d46218c21079e052430c80a306820e7a093c0f1009a049c0b18c2102060ad46214127813e30ec02680bf01e22ef409382b7013e30ec6b18c25177a011c05f80f1048e0a4409c41279ac63094023804d079e092412382911b8202d40d38638813f049c04f8b7f01ea058c6104127817a2ef404f8b7f01f203d46218c21067a028c1248ce11849028e6ea86911a2605745f3811f1a9d027e078809f18423404612833d0782092475b409f959205ea020c09d0086005404f82d50082049c0518af701f203d45a48b11079e0524020812701462bdc07a8d191621028e05181630275028e0b181590145049e02082d501e2049c19d829d04922d2458e810316662c4219dc05501e23a3c58281571622040c15a8b48824f015415b8159024d0ade0788bf6824f03c409380551d3a040c59e82b59d8209f630781df856a11fa093c1a51af9010616a81fd017a02fc093804115fa3a2c57b812101f203d43348b4916220d941e781cd07760ce413e8db91baa0526122841e80830b540fe80bb017a02fc0788065008239b424181210cd2181c1b783690276028c0eb85b7029203d45688b91008e05d43278e631ada18540bc8dd51b46139c2ff855919d505265c58149189104ee09d81df01ea092419d41df84921d2a09dc13b01ea040c5d7413b971603e463340a39d4a03d474e404182ba0f3c16a81fd017602fc078806503be091418c829104f61a6c6f986531b1a19046368121056e03e40ca80410cfe04ec30e80a318260fec67c8c0a856f37445b741df817e03c4752868f0cfe2ecc0a48d0117e5049e16a80f1011a049c0ef8b1102062d2414e8e8f0d162c1214ec245049237ec58e427d817e03c434d8de904f5077e5998b1d04923a6209cc04d1ca1049e02680f11935027e04e8043013e049c09c827d0972077c57b80f5162109f609c8127013e010c0fe809d017e09f459b8b1106da0a04271869c84fb015407881df17ee3a3c0ac8c0483bf07f405f836d1bee0a0434e86c902b22fbc73383c11bc904e604f8043013a02fc0b181570271049e04f8137008607f404e80bf002a0a74570812717162e9c0ef827c824f0054021809d017e027c0c68dcd024e2c7412482b6824f07f405f80f1026e0a7425a829104f61a6c6c68bcf03fa09ec34d8db9026e0a74570818d02b2049c318429d831a))) (q (q (ReplayFast.packedGroup 6 0x17e467540218fb2025c01080448073024c047852d0a4900860c68273077a1ae407080df01ba00840698093011a00b40148019012200ac04781ef035606bc0bc83d70a5a0cdc27685f70bae33bc2ba816709b2091421c85c9081a163c00a849b01e6026427e8039173a2e54747875c813302645b8846316d903ce433853510c502662328467181900e6041809100c6051c27e809901e600e4039863b0c5a314462582cb0dd502661a08b24808b025c0c682730fb20ef435c80e101be037401080d3011a00b400c8091011e19e404c85450826048c0f781ab02f20f5c33f8167081a33bc12283e1028e106407a8dd71a0e2d045a680451d79106662a8e8f189d0f865f88b09036e341a04cc08d011e14b438d409784e6038406e80990a8a1f6435c808f012e1e3443f887b0a6a09c60b9812397d60d0461640978d721f6404c8271071609cc07080dd0a8a0c9c049808d09be106404b8791114605cc0918613041e0e5433f860d06e6122435d83f707c1025e2fd838b0c0e14d4422809711521a0e26386a2812f19fc049808d005a00642e585d30822122404b467f81c2034c20ec5d509b5106635c80df01a60234048808f082610641a08c2d191a09d414b829b0d06324c63785b504d20c7220cc0d301222ffc14b829b18062fd41348cee88272dcc1a08b9884e7037c015823d0b12090a138c0e101ba1514193808f0f961e0c3e187c7071a05cc27085350a162fac19f867f0e3102663ec86070126023c04c85250a66083c13887cb0f061f0c3df8413071a17ec2628d3e84e3083c07080d3011a00b400c84d5081a09c43c6887f10ba20f404d84c1175610044414271841e0e2c303877c841f03840698093011a00b400c8411090e12342ed84da8247212c2fd838b0c0e219c1ff866481331f6430083270c0e0234016801901221834295840d041e212c3e5879110fe219c1ff809b0bf6137c3ab8b9b04ea22ca04bc02d00321034048802b012e21c441c858b0ed621a410f87a304ea1db204bc0e101a60234041802d00320244015808f0862135420680970f16216c04d858b109e087c3d08405042a2e3a04bc3ff098230fc6068caf199a2eac0df812300c609c41398419083a026404b8d668827038406f802d003200ac3e187bf0fa6162c2c287cd082608f43ca87cf08721ef4202822908423262107c52b0fb2181c10787830f861efc1c685fb09be1d8c38486f309e1083e295860d0c020c9c30386b901260234048838b0f021e4c2f885a50efa1e34444809b04ea2b3c107477d8bf60fbc3be4793811e024c29485330716181c3c987eb0bf2220a3f5c7630e561524260883c8f2700a401585fb09be33ac2a883370bed1e0629587ee8efb137c27887ef07fe1faa3b6c403042a31c23b5c5b510d91d9e20285608ebb2da41a08b768eaf024c04885a5115a1544202874f8eba1d2e38484f08e3707bc0d7462b8aa615ba2cac5550b29083e1c586070c560c9c1c58275041e0ddc19f8b6b032206545f6816517611bce20287cc8dab0234048830d0d391b165e0819116a9067e3058675033d1b0e3cc821510051a0e34187928d83138427946b9805203740aa46a98aea17da351c7610c521732350c6070122023c1bb8ad50c551a762d782bc8d371d8439b85608d271d5c3b0468f842a11fa344c5550ac50ade15b8594841f181c1c5820e8d0705cc453467f8d820dca33cc1ef07a919a60cc818f17010d0e1a187748ccb0fbc27846638e66189c2f385628cb70b64103823e8caf355c6a7465585a607fc12d823e8bc7256c4aa8401128d13fe2f185eb09fd083e13a8cb0841b083410785f68ca702241628dc68ca307fc12f823e8c9f048c2ef464b8116126c37540d184960342321c1d306fa061a320c1150c7f0734077463d822a073c0774639895e10da318c1cd05aa0f3c1dd462588ca118c5af4127824e10a2216c11702122d920abc495087e055c216461b8b06090a30cc09105b603ba0d8c52d0361185608f812316a117be099818a8bbf018c6c545dd80be00d22dbc55b0bed157616681fd068e08cc2acce6f074114e605482bc84f70b140fd829304f5143611f801d0101139e0e8812d02a9138e256843688f7129c23d44d78372363c0a644cd83a60df416d83ba89730df46924323821602d218dc32301b20c6a25ac52f015e06ca241c73708ff154c2b1447d89be13ca23dc3eb087110562b0872d0e910e5e1cb846e8817102c00f8414884f11d426944238ec2106e31485d087f7043405a43ef8e121d8a1f4c7030e6615842f584f087c31c1427843d98ec21d0c2cb43a3850a0e121cfc52d06cd0e5e39086f286e31c942a443678306148a1a1c70509e50cee18983d6860319d430542b78e421dba15ac3011c710a862de80ee853b0c341eb427f850a0dfa13ec08b010a091a0efc08b0112077a133c30507a5091e262846c8437021c0428391043307840ce41df8aaa165a0d3c5ab0c1d0696270850c82f7023408480ee82f314bc69380ef011a06ba0bbc52b0a4d05d62b881718e7a1b520b7c36d0745058e07f80f301fa2e920acc42b02af392403b414f839e045c726414980c613f43bb8d15029d04f616483c3073104ee16483c31b8e1b2c1cc4139807e10f421581279c9201d2090c33f1a9d03e60888053193502e60e283471a9d028e1a08c12813f) (ReplayFast.packedGroup 6 0x1e9627084f08ee31dc42a747a38a0215123cfc51d03111e6e0dc81010bbd194e6ee8df30ca51e4e19c84cc8f233454217478d89fa052a3c5cb0d162610ec587478388762c1a3a1c3470ebd1c3607e824f058e1bac2ef862d000601ca112c1fd04491ad61658da2840b092c102464f8b5e183a27fc1830e8513d627f856e89e7317421f8c6089071b7c6cf8d131b4200240a54363859e38ba10fc21f183e06545c4421f8332063c5be41599afe353a072c1bf0c9d00863f380e5004216242c58363043e120c263887d112222ac0ac88ae8907009c00b841100de01b4035888b117622fc44f8403084230241a08c98843f1e6c40d4021843e00843f380e500de01b40348027002e0d8c40d88171032131c4108585103e2074208842108061e8c59d43638fce0394036806b06ae1ff43f887f7064a0cb426385fb09be1f6c40786070b0a1ffc40285530e1900863f3802101ca01bc0368027002e087c1ae882d104a131c41b88290b0a20cc2088831084208a43c1421f8fce03943d687a50f221ebc3d487b102b3100c26f878d1a79004e009800502b100861b1813701ca1ad427a8027002e104407380e300de01a410f85850f22215c44588bb113e130420184df10de13cc383873700421f442d8860f0a5615145a0843f199d087e1b18137043e213445c88950f16220210fc36302ca04dc35a821f1076215c41f88510b160a7426f84f30f3e1eec38382150905087e1b18165026e039435a84f5004e005c208806f00d200943c9888510e6222c210858b053a1e9410f87c1042a31ec2208b1a8f270394260840309ee1c1c38087371a5e1e4c3e1c5530ac11ef626f8d3c8f27226443584df1a7a100c07284b301ce038c0348561083213fc45e843f09ba15145a044f5908e21f445588b50806161444888af09be34f469884f48d6b03941b181370d6a211c43e88ab0806224426f84f50e0e1c0439b8d2f083234f445885bf115d1ad626387e686c70d8c0728027002e1ad420887bc8f17137c69e8d3108f91ad61b1806b00d2211c41d816b107e07743934363877a03943c583630fce0394037806d087e11043c98c9886c700ec07f825100e618cc35a83628f47094464c478b8fce1e2c0358069004e005c3d1841116011e8e3c587a301ce038c0348027002e1db43e1854508222d023e1c06d00d2009c00b87d506822c8c69c840c8f470394036806b00d21e4c3c58b0116460d043b6881b0982131c40a85ad0f451e2e072806f00da01ac034843b16062c941a0876d0f151ef603787bd0f7f10fc2208bd68f7b01bc03487b595f610ec57c47a380d601a444588211176100c1a08b008f2316242c287908f37131c4104793804e005c20847918f3e131c3da413987b604e23c7c52d0c1d0d6e036806b07620cb41ad478d9a6213c23c5c81708062072072c06f00d2009c00b80e50efa2d3466c841119a610f43f340e581ce038c2a280d501ca136c26a85db1a711e0e2018c988f0309cc1b8470d8bfa1c3469e455d89be34f42a48d2f0e450396037806d00d6009c00b861106b21e044098819102e1e0c0728589103e2074208842108063332072c78101ca0354037806b00d21e6c126824904a22d145838b39166a2c7c21081c519de175c1558321165a0ef42ae4783902601bc0368069004e005c6508b29087a104464e478180da1e0419f8341192d1e06036806b17f20cf4603477d81ce035420e476d80da01ac1d583588ed718cc36f843f1c6d04f60dd813c8ebb0b1c11246178c2e08b2108c5f10bea08423abc28f0e870cb41c0471b9d561bf238ccd1108711c560dd83c11ab91bce28d818a8d77082c11e46b98a0a05f2350c3f30bed19fe16582328aeb17dc281c4ab0b3a0fcc22d44ef8ec21d0c2c944d98e861c52238c06d047e00ac07744658c0a0c9c0b98d348833100c20ac5550ac1104e1d5861287c310042b042a9839a1862139c40307d109c62f584ef0ac9083e3a985d082f31d8437b8470828f155420a859282470e3c10a82eb055103d617285ce81e7005436a858c81471cb43aa40998e5a158a00ac0150fbd01162df8242804308542b340158042005402286070f8a224c43b838b0bf6023404780991a7613840ee888f0a5a06ba04cc5fb011a023c69d876303ba1c240d5813709e50116010878f002a008413987d90d72011407080dd011e223c2a28270808b09cc35c808d005a00643e288771082025c42f809b07fe103402240978a56083a022cb6d06822e4a00ac02101c2034c049808d005a00640478533002a149401c87c511261e3c43b852b081a135442f884101360ffc2608baa802b00843ec86b9008a025c44782730126023c04880150a0a02343ae802d00321f143c7889d0136217c20885a90cfe122204bc88f0f8a09cc048808f04ea1e3c0b98c2706822f92022c2730fb21ae407080d30122025c29780450132136407980a30f8e228c454886304ea13145fe83411915028e07080d309b2024c07a87cb0fa61efc262844b0146328a07ac3270126024413a80f517f60d0464440f584ea0e2c28286a081e7038406984d90126024404788b3114e0054460886d0a0a13145f48341185502662eb8d76808b025c306802104e61f640498091011e163c2d280150aea011204bc08d011e1c6a022c3270c0e1f14447889b112e0e2c28185ff0aa6)) (q (ReplayFast.packedGroup 6 0x1bd630186f495bb03ac26a42ed85e20bb449e4adb85e21a4a56bcced12b52b56387850a8eb71cac3ad4ad3898a13045374ad18a660e5430947518e3e1d42460c38f0169206e1d388c0816b189c39281830a5a1dc42a481dd0a6606bc40d80b50a492b3e254845a959304dc0d64ac78a66207a19dc1ef06752986270844b08d70ffc26084f108d625b637b870692b71384285495585e2108a495c08f00560f3245ec4c5098e2722434c8690962151406e88bc86e3367429a837091df25b41c789b691c718143018a0091bb25ec1c789c491af023c048838291ab0ccc19a803491830e0c04888c091930e9c1ea48c5898e338a086c48d021a136a45ec1d5117923061d38d2d05ba0e0a45fc53506e2337a45ec0e903b634b2053c0a701dd22ee19683b10701222619683b106fd02c6302888880ab015405848b999a6336421e8b4c916b270c1c7897889df25d41c789be879b0e141c082db0511039e260854881370f344f883cd013616b467888e501ce25bc1c989ed0bf213ba237c32d070d0f361e6886909ee268423789c491671d2c20a48b1880610643a5c74b0e7111762dd845c90db0ffc43643cd813616b4458886919e216e42fd8449079a22a645488d7071e237a458c5ad01cd026e04d88a789561172451c4050806298244cc40309e1222627082968deb0e3c3b1409b813618342d686130b76116c28183f10a4619961bd85f68a3f00746a04515876a184a277c4491131026e69c809a88df162c1ae8926879b226427743038a3e17da14bc5fb0cc9029e0538888851b0c0c1eb421983c2086414b83cc8137145414688690136214422489f113da17e444c409b8a2a026c2fd828d10d2238c46b88ed11d2237c202838f11550a36296881d0b760a3204dc51510d216e422488a713c625ec5078a13080a026c2a9846f11461bd2453c449115206342fd85b91162229c277c603141a215c2ab84ee9163277c4b6839311312076296881c8d430fc435048af8b0a2a2a456c40511571554301869a91530e4c1c88968914f10142aa86030bf61a6a451c72d0ac1227602b80b28a2b024c073878f0a2a183c28b8385066622742dd845b004e007c15a82bb0b16088244ec0d701d6116c00f80b3113921a61d386128aeb127c22d451581ce184c30783790a2a15d227bc3b10c250fbe1f784f68a73101469140e790d234e407380930c260ed42dd8538913f0dfc0e98188913b0af415f83090441226e30185551b5914e617185389133180c2aa84ee8a730ad429c80ee912f0e3447048958062117a449c9a7071226d2448c72d08290dc63888370911f007c11040e7804e039a445c305058107a60f480ee911307b40d740e781ce117a434cd3910d2220a442c7090e71220e25582dd051e00cc22f488191d60e444e14301822e136a0d0c301034121fe2a9869a90fb131c3b8487b8e8e21de3a985cc90e7131c2e648699a7221a2438c1eb07a921be167882890d312ac434486d89c2069469b84f090d70d440b5486988be0fcc1f885f706f2184a433c70f0e451b4636883cc90c710842b7485f8806348a42ec8ef0722271a26bc06309ad216e0f08770813302643a4485793820e44474485191ca0e444dc43d98bf20f62426c8ed072227123c2c7e107221e12425c2dd051d211e18683d2907f081c16c828e87b3180c2aa83d8907726b41c688e8906f181c30189b090670e441c488dc906326c41c688ec905b07640aa40438382010a020c1c100811dae07f876a90530944739415781fe055a0a4c1c7029105be166816e904b03f468e47bb8b561eea35cc1c30d71034601e80d08c830b543204121838a048213cc2cd04f11dee081877a8eef019c3bb481f8a5a207a3e7c05f0f9d1f3624987cc8f3f07543cf461b85c2186a3b4c1110ed11bce0ea86f28f6315e43d8404d809a39da410c59f1a51206616c8ce8816b206441080b486cf0b74144428d88ba116c01983f106ce0a32410c01d003e0a24076845a903f060c292481d8306206e29185f50709206606c80db051200cc22d48178962205616e80ee901712b475f474d898a152237cc32d06a511b62e881dd05ca0f5a1cbc815072e1edc23687ed0b52200440585f90c06077c2aa87490e42205a236c3970f6e1fa43a68811102a2004200808b010a130c23686f50e5a1be42fc85670ac20a7c2f38762872f1fa404580850b5616c4400880b0fda10041cb81de902f1cb42b1829f0edd1d3604580850e9920560458085102a20443a6c5a70b5a202c3f6880103be1d3437c881908dd205640d880b102a205a40dc5a90fda200440c80850b521fb4045846f0df21d6c2e884c30fd1206620087e8902f077c40048158e8e204e3a985ce901f0b4c12046dd805e006c11040bd8dba0004006812680770d04128811f0076203c6a780cb017a1bee37d8230901f00ec128865f1a2635343198231017e01ca402cd5700e91dce2fa835684b7096c3b947fd8526383230bc4ab05ba16842e440138026185a3f7c1f9049208aa33fc1fd0cfd016e02d81428fd70e141558d1e8fa7101420189448de704d437947d183f20b3c11547cf84d20aac6f347cd87ba118c22647cb8af610d23e3c1350a3e062a3e2c0fb00e51f0646188d7042a23a23ddc28505751ec62f8826304161ebe169823e8f5b007c21841b38a5e06ca3d4c43b1699) (ReplayFast.packedGroup 6 0x1ea265c46309952eae02980809753196c32a82be974f0e4442d4ba58bbe120c00884288fbf0e140e9837e8a6f007429b47b98fbe0e2c3dc4021973a008434e41b1811a023c0d84509811e024c2958525011a00b400c8d6f0a112e8e262854e973b02340488d9280430064015802104411b461c486d0973714cc20945098822121a26cc44b09b2142234ec08d01221a72362c6c517692e0e5c18c17032a2f025c2c08d00320244015822105712d160ca8b84843f087c5a24b9981be037400a83ba972f034c6ba49dd865a27723bbc8d7171d1b6e3bb86db0d712e560198031066d2e4e1c986269723151c0de81e6971f1b5400a4b8b93ea27f426389cc971307e4125822e92eb2484502821512e92e1e6a8856095ab18b403940a981520b02464c3a7079a184c56a88c887e30fc428c845e84cf0eac13342a387160a8a5c0c3ab082618f61ea83d30ba312c431e456784ae09642e88566936f07544db41af8c1a06ba59bcb3504aa2cda5bec7db07560f445bdc1f305412dde30682bc96e7348c26f8d3296e3175c30b4b6d867a2db25b7c199031e2dda5b6c2cf04612dae1e685c896d3128421b4b4d875a184a5a5cb4b032a063c5c34b4b96f6066460e4b45968a2d825a1cb4316ad2d265dc819117892d165e3819117752d0e5db8191178525964ce821512c92cd601e8b34967b00f403a4b3b841a0a1a59cc57d047d2cde70282f6966b09540394b3382620552596c32706e52cae1a883d0963b02240438b7896272d6c5aa8e3116b12c460198031066e0f9a580c1b91c8e353a4dfc089058a0a4c6a4496d86ba26fa43dc20705b208f23ffc11105a60c823fbc5cd0f9a194a3f8c5af05751f9e17082408fc314d42a544cb8926132a051c5cd014615820b8c1710add1f6e0f583a907a11f5643d85928e8b017c1f246218e8a25b4691404b87ba012c310479580c2387a3bec091011a0ae43ca40f7868203da1adc11300d2076c726430981220b64077429f89320f7c2144027838e3aea010c3090445005e3f887e70fee0a7c3ea8027002e1df4208806f00da01ac034802106b62c023b6c7030dc90d6e20187fe853f1fdc3b687e106b61f6c1c486070ffe1f9c3f884df053d2c3e3a8856e961b05cc6ce4b0b8c9e029a584c0fb03c636dc03a4b078be60d5a582c4fd024d2c0637a834109fa3262448c2dd041a1d5a441c583112105be0e0816e813f14cc04f47d18b42220a283c6050a0d12262fc8d3a827706ec09d41a985ae06a2241c0630905121e244860d090d1dae19e87d08ecb110401f8074824f1dac21f8d130eca0044001812695fb021c07246638bf2198a57dc2e30c252bde08b8dc2854316ec1504add875a184c1ea8ad587a618f616b863c875b0ebc1d680ee959307842a54a61811a024c2464a5d9ad618ba151c2750545259e1c4896693bb023c048838487cb024c1f249b783b60e024b9c0d301be0c62495c0d715b923be16a831891bb074c0c543e587ca00d204fc49b013d0b6e16d828e8dd317d42f986e891832cd465e843d1981228e19785f6913704c42fb432f865e0cc401a44d589461352448c2e1047d1c36032870c86a717d41a940bd80ce02f2095c611112104a6094812b0bed07a60f681e8912307641ac486983fa010240dc35d123d1d1e05282bc8deb3034580843f18111ba61fa88d48ca715542c940998c0602622cacad50edd13be1da817f07011066202840314b9060e0c18380856f15542fc82b685331c3c4ad40998bf20264313876f11361d4c39085cf0526165204cc0990ea61ccc3a38689053216520b6c2c50ca5048e0ee816d0a5e2b2205ac0950245029e05380b51409029e05a8a09014e21a420c44558c260f342a24419816a25d405a89eb137e17e4301838f0ec21cdc20c89d0814f060c40d84550bf202d405389eb115a277222ac0b509dd06b60b681ac882b1ba439c429f88060a5a04cc5550b9e0a5414f80990b290cce2fc88aa816b105405a8cf1014e16b41998a03142e28444e389d912fa17e437a870913e6100c3d2433391c611544e08977066621de2fd89ec88ab224422a887712dd11562fc88e306670bc41c78692814f33c4297818308aa029c2fa833302ee0e7c1c1809308f214cc2a183b3035e00840f680ee8ba3028c2e8487792f625cc4b584e1116225da3c0c4c70f010d9e263827310ed0cce1998366912326d44e289bd138226e420184e1116515c62ff82290ae10f362588612814f14bc22a892b079a0e141c0802505b60ed405344558a82115429245db89561a8422f44d989b2164a2d9c03309d902d605a84159036060c43440b5882a02d44f64415816a27c405a84151372276c20086030bf216cc44887748b670e3c4b74415939602d605a8a0f016a27042fd8603082a274c4ff89df12ee1304460441593a629844ef40b5881617ec47785b3082a228c4eb8a0111ba278c29680b4882b105420186030bf6176c1c789b712e1176e3ba872d0831105630185fb15ee1dd439689c9080a10522d9cafb138902d6260860f016a16cc2ed8aee95f726d420189bb136f137c45948ef936e23bc45188dd016123be57d8a61080623bc0584afb95ee272457cc405016126de4db89c495ef0e3c4b54aeb8e1e1cc2574c04708712b9e2fc889a95cb10143d28ae3910a159a570c405116526de4da8a61136d))))) (q (q (q (ReplayFast.packedGroup 6 0x1e760dc81bb0ef72d3c3aec35116b91bf627e87ae8d3f0d440aa812f113507ee0fd82cb049608b2349cd5500ed161e08c8b650b6e03c40888af5022a2d4c2c38b570112036c06c869f16c21a4c11f8243048a35cc1668b5d0df70d2c574469f822a2d4c0888af50372018408c8b6501e210fc09384fd167a2d9c6da823117a51a4e01980db087116de249849516c611ec5b0458783720b2c414451f89fa2eea0aec1c7037a2d3c5a9815d17822bd228ccd7f09920ce41a8814d169d13262be869688e720a45ab44698b1e0a3a1d0c069022203ba1cec33906a235c45a741b786720d941d88b5d07820e7205ec0bd16ce057c5a981bd1ada030419c806101e206dc5ae835116ae094403d86330c6e19f437f83a107db1bac005822a874306f407880db01ae03545658acd058e2f545b285470ef6079c1e38692836f06f468b80c102a20ce403080f101ae0f041d084690dd62d6c167811916ae2d94181854716c6079c0bc867b036e3a0a1d0c087018a00045a88399161205de1b280fb831a061a05ec0bd02be2d4c060806101e210f421f842116be2d9408c8b5b02ee09641e58b6301f611cc5ae83d109a611a43ce8587100d02f65b380c100c203c405e843f16ca10b408c8b5307422d6c0de8b630116192c23482c70dfa2d721d0c0bd087a10fc5af8b6508e6078e2ea84d2817b03040af8b53037a03c406d80d701aa02f40f18b6502322f545ad8b5707962cac52341e38a8e29ca0dbc24504ae2d5402f8bae806f01c408a816b018204645b280f101b605e475f8b611c4610fc371863700f62cf403a824504a22d5401b8baf16ad05e608c8b65022a2d4c07880db01ae2d7c3128765088218b431b86d30dfe1f3426485010a8e15145b3417783ba01c407880db01ae2d6c08d817716c22da4218803107da05542db8047069e0b1c5ab417783ba01c408d84b316b60f2c030808b01e22b2c566849907be04e45af83a10c5a18cc36c86d30cfa10bc215846916ba03ec2738b5102ee06dc5b381e703c614d40c98179089911a60dd82c90dd50e865ad825903ba01c408d80f10f8a2cd401b800516aa11a43ae8b5703fe097c110430386a22d74170834f018205440a9806b0672024c25580ef01e2057c5a9851916b2081c2d083a10bb61d5c2c083028a330f040dd8089059a192438a86c9031a37941cc8b5106ca061a1d0c2e1040e168430b85db0a3e1d5a118c089059a3682060c16115ea0304067849106720e845b2849509262d845b18ebf08f62d7c2b485830eca2d5c31682511ada08c21d0c16115ea0304067849102a601ac0238b61178e127424c8b6716c60e84049854516ae14641a782e10bee03bc281859d0b0213445b5404786723afc5b4843116be15a4023803f069e2d5c12886fa874303340678339178e2d740af8b5307820e843638db51b72366a07dc35116ae054c035815f02c218445a98af516ce03ec24e849b178903ee5b381bd04a203ec2528bd506722b5434f8b6297ab0b1c1658b5b1c7e2d6256ac08b037a03ec032864b1b8e18b46a68d9a8d3f12941718339012603bc08c8b5b058e2b542b485d50c2e17245ac858f08261a7a5e3c49d0f5d2f165b08bc39a162d8a2eec22b1aaa01ea265c3e70bb9103e0368b3500e62d5401b81ff007e00d41f38b5e85f7019c249808b0206132c21d8b5f00a603e45ad8bd117721bac33b86a71792131c1e582fd05f60934129829116ae103c5aa4bb983722f0a265c10300ce124c04584cb16b62f445dc8da1128b06ec0de8b5d0f5f18445b344cb80d204445e28b67099606ec0db8b5d16a2023c62c46fd86a22d5a265cbc516ce03e45af811104da040c0ee83df00ce124c04587af0856367c37e8da109960b0c2e583210c220f523d7c4b3089203e42438625022209b42b48d97010225145aa801d04921ebc5ab4bc581f2189408184930a8e132437e8d9f178d2ee66cf829f17722f145b34bb9977206ec5e94bb997a2124c1ef8d9f085615a4081806701161bac32286770d4e1bb45ea8b551b2e2f2406c80d701b60f2c5dc854516ae1404126844d098a0bf25eac2e51b7207745ea83cb04a624e430883d097ab09141328b570ed62f4e3088b5c979f022c21d8b5f01f22d6c5e88bb316a6040c24a8067037a1bac5e74bd185860b141638b5916ae081c1328b38979f2ecc5a98547037a10ec5af80f916b6040c5e64105858e12540338105096212ac5b38b63011605a45a981bd0a8e1bac5e6c67717930f2c0f34bc7853e2f1627e8bc382c22d3a5e0cbb316b6041412a803d00ee18b436c84b109562d9c5b1829f09fa2ef60af8b4e977705545a74bb983fe097411f4bb1893a2ec45b34bb781fe01da5dac2c916b92ece21f87c782d22bd228fc5170c9e0a221d4c2610a3e02021d2c33907520f3c1d28b530f8e06e430a8d4e8a3735c45a8422581120892234c05f036a06f40dd81b9036e2d9c5ae8b4f16a2128c035808f025a1514273851b069a34342344ad5846236246b6800115a92ec624c849516c62d94049835a934b38bc5a7440f84ba395a0bbc1d7087a10fc5af8b65094620b42a2801b006204c4207847302ed11a61f38034871f0e2c1c789a488cf03ec0f1446388c62f842338b6488c711a42318b628e3703fc38d84ca910712bc4414baf83fe0882441c8830b0600cc21c4bad84a2) (q (ReplayFast.packedGroup 6 0x12ec08140e582022d940e48af502d22d4c2a3849701fe038c5ab8065036a03945a781d703a22d745a882cf010e192433e81e681cb04045b2849703922bd40728b6101d6072c0e98b5d04c20d7a0e5c0e316ae072457a81cb058e2d6c6808b5503f22d440728b6101d60d046e882490cbe353411782618ad210da0e5cb51010e18540808b65092e03fc0718b57036a0d046c341c9817204045b280e516c203ac220835a817304045b280b909262d8c072826082070f0458040b982022d9407f81c902062d4c05c8af503962d740eb8b4f03b62d9c2a381d30c2a2d440718b5706823744580865f079635345ad8d0116aa07e4124822e839704045b280ff039202e457a81cb02062d4c0718b5700ca06d416786490cfa0d7c5a781d916ce151c0f3c3c103cd0d7e0718b5702022d9407f81cb036a0b3c0728b61068e36241228790839703945b080eb01162d8c1f58430817304045b280ff01c62d5c0e58087000200245a881d103a62d3c5ae88050171072e0818b5302022d9407f80e516c2038c5ab80eb0af633f45af81cb059e0b2c1638b5d16b22d6c0ed8b7116ce1d9423185470979072e0808b6501fe07240718b57036a38ea081c10116ca03fc0718b57036a05a40e581cd15ea2d3c4378b5c81ff03fc0818386869705a45a941c98ad203945b080eb086d004e128801281cb03945a7812783ae076430940e582022d9424a80e316ae06d40e48b530206039427e8b6703b607545ae8b510c2a0b3c1a383da81cb04045b281c916a6040c24a834b16ba074c5a88afd01c62d5c1638b5b06962d740808b6503922d4c24a8103024e2bd40718b571a022d54124834101c90d2e0808b6503922d4c24a8103024e2bd406b8d9706be2d520e4c10116ca12540718b5702d207240e781cd15ea2d445b38b5d01fe13f43bc42619a162d82080c0eb01ae1072071c0e30a3635fc0808b5b04c22bd41a586b7074a2d745b386330cfa0e645a983c1024a2d942ec83dd81d6035c26d43998396201c1cc410187ba03f608080fd070f1f1c5a9434b8a3635fc1c381b503ae074c2ac8b4f0c2a2d840a5834b0c350f761ee83cb077e2d4c0e68b5c87bb13243558db507b913261c380e30a1a13245b0825f16aa15fc34b8b59058a3852264c51b1afe038c286855916ba0b2417b825f070e2d5414984c916b115660da81d703a6076c5a786150f1a2d9a28dc62d07bb0e9457a826501c50e96071826304be2d6c5aa80fd16690e1e071825f01c62d541c383dc8733072c0e48398870f0e1c57a803d067214340da80fd00e618b468b8d7f074a07ac5ae43a583ae074c1ccc51b169d07ae07e83bf05922cdc1cc8291052607aa1c3c0e304760ce40b4826104ba054c5a98b55169e0e1c32f8d7116a2074c31c8b5d06be2d821c3cb5b16aa0ce428686cb0d5e0ee45ae86b3027a1ff40f5cb5906ca20620d0c43716c1038e2ac86d301ae007404080e3074a2d3a071c6d316a607345ae81c916a2143407580e901c603745658acd0412081c5ac838706da07a40f588c7126e0e440d0479181d6035c3d680808a1b1e442be824501ae03a4286479181d22bd42be865102c51b4e0748b388d6f07640e78b4f0c2f0e945a9455981d2054c2be8240883f18b46bf812087bb098c5ad43db810e361a1d4c2ab06390e960ee8145828a05aa1adcebf16bd0d2e2be8033086a1bf45b0431983ae05520b1c25716a9049607f8b9082230914259826504c6097c2be8af516b6058c5aa803d02222d8421f8495176e18b431986351b76345c36c8d7f0da619f43578125178212c45a98b67037a05361e58e40824b2bd40b18b5b05c217242c7827b16b21a5c30b833916c60f7c14f84530a0204945a7835116ba0efc164839b05ee0d941488818824b13f46b88b6716a207542a24111807a15f425984af19fa04445af858f08822edc3168dbb0da609ec5ac861716c6118c24983dd089d044617084af0b9103960b48b53020601a40a6856905f62d8c072811116b60b1c1e5812481cb12ac04982e318b203bc5b381d309fa2d440438e8d01ca2d641638b7116b505360fc816916a606e4034822f0d22344c753814d1a9e0f2c27e861516b62d9c047811118b103e607c835f16ba05a45a981b906322d5c1a586911a261bf40a6434b822601a43f78dd505860b1c5ac84a516b6186413683af083d0c6613282df022605a45a981b9172e33e4040835b16be00745b383db047e13f42b4834a81f30d7c5ae816916a606e4122824904a62e5c5ab8b5b01f20b7c08883a901022d7c5d88339003a0f6c11f856906322d941ad8b6709fa0d2e3c8814c86331ec41a585f701f22d7c1ed833905be2ec4088816916a62e5c0dc806905f610ec5b1842b0dbe344c0a68d4f074a13f430a87ff06322d9c0ea84a905690d7e0b48b530372019c2ac8b65092a040c44d8b5706be09141298b5b02220b4c040801d16710d7e033816916a606e424a810311362d5c19f83c11d4e291c32f86b706bd291e0b48b530372019c0a68d4f09fa002430a8b670c92023c0ea82c916b6044472c489b867e07e412482cf04561a446dc8d131b4200246a74559867e05a45a983c10372226c5ab81f904920b3c2ac822a8d670cfc1e082911c1a1aac359835e913705a45a983c1072a099472a83d116b6094c48a4807867e2d3a3e6c36d02f9) (ReplayFast.packedGroup 6 0x10e0218b59025e04c43548031005e0d7c04e4043806204b40978131017e00a401180b901de03245ab86a904ba03c40218b5d00ca2d440438045023a17dc3088b67038619243268d790e3a1bc40678b6303b316741c340cf83862b2c56683df0a0a1ae4229836906de1644708853e817f010c5ae80c916ae01940968b51010e011408e802915962b3406d849102a202fc5ac84af16c21a2c25884ab16ca2d9c5b181c3062a0f7c3248da11af2367c35c80cf053e0da41b7856b0ada383a0b7c25115e903e62578b60817f04b45a880bf038612c45b340bf892203245ab8065025a2d4404380450c9219346bc86f1017d033e3ac816115e902fe248811d005e12bc25884ab16c22d9c5b185050d720f7c05f404381922d5c032812d16a2021c0978045023a00bc1ca81c102a207646bc8043092212bc25884ab0c9a2d845b38b630de2141435c83df06da03e42294043826204bc3548029004602e407781d91af205440968b5103820e540648b57026204bc08e8031005e09741cc804316c60e040678d0916b214043e64043806205440968b51010e01140e080c916ae019409781310052008c05c80ef04ba371c6f981d90d9235e41ca811d005e2b2c1a580cf16b207f41b6804302de09e42fb817d07260d241a285510a0d0d2e032858f0bee167c1a5439982a204b45a880c916ae00c409781310052008c05c80ef04ba07646bc8395023a00bc5b3839916c61ae41b68b5906be033a1cccb5107020e1e22f845b0a56148a1c0c0650b1e16841a5c86916b1097612e8b67093a0cc621a8b6084bb10d45b0849516ca097424c8b6284bb0cc426885b5159d07660a8812d16a207040648b5700ca021c098812f008a19240ec849509262d845b1857708f50766018812f026204b45a881c1010e01140648b5700ca05443248029004602e424880ef04ba2d9c3568691072a00bc5b2842d1c9e044c5a98b5b15ea0f0c12782fd0b9607645b0849916c60cc42b486b516b2168406743318b920b0e2ce85f684bb12745b081d98aee10d20a8c023005202e407880ff01de12945b240f98b1e2d64067c381051d03260a88131025e00bc062c1f9048502fe229836508d1011616180c9005e031402280c90b7e0cc419c81d916c203242c780c5019e02fc1618031003600bc11f824504c62d6c16282c916b22d742cf85a106a217dc5b18b4f026a0f7c5a8834b15ea09745aa839d0cb21bb407c8411089e18945b2434b9c0200f4144c65116a9079e131823e83b3031401881d881930314161811d005e032425284af096212ac5b28b6116ce2d8c144824306720c540f38b4f09fa009c68a829e83cf00bc06282c30512090c096813106a22d7444881e6862b10fc5e78af485131714064c0c50586008c014802f017203bc064828f16b20b145ad857d0b920c5411f40c980520b0c01180b901de0314018801b005e235406481f90486172411f831507622ed45ad41f98b0217da064c0310052008c00d88d506ca0314161811d005e04c42758135169e117c5a88b63019215a42c18b6107021b6c3d740c984860ec43ab846e818b02fc161811d0062006c0118029005e02e45ab82cf058e0b2c5ae8b5b16b203141d08af501920d9446a837d16a207e414487eb056a2d5430885c916ce1aa4275845f16c6382452e86b883f32d5c1678b5d0f5e2d5c1658b590b422d8c2c782cf16ba03241be8b5106ca033c08e80310a0a1ae433686f108a60f7c3e58b6081932d5c1638b5b017200a416180c507422bd41678b5d004619045a980ef070e2d941658b59019e02fc018802f051e349418583bb066218441af85bf16ce04c421a8b4f160a2d82062cb5709562d8c2578b6107be12c45b38023070e2d941658b59058e2d6c1678b5d019e032c06480c50586047401785c105120a3c155836506fa2d545a881f90a0a1ae4333866d0c3a1b3401e853d15ea151c1a54387817212945ea435f8b3e17da166c2d7054203bc19082618962104a117cb5301e22d6c0dc833905c202e412c83cb1b321b2c0db822f1a9e344c3198b3516aa15f4328422f83720474001861501f618ea0f3c2cd16b1075e0e2806301fe075c0ed862d1b6a1b646bf8d4f0022220c5b084950eb208c42b4865b16b1076e07f876516be0f9c03a843f16c207662bf843483af07140038003007a353c5aa86610caa1b8c2b487590b062d820e8c06501fe094419e8dd51b7208c40dd81c503972ef45a941b5895e02e416b83a100321da2020c0b90ad201045ab82d304c612c42384041836a2bd42b4849501fe019c05c84b105ae1724308858f16ba072471e80ef16b2023c0fe804116a10726167806b169e071441441b5817205a41368b53172e0bec5b184a902070b5c1d041018202175c5ad41018ad20404081825316a9040e6cb80d90ca209345ab410197a2172c0b48b53177215a424a80ff00ce04045aa8d9701b2058432883cb169e2d5c17e83410d561a9c6dc83ec82032f4417285cb02d22d4c17d8b63092a03fc03380690426040c0808b5901b212a42e985a107e208341608288820712a4049849501fe019c05c80ef18b20b745ae8b59078626fa080c0890526351a072c57b09c5038e2bf8b56817306d40718b5702022d9407f80b903922bd40b48b5301ca2d9c0ec81db03aa2d3c5ae8b510c2a0b3c1a380871b0e))) (q (q (ReplayFast.packedGroup 6 0x5345b34103972e010c5b2816916a602e40da810316c20bec5b1415d80862d92082c0fd1791040e255810280ef061c5a8406796c22d5c033810516a9019e163806701fe124406d8007017212ac2588b6316ce022c1ef831502ba371c3758da11a9a18b46cf84290a3e0ce403b8d9715e905760de81c70395041616382e509562d8c2588b67062a022c07f8491020a2bd401e8bc10f2a06f45a9415185ca12ac5b184b116ce0c541ef808b03ee019c07f8491000e02e45658acd044e07fc1038b5516b20b14149815d1b8e36840b68df31b3e09ec214842b0b22147c27d84f909fa05d45a7836b0eb900c62578149017200c209ec365027901c65ad8091046e08e411d83cb04b203f40388b5d059205441438291166e0a220a8c33901fa001c1b2832d027a1b1c6da840e80e30774038886a82930524131880e829319545aa803d022a2d4c08c8b6500c203c43ce825700e6098c6da865b0b6e2d6411885870ef5047612780fd1d05038e5a781c5134903265ac864316a102fe170857d08e1019608b80448087010c5ad85d5094a12cc02280d301aa0364216811316a62bd40328b5701922d6405f8945067209641e580e316be00fc3e28ea70c65038e16380fd067208145aa820104b201841e5800700be0f9401a8b6307c6022c5b084991a92371c14886cb036e0a1a05fcb5b16a62bd45ab80bf169e001c05c81548193010c5ad84b3008a10b45a9811315ea12942ea806516ae02fc5a78007017232ec0218b5b058e09641e580fd09662b2c5668dd5104a36e435582f7052a1a8a05fc3410ebd01965ad825916a60f2c06c80fd0afa19442e48b550b1e2cd4589862d0d2e345c19c879d045e07ac3bd40458baa129426d4043894a046420e403184c611c2013c2d31671008e003802b003200b40498b6309322d842bd8718800f00c40648b6100ca2d440998135000e124424e849916ce2d8c28e82c308bd001e0138b67000e03f405f82d716b5001e0218b4f004e2d9c0be8043169e001c5ab834100862d3c022811d004606146c340238046022416e8b588047010c0718b4e800f0b840038af500ca2d4409a80310036008c014802f04ca08f411f85791145001e0648b6100862d3c0a4802716ce02fc022811d005e0544003817d838a2f4a0a8c02716ce01945a880b901162d8c254814f8a3a1512003c0631b0e193432383390dc6001c12185690eb105260138b67017e01945a880c916c2010c5a78063008a04740188023005200bc05c8b65029e128c5a980ef0372044c57a85450a0214745b1808b07be191432386ed007e00f42268b5f16aa118466240bf804600a405c80f101fe03bc2518b64804f01945a88027017e0ce4017815116ae0b7c1218135026607e205fc15116ae009c16f8043169e071c0648b6109fa01945a881350266011408e80bf1b6602240458b5916c60df441f85a30bed02fe01780fd029205f45ad402782a22d5c0178b5d017e009c07e8b5b05a605240bec56903cd009e5ae80c916c204740218b4f017e009c33086e31b1a05445ab81c709fa01945a8813300c601140178db3046200345ac842f05b215a41aa824282a305f45ad8043169e071c0648b6109fa011408e82d702a2177c0c2c06516a200c4017808901162d640c28b6282fb010c5a781c701922d8427e8045023a03f40be8af502d22d4c2ef802f0112022c5ac8b63037e168442541bf80ca2d440648b6100862d3c08e836506fa2d741a380271cfa04f20bec0fd02f9061625585a1051e061422f417d80862d3c02281c710510196032827916ae010c5a781bf008a00a405c82d702a205f41d0882915e905f60218b4f037e021c0648b6100c6011424884ab096212943268b6316ce2d9437183df09fa0c54214406580862d3c13c8b5706822d6c032827916ae03245b08043169e008c01480b902fa2d7412e8491092a2ec4077842d15ea1d7c5a9425d96b605f45ae80fd00862d3c0df808701922d84022811d0dfa36ca0bec06501fa09e45ab825d01922d840218b4f004600a405c8491092a03bc5b28113085a2bd43a18b5280cb03f413c8b5700862d3c0df80c916c2011408e803101da0b8c16e8b5d16b20d1c1b6806504ba05f424c850116c6170c22f42819c462d8a0a4c0c916c2010c5a7811d004600a405c80f101fe03bc5b284a3093e2d9c0a48b6284f300bc2be827901fa2d6c16981e684f3021c0218b4f037e0114031857d04f21924689811d005e0b8412183391a9d09e60648b6100862d3c0118029005e02e4248849d092a2d9c5b282e115ee393c12180ef022608bc57a425d80862d3c04381bf01c704740228d86819309740718043169e0d04064425d806210e4064833900862d3c01780ed048604b61a08b56819303242568b6700862d3c24881c709422d9407f811d008a129c5b1808b1b0d0326018843080ef01dc002822a817f010c40340658cd61b2c6f986671b7207f41a3827904560bac6f240438062033c198804305ae2d6c1708b57049a0b8c5ae82dd16b22c9c02182e116ae01940968b5105c62d7416e8b5906da07f416b8b5b01fa02fc0768087008a0474018868d1b7236946b58da1050205f424c858f0191033e098812f0d510326280845f16c502fe02180d9025a2d440118029038607045b38c5916b9010e05f8131025e00c4021843316c1) (ReplayFast.packedGroup 6 0x2d741a88b5704a201ec316861101790096009802316c2001c05c815501820ce4078800d15ea00945ab82cf040a2d5401885690bae09a42c64031802603c40068af5059e08145aa811516a606ec030813916be1f3c0968b58804b004c0068af5000e02e40aa8061029215a401b830316c5008e00380b902aa030400980db001a2bd40af8ebf0046046c0bc8bc28047001c05c8155002603c406d80d5001a2bd408c804716b633d45b48bd50592156c0728b56802700c45b084af00622d840068af5004a2d5c0118013169e07145ae80b900de18645ac80410c5a35b407b401380622d840378013004a2d5c0068af5049e001c05c8155067201043168d6d1baa2d6404888148083010c5b2803116c2003457a8013004a2d5c127803f06b5008e0118b59012200c45b0806f0172205401880f88047010c5b2802300622d84009802516ae0b1c0068af5049e03f40308089044a36842b48db5007e386c5af403f807e11045db402380c62d9c009802516ae0b1c07e800d15ea093c02080e316ba00c45b0806f00463162031c013004a2d5c16380fd001a2bd4127804101c62d740188b6100de02e424b849b16ca2d8c1718d908083001c05c80c102a900c60ae8417002600945ab82c7001a2bd412780fd0172019c21f849500622d6404882dd01de01ac5a780630efe0102031c1c500da2d72018c02516ae003457a8013049e105c033803116ba0b8c031806d169e12dc0478b5103861eba036c1c70f5d018e0128b57011212540068af5087e004c163824f01fa01060308d44806300945ab81fd001a2bd421f8013004a2d5c163824f01fa1774012833d16ad0096170815d0afa00945b08013017200c411f815108e100c60128b61002619445aa800d15ea095401e81210c6a1abc07e81110b9601045ac80310d2d01061628062806301b400982e5001a2bd405c830900e22f045a940258afe02e40804013801a2bd45ad8013004a2d5c169857f006100960068af504a22d6c009806f017203fc0128b6301263292012c02516aa03445ac8b5b008203fc05f804316ca004c037800d15ea02e424981d116ba0b54077857b0f6503fe5ad84af0025034605f804316ca2d6c009806f001a2bd405c8e3d024a1f3c25385cb16be2d8c01f84410e3500960218b6516b6004c0378041001a2bd405c8024817f010c5b28b5b002601bc020800d15ea02e4134826316aa2d5c012c0250c5a35b40fd8b59095e38f2012c00d15ea03fc7044013808603445b0804101722d940098b63004a2d640488e3516ae003457a8e230dc618dc21f80ff175900960098b6316c22d9406880b9004a2d5c13180be804b01040068af51c461b846a682510d69004e5b08b65092a003457a843f01fe034402080b9012638d45ab85d7004a04140098b58820b01040068af501720b4471e831f064201ac1558245169e2d541a08104804b034405c80931c6a2d5c5b080ff0082003457a82d701de00940a58b590b420a3c1d381c916b9052e24a800d15ea10fc07f80138596004a096c2311b7219fa092c2d1075103465b0804101a204b40a58041001a2bd41de814d16ae055c5a9804316ca12c40a78b67024a1b7a0abc00d15ea0f3c5ae825116da1a54371814f801a2bd402184ab05022d920a6c14d0c1a0104068857d1751053602080d1092203b40068af5063a172c2f08b6501fe10fc0a6821d16aa00f40ab81210c5a18dc36c86ff1c46133c5b184a916ce151c27e81ca829b00340a68af4827b00340b7412d80822d84068800d15ea04b409e814d84ae08745aa413d801a2bd430782b302c504b60208b6101a2003457a804316ca33bc2558b631c461b8c31b8121007a35845aa41258cfa0492068c24504d2098c5aa80d116ad048621f8bb681a3003457a803d000e02e402184b116ca2d9c07f8157087e147c19c81048083003457a812116ae04f4122826916aa00f40968b610082010c0d48b6505220342096c569025a2da45b2412d895e003457a813d04d22d5401e812116ae09142b480b919fa2d7c2208bb70c5a35b43b58b5d05aa04b2080c4af025901060908b57027a010c5b28313077a003457a826916aa00f4122843f00822edc5b3862d0c6635b433e876b024a04045ae40d1887e2edc317868501a1052e2eb82d7064104f62eb85690b1904b603780ef005a10e2090c5690172098c169847101c2203c03682cc820b2e2401e86928207082c11f4101879e2d4a072c69f16b9018e14982f8802304f40c3400d82d22d4c0b08b4f00c606e40218b6501fe0034122826d04ca09ac5ad8b5716aa2f441e583410fde1a446dc8d4d1a2619f43558d4f020a0bf400484bf1b8d00360218b6501fe05a45a98161169e06e4031810316b62f440068b610af611ec0728b6316ce192c2a38bcc801b010c5b2816916a60bec5b184ab02c22d3c05c800d09fa2d9c0088087029e2d42008c10316b62f440b08b4f00c605a45a981b900862d9407f84951b42363400684fd16ce0bec5b184ab0172151428e86110c2a04845ae400d82d22d4c0b08b4f00862d9407f810316b62f4424a81b9090600345d2879b09ae10ec008833916be10bc5d5856901b20904096400d82062d6c5e88161169e010c5b2849502d22d4c0dc80ff09060bec5b184ab011200240068b59029610bc16e85a11b1a15a42e4867b0202)) (q (ReplayFast.packedGroup 6 0x18a40094077941e01dc03dc809101a232203bc585142601dc2fe89fa80ef284c03b807b134103462eb8b7c80f7275c4f8840313f610845cd8b7280ef27ec4d883271426154c41b85f900ee23b450480d10c9e03dc31187410e021c4c5868a010a5601ec4f140f789be27c2068ca130aa625ec2c5892704521a3c398871f0ae610844eb4077941201dc4fd85351402174c3c7407793f601dc1d58cc3134216144f18601141e284c4eb840108422dcc4f8407787aa01dc0ee8847014e20dc0688a0880ef01dc42380f7074e20c207cc1dd053903de03b81ef05390396682807681c7029408d40d599c625ea068c489141d03362fd8342819711e456740c98142217a060c1730b2902fe27086c10a1604dc0d640bd89be27ea05cc5f90aa6343c1f040a1910a158203dc53913e101de4bd838b072626c405388ec80eb17040778543169901ce2fc85fb14d101c62a9876680df1c5c38887630e4a066c2a5406d8c7a184a035c5fb00cf181c3688ad11a75018e2d48cf080c3087411085af1bd9016629a8d3e808f15f43f340438bfa34bc38f84f4807f17ec1f7403d807a00fc4ab404193a6272420289ca807f178c01e83ff129d00f63e985e2806f01640504031821e0aa2013cd1b0c25009606980dd03e9008e2d58285057d004e26285cc802316c4160400f8bea0d52006c5530145002e2d582850b49002630280078bf62b5a002c2e30c7d000e23a83fb003e15d2000c00b169e00340a280010026003457a811516b60b1c5ab800504aa000c5aa40058002004c08a8b5b05922d741628b59058e2d5c065800b169e00145b080070c5a1bf428c4007802610b40068af5022a2d6c0028b61087e03c403d400580020b245ae82c516b20b1c5ab801301b6160c37d8ce68003002c5a7801301e2003457a8001019a001c002842c800f002c5a7800d0c2d0016239800516c2125c5b3858309c500160058b4f0026003424a842d0c2d000e0ff8245001a2bd412c802716b500060068af500022d5c001824504b2095c5ad8b5503fe009a001c031001200045ab800500162d3c00980f1001a2bd40308d7b000600f46c38b550672008a002c00701720224045808716b22d8c5a8820706fa12e441f818b0b56145c3074001827a00240058b4f002603c40068af500c22b2c566800f16b600441de80010c5a18cc31a80370cfa1abc5a982f70372119c3758393010e067a000c13d002603c40068af500e600940008004806f35b46bf800b169e004c0068af5000e07c407b8dd10191004609e800900162d3c008806d000900c60058b4f038e2d9c3088008804b004c0058b4f03722d4c21681c716ce03c40068af50eca01ec5af8bb310162d82002c00f16b604f40058b4f002603c406d800d15ea01843758da11af61c343168db9000a01ec11684210ad20682008c00b169e004c078800d15ea022404380c316b22d443c98d58801f002c5a7801301e2003457a811516a606e4414400980162d3c00980f101b6003457a806116ba07140128b5b02322d940048b57068e08140078b548013002c5a7800d15ea004c0128b5b022a2d4c0088b5d01e2096c5aa803d006235cc0398009083d00c60068af504b62d5401e801300162d3c08c8b65038a03c403082451a8221ec1048b59046236d40ed40258022003457a802504aa093c01b8b5503fe2d5a012c01301e2003457a800b169e2d740e2802506c62d5a012c011001a2bd4012803d16aa008e0ff801301b2008a012c00b169e2d740e2800d15ea018400980f11af600445ae800b169e0224000800916b200945aa8201006e107c0184037802603640068af5048a093c11e8b568063004c078800d00e62bd2012cb5d001a2bd4004800b169e071400980f1067e00fa008cb5d004a2d5c018801116be001c0448b59040e022c5b1801301aa1d145aa80090672002c5a781c501e2003457a803716b600fe6a78d57166900de0058013001a04540b5401180620024000833900162d3c0e2801301e2003457a801116b604645b284410cae01d2008c031010e2d44004833900162d3c0e28013001a2bd400380b9006e10b45a983c31a9e376c32f818d0d96004201bc33900162d3c0ac800d15ea18b412c803e80630ce40058b4f038a004c078800d15ea01843758da10cee3634018800b169e071400980f1001a2bd4030800701722d94216811916a62d6c6b883c302762d440bb84668063002c5a781c5001a2bd419c80310c3e2d6a018c01301e2003457a806100162d3c0e28da11b1a0ce400380b9022a05245a9823b1ae2075c5a8832d01f61c52007c0310dd636846c3862d1b72000c007876500ea08cc5af843f0ad233f45b04031802604645b2800b169e03c40068af5011200245ac8d4f0f9e344c5af86330ec90096005822706b1008e12f823c8017004c07880d901aa034c0068af5000e02e40aa80c100462d840128b5b00162d5c1a8834f16ba0b241df8259081e18b431a8d170d5e0bdc0188b5503fe132c5af81390ad21942018c291077e0b2419c801301b20a4c5ac8207050e0d941cd400b804a2d6c0118b61000e02e40aa80c10672004c078800d15ea0184113824f058e010c5b2811b087e07b403d811d0c5a35b405e822b001618446d08b5d0df2070403b402580462d8400380b902aa004c078800d15ea04645b2843f004a) (ReplayFast.packedGroup 6 0x35c09587db04c60c72003c0cd000e030400a8078818314bc34c8098800f13840068a75150614d40608343000e34ec09188f8813325ac04c8008819b0e2c4b5407989c2033403c85bf033501e60cc8078819b03344784079801a01e446c809911f501be025816300e601bc4e78cf3112e01cc00684e111c203045cd80cd871a003403c81bd143e14d450d406f946628c42708a3519e623d40068a2f0a6a01bc0038489031e0332037c53500de1b04393870103260a62037c19700de256a025c9cb02c601cc4d3804b13b206e40f5c9b503d625aa025c9cf13b206e40398cf309c2003402588e100f305cc3b780c11b6207ea025c1b913a601cc102817309c200343b0876f01821cdc314870f1b6214cc0d2861301160e542e78373136a1f942f6832b06520bd42b1856100f2012a102ccf311c105de0bb868883ff2a542df8a9283f72b4459641b9871207c41c68cf311ed058e4e481b903f616d4039816314ca28b45348a6d0aaa0814209853309b217940ff42059432081c225800d0412084a0b1c017037207ec2da807302c6081410b88451702081410b8a810aaa162c4a58405143a161453f87c30e621c7c2b84217880a162c0fc8953042e28941d5884715ca08544c7421789c200340ed85851521058e53e8a35151a138422582170a66058c4574217801a16e42098a8b144208262ab820883f707ec4e4417782ee1cea0fdc1fb1395084e2dc8a6a84130c9c2ff87410e92164a0fdc1b900e6274c2da82050412101454081fb14910826202800d09c207e45278389052d08161028a3083ff29b42aa844b0ca61d240ff820789ca298a0ffc00d03fe13620edc553064e076a102c1f9147106e64e481b9139d07fe3a08533064e104c50c41b983fe06e40fc8555089629bc3ea8ad314cd06e60dc800883ff06e45468a7d08962a3c54184c5117e29d20fec0171701051e2028147001107ee1c488aa828f112c0a341f9889610140a3419b8b82066a0fbc02f0b6506e62df89c91396274c20281b914fe1f0c39c87091a4629c20dcc9d315f206e44e9807303ee16343068893060a0f5c57282130a62109444541db8bfe2e1a0dcc9c90b7e069c00681db0b7e01cc0dc89cb03ef101400687a50e0e1c1439b87c3146e26341c5877483e30e2c1c48980837301cc51a898b151e0e2c00687630e5629d40dc8a828337005c56e819b0b1907ae0068ada83cf0e240da41db946229f45328a7f130e10641c581b483af0b5c085831e83a314ac68240bd8c060022006c6030c1202f40e88181139216d42df81d1030227544ec89d300822744262800c83a318144e741ad802e06b20e5c54f0eb6338a0c0c52b0d3104fe0c0813e8393005c40e839f050605b20e2c409042e11fa0e0c43d193906fe2ab8862837b0e3406041bb887a3192064c4030aa603220dcc5350e9906de1268b16836b17e443f41ad874e235c46441a182e60dc20cdc3110335067e185819b83e60f5a0ccc38b071a23620cac5a505ba2cea0c8c65b0df1029e2da80a682f305e43624185830a06540c88bca830b00040c78b8c82fb01044f683ff13bd05e65c18199031e2dd20bbc6a5054505be042808b16fd05b627584e90069058e2ab84d882bb154c38387370dce1cf42b28445049615ca0abc5b50b7e055c42e41598956002a0abc8df106622a414285cb11d6055c2a8815911860bd42e787550e6a15c444488da82b3237c41988a9050a17cc1bf88e90fbe1544475878902b2173c17287bb042611fc39888890e3e236c2ff856f11d6239c21088e082b322a43c287530e6611fc10987bb07660c1c2e080ee82af237c41988a9001612ac475828510ba1e243c288e9078a173c3a9873308fe084c3dd802305ae042c07783b50fbe0e0c419833506f61e7c309415194a223f40f08a88829f0a1472f414d8122205a0a5c3d307ae07cc0024149921e2434201890a827f04fc0d541458ba2184a09ec11909b504ee691876d0885010e02187230a9104e62a983e0825b256c4338ac8824b02542464121898e2e9a08eca0511d207844e0411b871a26aa08ac12f0631039646b8d2c80d3018c072403180d200c2088c30d0fe1043e0428b1c820b0e4c10c41018bf61d3a07bc5430a29035610e822104022dda030c0610581002600489f0817f105466e400993ae02fc50b8009138a02f41c489b1109a282406a80e51402278c1ff87a501ee1c1a06ac009017a21344e28389136203944f183ff141227ec3108a0f08922b1c3c0407780ee153a05eca0901aa278c05e84c113ad039e2968b0a817b275c06a89e313e2039c1ff80bd052d039e1ff8a09001227142f488e3106e11ac27884490e061c94073854f0a66078440f88ec81ab27c450789d708060354072883701ff17e407ec761052e1cdc2f5856081cb33cc05340d593ae283c2fc80bf142e00244e28a0911da0784263854f10b61ca447186290a56341406a40bf941e27ec4eb8585142610842fe862b0e7e1c0c42f89f080f718042108553045215ca03bc41b0e510026404880d0012232441b400993ae282403b8a170012278c50780130ea609cc4f84009801214ac0728a0900ee285c4f885fb0d06275a004c9fb1412280429a800911da14bc0728a0f0bf21d8c384871703de02fc4f8400980f626c450489fb140214d41c68173001227c207dc72901ef)))) (q (q (q (ReplayFast.packedGroup 6 0xd040fdc6f503f61e0c581421381a6037c18e420596821ea45a341bd837a28a20e0c1c10409082612c825704a231aa103cb1b163e10ec58c420596522c8c21d8b2483830704220843f193107060e08ca083ff2cbc21d8b3083f7110421e8c1082ef08540bb41f58e3e1c020f8c40315c6217a0f5c5fb0ec21cdc20185610bd60a5a0f4c4c307fe04ee210813a83cf024404682be83bf279c4e5842113dd076e26089e483b3342404d41c9922a08544b441c5898e2a7a035c3a700d500e601c81c8838717c40e1416f810e05ba08ac34d02290166302805883870fcc0ec41bf8bfa06fa0dec403144d06e64b7838b135106ce4e38389136504b609689c082e70ac419141118b5e05cc088419b96862dbc5a28c18833326b41c58976832f0e3c4b38968832705cc15d410982120af20c7c3ff1541060e0f9810082f7036c18f4175959e026a0b9c89d057905b606d80eb03e904a66958128825b0e244d640678712019a081c6070259003e007810282c70e244d4415382a60d6201bc485006e122a0a6c3b109fd051e2e385c5012904b63018a4481cf225c4d340b58bf21a6a04cc545004d01e617f8307012901ce1e7814480d70eac5cc812c80930cb41d884ef0306115200ac3210571001e00381ad002901060f9812a802b272c4da80070092010403485bd00e6162c4e9806b0a56193c07b85bb0a5600542d6800d0c161a944b5807907ee298404a84d1091e02d448b406b80d2005400686270e4a27444e689cf00d62382020c04900e60034073801513a61dd439687050082161404c404180821f0a073c049000e051c3c785a701cd051e02489d30b6a27240a389ce802f005c0a64151802e2b720a5c01702d9052600b814a828b005c0a24075802e01d2036c01700d9001600b8004826f005c5a6412d802e0eb2095c0170541049600b81e88247005c3744105802e0cba080c017051903be00b82a881a3005c32040cd802e0ad204bc01702f5025600b80ee806b005c01a406b83c21f82024c9cb136a2764024801500e623844e8800d03c21a8c45e87630e5607ac682852b139e1f844e6404993b2001c03489d31392012c4e8401587222382003c049002a001c2dd883d00d5001e02480150b76001c420806a800f033400380950a56012400a85b50b76137c0918b8f00d7005c0354095819a012400a858b134e001c0398585012a341404b89cd0202275204bc017012e0342080c5fd09be245c2a9800d12d6264c34783271aa102560248585139a137c04a8049002a03344d3800d024604145488a5f1446155420283270c020402091c0170bae2df441c8ae110a5041606684df134e01cc006804103b6264a066c017109e005402485bb00d7041456e40159396001c00a852b024500564e989a7002a01240038073012a162c4e881230b0a273426f85ad019a01ac5278939149a155445983f703a2260413a82150d1e1cc439d87210d4a165c1538449024901ae48b800913aa00343b7872103be155426f8297080e0ff43b1872b0bfa33ac194832b001a23843f281e1174e2b2403584970a760ba41798d66824701cc4d38015019a274c04a812314b622b453c412389be003414b8405139100564e58049000e14b432785bb024619e409583ab002904ae00b81ef0cf20ebc14641238092001c4d3807313a6330c296864f03e200343ba8705139a14e44e44105862e052a07ac1f3053903361c4838d11ed026652f853914ed02562da804880f3003414b84df139901264e589d9000e01e4024852b1a0a269c0cc8073001a274c3ba87050132170404a83f70183348c4e640958b52115c295810d09b901264ec8095009201cc00686270ea607bc07a83d6812b01e4003852b1a0a03344d3404980f211844d3800700e600340dc8049012a216442a8a511512054447e81d113222e4c3b7860b0d9e36c433a877100d634ec17782e70a66125c3098e21072a070c0828374812b26d403c89a7037201cc0068adb00e6001c03c89a70372012404a812b0246003446c81e100d60bd44858589131a079c1fe8407018104ae0068adb1311048e54188f913160784178806a812b01e40e88006809327644da89cd00e6269c03c81b919e6001c04a84df001a0d0c14b804907fa03061fb8073001a1d8439b876f0e42189c3a984610a021a8c56d85cf09660bd426e8149131e162415b87f7131a09dc37786870dae071204accf3037200345258a8313160bc44aa860b0ec612cc352870914ea33cc4c58d2308fa01ac1fb813703ba13740d98a8d012a09d415240799396274c4e4807914f6012c5394079880a137c29c8ae10e0e1cdc03c87c300962a142df8a8680f32b843e181fe80df1dc41e58422809710141f480138ea6004a003c073001a001c025858b00f216e44d3806f14ca29a44a38a1914d6081c060406f934e058c003804b00f201cc03789d280f30eac2eb83d280df16e44e78cc300de01e4270800d0182275203cc4e10b16253446585b912a2154c2ff812308c901be661858b11e224b42dc8a23143e01bc50d897f161a2bac347404b939601e44d389cf136a23844e881730095048e29a89488183154c19385ff045205d203cc1631986001a037c0170daa211c14e83af16f5012e09685351399001e4e589d90096058c039806f134e01e400389ce80f30eac209845501d2) (ReplayFast.packedGroup 6 0x1f455f8ab1045604ea03ec877141a10840608af30d0604b413d884c80cf019c679805880cf00340fe805910ee16240338ac115762ad45478ac310ba01f40e88abc80cf003400389f7001a016450284c7141a0304004827b0302019c2ae853513fd019e4838a4103422aaa02cc007017a016403381fd001a087450889f7138225dc2c282eb0c72283421085d718ea095c1248b31191e013432d8ba10536329a05ec067001a248a02cc1fd001a28142638105001a21dc4fb80590d06003430389c112ee072c4ff89ad029a0472033c1fd001a162c0338a1080fb181429a870b0f79019e0068589140a283443b89f7020a001c26384210bfa1a0c2e685e7161d00fe0bc8249033500562dc8190801b019c06f80d3003200ac006822100fa02f400a8585010208fc0db8b9d12e50056006807d00ce088400a8209007d02f6033800d0f56019c00687a7017a16143d080c90f6502f603e800d00ce088406f80d3064200543be86c3007d01f600680670442037c0698019005602043cc807d0b0a08fc2eb81b680fb019c049808f001a163403e80bd035e183429383ab0afa0d4a05ec0670032034c006858d0f32020411082130afa06da03ec27700cf003405e858500ce27ac03e89d1080627d4503885f084217f40ae407d92c6257c064894c80cf001c03381fd017a1614006819102c626ec4d5838900f9058e0d9825880cf07f40da80bd0b0a06fc00685f913ce272c0c8816313de26e44d480bf13b633cc47281e10b6a0024573825300cd06d600380bd0b0a09940068227123902f60df800d036a07f405e8a0b124227ac12f825313a209cc40940bd842a02f413389fd13b206cc12e4267845a001a05ec5f9139627cc0b186830c0e26a413d80bc842b00341328929000e100c3c080a101fe14cc27b821484cb003448d426181420a5a11dc72504d108b62018273098e1b942b38446842b24541c4891283e31d4c236854e83d716fc2c641bf83fa085401f810515ce096201fc00d020a001c18d821d0bf206fc12f803f04c22b7c34181eb13e500fe003831b0bf208b401f8a5305da2b7c34141bf847609940df86630ea623144ae81f112c1099649e81f1127d098617a82eb12f9097e4e889f503e227aa11dc94d12b207c44af422d930626040f88984837f06fc485421583fa082600689750bf208542c28209000e041410cc25f0d05085600680070432085448e891b044f0324492421992de25e40648970841325f410a8928837f17e4486803f880600fa007c00f06b106de0df8209036e2c520dfc2530492095c59041b5801a16320a9c227043103f6130822c817f100405f8138801b003407e89dd0f72099c07e800d13ba1ee40108153112503f600680fd0fe906ce26f88b0801b07f400640fd849e03f20cbc4c70a921d6c2e640a38c0e1a0a006c58b001901f62da840304f10036006807d049e058a03ec589001a01f40cb80a3049e27ac4e585f903661a0c3038603147a09ec55441b3898e17e40d980c100b21a0c30381d1155e09ec51f41b38b622a9c53584c700b234e455640a3814600320cbc00d049e01f4006858913d6028c23082450bf20ce44f783611372272c4b789e70d620fe421084c701820bc437680590012108c22889e908ae18e457840c1837e21ca051c24f13e50036006807d014616240b181970f861ce438480c11a4627d2060c7c30e721c241b380c0832f065c4ea40a390ba01a40d9400d801a162405140fd8bf2028407e40a38bf202843ba87050ec21cdc0da856113aa17ac44c400d8b1227cc0068a671566154c3e187310e3e2a8c2fe8862801b17e400684c70d06179c051400d801a06d4535403f807e179c2f4874b0ac902862f385e9001a028444c407d83ce01f20dfc751037d01f603e800702a7054c2c48163032e03241b389f482c721440248162832f0d9c503415390ba01240d9407d89a6102c00385890c7209fc11d826500f904164548049032d01fe63d8c7f087e081a03ec15300fa01fc0b083590ee62c1c1ab83b7020a025425583f484ff17e443f81eb156e1a0c559427b865a0ec413f42798666002213bc0e101ba08b62a2841283cf001c1168276835f08840f34091811e024404681af057d08860158019044109de20189da82a70ee40a9405380a6104213ac9af0712270a0b1c163137109c644a818a84db0c146bb426b8066223a0abc3bd0722055a134c3c70a9d098e472838d1351097e301825d8b7e00220e1c4ab03850446186811082b3002c0ac8458845b1004003422b845608b212dcb950d4106461d881911111046e08d88e684b316d400441f783ee082a12ac52b0cb90056048808d01a6037c00a425189be11aa04ecd0d013905ce2e185c10129015e02b8172841b07ac0034183841a212a0a8c06d075e16ec0c1815081f703ec5d1422583fe0f2c0dd41ff918208940ff424f8806001a125cafb0b91090e260854c838b130c0e2423b958a2bbc21f8aec80032d2c5a4800084730b84121423787762daa119c15f06b106ee3c584f3088206ea118c16d0601085e0aa816a807f1d8401f82970e6e09c20bdc217038103b6076817a845f03a406b831e80772f6c64e8c0d00762cfa0c7c18f156908b655883ff153d08ae2008403152d08a621e8c82844f1efc5ed843d17bd0896220843f197108663da8afe842f)) (q (ReplayFast.packedGroup 6 0x21602c85b500b216142c58087000d01b602c86d501ea04aa02cca03000e27a41b381ae805b131c0034025801a184c01285b9000e175c2da85bd010e1ddc1e881f302c50096309853300b20f34309802510e21512012c02d004a01b2016c08b001a184c0af816900ca14cc023810500b2001c2dc808502f60954205402581160034014802d01ba03840aa8431015e00940b281b0815f034c00c808101be0034015823d01c200b4045877709b6001c284840d02f61f62045c3d50c2614cc02c80070b6a16e4043c0850012021c1ae89bb1382270c044c0c91371021e48e891b0366248a042c00d00f1020e498892f126606cc49a4079932e26744ca80c9133d01660d0800d000e01640cb89a280b3068402c8197125101661ae89b9138e0d9c4e0403980fe05ec0c240238b5e1e3c0c940058a22026a001c1e5000a000c07c87870fba1f8c0d783970c1e086c29580230ce21fb43eb86f704fa20441ae858b0f2d008e45d851309ed00160018787035e00141c480870112086c3378db106ea0e5410d86750e5e184c2998ac8800b03e43f1400381f20444001808b00d200140ce8879111a210c1288860800b021c04588a113d6212443688648007008c0c680bb018e030c0418087011200e4255805900f2184c042810f186e0034084825b000a306c057800308be30d428085470a7a1b340a640af821e021c04485b5084e075c61a8c2f0a8e20bc3e482f1116d01e602c8039004602143088079001a02ba03cc089010e30c408785990b6a10940eb8c1b00f230ba057c25b021e02bc065878e815f176c5ca8d08810b16841454059807212ac042851d03aa17bc138806300b102163098afb03a600341dd4039804600e40f4808b010e02246198023051600e42cd85b5084a075c6108c3907961f8a03cc3c30fc500e6045808501122e7c0b7828b0072184c379859b1042065201cc085011602245cf816f001a1332011c08b010a022401c8111004601e40578b9f02de184c57d88dd017a00bc09a835f051d02be2558079022200e4057810f19e6184c05e8058815f008c08887d080f3008c0888039010e0214044807903aa05bc3e88b7880f30444011803900f212a42a24079811602140448b9f02de062c2f786f3005e17dc2cf884a804701a401c80850116008c0448b9f05060a140b7817102fe044422a4023822200e445380830046053c142810f0a0612ac0bf815900f209aa01cc0870116022405781e9007203dc296878f034e0abc61981bf03fa1a8207bc03910021fcc3fd8087011618140d285f90e2e1f8c3ee83890ec500e604181e9007207e44004039814a02ac07b878f00720abc2a08383076602520fcc083014a08040578087011602244538c33055e10940fc4201850a0e0c1da817283f317e4043808b0112229c6198ad918420ab461c81f907921dbc1ec870f110e069445241f9904620ac41381f9106907f60068b9483d3068c1cb860e81f303e40f2c1af0ff606760ce87130e0a1fe43f487f309ca2264400419d810e022c0d28cdf10e903e60d78083072e1e3c3c381e50f6e07f40e887d70fda03e40d687dc81f3021c045808501120e3419383770d7a1afc37b8673048e067407c881083cb0e5c3c7878707261fe40d687f30fd21f742fd86070d0620442da800903662002088c3970f1d005e00b811083c328444fb89ed03d2277a09cc9f313fa04e44f241d9925e162451541cf9bda0b0203fc07f040e11041144163839e058a0e5c2030402227c69040d981b237c206ac2c100a203520a2c0d1028907262578ae8838b233426088ce837f12ac22d419b928607844694175833605d2081c133020506d608b84d4817b074c05e41af836a00240df89d1035e28120dfc5bf140d06d650289f513d606cc4e841af93ea03244f541a1924200344b6899a833709540ec413990be221409c419187fe001a0c7c00d1cc106164b28910823b25d40f0811c830314b43274179878a083a0b8c37d05b5058e258809482bb121c7428dc0829b1a040f2414b846a08e209dc211029504b62fc8876824300344c9411d83922702005c3a30be6002a084c0d901ae0eea082c57b0c71040e1bd8336817b0dec2f74067839a073c30940598d421162024c0d901ae0eec22a400f805e006c111400d801e0034401400f80ce003c02c800d03fa28144fb89d30b0a28444f684c709be33cc20589df09a60ffc5778297009204b2033c059001e019c0068007140a27dc67989ed0b1a16bc3c789ff0a6a28342fe842102fa2dca000c001043e10ec0c280bd18450306263855c817b06143348bbe812f025c160407d9172081421f8441199d00560848192801f019c006807d03fa16144e989f70b7a18e42dd800f0bae248c08e8a0d0842315c129824d188e1944625400f80ce016400a85bd001a27b44fb84df10ee274c2c2815f001e073406880970b6a040c50680090bfa10842ab8171064a0d5c32d8651057101f6033800d03fa215c5028a110b1a274c43b821880cf162c033800d00fa2b0455d8a8f1542063c55a8d230e0e1b9c2c48cdd158501f602c807d04da019c00689f7001a28142c4800d000e07142698877009218e409686830c0e2bcc2108a4280fb003450880670816134c006887700b207f400381c50b1218e403e8ab914aa2a944848a9b02420ffc577407d838a) (ReplayFast.packedGroup 6 0x434269402b87ba08c410b401f804e007c62f87a2800f348c3b68017000d008e58785cc804301ac682401f879a1e8a00dc06b0022121200ac06b00220052003c443000d005e2108006802b149402c401188ae0162002c4e900b1000e1258001801a005c00080030042193c2d785bd0b16175400285bb0072175c0928091011d0016000800d002e001c0018181198617542da80210b5e102c2de85b90b161f9c008800503da049403383cd095a005400d801f00ea055427685f706f20afc028817b0032020a00ac0070102057c0bd80191221004600b80010006060466185b508ba0084327840b0b1616e40d180ab014a18e40918025070a0ab404940058002003400b8003030216d42dc813f000a007c0a08075035605fc276866508a9001600680030b16175c03040038002029c00b40018032000412a80050022000c00340118b16248a002c58b1231000e0088003000a22a405c860304b100462dc858b124900062dc86390b72003400b8011076a16d4015861101361754001858b0fce016400288a900020fdc00c80b112350006003821d002a000403f40158f82047400380010376057c01140019b8205a424380008023184c2da80110006003400b85bd01c900462dc81d50b6a00aa002c00d035a005a001c5b50b16003400b80030042193c2d785b90baa175c01a801100e612040568477007e18e40914003804a000c0068017035a193c2dd85bd004216bc2dc83b5012a033404886390816175400385b9037607fc00c81a10796066c4a0893f017e24ea001c00d002e193c29880050b7616e42de8241004216bc0a28015004a0ed4044837901de012c018826b0dba331402d81c9013a03c4003815503fe07040a9850f03f60b1c03e817b023e027c001403f807226dc0954039812e184a015c18919ca04cc01c40178116005c2dd8099024e019c2dc85b500f200ac024858b0bae001c31c80810baa01ec01ecb110821000610e804d0816001c0b380010f82006401e81c518fd00e669585f68047087401c40178b16005c2dd80570bae00fc0a48026802f16e42da825500da18e40038023002e16ec06e80d700ce02140938543125604dc20585290c2614942c588ef0a5a011c10e80b7027601ec027800111ce017c00c81a111a202fc469407b83fe07ec0e08225031d01b612d81be80af008c5cc858b004900fe3088024804709542c580170b6a01b4110826b0dba008c0df80570bae021401f818680af162c2eb802516ee184429240238b1616bc00b80571c4a14b400a8023053a0424012406d802e175c3f840178b6a060c14585af002e184c287860e80bf23fc466890311e6240403d8904802f09542da81830516005c30884cd021216bc27481bf0a4a14b42eb806c802f074400b829c806b008412a86dd04d6072c0ba8035015a017c2434097876a04aa049c3b5012501862d7806081271a740954091820e0352028c04d1a0201446f7408f861e038a046c52100b102260e680d1012d021e260800680f3007400d801f00ea0cdc27685f680eb007400f855e80d714ac02c404582260112025c11701dd010605d81ae8017012c0a783070082002c04982008083012c0a78307011e0102025c08d014a0804020c17f02e500fe2d78747025500ee29a80c1000d00ce0648006805707dc11c4017835a00ac0ee8033008214cc00b858b000e07bc09681af0112090c39288370e0600fc43e803a802f001c02081b50066138c03381ef03e605a40af840b0b1a005c006821d0fce00e2020c0330096104c079806700821632025c0330b16001c0ee81af011203ec01dca1502722842019c0670b8e162401d84130c26171431881f3006500ee2be803b075608ca01dc589004a16242e380670c6207cc2588033812a2e14035402b8b7e01e4003858b035a06bc044802b03c204e402580bf13cd00ae03c858b035e001c0d68089098201e400386390b16134c006824503e605a40b2815f081600ec0a58239005600bc019820b00ea13b201dc00d02f600ec04381d88113278400381ef025a277c044836701922a72044c2631532028c51d40798b6a07aa001c1c7000501ce18780a880db064c425801d0166073a01fc26301ce0ffc1318d230235000e0018d868033091400680470032022412281ea803302240048019005327cc4fe84df000e22c45084019800e022400c8079015e0e9c41b8009035e04b40368683037206cc0cc401980f202bc044824500320f3c5c280bc8033091403c80890122030c2c68073011e0064014808d0f12050c01f40c380f209140448221017902461228079011216340398221012102f6039858c8177001c45e81da80f3001c044807906ba271c4dc89c1045a06ba057c245004901ee03d81f510bd022603c835d015e27042c28007138602244dd40af801a091401283a701172e3c0a8407980f20482043c3ff037901e600680871346161403c4087801a06bc4ca822d133901ce01283af033e051a036c9fd13ee08b44f3405993fe0164006899880b301644de80871035016602c806d00ce0ebc2eb83d080db016403680fd00e616ec045407380e6016406d80d30201022e0358777025501ce02c858b011601b410e80fd0fce06b40b480f300e606dc48f408b8b0a0162043c58b00b102160e981d50c2501b602c806d00ce0a74042406d80da))) (q (q (ReplayFast.packedGroup 5 0x46000802d0a6a00d4002cb73049e2842001c6130066008c035801100ba000c0348d0501b612ac027808d000a0054243815d00aa05aa00ac02b00a605aa008c06b0b52006c00880150a6e040c01b40338052005c00080230966036402284a500ca17240d7816b008600ac29a80248053002c0118001035e2854506806713de093c1f480a10e4a01b42a7400b809a008c00480290096137c0054029809600cc01f40258002134c03585a9002200a2011c5890011006608c80488013002400c8001008e001c1ee802500d2009c02c8d0280330184039808703c6001a004c019001201c401e803909be008a039c019123101be1ee806e80e30064491406f808e001a036c24f041a0fa41e4820e80cf06bc0168a14808f0064023405d804e03ac0014047925200b4030403d808e0e44461402b80ba39740a1840b00d200f2009c0130055007e009801e80c7004c11840618026068202fc01303510166009810880af004c11b4051802608ba027c01302d9009e0098026809b004c4dd404b802626e2024c013063d011e0098914807f004c4e0403b802603b201cc0191239008e1278260800f00640008007006a24a42c48a11142a00fc4fe40078072001c4f38019123a16244fc89f70aa6093c05080b507d205e2003c019000e162400484df1246093c459825c8013006448d40078c7200e40d7812d000e27bc00b8af300de0f141e38076800f00e40d784df000e283412780a107d208ec14b4007835e17f400b800700760fdc127819113be006c0118008807f093c0034039802600e44dc89bb09be00042c6803f0017004c52b824f014203fc4598275116a22040058a58807f004c003824f1381006e2d4801a8073004c00c85891229008e2ab8022806b00044f94031847209ba014c5c10061004e0d7803f0b16004c4f389fd007227da009c1af005200fc2c580bb0b1200d400989db000e2782009c1af010e00d401f8589002627cc0038a14802700a426981af010e00d401f85890c72102c0098ccd0e06348c0ef403f803200d40148919123a246c4918d230e0e1cdc01f858500e2249201fc91b035e00e449440358052079c0be4029805206bc016803503de0f5c172806900c600246798603025a108c0dc8039033100a601f803500c6002419d8028807f00d40f783d705ca01a467980630012330c508897d125205dc4d94035806a04b40d6883b035a06bc0008a11135a00b40234035800217e40d78035007200b401f81ad1352011e30386a2807f06b41314039805a093c1f4872503e100d64fe89f309be093c45980090b7e27cc12789fd09be13c4383873d142a17f400b862a8063) (ReplayFast.packedGroup 3 0x1bc0aa400f819e000a005c0030016045418c82df005e04c4062400b8006002c2bc8589001e01bc599400f8d7617dc074812f02a9002e001800b105a184a005c02f04710026007826e800b0584001c0150012181409680030002002c0118005000e134c06c8069094a17240ab86a313f900560008003002a2e2c0034015801200041ee801e801300040118015000e0f7406c80450012009c02b8d6f004a00ac0b540098002005400384d300d6011406c8023001201a46828063003205ac01580250252050c02d801d00610056001800580022e2a001c001005217f400b8033000e01040d7802d002200d400185330009)) (q (ReplayFast.packedGroup 2 0xf740098b33025e39742fb8d2b0746007c0124007800e2e2c00780670012002c00b85fd035e0044010400b89a6002a004c0090076005409e800b8082001a004c00300160014004882d0632184a00ac003001e139c028803b1666055409e812f1cba17dc695801b0f46017c08581c3090d003e0018589001e) (ReplayFast.packedGroup 0 0x340008003001e1632001c003001e00140af815b09ce002400584b5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27225 : (runProg 6 (evenMask 217) (s27225,get4 s27225 0) p27225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have good : Claims4 f s27225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5393 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z7242,Z1724,Z1724⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z190 u100 100),(R (R Z4566 u106 106) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5683 u100 100),Z1049,Z1049⟩,⟨Z1968,Z7546,Z1968,Z1968⟩,Z3475⟩,⟨⟨(R u7 Z342 7),(R Z5003 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z6756,Z1212,Z1212⟩,Z2295,Z3707⟩,⟨⟨Z631,(R Z5235 u100 100),Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z6927,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u119 Z2652 119),Z4052⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z5448 u100 100) u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1773,Z7301,Z1773,Z1773⟩,Z3323⟩,⟨⟨Z270,(R Z4623 u112 112),Z270,Z270⟩,⟨Z1088,(R Z5740 u114 114),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z7613,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3527⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5081 u26 26) u90 90) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1233,Z6807,Z1233,Z1233⟩,(R Z2342 u125 125),Z3757⟩,⟨⟨(R Z678 u46 46),(R (R Z5323 u26 26) u90 90),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1578 u63 63),Z6985,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u119 Z2761 119),(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4480 u100 100) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R (R Z5545 u106 106) u114 114),Z968,Z968⟩,⟨Z1831,Z7377,Z1831,Z1831⟩,Z3378⟩,⟨⟨(R u7 Z306 7),Z4712,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R (R Z5840 u112 112) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z7713,Z2041,Z2041⟩,Z3596⟩,⟨⟨(R u76 Z477 76),(R Z5121 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1349 28),Z6860,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u127 Z2441 127),Z3787⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1612 28),Z7068,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u127 (R u119 Z2865 119) 127),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4523,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z5659 u100 100),Z1002,Z1002⟩,⟨Z1924,Z7463,Z1924,Z1924⟩,Z3430⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6425,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u57 Z2089 57),Z3649⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5162 u107 107),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u26 26) 28) u60 60),Z6894,(R (R u28 (R (R Z1418 u12 12) u26 26) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u26 26) 28) u60 60)⟩,(R (R Z2581 u52 52) u54 54),Z3839⟩,⟨⟨Z774,(R (R Z5368 u26 26) u90 90),Z774,Z774⟩,⟨Z1680,Z7158,Z1680,Z1680⟩,(R u116 Z2923 116),(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4298 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5399 u26 26) u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z7265,Z1735,Z1735⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4576 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z5690 u100 100) u112 112),Z1072,Z1072⟩,⟨Z1973,Z7572,Z1973,Z1973⟩,Z3495⟩,⟨⟨(R u71 Z362 71),(R (R Z5023 u107 107) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1221,Z6761,Z1221,Z1221⟩,(R Z2316 u46 46),Z3713⟩,⟨⟨Z647,(R (R Z5251 u100 100) u112 112),Z647,Z647⟩,⟨(R u62 Z1504 62),Z6939,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u124 (R u116 Z2701 116) 124),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4434 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5458 u114 114),Z926,Z926⟩,⟨Z1787,Z7326,Z1787,Z1787⟩,Z3335⟩,⟨⟨Z289,Z4640,Z289,Z289⟩,⟨(R Z1102 u54 54),(R (R Z5757 u106 106) u107 107),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2018 71),Z7637,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3546⟩,⟨⟨(R u65 Z421 65),(R (R Z5085 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z6813,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2347 u125 125),Z3761⟩,⟨⟨Z696,(R (R (R Z5330 u26 26) u90 90) u106 106),Z696,Z696⟩,⟨Z1585,Z7010,Z1585,Z1585⟩,(R u126 Z2806 126),(R Z4154 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4487 u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z972 28),(R Z5590 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z7405,Z1871,Z1871⟩,Z3386⟩,⟨⟨(R u7 Z312 7),Z4908,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),Z6007,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z7776,Z2052,Z2052⟩,Z3610⟩,⟨⟨(R Z514 u12 12),(R (R Z5129 u100 100) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1359,Z6869,Z1359,Z1359⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3805⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1620,Z7076,Z1620,Z1620⟩,(R u119 Z2874 119),(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4532 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1009 116),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1937,Z7476,Z1937,Z1937⟩,Z3446⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,Z6577,Z1187,Z1187⟩,(R u121 Z2126 121),Z3658⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5195 u26 26) u90 90),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1455,Z6901,Z1455,Z1455⟩,Z2613,Z3861⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z7183,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2943 57),(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4303 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R (R Z5405 u26 26) u90 90) u114 114),Z859,Z859⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z7273,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4594 u107 107) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5698 u100 100),Z1076,Z1076⟩,⟨Z1977,Z7582,Z1977,Z1977⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R (R Z5073 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,Z6787,Z1225,Z1225⟩,Z2323,Z3735⟩,⟨⟨Z654,(R Z5255 u100 100),Z654,Z654⟩,⟨(R u62 Z1516 62),Z6953,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2738,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4446 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5524 u100 100),Z942,Z942⟩,⟨(R (R Z1813 u100 100) u107 107),Z7334,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3353⟩,⟨⟨Z294,(R Z4658 u112 112),Z294,Z294⟩,⟨Z1114,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1114,Z1114⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7667,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3582⟩,⟨⟨(R u65 Z428 65),(R Z5093 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z6832,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2396 u106 106) u112 112),Z3775⟩,⟨⟨(R Z703 u94 94),(R (R Z5336 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1592 127),Z7041,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u126 Z2818 126),Z4170⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4494 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),(R Z5595 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1896,Z7427,Z1896,Z1896⟩,Z3413⟩,⟨⟨(R u7 Z317 7),(R Z4915 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6077,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z7803,Z2072,Z2072⟩,Z3619⟩,⟨⟨(R u76 Z522 76),(R Z5133 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,Z6885,Z1384,Z1384⟩,Z2507,Z3826⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5356 u26 26) u90 90) u100 100) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7112,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4242⟩⟩,⟨⟨⟨Z141,Z4544,Z141,Z141⟩,⟨Z1025,(R (R Z5672 u100 100) u107 107),Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),Z7504,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3455⟩,⟨⟨Z334,(R Z4954 u100 100),Z334,Z334⟩,⟨Z1197,Z6631,Z1197,Z1197⟩,(R (R Z2157 u44 44) u46 46),Z3670⟩,⟨⟨Z605,(R (R (R Z5199 u26 26) u90 90) u107 107),Z605,Z605⟩,⟨Z1469,Z6912,Z1469,Z1469⟩,(R (R Z2635 u52 52) u55 55),Z3874⟩,⟨⟨Z798,(R (R (R Z5378 u26 26) u90 90) u106 106),Z798,Z798⟩,⟨(R u65 Z1703 65),Z7199,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2961 121),(R (R (R Z4274 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z5444 u100 100) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1767,Z7294,Z1767,Z1767⟩,Z3319⟩,⟨⟨Z266,(R Z4602 u107 107),Z266,Z266⟩,⟨Z1081,(R Z5714 u106 106),Z1081,Z1081⟩,⟨(R u7 Z1990 7),Z7605,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3519⟩,⟨⟨(R u71 Z370 71),(R (R Z5077 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1229,Z6798,Z1229,Z1229⟩,Z2332,Z3741⟩,⟨⟨Z663,(R (R Z5319 u26 26) u90 90),Z663,Z663⟩,⟨Z1574,Z6968,Z1574,Z1574⟩,(R u119 Z2748 119),(R (R Z4128 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4472 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,(R Z5528 u100 100),Z948,Z948⟩,⟨(R Z1817 u107 107),Z7347,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3372⟩,⟨⟨Z298,(R Z4674 u114 114),Z298,Z298⟩,⟨(R Z1123 u94 94),(R (R (R Z5796 u107 107) u112 112) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2033,Z7705,Z2033,Z2033⟩,Z3589⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5115 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1341,Z6851,Z1341,Z1341⟩,Z2406,Z3782⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),Z7060,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 (R u119 Z2856 119) 127),(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4503 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z987 28),Z5643,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1919,Z7438,Z1919,Z1919⟩,Z3424⟩,⟨⟨(R u71 Z321 71),(R Z4925 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6271,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u112 112),Z7824,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3642⟩,⟨⟨(R u76 Z574 76),(R (R Z5150 u106 106) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6889,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u57 Z2521 57),Z3830⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z7146,Z1659,Z1659⟩,(R u119 Z2914 119),(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4559 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1044,(R (R Z5676 u100 100) u107 107),Z1044,Z1044⟩,⟨Z1960,Z7533,Z1960,Z1960⟩,Z3470⟩,⟨⟨(R u7 Z338 7),(R (R Z4996 u100 100) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,Z6740,Z1205,Z1205⟩,Z2200,Z3677⟩,⟨⟨Z621,(R (R Z5203 u26 26) u90 90),Z621,Z621⟩,⟨Z1484,Z6920,Z1484,Z1484⟩,(R u116 Z2643 116),Z3878⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z7222,Z1715,Z1715⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5394 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z7245,Z1726,Z1726⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z194,(R (R Z4568 u106 106) u114 114),Z194,Z194⟩,⟨Z1054,(R (R (R Z5687 u100 100) u112 112) u114 114),Z1054,Z1054⟩,⟨Z1969,Z7547,Z1969,Z1969⟩,Z3488⟩,⟨⟨(R u7 Z343 7),(R Z5006 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z6757,Z1217,Z1217⟩,Z2306,Z3708⟩,⟨⟨Z635,(R Z5237 u106 106),Z635,Z635⟩,⟨(R (R Z1497 u94 94) u125 125),Z6932,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u119 Z2658 119),Z4056⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5449 u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1776,Z7302,Z1776,Z1776⟩,Z3325⟩,⟨⟨Z272,(R Z4624 u112 112),Z272,Z272⟩,⟨(R Z1098 u54 54),(R (R (R Z5754 u106 106) u107 107) u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2012 71),Z7618,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3531⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5082 u26 26) u90 90) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1234,Z6810,Z1234,Z1234⟩,(R Z2344 u125 125),Z3758⟩,⟨⟨Z687,(R (R Z5324 u26 26) u90 90),Z687,Z687⟩,⟨(R Z1579 u63 63),Z6986,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2764,Z4148⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4483 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5572 u114 114),Z969,Z969⟩,⟨(R (R Z1839 u44 44) u52 52),Z7383,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3382⟩,⟨⟨(R u7 Z308 7),(R (R Z4905 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5854 u114 114),Z1129,Z1129⟩,⟨Z2042,Z7718,Z2042,Z2042⟩,Z3606⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5122,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u28 Z1350 28),Z6863,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u127 Z2443 127),Z3789⟩,⟨⟨(R u7 Z720 7),(R (R Z5347 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z7069,Z1614,Z1614⟩,(R u127 (R u119 Z2866 119) 127),(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1003 116),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1925,Z7468,Z1925,Z1925⟩,Z3441⟩,⟨⟨(R u71 Z327 71),(R (R Z4941 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6427,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u57 Z2091 57),Z3651⟩,⟨⟨(R u76 Z583 76),(R Z5173 u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u60 60),Z6895,(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u60 60),(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u60 60)⟩,(R (R Z2582 u52 52) u54 54),Z3840⟩,⟨⟨(R Z779 u12 12),(R (R Z5369 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z7160,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2939 57),(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4299 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5400 u26 26) u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z7266,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4578 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R (R Z5693 u100 100) u114 114),Z1073,Z1073⟩,⟨Z1974,Z7573,Z1974,Z1974⟩,Z3498⟩,⟨⟨(R u71 Z363 71),(R Z5061 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z6773,Z1222,Z1222⟩,(R Z2318 u46 46),Z3716⟩,⟨⟨Z651,(R (R Z5252 u100 100) u114 114),Z651,Z651⟩,⟨(R u62 Z1509 62),Z6940,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u124 (R u116 Z2710 116) 124),(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5468 u106 106),Z938,Z938⟩,⟨Z1788,Z7327,Z1788,Z1788⟩,Z3341⟩,⟨⟨Z290,(R (R Z4650 u112 112) u114 114),Z290,Z290⟩,⟨Z1103,(R (R Z5762 u106 106) u114 114),Z1103,Z1103⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7654,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3547⟩,⟨⟨(R u65 Z422 65),Z5089,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z6823,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u126 Z2382 126),Z3762⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1586 127),Z7011,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u126 Z2807 126),(R Z4156 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4488 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R (R Z5592 u100 100) u114 114),Z973,Z973⟩,⟨Z1879,Z7416,Z1879,Z1879⟩,Z3388⟩,⟨⟨(R u7 Z314 7),(R Z4909 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z6029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z7782,Z2053,Z2053⟩,Z3611⟩,⟨⟨(R Z515 u12 12),(R Z5130 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,Z6871,Z1378,Z1378⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3806⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5353 u26 26) u90 90) u100 100) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u28 Z1623 28),Z7077,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2878,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4534,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1012 116),(R (R Z5667 u100 100) u106 106),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7490,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3447⟩,⟨⟨(R u71 Z331 71),(R (R Z4947 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,Z6579,Z1193,Z1193⟩,(R u121 Z2128 121),Z3661⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1458,Z6905,Z1458,Z1458⟩,Z2629,Z3866⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5375 u26 26) u90 90) u106 106) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),Z7185,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R (R (R Z4268 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4322 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5408 u26 26) u90 90),Z864,Z864⟩,⟨(R (R Z1763 u106 106) u114 114),Z7278,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4596 u107 107) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5699 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z7585,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3505⟩,⟨⟨(R u71 Z367 71),(R (R Z5074 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,Z6788,Z1226,Z1226⟩,Z2325,Z3737⟩,⟨⟨Z655,(R (R (R Z5315 u26 26) u90 90) u100 100),Z655,Z655⟩,⟨(R u62 Z1520 62),Z6963,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2740 u54 54) u55 55),Z4108⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z5525 u100 100) u112 112),Z943,Z943⟩,⟨(R Z1814 u100 100),Z7337,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3355⟩,⟨⟨Z295,(R Z4660 u112 112),Z295,Z295⟩,⟨Z1115,(R (R Z5769 u106 106) u112 112),Z1115,Z1115⟩,⟨Z2030,Z7673,Z2030,Z2030⟩,Z3583⟩,⟨⟨(R u65 Z430 65),(R Z5096 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z6833,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,Z3776⟩,⟨⟨(R Z704 u94 94),(R (R Z5337 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1594 127),Z7047,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2821 u114 114),Z4172⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4500 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z981 28),(R Z5614 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1897,Z7428,Z1897,Z1897⟩,Z3415⟩,⟨⟨(R u71 Z318 71),Z4916,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6079,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7809,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3620⟩,⟨⟨(R u76 Z525 76),(R Z5134 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6886,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u57 Z2509 57),Z3827⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7122,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u119 (R u116 Z2905 116) 119),Z4244⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4554 u106 106) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1028,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1028,Z1028⟩,⟨Z1951,Z7506,Z1951,Z1951⟩,Z3456⟩,⟨⟨(R u7 Z335 7),Z4955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1199,Z6635,Z1199,Z1199⟩,(R (R Z2159 u44 44) u46 46),Z3671⟩,⟨⟨Z609,(R (R Z5200 u26 26) u90 90),Z609,Z609⟩,⟨Z1470,Z6914,Z1470,Z1470⟩,(R Z2637 u52 52),Z3875⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5379 u26 26) u90 90) u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z7209,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2962 121),(R (R (R Z4275 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),(R (R Z5445 u100 100) u107 107),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1768,Z7295,Z1768,Z1768⟩,Z3320⟩,⟨⟨Z267,(R Z4604 u107 107),Z267,Z267⟩,⟨Z1082,(R (R Z5719 u107 107) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z7606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3521⟩,⟨⟨Z386,(R (R (R Z5078 u26 26) u90 90) u106 106),Z386,Z386⟩,⟨Z1230,Z6799,Z1230,Z1230⟩,Z2334,Z3750⟩,⟨⟨Z664,(R (R (R Z5320 u26 26) u90 90) u112 112),Z664,Z664⟩,⟨(R Z1575 u63 63),Z6974,(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R u119 Z2749 119),Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4474 u100 100) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z5532 u106 106),Z952,Z952⟩,⟨Z1819,Z7364,Z1819,Z1819⟩,Z3373⟩,⟨⟨(R u7 Z302 7),(R Z4682 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u94 94),(R (R Z5804 u107 107) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2035,Z7706,Z2035,Z2035⟩,Z3593⟩,⟨⟨(R Z462 u12 12),Z5116,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1343 28),Z6856,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2408,Z3783⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z7061,Z1600,Z1600⟩,(R u127 (R u119 Z2859 119) 127),(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4504 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z997,(R (R Z5654 u100 100) u107 107),Z997,Z997⟩,⟨Z1920,Z7455,Z1920,Z1920⟩,Z3425⟩,⟨⟨(R u71 Z322 71),(R (R Z4937 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6325,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7834,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3644⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5151 u106 106) u114 114),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1393 u123 123),Z6890,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u121 Z2547 121),Z3831⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z7147,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2916 116),(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4560 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1046,(R (R Z5677 u100 100) u107 107),Z1046,Z1046⟩,⟨Z1963,Z7539,Z1963,Z1963⟩,Z3471⟩,⟨⟨(R u7 Z339 7),(R Z4998 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,Z6741,Z1206,Z1206⟩,Z2206,Z3689⟩,⟨⟨Z623,(R (R Z5204 u26 26) u90 90),Z623,Z623⟩,⟨Z1485,Z6924,Z1485,Z1485⟩,(R u119 (R u116 Z2645 116) 119),Z3879⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z7232,Z1717,Z1717⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4283 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4294 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5397 u26 26) u90 90) u112 112) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z7259,Z1729,Z1729⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R Z5688 u100 100) u112 112),Z1058,Z1058⟩,⟨Z1971,Z7552,Z1971,Z1971⟩,Z3489⟩,⟨⟨(R u7 Z344 7),Z5007,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1219,Z6758,Z1219,Z1219⟩,Z2310,Z3710⟩,⟨⟨Z644,(R Z5238 u107 107),Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),Z6933,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u124 (R u116 Z2697 116) 124),(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4430 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z5450 u100 100),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1777,Z7314,Z1777,Z1777⟩,Z3326⟩,⟨⟨Z287,Z4635,Z287,Z287⟩,⟨(R Z1100 u54 54),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7620,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3534⟩,⟨⟨(R u1 Z405 1),(R (R Z5083 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,Z6811,Z1235,Z1235⟩,(R Z2345 u125 125),Z3759⟩,⟨⟨Z689,(R (R Z5327 u26 26) u90 90),Z689,Z689⟩,⟨Z1580,Z6987,Z1580,Z1580⟩,(R Z2770 u125 125),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4484 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z5573 u114 114),Z970,Z970⟩,⟨(R (R Z1842 u44 44) u52 52),Z7385,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3384⟩,⟨⟨(R u7 Z309 7),Z4906,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5999,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z7720,Z2044,Z2044⟩,Z3608⟩,⟨⟨Z493,(R Z5127 u100 100),Z493,Z493⟩,⟨Z1352,Z6864,Z1352,Z1352⟩,(R (R Z2449 u107 107) u112 112),Z3801⟩,⟨⟨(R u7 Z722 7),(R (R Z5348 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1617 28),Z7074,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u127 (R u119 Z2868 119) 127),(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4527 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1006 116),(R (R Z5664 u100 100) u106 106),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1928,Z7469,Z1928,Z1928⟩,Z3443⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6469,Z1182,Z1182⟩,(R u57 Z2095 57),Z3653⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5193 u26 26) u90 90),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1447,Z6896,Z1447,Z1447⟩,(R Z2585 u54 54),Z3841⟩,⟨⟨(R Z780 u12 12),(R (R Z5370 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z7176,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2940 57),(R (R (R Z4265 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4300 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7267,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4591 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R (R Z5694 u100 100) u114 114),Z1074,Z1074⟩,⟨Z1975,Z7575,Z1975,Z1975⟩,Z3500⟩,⟨⟨(R u71 Z364 71),(R Z5063 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,Z6785,Z1223,Z1223⟩,(R Z2320 u46 46),Z3722⟩,⟨⟨Z652,(R Z5253 u100 100),Z652,Z652⟩,⟨(R u62 Z1510 62),Z6941,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4442 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5522 u100 100) u106 106),Z940,Z940⟩,⟨Z1790,Z7329,Z1790,Z1790⟩,Z3351⟩,⟨⟨Z292,(R (R Z4652 u112 112) u114 114),Z292,Z292⟩,⟨Z1105,(R Z5763 u106 106),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z7661,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3548⟩,⟨⟨(R u65 Z424 65),(R Z5090 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),Z6824,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2384 126),Z3763⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5334 u26 26) u90 90) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1588 127),Z7016,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2812 126),(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4490 u100 100) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R Z5593 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1893,Z7417,Z1893,Z1893⟩,Z3390⟩,⟨⟨(R u7 Z315 7),Z4910,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z6031,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z7798,Z2054,Z2054⟩,Z3613⟩,⟨⟨(R Z518 u12 12),(R (R Z5131 u100 100) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,Z6875,Z1379,Z1379⟩,(R (R Z2479 u44 44) u64 64),Z3808⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1630 u64 64),Z7089,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1015 116),(R (R Z5668 u100 100) u106 106),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7495,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3449⟩,⟨⟨(R u71 Z332 71),(R (R Z4948 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1195,Z6603,Z1195,Z1195⟩,(R (R Z2131 u106 106) u107 107),Z3663⟩,⟨⟨Z599,(R (R Z5197 u26 26) u90 90),Z599,Z599⟩,⟨Z1461,Z6909,Z1461,Z1461⟩,Z2633,Z3868⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),Z7190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2946 57),(R (R Z4271 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4326,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R (R Z5409 u26 26) u90 90),Z877,Z877⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z7280,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,Z3317⟩,⟨⟨Z247,(R (R Z4598 u107 107) u114 114),Z247,Z247⟩,⟨Z1078,(R Z5702 u100 100),Z1078,Z1078⟩,⟨(R u7 Z1984 7),Z7599,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3506⟩,⟨⟨(R u71 Z368 71),(R (R Z5075 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1227,Z6793,Z1227,Z1227⟩,Z2326,Z3738⟩,⟨⟨Z657,(R (R (R Z5317 u26 26) u90 90) u106 106),Z657,Z657⟩,⟨Z1553,Z6964,Z1553,Z1553⟩,(R (R Z2741 u54 54) u55 55),Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z944,(R (R Z5526 u100 100) u114 114),Z944,Z944⟩,⟨(R (R Z1815 u100 100) u107 107),Z7338,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3357⟩,⟨⟨Z296,(R Z4662 u112 112),Z296,Z296⟩,⟨Z1118,(R (R Z5776 u106 106) u114 114),Z1118,Z1118⟩,⟨Z2031,Z7675,Z2031,Z2031⟩,Z3585⟩,⟨⟨(R u65 Z431 65),Z5098,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z6834,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2402,Z3778⟩,⟨⟨Z705,(R (R (R Z5340 u26 26) u90 90) u100 100),Z705,Z705⟩,⟨(R u127 Z1595 127),Z7054,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 (R u119 Z2853 119) 127),Z4178⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4501 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5619 u107 107) u114 114),Z982,Z982⟩,⟨Z1899,Z7431,Z1899,Z1899⟩,Z3418⟩,⟨⟨(R u71 Z319 71),Z4917,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7818,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3627⟩,⟨⟨(R Z545 u107 107),(R Z5138 u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6887,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u57 Z2512 57),Z3828⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7139,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u119 (R u116 Z2910 116) 119),(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4555 u106 106) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1032,Z1032⟩,⟨Z1954,Z7515,Z1954,Z1954⟩,Z3458⟩,⟨⟨(R u7 Z336 7),(R Z4967 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,Z6713,Z1200,Z1200⟩,(R Z2160 u44 44),Z3674⟩,⟨⟨Z611,(R (R (R Z5201 u26 26) u90 90) u112 112),Z611,Z611⟩,⟨Z1471,Z6918,Z1471,Z1471⟩,(R u119 (R u116 Z2640 116) 119),Z3876⟩,⟨⟨(R Z808 u112 112),(R (R (R (R Z5383 u26 26) u90 90) u107 107) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1706,Z7212,Z1706,Z1706⟩,(R u121 Z2963 121),(R (R (R Z4276 u26 26) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4346 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R Z5446 u100 100),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1770,Z7299,Z1770,Z1770⟩,Z3321⟩,⟨⟨Z268,(R Z4608 u107 107),Z268,Z268⟩,⟨Z1084,(R Z5722 u107 107),Z1084,Z1084⟩,⟨(R u7 Z1995 7),Z7607,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3522⟩,⟨⟨Z387,(R (R (R Z5079 u26 26) u90 90) u107 107),Z387,Z387⟩,⟨Z1231,Z6800,Z1231,Z1231⟩,Z2336,Z3754⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5321 u26 26) u90 90) u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1576 u63 63),Z6975,(R Z1576 u63 63),(R Z1576 u63 63)⟩,(R u119 Z2757 119),Z4139⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4476 u100 100) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R Z5542 u106 106) u107 107),Z964,Z964⟩,⟨Z1822,Z7371,Z1822,Z1822⟩,Z3375⟩,⟨⟨(R u7 Z304 7),Z4694,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R Z5825 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2036,Z7707,Z2036,Z2036⟩,Z3594⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5117 u106 106),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u28 Z1346 28),Z6857,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2425 u63 63),Z3784⟩,⟨⟨(R u7 Z714 7),(R (R Z5344 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z7062,Z1606,Z1606⟩,(R u127 (R u119 Z2860 119) 127),(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4516 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R Z5655 u100 100),Z999,Z999⟩,⟨Z1921,Z7461,Z1921,Z1921⟩,Z3427⟩,⟨⟨(R u71 Z324 71),(R (R Z4938 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6327,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R (R Z2082 u100 100) u112 112),Z3645⟩,⟨⟨(R u76 Z577 76),(R Z5154 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1399 28),Z6892,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨Z758,(R (R (R Z5366 u26 26) u90 90) u112 112),Z758,Z758⟩,⟨(R u1 Z1666 1),Z7152,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2917 116),(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4562 u106 106) u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1047,(R (R Z5681 u100 100) u114 114),Z1047,Z1047⟩,⟨Z1965,Z7540,Z1965,Z1965⟩,Z3472⟩,⟨⟨(R u7 Z340 7),(R Z4999 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z6742,Z1207,Z1207⟩,Z2207,Z3691⟩,⟨⟨Z625,(R (R Z5205 u26 26) u90 90),Z625,Z625⟩,⟨Z1487,Z6925,Z1487,Z1487⟩,(R u119 (R u116 Z2646 116) 119),Z3881⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z7233,Z1720,Z1720⟩,(R u57 Z3032 57),(R (R (R Z4286 u26 26) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4295 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5398 u26 26) u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z7260,Z1732,Z1732⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4575 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5689 u100 100) u112 112),Z1070,Z1070⟩,⟨Z1972,Z7554,Z1972,Z1972⟩,Z3491⟩,⟨⟨(R u71 Z361 71),(R (R Z5015 u106 106) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1220,Z6759,Z1220,Z1220⟩,Z2313,Z3712⟩,⟨⟨Z646,(R Z5250 u100 100),Z646,Z646⟩,⟨(R Z1499 u125 125),Z6938,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u116 Z2699 116),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4431 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5454 u106 106),Z917,Z917⟩,⟨Z1782,Z7320,Z1782,Z1782⟩,Z3331⟩,⟨⟨Z288,Z4636,Z288,Z288⟩,⟨(R Z1101 u54 54),(R (R Z5756 u106 106) u107 107),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2016 71),Z7636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),(R (R Z5084 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z6812,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2346 u125 125),Z3760⟩,⟨⟨Z693,(R (R (R Z5328 u26 26) u90 90) u100 100),Z693,Z693⟩,⟨(R u127 Z1583 127),Z7003,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 Z2800 126),(R Z4152 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4486 u100 100) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R Z5589 u100 100) u107 107),Z971,Z971⟩,⟨(R (R Z1844 u44 44) u52 52),Z7404,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3385⟩,⟨⟨(R u7 Z310 7),Z4907,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z6005,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z7770,Z2047,Z2047⟩,Z3609⟩,⟨⟨Z512,(R (R Z5128 u100 100) u106 106),Z512,Z512⟩,⟨Z1358,Z6866,Z1358,Z1358⟩,Z2463,Z3803⟩,⟨⟨(R u7 Z723 7),(R (R Z5349 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1618 28),Z7075,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R u127 (R u119 Z2869 119) 127),Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4528 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1008,Z1008⟩,⟨Z1931,Z7474,Z1931,Z1931⟩,Z3445⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z6471,Z1184,Z1184⟩,(R u57 Z2100 57),Z3656⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5194 u26 26) u90 90),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1450,Z6898,Z1450,Z1450⟩,(R (R Z2586 u52 52) u54 54),Z3854⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z7182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2942 57),(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4302 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7272,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5695 u100 100) u114 114),Z1075,Z1075⟩,⟨Z1976,Z7581,Z1976,Z1976⟩,Z3501⟩,⟨⟨(R u71 Z365 71),(R Z5067 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z6786,Z1224,Z1224⟩,Z2322,Z3733⟩,⟨⟨Z653,(R Z5254 u100 100),Z653,Z653⟩,⟨(R u62 Z1515 62),Z6951,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2719,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4443 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5523 u100 100) u107 107),Z941,Z941⟩,⟨Z1791,Z7332,Z1791,Z1791⟩,Z3352⟩,⟨⟨Z293,(R Z4654 u112 112),Z293,Z293⟩,⟨Z1112,(R Z5764 u106 106),Z1112,Z1112⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7662,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R Z5092 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z6831,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2394 126),Z3764⟩,⟨⟨(R Z702 u94 94),(R (R Z5335 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1589 127),Z7022,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2813 126),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4492 u100 100) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R Z5594 u100 100),Z976,Z976⟩,⟨Z1894,Z7420,Z1894,Z1894⟩,Z3412⟩,⟨⟨(R u7 Z316 7),(R Z4914 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z6053,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z7800,Z2055,Z2055⟩,Z3615⟩,⟨⟨Z519,(R (R Z5132 u100 100) u114 114),Z519,Z519⟩,⟨Z1381,Z6884,Z1381,Z1381⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3823⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z7101,Z1640,Z1640⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4542,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),(R (R Z5669 u100 100) u106 106),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7498,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3451⟩,⟨⟨(R u71 Z333 71),(R (R Z4949 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1196,Z6611,Z1196,Z1196⟩,Z2145,Z3665⟩,⟨⟨Z602,(R (R (R Z5198 u26 26) u90 90) u106 106),Z602,Z602⟩,⟨Z1464,Z6911,Z1464,Z1464⟩,(R (R Z2634 u52 52) u55 55),Z3873⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z7196,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2948 57),(R (R Z4272 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4330 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u26 26),(R (R Z5412 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1765,Z7293,Z1765,Z1765⟩,Z3318⟩,⟨⟨Z263,(R (R Z4600 u107 107) u114 114),Z263,Z263⟩,⟨Z1079,(R (R Z5710 u106 106) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z7600,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3517⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1228,Z6795,Z1228,Z1228⟩,Z2330,Z3739⟩,⟨⟨Z658,(R (R (R Z5318 u26 26) u90 90) u107 107),Z658,Z658⟩,⟨Z1565,Z6965,Z1565,Z1565⟩,(R Z2744 u54 54),(R (R Z4127 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,Z4458,Z35,Z35⟩,⟨Z945,(R Z5527 u100 100),Z945,Z945⟩,⟨(R (R Z1816 u100 100) u107 107),Z7340,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3359⟩,⟨⟨Z297,(R Z4663 u112 112),Z297,Z297⟩,⟨Z1121,(R Z5780 u106 106),Z1121,Z1121⟩,⟨Z2032,Z7699,Z2032,Z2032⟩,Z3586⟩,⟨⟨Z440,Z5102,Z440,Z440⟩,⟨(R Z1282 u90 90),Z6850,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2403,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5341 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),Z7055,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u119 Z2854 119),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4502 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R Z5638 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,Z7437,Z1905,Z1905⟩,Z3422⟩,⟨⟨(R u71 Z320 71),(R (R Z4921 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6269,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2079 u100 100),Z7820,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3635⟩,⟨⟨(R u76 Z573 76),(R Z5142 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6888,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u57 Z2518 57),Z3829⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7145,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u119 (R u116 Z2911 116) 119),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4556 u106 106) u107 107),Z164,Z164⟩,⟨Z1041,(R (R Z5675 u100 100) u107 107),Z1041,Z1041⟩,⟨Z1959,Z7516,Z1959,Z1959⟩,Z3469⟩,⟨⟨(R u7 Z337 7),(R Z4979 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,Z6725,Z1203,Z1203⟩,(R (R Z2162 u44 44) u46 46),Z3675⟩,⟨⟨Z620,(R (R (R Z5202 u26 26) u90 90) u114 114),Z620,Z620⟩,⟨Z1472,Z6919,Z1472,Z1472⟩,(R u116 Z2642 116),Z3877⟩,⟨⟨Z811,(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),Z811,Z811⟩,⟨Z1712,Z7221,Z1712,Z1712⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),(R (R Z5447 u100 100) u112 112),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1771,Z7300,Z1771,Z1771⟩,Z3322⟩,⟨⟨Z269,(R Z4610 u107 107),Z269,Z269⟩,⟨Z1087,(R (R Z5732 u112 112) u114 114),Z1087,Z1087⟩,⟨(R u71 Z2007 71),Z7612,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R Z5080 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z6801,Z1232,Z1232⟩,Z2339,Z3756⟩,⟨⟨(R Z677 u46 46),(R (R Z5322 u26 26) u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1577 u63 63),Z6976,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u119 Z2758 119),(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4478 u100 100) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z966,(R Z5543 u106 106),Z966,Z966⟩,⟨Z1825,Z7372,Z1825,Z1825⟩,Z3376⟩,⟨⟨(R u7 Z305 7),Z4698,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R (R Z5838 u112 112) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z7712,Z2038,Z2038⟩,Z3595⟩,⟨⟨(R u76 Z467 76),(R Z5118 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1347 28),Z6858,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2427 u63 63),Z3786⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5345 u26 26) u90 90) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1611 28),Z7063,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u127 (R u119 Z2862 119) 127),Z4212⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4520 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1000 116),(R Z5658 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1923,Z7462,Z1923,Z1923⟩,Z3428⟩,⟨⟨(R u71 Z325 71),(R (R Z4939 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6359,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2086 57),Z3647⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5158 u107 107) u112 112),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6893,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,(R Z2556 u114 114),Z3837⟩,⟨⟨Z772,(R (R (R Z5367 u26 26) u90 90) u114 114),Z772,Z772⟩,⟨(R u1 Z1672 1),Z7153,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2920,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4564 u106 106) u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1048,(R Z5682 u100 100),Z1048,Z1048⟩,⟨Z1966,Z7541,Z1966,Z1966⟩,Z3473⟩,⟨⟨(R u7 Z341 7),(R Z5002 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,Z6743,Z1209,Z1209⟩,(R Z2210 u44 44),Z3696⟩,⟨⟨Z628,(R Z5210 u100 100),Z628,Z628⟩,⟨(R (R Z1495 u94 94) u125 125),Z6926,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 Z2649 116),(R Z3927 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z7235,Z1723,Z1723⟩,(R u57 Z3033 57),(R (R (R Z4290 u26 26) u90 90) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27225 ok27225)
