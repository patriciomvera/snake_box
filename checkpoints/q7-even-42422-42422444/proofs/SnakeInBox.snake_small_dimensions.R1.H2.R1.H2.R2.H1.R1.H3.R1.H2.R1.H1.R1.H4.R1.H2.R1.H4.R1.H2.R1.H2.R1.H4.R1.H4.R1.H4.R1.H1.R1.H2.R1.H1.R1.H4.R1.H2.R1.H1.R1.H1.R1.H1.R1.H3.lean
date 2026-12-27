import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822176177757792567324) (lf 90117) (lf 90117)) (node (lf 1026915284316102818) (lf 128657088397396) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 58829979623499) (lf 974903)) (node (node (lf 647185) (lf 11274879016) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 1044931879700398088) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 101553310987325458780586000) (lf 3326247)) (node (node (lf 810733705035423890) (lf 8412535051706494795828) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388643) (lf 909817289648668694) (lf 12282388643) (lf 12282388643)) (lf 12765570287955625001034) (lf 3359079)) (node (node (lf 87971467526284) (lf 102261024423994) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819325087) (lf 7674755355251759988778) (lf 12819325087) (lf 12819325087)) (lf 127558718603428) (lf 6862945483724127797272))) (node (node (node (lf 1597603) (lf 810733702887145500) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 119854821277786) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1053955576194228418) (lf 3227907)) (node (node (lf 927837191354318982) (lf 1026913080728879144) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768634470564) (lf 5682263784414951669772) (lf 96768634470564) (lf 96768634470564)) (lf 14295916691) (lf 3473717)) (node (node (lf 18143619768329) (lf 8412670159695316156468) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691307031) (lf 7453340374375221149722) (lf 3691307031) (lf 3691307031)) (lf 6510321749) (lf 3375485)) (node (node (lf 14966579355) (lf 116556286296136) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1044943977952362558) (lf 15235326147) (lf 15235326147)) (lf 13355938164705535475754) (lf 7896017195049270280216))) (node (node (node (lf 40133852209157) (lf 963856088607408156) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318121824421) (lf 983142) (lf 97318121824421) (lf 97318121824421)) (lf 114912724033677) (lf 3293455)) (node (node (lf 11879456905) (lf 8633913990591875072044) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 936825693675896844) (lf 11879702695) (lf 11879702695)) (lf 6376054807) (lf 3350935)) (node (node (lf 87971199090824) (lf 128654940913716) (lf 87971199090824) (lf 87971199090824)) (node (lf 8120623129) (lf 1044943975939096608) (lf 8120623129) (lf 8120623129)) (lf 122610177982670) (lf 83571943997464)) (node (node (lf 2885984291) (lf 125352379449416) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 1044957173300052048) (lf 125908377247941) (lf 125908377247941)) (lf 7315497005) (lf 954846689523990552))) (node (node (node (lf 1155085) (lf 774711502937882664) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 8781316786604770230280) (lf 58827831877675) (lf 58827831877675)) (lf 7449862223) (lf 3326235)) (node (node (lf 945853788618653843) (lf 8634040091381441675308) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 97318524526761) (lf 7453205263087864905748) (lf 97318524526761) (lf 97318524526761)) (lf 6510272537) (lf 3211601)) (node (node (lf 981886983818403986) (lf 8043744286519220420662) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104466155454618) (lf 1044931881713664038) (lf 104466155454618) (lf 104466155454618)) (lf 15772459235) (lf 117656804573256)) (node (node (lf 55528357437477) (lf 13691043916) (lf 55528357437477) (lf 55528357437477)) (lf 113263053914246) (lf 13651122103079349665842) (lf 963853891194765336)))) (node (node (node (node (lf 155659) (lf 6641602571436743295004) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8412697199984778100822) (lf 1368103) (lf 1368103)) (lf 99740291233317385788735498) (lf 991351)) (node (node (lf 647199) (lf 8412634124301227360296) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 7453367386077380771848) (lf 24741897609229) (lf 24741897609229)) (lf 114912791199888) (lf 3260715)) (node (node (lf 954862087519273109) (lf 837768494790950964) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482805) (lf 909831583300042774) (lf 1482805) (lf 1482805)) (lf 122610245066955) (lf 3441003)) (node (node (lf 4228128799) (lf 102262635233338) (lf 4228128799) (lf 4228128799)) (node (lf 12819243169) (lf 1044949474168406058) (lf 12819243169) (lf 12819243169)) (lf 61029808136231) (lf 756688308335345688))) (node (node (node (lf 2483101701) (lf 918820090991411228) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1053962167626055770) (lf 819750800901554310) (lf 819750800901554310)) (lf 1679437) (lf 3178761)) (node (node (lf 3288473613) (lf 6862999537914772619308) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 6272559594774731063308) (lf 1433647) (lf 1433647)) (lf 14698569923) (lf 3227961)) (node (node (lf 204823) (lf 963869282746941492) (lf 204823) (lf 204823)) (node (lf 105015642841255) (lf 1044946174559731738) (lf 105015642841255) (lf 105015642841255)) (lf 6241820701) (lf 3473789)) (node (node (lf 87046200935750735069642768) (lf 1053959967663112264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 1044946177378304068) (lf 14161633475) (lf 14161633475)) (lf 131407411765419) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 10469769244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 909818392046288934) (lf 128104984289447) (lf 128104984289447)) (lf 112713499443340) (lf 3293461)) (node (node (lf 14027202705) (lf 963864884029227052) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1044925282898968588) (lf 12819226795) (lf 12819226795)) (lf 135804653068487) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 954863182198407222) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120508441) (lf 7453232293481722200100) (lf 8120508441) (lf 8120508441)) (lf 122609909481630) (lf 83571944390680)) (node (node (lf 11208532131) (lf 128650914381896) (lf 11208532131) (lf 11208532131)) (lf 125358554316997) (lf 16040935598) (lf 1053925882802536472))) (node (node (node (lf 95118293082253) (lf 810740299956912168) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 5903651732698609958920) (lf 102816082665643) (lf 102816082665643)) (lf 16040730831) (lf 3211553)) (node (node (lf 83417800140907063963435012) (lf 1026915279752134700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 7453232284685629177876) (lf 11879686289) (lf 11879686289)) (lf 6510256201) (lf 3440987)) (node (node (lf 18143888236557) (lf 8412697182392592056374) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124085) (lf 7674755353052736733222) (lf 4094124085) (lf 4094124085)) (lf 15772442787) (lf 981902375571374166)) (node (node (lf 88255274378863047984037892) (lf 13691191372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453701) (lf 1859795) (lf 83569729601560)))) (node (node (node (node (lf 548883) (lf 8633850931400998748188) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 117654590062678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 120410282221763) (lf 7449862207)) (node (node (lf 1302673) (lf 7896161319033439420456) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651596) (lf 1044943974328483848) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1728595) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 1026919677798449204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 127556636950550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122060489244826) (lf 3482023)) (node (node (lf 6375596059) (lf 981896874993221704) (lf 6375596059) (lf 6375596059)) (node (lf 12752126112) (lf 1044943977012838448) (lf 12752126112) (lf 12752126112)) (lf 15638233256) (lf 774702703623634968))) (node (node (node (lf 2483200005) (lf 918820092333621276) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 835680) (lf 22542605918217) (lf 22542605918217)) (lf 44535388872717) (lf 3326217)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 7305577262904345001996) (lf 7449485359) (lf 7449485359)) (lf 51132995510293) (lf 3391803)) (node (node (lf 2214797321) (lf 8412697181293080428596) (lf 2214797321) (lf 2214797321)) (node (lf 135252682399922) (lf 1071984264998666266) (lf 135252682399922) (lf 135252682399922)) (lf 53332690034767) (lf 3383707)) (node (node (lf 10805829785) (lf 14630469704) (lf 10805829785) (lf 10805829785)) (node (lf 46734412161093) (lf 1044949476047454278) (lf 46734412161093) (lf 46734412161093)) (lf 130857655943338) (lf 819738701508034584))) (node (node (node (lf 756688309946753158) (lf 6641602578033813061672) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104447385737) (lf 5903588682303826657288) (lf 128104447385737) (lf 128104447385737)) (lf 5436465223) (lf 3277079)) (node (node (lf 1812111379) (lf 94566053642284) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7453340366678639755276) (lf 16040583343) (lf 16040583343)) (lf 135254360342726) (lf 3342663)) (node (node (lf 120407194837147) (lf 1053942375476953142) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1044931881579446308) (lf 1531963) (lf 1531963)) (lf 53332555735073) (lf 963869285364187188)) (node (node (lf 11476983971) (lf 8634058123372137234508) (lf 11476983971) (lf 11476983971)) (lf 56630151012419) (lf 131407344681134) (lf 112160387203096))) (node (node (node (lf 94568470151309) (lf 8412535045109425029160) (lf 94568470151309) (lf 94568470151309)) (node (lf 129205167038635) (lf 1044923083607244808) (lf 129205167038635) (lf 129205167038635)) (lf 14966972615) (lf 3195173)) (node (node (lf 117108257235091) (lf 94566053838892) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8781505944386189901844) (lf 3691421747) (lf 3691421747)) (lf 5704851481) (lf 3342687)) (node (node (lf 85837127663780156267462668) (lf 12214599734) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 1044949473899970598) (lf 4094074909) (lf 4094074909)) (lf 13134604257418382426180) (lf 119855828107354)) (node (node (lf 99517413499043) (lf 117661971955796) (lf 99517413499043) (lf 99517413499043)) (lf 44535120453641) (lf 991349) (lf 125354526933016)))) (node (node (node (node (lf 1335431) (lf 810733699665920028) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 117655798071382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 129206509461699) (lf 210014103650366)) (node (node (lf 1695879) (lf 8634031081983163662376) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8781587002582412951560) (lf 97318390292621) (lf 97318390292621)) (lf 6107586627) (lf 3309873)) (node (node (lf 84023517546408279781031942) (lf 918833288083767348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148048020) (lf 7453223280784909303834) (lf 12148048020) (lf 12148048020)) (lf 6510321755) (lf 3252619)) (node (node (lf 10805829787) (lf 13690830920) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1044949474571059248) (lf 5033746499) (lf 5033746499)) (lf 15638233256) (lf 8633850929201975492632))) (node (node (node (lf 581639) (lf 8043735265026314502172) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 983136) (lf 3288670245) (lf 3288670245)) (lf 100344827939109294114897932) (lf 3162383)) (node (node (lf 10805715085) (lf 8412535047308448284716) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 1044916486805815308) (lf 4228243495) (lf 4228243495)) (lf 117112082825364) (lf 3211583)) (node (node (lf 87971199090824) (lf 12080382004) (lf 87971199090824) (lf 87971199090824)) (node (lf 3691421721) (lf 7453277327278972731424) (lf 3691421721) (lf 3691421721)) (lf 6376087631) (lf 9060286475)) (node (node (lf 10805780625) (lf 128649974775880) (lf 10805780625) (lf 10805780625)) (node (lf 97926681079912863791333380) (lf 8191291228506517274698) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742797) (lf 819738703118647320))) (node (node (node (lf 106507) (lf 7895981175048344272936) (lf 106507) (lf 106507)) (node (lf 1044928033423917192) (lf 1044912088490803208) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6375989323) (lf 3195163)) (node (node (lf 12013707411) (lf 954857685445673004) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1071984264059142156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5839167561) (lf 3342667)) (node (node (lf 120409073868947) (lf 954863183003811894) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834534455804051482) (lf 1071984265669754916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6913040483) (lf 100064618807350)) (node (node (lf 15235113123) (lf 13690994764) (lf 15235113123) (lf 15235113123)) (lf 98531217821735768226848774) (lf 974899) (lf 954846691940007960))) (node (node (node (lf 112161730035853) (lf 918826688061177896) (lf 112161730035853) (lf 112161730035853)) (node (lf 837765199746654370) (lf 1044926382142177288) (lf 837765199746654370) (lf 837765199746654370)) (lf 1712209) (lf 3211559)) (node (node (lf 99516339658901) (lf 128654404042796) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 909811792090447894) (lf 12550840499) (lf 12550840499)) (lf 8120967193) (lf 3391845)) (node (node (lf 88521223348365) (lf 128655075131446) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 7453340383171314171946) (lf 4228341815) (lf 4228341815)) (lf 13134604257418382180388) (lf 6346382606463792283672)) (node (node (lf 125905692598437) (lf 14227865684) (lf 125905692598437) (lf 125905692598437)) (lf 4899512329) (lf 2023543) (lf 6346436651858344083484))))) (node (node (node (node (node (lf 155653) (lf 756690505747988508) (lf 155653) (lf 155653)) (node (lf 1026919682362613922) (lf 1053958869091172436) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 99739700883462732043010058) (lf 7986667575)) (node (node (lf 385035) (lf 92367030386728) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 7453340364479616499720) (lf 1417261) (lf 1417261)) (lf 12396576851988690042896) (lf 3162411)) (node (node (lf 954848893111279762) (lf 100067638165556) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12282388627) (lf 909818389160312854) (lf 12282388627) (lf 12282388627)) (lf 12765570287955625000986) (lf 3424615)) (node (node (lf 1302559) (lf 954865382027067450) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8191264189316566958122) (lf 12819292335) (lf 12819292335)) (lf 1044961022799544484) (lf 756688305114120216))) (node (node (node (lf 106663500726406) (lf 8633913981795782049820) (lf 106663500726406) (lf 106663500726406)) (node (lf 783718705347707014) (lf 125358956118106) (lf 783718705347707014) (lf 783718705347707014)) (lf 1053962173398221003) (lf 3252619)) (node (node (lf 1187857) (lf 11275075624) (lf 1187857) (lf 1187857)) (node (lf 96768634470540) (lf 5903624713299868942348) (lf 96768634470540) (lf 96768634470540)) (lf 14698602707) (lf 3522869)) (node (node (lf 2214797335) (lf 116560312827956) (lf 2214797335) (lf 2214797335)) (node (lf 7986405415) (lf 7453376403172240179226) (lf 7986405415) (lf 7986405415)) (lf 6510321741) (lf 3391869)) (node (node (lf 14966841503) (lf 117654187327560) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1044949475510583358) (lf 13624729795) (lf 13624729795)) (lf 13355929156955920744490) (lf 8043591147639215128600))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 15704457322) (lf 92919941079177) (lf 92919941079177)) (lf 114362968260804) (lf 3326223)) (node (node (lf 14026940553) (lf 837764096744439852) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 127552744243212) (lf 12819243183) (lf 12819243183)) (lf 5839052823) (lf 3547567)) (node (node (lf 1269787) (lf 1053941276905127988) (lf 1269787) (lf 1269787)) (node (lf 3557105689) (lf 7674755349754201849888) (lf 3557105689) (lf 3557105689)) (lf 1004422578034032798) (lf 963853892201398296)) (node (node (lf 2886000675) (lf 835656) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366530) (lf 8781650092559614853200) (lf 116561924366530) (lf 116561924366530)) (lf 1957999) (lf 963853888912949272))) (node (node (node (lf 42334217805837) (lf 6862999535715749363752) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 720650709317632008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027448523) (lf 3375389)) (node (node (lf 1220629) (lf 963864886311043116) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 6272631656766815633428) (lf 11879702701) (lf 11879702701)) (lf 8120885321) (lf 3244369)) (node (node (lf 981886983952621714) (lf 8412679167994082541622) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466155389082) (lf 7453340380972290916390) (lf 104466155389082) (lf 104466155389082)) (lf 15369789635) (lf 9060679752)) (node (node (lf 55528894308389) (lf 112158239932492) (lf 55528894308389) (lf 55528894308389)) (lf 117661100425350) (lf 2023651) (lf 981868288093667352)))) (node (node (node (node (lf 286731) (lf 6862963500321660567580) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 113813212455107) (lf 893021)) (node (node (lf 647215) (lf 8633995053186144632872) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 7674728314962298044424) (lf 33538124898317) (lf 33538124898317)) (lf 114912791199888) (lf 3309867)) (node (node (lf 30238650343447) (lf 954862082686779444) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074917) (lf 909834881834975254) (lf 4094074917) (lf 4094074917)) (lf 122610245066907) (lf 3457387)) (node (node (lf 6375612447) (lf 1053944575440011322) (lf 6375612447) (lf 6375612447)) (node (lf 1564849) (lf 1071984266072408106) (lf 1564849) (lf 1564849)) (lf 13208400242012121219142) (lf 6641602569237720039448))) (node (node (node (lf 4630585349) (lf 85768350007324) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 14630715482) (lf 1384489) (lf 1384489)) (lf 44535388921925) (lf 3227913)) (node (node (lf 2214731785) (lf 810742495758942252) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 6493920523659648335884) (lf 3288719403) (lf 3288719403)) (lf 14698569875) (lf 3277113)) (node (node (lf 2214797333) (lf 8412679166894570913844) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322663) (lf 1044949473094664218) (lf 135802505322663) (lf 135802505322663)) (lf 6241755165) (lf 3506557)) (node (node (lf 10625756950164884652056) (lf 14362001480) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15235375299) (lf 1044949475913236548) (lf 15235375299) (lf 15235375299)) (lf 129207851638955) (lf 810731503863889944))) (node (node (node (lf 79791760605869319544422404) (lf 85769960816668) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 909820591069544490) (lf 128104447402121) (lf 128104447402121)) (lf 114362968211596) (lf 3162391)) (node (node (lf 7674638256168252833928) (lf 94564443029548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 7453232280287582666764) (lf 16040452267) (lf 16040452267)) (lf 1108007568553951430) (lf 3227975)) (node (node (lf 85232590957989897477251082) (lf 981884780365283382) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1405152774043533336) (lf 1044926384021225508) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1004422578034032798) (lf 963856091224653852)) (node (node (lf 11476967587) (lf 983112) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 131407344681134) (lf 10201137176))) (node (node (node (lf 112710479126669) (lf 6863008542915004121128) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 7453178234893030866952) (lf 129204361732267) (lf 129204361732267)) (lf 13893198023) (lf 3244321)) (node (node (lf 83418980840616371656237060) (lf 94564845879340) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879653521) (lf 7453250299084138692628) (lf 11879653521) (lf 11879653521)) (lf 8120967253) (lf 3473755)) (node (node (lf 15944730714125) (lf 119858981978166) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 8191264187117543702566) (lf 4094124077) (lf 4094124077)) (lf 1053967672365564066) (lf 117656804655190)) (node (node (lf 95119098552483) (lf 8043744303011894837332) (lf 95119098552483) (lf 95119098552483)) (lf 4899528773) (lf 1859763) (lf 1053925882802733080)))) (node (node (node (node (lf 548899) (lf 94568469331996) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1053959967663194198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 129206375243971) (lf 210014640652382)) (node (node (lf 1433745) (lf 8043735271623384268840) (lf 1433745) (lf 1433745)) (node (lf 90673421238057828838834188) (lf 7674755336560062316552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5839167571) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 12080185396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 936859778536783894) (lf 99517816152213) (lf 99517816152213)) (lf 122060489179290) (lf 3359091)) (node (node (lf 4228112407) (lf 112156629106760) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 7674755358550294872112) (lf 1597507) (lf 1597507)) (lf 15638233256) (lf 7527046284777389129752))) (node (node (node (lf 73735) (lf 8633995046589074866204) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 8053899360) (lf 3288670247) (lf 3288670247)) (lf 100344827939109294114947140) (lf 3178765)) (node (node (lf 5436088337) (lf 810742498980167724) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (lf 14295908548) (lf 3506491)) (node (node (lf 270361) (lf 119858847760436) (lf 270361) (lf 270361)) (node (lf 135252212596902) (lf 7453223284083444187168) (lf 135252212596902) (lf 135252212596902)) (lf 6510338139) (lf 3408255)) (node (node (lf 88521223381137) (lf 119854821228616) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505183301) (lf 8781587036667273412678) (lf 55530505183301) (lf 55530505183301)) (lf 129207784521898) (lf 8412535036313332006936))) (node (node (node (lf 83572548509830) (lf 6862963506918730334248) (lf 83572548509830) (lf 83572548509830)) (node (lf 128104984289417) (lf 7231754255613330292744) (lf 128104984289417) (lf 128104984289417)) (lf 6376005711) (lf 3293463)) (node (node (lf 1812127763) (lf 918828888426643500) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1044943974596919308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 135254830145734) (lf 3162443)) (node (node (lf 102814874558611) (lf 12214403126) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064422427) (lf 7453340379872779288612) (lf 33539064422427) (lf 33539064422427)) (lf 6510223393) (lf 12080701492)) (node (node (lf 12013854883) (lf 119860458373196) (lf 12013854883) (lf 12013854883)) (lf 56630687948871) (lf 958563) (lf 954846690329395224))) (node (node (node (lf 112160656195725) (lf 8633895973994342301736) (lf 112160656195725) (lf 112160656195725)) (node (lf 102816082649251) (lf 7453223270889304653832) (lf 102816082649251) (lf 102816082649251)) (lf 16040714439) (lf 3227941)) (node (node (lf 99516339626131) (lf 125355869110316) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 7674755343157132083220) (lf 3959857203) (lf 3959857203)) (lf 8120868889) (lf 3408225)) (node (node (lf 88521223397525) (lf 100063611977782) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094009373) (lf 1044957170481479718) (lf 4094009373) (lf 4094009373)) (lf 13134604257418382426148) (lf 1106016)) (node (node (lf 125905692565667) (lf 963886876543598676) (lf 125905692565667) (lf 125905692565667)) (lf 4899528713) (lf 958565) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 7822230220953321111580) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 1053959968602800214) (lf 96218610196643) (lf 96218610196643)) (lf 129207314800843) (lf 3162371)) (node (node (lf 1433759) (lf 954855488033030184) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1044957168468213768) (lf 95119232770189) (lf 95119232770189)) (lf 14430150867) (lf 3375413)) (node (node (lf 1253401) (lf 7896161325630509187124) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 7453232287984164061210) (lf 1499191) (lf 1499191)) (lf 6241869909) (lf 3449251)) (node (node (lf 12819112095) (lf 963886874261880904) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1044957171152568368) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 954848889352650780) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 15301656676) (lf 26940786647049) (lf 26940786647049)) (lf 114912724082885) (lf 3211535)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 8781316788803793485836) (lf 7449468967) (lf 7449468967)) (lf 14295793812) (lf 3244351)) (node (node (lf 10738671764) (lf 98964100350004) (lf 10738671764) (lf 10738671764)) (node (lf 8120623157) (lf 7453340377673756033056) (lf 8120623157) (lf 8120623157)) (lf 105784551419033653416149022) (lf 756688309341978648)) (node (node (lf 725166411895472272) (lf 786504) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747289283) (lf 1044949476315889738) (lf 117111747289283) (lf 117111747289283)) (lf 7315742765) (lf 7527109335172172431384))) (node (node (node (lf 221195) (lf 774711501327269928) (lf 221195) (lf 221195)) (node (lf 1044931881915957384) (lf 666607513118081032) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7449731147) (lf 3244315)) (node (node (lf 14161191059) (lf 8634031084182186917932) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879504) (lf 720657306387398676) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 8120885333) (lf 3457357)) (node (node (lf 837756402579759250) (lf 8412670160794827784246) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584825526706189451290) (lf 7453250308979743342630) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7181475939) (lf 963872583899070522)) (node (node (lf 8338730055520019054755) (lf 112158239883340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98531217821735768159698950) (lf 811091) (lf 8043744270026546003992))) (node (node (node (lf 139275) (lf 954855485617012776) (lf 139275) (lf 139275)) (node (lf 1053937981860438178) (lf 7453250292487068925960) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53331750412365) (lf 3227943)) (node (node (lf 117108525703317) (lf 1053936878858616876) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 909815090625380374) (lf 12148170915) (lf 12148170915)) (lf 8120770585) (lf 3424613)) (node (node (lf 87971467575444) (lf 1053942376416755766) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 1044942877098541098) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 125909316706469) (lf 6641530511643681980440)) (node (node (lf 125906229469349) (lf 116556286394452) (lf 125906229469349) (lf 125906229469349)) (lf 5436416009) (lf 991351) (lf 6715371533333206204444))))) (node (node (node (node (node (lf 286725) (lf 8633832917002489233436) (lf 286725) (lf 286725)) (node (lf 1026919682631049378) (lf 14228062292) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 99740291179273090748661770) (lf 16577650871)) (node (node (lf 385031) (lf 7822338313941447966760) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 1044939576281907208) (lf 26941055131685) (lf 26941055131685)) (lf 12396644407632502259728) (lf 3195179)) (node (node (lf 954862087250813074) (lf 819754096281436212) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550824099) (lf 909820588183601174) (lf 12550824099) (lf 12550824099)) (lf 12765570287955624935450) (lf 3359083)) (node (node (lf 2214846491) (lf 954865383637680186) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 1044946175633473578) (lf 12819292319) (lf 12819292319)) (lf 125909249589412) (lf 756688306724732952))) (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (node (lf 819747502366670982) (lf 119854821326938) (lf 819747502366670982) (lf 819747502366670982)) (lf 1053962173263995074) (lf 3318163)) (node (node (lf 1140957193) (lf 92367030583336) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 6051198665889813790732) (lf 95119165653132) (lf 95119165653132)) (lf 14430134467) (lf 3178809)) (node (node (lf 1677910025) (lf 954862085102796852) (lf 1677910025) (lf 1677910025)) (node (lf 7986405399) (lf 7674755346455666966554) (lf 7986405399) (lf 7986405399)) (lf 6510321693) (lf 3416479)) (node (node (lf 1318945) (lf 1026938369496236104) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 7674737355146901635140) (lf 14161600707) (lf 14161600707)) (lf 131407411962059) (lf 810731502253277208))) (node (node (node (lf 79790579942186610048679940) (lf 981870487116922908) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 909801899371872264) (lf 128104447402149) (lf 128104447402149)) (lf 936861435992506508) (lf 3178773)) (node (node (lf 11879587985) (lf 918828887084433452) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 7453178237092054122508) (lf 16040468655) (lf 16040468655)) (lf 52232641372183) (lf 3227973)) (node (node (lf 50031738724379) (lf 12080578612) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606761) (lf 1044949473497317408) (lf 8120606761) (lf 8120606761)) (lf 122610177982622) (lf 1053925882802143239)) (node (node (lf 3422904355) (lf 8053899336) (lf 3422904355) (lf 3422904355)) (node (lf 125358017388738) (lf 1071984268622544976) (lf 125358017388738) (lf 125358017388738)) (lf 7449960551) (lf 981868287690866712))) (node (node (node (lf 80999653353768227677749252) (lf 810740298346299432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 909801896485765128) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14027448519) (lf 3391773)) (node (node (lf 46732801155093) (lf 981879283209945132) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 1044925283435839508) (lf 11879702697) (lf 11879702697)) (lf 5839069209) (lf 3342673)) (node (node (lf 1286173) (lf 963870383869182006) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 7453367402570055188518) (lf 102816283967642) (lf 102816283967642)) (lf 15369789603) (lf 963886877550231636)) (node (node (lf 55528894341157) (lf 128656551526476) (lf 55528894341157) (lf 55528894341157)) (lf 117661570228358) (lf 2023635) (lf 119856968712216)))) (node (node (node (node (lf 548875) (lf 774704902646890524) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 981902374564741206) (lf 56628540153895) (lf 56628540153895)) (lf 120410416455883) (lf 892989)) (node (node (lf 81605370723245044590002182) (lf 112161460944936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964941) (lf 1044942874816839688) (lf 59926403964941) (lf 59926403964941)) (lf 14027440272) (lf 3457325)) (node (node (lf 47830836387863) (lf 963869282075738164) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074901) (lf 936856480001851414) (lf 4094074901) (lf 4094074901)) (lf 122610245001371) (lf 3506539)) (node (node (lf 2080595991) (lf 12483231802) (lf 2080595991) (lf 2080595991)) (node (lf 1564833) (lf 7453340386469849055280) (lf 1564833) (lf 1564833)) (lf 13208400242012121219110) (lf 6715389545532692463640))) (node (node (node (lf 1409392645) (lf 85768752660508) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 15301640288) (lf 26940786663461) (lf 26940786663461)) (lf 44535388921869) (lf 3260681)) (node (node (lf 3288473609) (lf 7527082324569524437036) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 7010429357724455305228) (lf 3288719399) (lf 3288719399)) (lf 1744981) (lf 3309881)) (node (node (lf 1677893641) (lf 963869284357554228) (lf 1677893641) (lf 1677893641)) (node (lf 104465887019174) (lf 8781587012478017601562) (lf 104465887019174) (lf 104465887019174)) (lf 1826911) (lf 3539325)) (node (node (lf 10625756950164884619280) (lf 117655797940296) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 1071984267817238596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857656139978) (lf 819738699897421848))) (node (node (node (lf 79791760605869320014209030) (lf 1053928082765594652) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121808009) (lf 5460866824533992112136) (lf 97318121808009) (lf 97318121808009)) (lf 1695823) (lf 3211543)) (node (node (lf 1204243) (lf 1053936877918814252) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7453250294686092181516) (lf 12819226791) (lf 12819226791)) (lf 122060220809414) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 100062001168438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058061467672) (lf 7453250307880231714852) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 6510338129) (lf 11274616843)) (node (node (lf 12013838499) (lf 954875277631717452) (lf 12013838499) (lf 12013838499)) (lf 56629748359235) (lf 131407344681134) (lf 83570937364504))) (node (node (node (lf 112711552868493) (lf 819747495990444072) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1044919785072312328) (lf 102815948431523) (lf 102815948431523)) (lf 14966972619) (lf 3277089)) (node (node (lf 86321931657363) (lf 1053936877919010860) (lf 86321931657363) (lf 86321931657363)) (node (lf 797232803100295312) (lf 8781442893991406600212) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510256153) (lf 3490139)) (node (node (lf 18143888187405) (lf 981884782378696758) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124061) (lf 1044946175365038118) (lf 4094124061) (lf 4094124061)) (lf 1876069) (lf 117656804851798)) (node (node (lf 99517145063587) (lf 963886874932985940) (lf 99517145063587) (lf 99517145063587)) (lf 40136939708425) (lf 1728691) (lf 10201333784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704905868115996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 14362083414) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 129207314784459) (lf 210014640652350)) (node (node (lf 1695889) (lf 954855486422417448) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307602444) (lf 1044946173351772168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6107603027) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 98964100153396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162724) (lf 127557308121110) (lf 12148162724) (lf 12148162724)) (lf 120410617757850) (lf 3424627)) (node (node (lf 6375596055) (lf 112157031759944) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1044946176036126768) (lf 4765294659) (lf 4765294659)) (lf 15638233256) (lf 7895981166252251250712))) (node (node (node (lf 188423) (lf 112160655638556) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 15704342624) (lf 26940786663433) (lf 26940786663433)) (lf 100344827939109294114947084) (lf 3195149)) (node (node (lf 5436219409) (lf 7822239236948668891180) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 7674512144379207122956) (lf 4228243499) (lf 4228243499)) (lf 14295908500) (lf 3522875)) (node (node (lf 204809) (lf 981883682867068980) (lf 204809) (lf 204809)) (node (lf 135252682399910) (lf 7453232291282698944544) (lf 135252682399910) (lf 135252682399910)) (lf 6510338135) (lf 3441023)) (node (node (lf 10805813401) (lf 125351037239368) (lf 10805813401) (lf 10805813401)) (node (lf 55531042054213) (lf 1044957172628963398) (lf 55531042054213) (lf 55531042054213)) (lf 1071985919098699946) (lf 8633895965198249279512))) (node (node (node (lf 92368641532038) (lf 774711499716657192) (lf 92368641532038) (lf 92368641532038)) (node (lf 792726454291169416) (lf 7453115184498247565320) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449747535) (lf 3326231)) (node (node (lf 5570256915) (lf 112161729380396) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 1044949472155140108) (lf 1450033) (lf 1450033)) (lf 1108007568553951430) (lf 3195211)) (node (node (lf 120407060603027) (lf 100063611781174) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1044949473765752868) (lf 34638576050203) (lf 34638576050203)) (lf 12986944728738600452128) (lf 963870384875814966)) (node (node (lf 15235080355) (lf 981896877006602316) (lf 15235080355) (lf 15235080355)) (lf 98530627489893313900199942) (lf 958547) (lf 8412670144302153367576))) (node (node (node (lf 112161729937549) (lf 100066832859176) (lf 112161729937549) (lf 112161729937549)) (node (lf 129205167055019) (lf 1044925282630533128) (lf 129205167055019) (lf 129205167055019)) (lf 16040845519) (lf 3309861)) (node (node (lf 117108525670547) (lf 11543560236) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 1044949472692011028) (lf 3959873587) (lf 3959873587)) (lf 8120967241) (lf 3514795)) (node (node (lf 88521223397517) (lf 125356540198966) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1071984265803972646) (lf 1564735) (lf 1564735)) (lf 13134604253569890156580) (lf 9060679776)) (node (node (lf 125906229436579) (lf 981901273442500692) (lf 125906229436579) (lf 125906229436579)) (lf 5436416069) (lf 958549) (lf 1053925883742339096)))) (node (node (node (node (lf 1335443) (lf 810733701276532764) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 14362280022) (lf 100616656707747) (lf 100616656707747)) (lf 129207314768067) (lf 3187075)) (node (node (lf 1695903) (lf 963862685677174824) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 1071984263790706696) (lf 97318390243469) (lf 97318390243469)) (lf 14698586323) (lf 3391797)) (node (node (lf 13745439023113) (lf 8043735278220454035508) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309031) (lf 7453250302382673575962) (lf 4228309031) (lf 4228309031)) (lf 6241869901) (lf 3187075)) (node (node (lf 14966595743) (lf 116554675683400) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1071984266475061296) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 774702706844860440))) (node (node (node (lf 1368199) (lf 954848890963263516) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 128658162139236) (lf 2751766537) (lf 2751766537)) (lf 114912724082829) (lf 3244303)) (node (node (lf 14026940557) (lf 819749698234925100) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 882782497342144524) (lf 7449600047) (lf 7449600047)) (lf 1761367) (lf 3277119)) (node (node (lf 10268868744) (lf 125356405981236) (lf 10268868744) (lf 10268868744)) (node (lf 3691323417) (lf 1044942876427452448) (lf 3691323417) (lf 3691323417)) (lf 122610245099727) (lf 810731504870522904)) (node (node (lf 1335331) (lf 8053850184) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8781587038866296668234) (lf 125907840311491) (lf 125907840311491)) (lf 7315693645) (lf 837753100017549336))) (node (node (node (lf 352267) (lf 8633850937998068514856) (lf 352267) (lf 352267)) (node (lf 1044931881915941000) (lf 5682263782215928414216) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6375989319) (lf 3277083)) (node (node (lf 12013756563) (lf 954857687056285740) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842846736) (lf 909808493555531796) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6510272585) (lf 3490125)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 1044928583178731558) (lf 105015911211163) (lf 105015911211163)) (lf 7181492323) (lf 112155286896647)) (node (node (lf 1351717) (lf 125358016593996) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 811059) (lf 963853889584152600))) (node (node (node (lf 253969) (lf 92365419773992) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 1044928581165465608) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 53331750412361) (lf 3260711)) (node (node (lf 117110136316053) (lf 11543707692) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 127554086502422) (lf 12148170899) (lf 12148170899)) (lf 1794139) (lf 3457381)) (node (node (lf 87971467575436) (lf 12214796342) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325111) (lf 7453376411968333201450) (lf 12819325111) (lf 12819325111)) (lf 128108474179749) (lf 6715317487938654404632)) (node (node (lf 125906229502117) (lf 1026937271326900308) (lf 125906229502117) (lf 125906229502117)) (lf 1663051) (lf 974951) (lf 756690504137375772))))) (node (node (node (node (node (lf 548869) (lf 756690507358601244) (lf 548869) (lf 548869)) (node (lf 1026919682631073957) (lf 981902372954128470) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 99740291233317385855918090) (lf 16577642678)) (node (node (lf 385055) (lf 8043699242826365239336) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 7305793433487435923464) (lf 26941055131661) (lf 26941055131661)) (lf 14027440332) (lf 3244331)) (node (node (lf 954862087519248530) (lf 102266661453876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 909823886718533654) (lf 12550824083) (lf 12550824083)) (lf 12765561280206010400794) (lf 3391851)) (node (node (lf 2214846487) (lf 1026922976333529146) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 8781559999676346351658) (lf 860289795624386718) (lf 860289795624386718)) (lf 127558718357668) (lf 92369177608216))) (node (node (node (lf 1409359877) (lf 837755300651417628) (lf 1409359877) (lf 1409359877)) (node (lf 819750800968704134) (lf 128657491050586) (lf 819750800968704134) (lf 819750800968704134)) (lf 1053962173398212802) (lf 3350935)) (node (node (lf 2214731789) (lf 11275272232) (lf 2214731789) (lf 2214731789)) (node (lf 96768634421388) (lf 6124985642184786214924) (lf 96768634421388) (lf 96768634421388)) (lf 14430134419) (lf 3211577)) (node (node (lf 1677910025) (lf 8043744285419708792884) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 8191264180520473935898) (lf 34638307581975) (lf 34638307581975)) (lf 6241820749) (lf 3441021)) (node (node (lf 10625473221738958618640) (lf 117654589980744) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235342531) (lf 1044943978355015748) (lf 15235342531) (lf 15235342531)) (lf 131407411962027) (lf 8412526029114077249560))) (node (node (node (lf 79791760533807327459983364) (lf 981870488727535644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 936825696159399948) (lf 97318121824393) (lf 97318121824393)) (lf 114362968260748) (lf 3195157)) (node (node (lf 14027071633) (lf 954857684640268332) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 7453205258689818394636) (lf 11745452199) (lf 11745452199)) (lf 122609976631495) (lf 3162439)) (node (node (lf 85231410240267290920763402) (lf 918834384642572342) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606745) (lf 1071984265401319456) (lf 8120606745) (lf 8120606745)) (lf 122610177917086) (lf 10201653272)) (node (node (lf 6644129827) (lf 15704342600) (lf 6644129827) (lf 6644129827)) (node (lf 125358554259650) (lf 1071984269562069086) (lf 125358554259650) (lf 125358554259650)) (lf 16040935630) (lf 83569326751768))) (node (node (node (lf 81000833945388945089052676) (lf 98967321215016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 127552475807752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14966989007) (lf 3178785)) (node (node (lf 46732801187861) (lf 981879284820557868) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 8781388850795878055956) (lf 11879686313) (lf 11879686313)) (lf 8120885273) (lf 3359067)) (node (node (lf 18143888236565) (lf 981884780768084022) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 1044943976341749798) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442819) (lf 116557293027412)) (node (node (lf 88253503491431971867082756) (lf 1053954471044661324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 963883583311200390) (lf 2023603) (lf 981868289704280088)))) (node (node (node (node (lf 286739) (lf 774704904257503260) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1026938369496318038) (lf 56628540203047) (lf 56628540203047)) (lf 129206509478091) (lf 1711431637323710524)) (node (node (lf 1187975) (lf 918826691014000680) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 7674737322161552801800) (lf 26941055082509) (lf 26941055082509)) (lf 14027423888) (lf 3522861)) (node (node (lf 47832447000599) (lf 98962489540660) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 127556502716438) (lf 3557072917) (lf 3557072917)) (lf 122060489244874) (lf 3285391)) (node (node (lf 4228112411) (lf 963882476215304264) (lf 4228112411) (lf 4228112411)) (node (lf 1450145) (lf 7453376415266868084784) (lf 1450145) (lf 1450145)) (lf 1908964) (lf 6862963498122637312024))) (node (node (node (lf 2483134469) (lf 7822338307344378200092) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 125352379449440) (lf 2751782949) (lf 2751782949)) (lf 42336231399437) (lf 3293449)) (node (node (lf 5435957257) (lf 810742497369554988) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 7231790286609372577804) (lf 4228259887) (lf 4228259887)) (lf 5704818709) (lf 3359035)) (node (node (lf 204821) (lf 981883681256456244) (lf 204821) (lf 204821)) (node (lf 1107989974220161190) (lf 1044957169676173338) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690034775) (lf 3359103)) (node (node (lf 10805829789) (lf 119853210615880) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 1044946177512521798) (lf 1613893) (lf 1613893)) (lf 130857656139946) (lf 7527091320773662916632))) (node (node (node (lf 92919001391241) (lf 10469965852) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 5682227753418909384712) (lf 128104984289445) (lf 128104984289445)) (lf 5436465227) (lf 3227927)) (node (node (lf 1543675923) (lf 11543314476) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7453277316283856453644) (lf 16040452263) (lf 16040452263)) (lf 135254830145746) (lf 3293511)) (node (node (lf 102815008792731) (lf 1026920777310076982) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405189057927249944) (lf 7453277329477995986980) (lf 1405189057927249944) (lf 1405189057927249944)) (lf 53332689952801) (lf 94567060668460)) (node (node (lf 15235063971) (lf 954875279242330188) (lf 15235063971) (lf 15235063971)) (lf 56630687899719) (lf 16040706222) (lf 918817893310365720))) (node (node (node (lf 112711552966797) (lf 7527091329569755938856) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 7453205256490795139080) (lf 129204227498147) (lf 129204227498147)) (lf 16040714443) (lf 3293473)) (node (node (lf 99516071190675) (lf 11543511084) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 7453340371076686266388) (lf 1466419) (lf 1466419)) (lf 8120868937) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 1026920777310273590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 8781559997477323096102) (lf 4094074925) (lf 4094074925)) (lf 55531981545509) (lf 14630838362)) (node (node (lf 125905424130211) (lf 8412679184486756958292) (lf 125905424130211) (lf 125905424130211)) (lf 5436416071) (lf 135255098540210) (lf 83570937561112)))) (node (node (node (node (lf 1204359) (lf 6862999529118679597084) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 117655798022230) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 120410416439491) (lf 210014640521278)) (node (node (lf 1302663) (lf 8412670153098246389800) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1044949471886704648) (lf 97318390292645) (lf 97318390292645)) (lf 6107619411) (lf 3260721)) (node (node (lf 84023517546408279848181766) (lf 112162266251316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148162708) (lf 7453205266386399789082) (lf 12148162708) (lf 12148162708)) (lf 999919527894007962) (lf 3539315)) (node (node (lf 6375858207) (lf 1053954470104891464) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8781560002974881234992) (lf 5033730115) (lf 5033730115)) (lf 1908904) (lf 774702705234247704))) (node (node (node (lf 319495) (lf 918820093944234012) (lf 319495) (lf 319495)) (node (lf 2751782921) (lf 128650914381920) (lf 2751782921) (lf 2751782921)) (lf 100344827939107644646129676) (lf 3293453)) (node (node (lf 9731940489) (lf 819749696624312364) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8191020978444014092300) (lf 7449468971) (lf 7449468971)) (lf 117112082825364) (lf 3162431)) (node (node (lf 88520954912905) (lf 1026919677798645812) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421737) (lf 7453250305681208459296) (lf 3691421737) (lf 3691421737)) (lf 6376087639) (lf 3506559)) (node (node (lf 10805813393) (lf 6845890632) (lf 10805813393) (lf 10805813393)) (node (lf 55531042086981) (lf 1071984267951456326) (lf 55531042086981) (lf 55531042086981)) (lf 7315742821) (lf 100065759117336))) (node (node (node (lf 92369178402950) (lf 7822194198753371848744) (lf 92369178402950) (lf 92369178402950)) (node (lf 1044931881915957412) (lf 7674476113383164837896) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5302214727) (lf 3162395)) (node (node (lf 10403094675) (lf 918828890037256236) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1044957168736649228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510272597) (lf 3244363)) (node (node (lf 120409073885339) (lf 8633995060882726027318) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834534455804051498) (lf 1044957170347261988) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1859683) (lf 12214919222)) (node (node (lf 12013887651) (lf 1053954470105055308) (lf 12013887651) (lf 12013887651)) (lf 98531217785703672605851654) (lf 974931) (lf 116558433779736))) (node (node (node (lf 918828892453732493) (lf 7527109343968265453608) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167022243) (lf 7453232278088559411208) (lf 129205167022243) (lf 129205167022243)) (lf 8781650092566125297862) (lf 3162407)) (node (node (lf 117110136283283) (lf 94566053888044) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 1044957169273520148) (lf 12282405043) (lf 12282405043)) (lf 6510157849) (lf 3375461)) (node (node (lf 86322065875085) (lf 100063612026934) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 7453277332776530870314) (lf 34638576148511) (lf 34638576148511)) (lf 107598678076771388835266596) (lf 1106040)) (node (node (lf 99517413531813) (lf 981901275053113428) (lf 99517413531813) (lf 99517413531813)) (lf 44535120437257) (lf 958517) (lf 10201530392)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 14630518874) (lf 100617059377319) (lf 100617059377319)) (lf 981897982156300482) (lf 3195139)) (node (node (lf 1695919) (lf 981877084186689576) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 666609712141336588) (lf 792728653582860428) (lf 792728653582860428)) (lf 14295916739) (lf 3424565)) (node (node (lf 1677910037) (lf 954862083492184116) (lf 1677910037) (lf 1677910037)) (node (lf 4228309015) (lf 7453277323980437848090) (lf 4228309015) (lf 4228309015)) (lf 6241869853) (lf 3219847)) (node (node (lf 12819095707) (lf 14227767368) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 7453376422963449479230) (lf 14161584323) (lf 14161584323)) (lf 13355938164705535475786) (lf 810731500642664472))) (node (node (node (lf 1630343) (lf 8043744272225569259548) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 15301804132) (lf 3288670217) (lf 3288670217)) (lf 112713566560397) (lf 3260687)) (node (node (lf 10805715081) (lf 837764095133827116) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 909804095509020684) (lf 11879702699) (lf 11879702699)) (lf 5839151127) (lf 3309887)) (node (node (lf 10738671752) (lf 98964100399156) (lf 10738671752) (lf 10738671752)) (node (lf 8120623145) (lf 7453376406470775062560) (lf 8120623145) (lf 8120623145)) (lf 122610245099679) (lf 819738704125280280)) (node (node (lf 2617548835) (lf 1053967664244621384) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1071984268219891786) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 918817891968155672))) (node (node (node (lf 614411) (lf 94569274638376) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 5903624711100845686792) (lf 1400875) (lf 1400875)) (lf 7449731143) (lf 3293467)) (node (node (lf 14161240211) (lf 963864884700430380) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227708629008) (lf 7453178241490100633620) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 8120967255) (lf 3178833)) (node (node (lf 981886983952629915) (lf 954863184614424630) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466155454634) (lf 7453277330577507614758) (lf 104466155454634) (lf 104466155454634)) (lf 6913024067) (lf 116557292929096)) (node (node (lf 29140078370853) (lf 1053954470105104460) (lf 29140078370853) (lf 29140078370853)) (lf 963883583311200390) (lf 679987) (lf 963853889986805784))) (node (node (node (lf 385041) (lf 1026913080728682536) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 7453277314084833198088) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 53331750395977) (lf 3309863)) (node (node (lf 117110136348821) (lf 8043600170231632674868) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 765702099425329174) (lf 12550856883) (lf 12550856883)) (lf 52232909840411) (lf 3539301)) (node (node (lf 86321998758028) (lf 954865381221662778) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325103) (lf 1044943976610185258) (lf 12819325103) (lf 12819325103)) (lf 127558718603460) (lf 702645112806801432)) (node (node (lf 810742502202319010) (lf 116556286443604) (lf 810742502202319010) (lf 810742502202319010)) (lf 50033081294923) (lf 974935) (lf 7527028272577902870556))))))
set_option maxRecDepth 524288 in
private def p23905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x351453f8b07159e04940528c729a8b0ae40c78d3d160a29ec67cc0ad19f134f615c8037031e33d469e8c629a7708cc69d4d4396c62e345418b09055a02b411a81251a83063469fc32118e534f633d87190d7534ee11b8a7e9a730c7418f8b029a6f2c6c5908a6b163e2be415c8235064e02b4092819318e51b6636086d8906710b441946578e3a195a69ac1a11a5134ce00f83c680ab00ec02a4d3188ea3452697c1c9040134b605f8c868c7f18fc0464ced806e33b2695c0c908ca0282694c0c91a4f119c050463d84a6015231cc033011a00cc31c863d0e3a1c64314864f008a0444115831b0441349602e8cb49a471b1c31446258066017c3128d089a4333740d64d038732340a33bc6770119347e1598c629a3b032468c4d1b8d921b5638f86d49a330afc0504d17846e00cc04686390e3a18a4024800519f5325e0468c9702251b2e04686390c7a1c7438c86290d96011c00383d49a2b00f416080a09977013465d81ac9a23063c02d8d109a270c9c6394d1181a6343e1938cb49a1b099c00781469a1732e43434d09889e00cc1cc83f107ad341e046863d19720122321c6430119341601981210225340e2ce8408890b153c2424d0199721b8a67fc28505ad337e0908cde99fb18e40464cfb98ca084a67cc12518e533de01982310052011267ac35506f533ce65c869499e304840558235055a31ce0198ca30dde19fc108800f000a31ca651c0330c5e194c65146778cee085a35ec70f0d7933be14e82ec98ef023463b81ac99db034c0c6805d06aa0c9c0a38ce11932196a673c18f00b6339a362c7190d8933ae1018ce983960a8a368c6c10da1339e1bd81470d7e1bbc32f4ce5839607fa5fbc63b01191216046848517ee18e2671ccbb034d338606981108a5f146424b852f0a05315601e8c548d631c943584cdf806602ac0c381a70222337664c866a99b71c3c3444cd98076030402a4cd78d161bbc31b4cd581760a740384cd3836a05ea668c2c1044131561608c548c8319040464ccf8bfe14d430b4ccd833e0e1a665c03b00a5332617a837906b1331e05c8c8e998b11a40504cc388ea151a660c0b700e11a0e38e8682997f070c2c48218997b1c6433d4cbb8cd632e638c862a996f04840d34cb5806a023464b811899671a4416e46af8e621aba658c09d070d327e3428c9f05b118d638f863497b717843078bdb0e251cbe3978616995317c4626872f8c1e2f6c3974c6d8bc231b437b4c9580ba00dc0e18ca904c619e4648c71f0d0919de64a867a8c4f00dc65446258da2023431386428c3b19dc33f861d0c4a18a43678c90995f18f40464c9199220122656c7190d9532ae33f86ef0d9d32a60e1821280a7046c0294ca7873213141ed4ca5824a3172311c035015a08fc092808d0c7218f430e86230c52193c651c04500060442650c06505ae18d464fc71f0d25327623180a09937325c0464c939926023264cc7190c9d325e3278c958e3218f2649c63f181e044234cc6250d31324600383d6991f05e4038464b8e3a192a646c035005202ac0908c5d808a023462e862899171c3c32e4c6f98de19da644c18d0221321e01d8052990b1c7433b4c8380760142640c71f0cb11b1e38e86c698ff017415580b118f531f601b82330422069c33b871d0ccd31ee0d38c79811a31de62e866698eb1944387867c98e704440228c718c9631be38e86288c8f1c7c3234c6d8e621c4a635c6250cfd31a6166833298cf1ccc383c7250e0d319633f808d0c4a1902631c1c30421318616b8c5f811a1a4462ec71d0c71316e0488c5981260e1a62bc03d059a31560e4822080af00ec02b4c5383f60c52628c1d303aa17ba627c04f027d05be0a2816e989b17ec30b469d8e4a1a72379c2f7062d155630785550de61c8a625c1cd004531263008616988f03e46214c4581fe12d2621c2f9062d1bce39286f2988303ec0bd4c3f893630f607d84b4987703f418b47158e2a1782359c6ed0dea1aca373c7310dcd30e62f086e90e361c5261bc36106c60c1413d469f8e361a7a61ac01d003e15aa619c1b700d605f2618c2c904f130be163827a985b0f04221448f882a110a243c487012a123a615c01f078530a61b083650396309e164827a984b00ec060824d00a1308e01d825100ad308618980d90201134e1d184d2983f11ac1d18426983b0b6460dc6770e3a1a4260cc091012a151a35bc71d0d6d305e04a809d037530561f78a9087c300fc1f04c13807602fc09b805298231b34607c70f0ca1303617c8314981702640114c098be615e4603c60f0df61c6c39341cd839a073c2f743df807e11ac1ef4c0588ea0282601c5e30bd2133a600c46717ff06742a14bfd88ce12325fdc03b0182093402a4bf98076094402a4bf78e3a1b7a5fac2c50b9d134e235841e899b134c2f284cc97e7119c24680910a8d2fc60ce81ba97df2fb42664be3873a2f8a5f6c4650a8b00fc1cd83e08a83151404e854097d711942464be98076030c02a4be7833a119c2a34be58076030c0294be38876118c20f4be1894a129c2f6831517bf07d40114bdd8c1e1b9c5edc7310e412f660e882788df31c9437c4bd78c1e1a34388872897ab17b42f2819f06612f4e28c850297a31cc439749f193e227e45e7c4db142927c626f84eb13e12f3624f84a100452f2e0e882c704512f2626f84e31299) (q (ReplayFast.packedGroup 6 0x3222328c1790ca11cb639682668e63069c337869905b90cd6068808c865b0cb42f383348e5b1a2435e837a8c7300f431c468b80661a2a1e9c2ab07a518de15a86368e5701646504729806e33ea33bc0370ced189622b86248c3b00e430e4725830e3232046c2b501191c8e02f8d028e3f0ae4688471d807232fa38dc459194d18f601f863c8e3300fc6954715830e3412388c18719e11c3e1598c948e170fec60a404980660122022c0330089012e019804a808f00cc023404d806601322bac5f30ae915de2f98576828f016c0a34211806e0842131c05d04c5052602d8148829b016c0a643d780720f5a032c05900c9101602f840487ab00e41ea43db80720f6a1ecc03907b1052e02d814a842b00dc10a4219806e0862109c0370425085e01b8216823300d408c4113806a044a08ac0350229045e01a8116822300d4088440380be100a203c05f080d019e02c8066862317dc188426780ba099a204c05f0811099602e82648af317cc2bc45718be615c22b9c5f30ae51c1638d87148e071c6c38146fb8e361bea37ac7250e4519963928664802b1c6400a46a98e321aa2339c7190ce51b4e38e8cfc8c371c7430d46c38e3a1b4a35ac6c30d691a8e36186a28d1f1b0c34746ed8dea1bb236ec6f50db91c06388870a8db71c4436d46fd8e221bf2310c7310c411bc639887048ddf1cc438046c18d821bc2372c6c10dc91ab637786ac8ceb1bbc33a46ab8e1e1aaa336c70f0cd9187e38f861e8ce31c7c338460f8e5a183a393c72b0c1d1c8e391860e8e431c8430747178e52183a389c7270c1d178638b85e08c431c4c2f040158c42005230fc61f0029186e30d8014971b02ac0198b8c99770d540c782b506f5327e01b8d1e9913034c01a8c888d1b06143464c8f816e320a63ec03d19a131ce0618bea844300f41104229807a08a2112c03d0449088e01e8222844f00f411343e3807e0f8a1f2c03f07c90f7e1d183de98c7030c5fc4bcb807a2f2a600c179026e19425cfc0b7190d2e3667180448d1b016c0688167028d1a2e2a983fb1975122e2b380228883110424546858e221a32315c62b0e321a5416e467b80a6069a32cc5610b65194605c81ba8c9f0ae402d81c306aa099c342871f0d72063c18e8cf48c6f01741aa82670d161bbc31b808d0006019231dc0b105ad0f4e64f8262823b0c7469e408d80ba063c1aa8d37028d014e02e866d0cd21c3c38f86890cb23432028c11d00a22d8c5c68b2116f22c24156818d0386014c59d80b1011a2b440b48321024631f2046cb2100a62cec05881c301a6063402d82ad016e0c84119812318fa14e40e182ad006e00ec1318c950d0e1a1438c871f0c9e18ec089808d097a0f4c22683e5173d014e0e180d3031a016c156803700a62b4414382630d0e1c6433d83211801014e0e182ad006e0c841198c630cfa1c3c33d86510e320444343811f04c62bbc1418cc680a3014458f8b5f16ee2c1c02d818f06aa0ae40e183271a9101460288c8f18e62c745828acd0152014c59b8169024633760c78acf0cff33740d34053807602fc02980bf064e19fa60ec0a9006e06fc116828f183a0842639c2af00ba070c6708c7315f133860e1805d006e0abc1938d47064e070c02e8037055e0d5467082669a8f2b14143826319c3351c3434c8f855e2d6c58d8b03159601740c7835501a60a1c132868b0dde197c0a3816902d62cd435dcc1315d1014635d8051163a2c140948327016e19fe56786510e1e19f401b82af046608440df8b4d17f22e12028c2af19c22be40c9832700a219fc6a580b1162d01460e1805d006e02dc01d811b00a208ac631867b0e321a1c13182830246047c6478b169a970c9c0c981c3006e0abc33f8b171a86351e38c867b1801350e02e80b70cd61a1c0d382630a73059429c467f8386017401b80b70466318c33f867b0dde1c6432986870222098c0678283191f323c56f4ce1838601741578c7386aa099c34387190cf600dc1578d39180308cc6314acf831e00dc1938ce08d7702dc01d8b5b16362c0c02e8355031e1aec05a80b116d22cd46008053159d300658180d306aa02dc1578c730cb92b3e06980350d0e1a2c38c86ef0c9e197c089814d097a130427e8c0116d51aee58180d316b60d5415786bb02362b3c639c1651a72339a567c03b016e014411582af00e219741418c9e8d772c0c01a818f16b60d5405b82af159e059432e86bb0d0d2b3e58180d3006a063c1aa805d028e196c35dc7190c9e34e4670411d823a350c590411d959e31cc5af8b5b14ee2c6c5818d390239197602e82650a730a0c038411d81a6063c056835500ba0abc08e814d028e059429c8b6b0d76048459a80b90cb91aee0c78033055e338432787190d7633d232ec11b17e114e629b853919690476019805d0cb6197438c870f0c9e1a246708265024204741418b35198e2ba2639cacf1a720ae401b8d4714d62c7c58e8af9015a08d402e81c3032633c46318c73162e19ec08e871915be1a1c663828304c5351e15c805b031e351c1aa81c31a93099c342871f0d7233d26a3cd4716ed0f9e01f83e69a8f0ae40c78b0514f633e611a8cf89a8b326435d4d379946099a66dc5470a92128c28a4ca399b61972567cd371a86063c69c8acf16be2d6c53b8b03055e08fc056812519ea328c35fc6ef0d7d2b3e0c782b91a76) (ReplayFast.packedGroup 6 0x2d7a074cb1f06a608ac028865d14ee2d6c58d8b9302f22ba40138b4f01a2051c0468645037a070407481c716912c7e1a980510cba29dc0b28b1e9727197453b835300a22c7e66a823d16910d4e028865d14ee2c6c5ad8b77166a02ac1a98b1f171f051c314804500060014046414786aa0ad432b8683028e003c1334353815602ec0b28cd5169201c41418353056a2c7a0a3c355031e051a5bbc38f00a12d7e15a83550cf52d3e1c48b628cbb19741158cd900a12ce61c080a08ce716cc2f581cf0ac20c5c101465d80a22c6c5ad8673166a197458fc38b16c52c0e16181a31a5114c60d185308213040c08480d90629197615a83550cba2b2c0b480a70cf519761aa82b5018219745818d3901a6339a32ec355056a059432e8b078d1229fe35e886b9a7232ea33dc1850cf519ce02883890ce51aee0608c868ce72d6c58d805116c60d543398acb0d762d24126832d1a720d8c43546bb83820cd435d467396362d8c0c78b5b06aa014453f8137160634e457480d3022219cc3268b49190233540b2814694ff2d6c58d8b6300a230946478b490ce62ba41738cc68ce7070415a80d1006202346788672838f0a7418481fe80a301440e38b1f14fe04945834b1f9a062ce40918b06838f014458f8b7716be2d3c69d81c6969f01445af8b7705662c7c6538b39180a08ac1178b95169e318c5c980550126025466b8451172e2e3a66bc0b3030a016c01b8caf193235345834b9788aa2e5c2e883e1074e16ca653c0bf180a30761158054980b01445bb8b5f163e071e5248b06838b00c418780e880a3071c02881c514f6049458243d387420f1a0e2cd03166e048c5824051838a071c58e8051166e0f4c53d82ad046602c435a43d3966e2c74156823307a630066a68b0487a7061405886530c961a6433382d7034e0a0c0b2816919822b32028c1c5038e08cc58e82ad00a202d40568b8114f60f4c5828c890ca631ac10881bf170b329c5a64051838a071c1198b1d055a014453d86b59a822c12328c4751a8d14c61688c0480a3071c0288acd038a08cc58e82ad1a5a04dc5828aeb01a60c84644816b005a14c460e864d0ca62d3431a864718d60194074821105060c240de81fe8a630ab41908c1d169a09445c2405180a207140e38233163a0ab41e98531031a2c12298c19b18022bac06880bf00b600dc3288211037e2d3435a8caf193214c235ac6b51702329e6318b848ca319f4607853182222c121e9c3211609071e0e281c3038e0a1c054805d04660f4a0e3c1c500a214c45628233038e046c3288cf502622e7c53546518236066c05c865115be04b46438a6a838f07142988ac5194e071c0c38af8864b340424041c7816208cc0e1805d07a60a0c1928a6b038e02f43458b24864b08cc0e180b100ba0f4c14182ad0649329e2988ca7162d32fe23385488a6307146888531197e048c55f4cbf846632fa298cd11038a14c466b8131046a061405881c300ba35441e98283038e02f43458b12838f08d405882ad038e01c26a8c2351491335e66b8d4f8246299266bc23314922992398ccd7193d14c605b8ccb1a2207142988233030a02c415687308a6334440e2816519820a0c11985309a9b0c84644402f851200ba0e2cb1b038a2d6a5bec46509111ad635a8451007e2df26a5c39b0785352601083c4970f1b4c32186290da22e1a67accf5162d2e1e024800707a92e0e26281188d6b114c35a81a317051ad6226845501420b445c345e18d6a17826a3c2d10b9d34de0f680228a6302c42984d2b897a150a68fc5b30ac215a41024d11838a08cc67a4cfb87360f9a67accfb194e33d4686c12515f5328e0a38ca304cd342e0e682049a0b32e40244cfd88e6151267dc1c50386017467a8cfb19fa2b1c14380a907a533f608d8cfd014602a46438a5499fb070c02e8d0319fa2952681c11b1a5933f614383d299f733d408d8ca7173e29ba646cc8d0d0d33d60e28ca716c9335e33e86ab069532fe5248abe98ff0b44611c47301412d9657d8a4986421a5e64f8c75191114c60e1805d07a507166538b35038a14c465f46938afa0f1a298c22b04722db45a485310236308a298c0b1030a0aac2208acb02d2069c334863519220a1c032800504c5110605b8054869f1b9c2988500838b329c59a80b1038a29dc1a780b1030a0aac098869305061a5c0158b650882059403880bd16d20fec315804c888304c401980b118fe069c226866b088232e4026444187f6110234bc0b1055618ac02246938556017416b83d30d2a001465c8044897f0e6c1e3444196d202f42204353838200a41318d0b008907166538b35016207141a7cacb02d20a1c155805d0e5600141e9402f805e07040328cd704c5071659a80b1030a29241558b9f023633d40718b03038a0a0c192ccc1038f059439841c581a602c466881850556017416b83d30d2a1a4c34b81c5038e32643548c910cda04440898265035a0c9425f835309be18841a7869b062133d659a80b1030a0aac5748167034e19bc34c82d7050605ec6604cf1850605946604cd180ba0a146684ce3825a0112670cc71008933460e083d2997f08fc53b43a187420e7c2f74cb3808a31c46444ca7871a0142339c1c1061e098c0f386730d0d328605f813719050cd60b58334851f02a4017828f0e5532566428cb2991b32f464f4c158242))) (q (ReplayFast.packedGroup 6 0x6fc033831d042219f46078c00811b2cdc58e8a4b006e2bac5fd80d102ce2d340df803102f20c3c32286490cae321430d86750d1a052424c822f037e0844109855f03ce0bd41b5831d064617841ab4067845e2e12025c02d00a20234055804b071e2c5a025c02d011a0294055807f00ca01440258ac700ce0e245684067846e06a2025c08d00ca014411b838b009600b404680ab00ca070c03f81ab00ce2cea0d5c1c3198e0a0c1318687193232f464f8d390c69012e016808d00ca0144025823701560e245b2404b805a023405780ab00ca070c03d807d00fe00dc0288b7716762b845a1835501a2009c1338ca30d0e059465c8cbd002a33541c98b330462012c31383cd167e052e23283e0811b00b4032805104ca023453540e988d2173a046c08d07162c82046c353011a2b140538b17026e32846128b1905121ae2046c31d00fa028c0a58b1701662c94074814b162e02340b2831d0cfa303c33681ab15f2045c29a8bfd164d0d4e56f8bfb16320c74187822f0e61052e0a5808c84cb01441c58264869f126c259428d8e0a1ba4280428b84a60152132c065038600b403f81c7014621ac0e1807f06a5071e0e38a828353070c033c355063a3234133402d80a20e2c033802d163a01945bc82b9046e1ad20c2c1bf19ee31bc108406780a20e2c033414788e60f8206ac2f70629019e028802d14f60194033822f0309019e016805114f6019406a8051005a019458e8b79028e2d34612824d159a0c740d48b3702d2019a0d4c1b519420cb4575816b0ff5035606a8a7a830b2fec5a6417981a2071206acb7901822c7406a8147169a09346774147863a0ae40df82110cfa303c5678b0481ab2c7417282e3191e33040da8165166e019e66e8b04805b01441c5802c80a7093c176402d805a014c028806500ce2c8411b8ac5004a01143148c850cf5019e5908067046e062458b80d50c5233dc0228b19004e33540bc8ade81ab0acc0e18c850d06327c1bb826680cf2c840338b17046e02ec15981c3063a327c33c867d192219b41318539034d019e59082b3038608dc18e8c9f0cf231ac648862f04c601141418027198e2b7a029c02d00ca08dc016806500a20acc0e1806716120d545c7826702ca1a1c65c8cf7008a2c04012805280cf0acc6a0405399aa2afa016c051071600b2017c5610afd00b603282b30386017401b8051005a030405d80c5019229ac5418a6f14aa0614549835502d2014c6518267028e06a40018c910c662fdc23d8066805b0194028802f164229ac57c832701aa2b140168b1703120acc02e803704ca2c645948c630c7a2c94591855308a231da132c2b303860a241318687197a03a660e8c9e81ab00b458b81890566070c6a18cbd01d20c7432e402d81aa00b40a5caf9063a05e456f81650326033c088864d0c8e0714074cb1917f22ca206ac08d005b2b1457c82b303860c9c0c9802d15be3284115824d193e2c6433c82891922098a016c2b30386017401b802d019e04443268653181e187c635863f0726086422683d107c22c8a046c2b3038633546608b19050608bc131831d191900be03282b30386017401b805101d209940c2864f005e29145418a6f06aa023431b814700a6099c00180d505160a3431981a90d123244033852319162fdc390834f029500be159802f0e5a2fec5a9464f8566070c0b48b3b06aa099c3438c99159e2bea132c2b30386193c334826510d50cd616282ec84cb0acc0e18355066a33b41338687197a0992327c2b3038605ac334864f15de32841158a491611099656e8ca1045634e464f40e980ca09940748a73150633b45324a7380ca21ac396cced16be2bea074c0650566070c074866995060d4e1aa8b0704cd03a6132806501d22b446768abe81d3099403280e906a605e4334872d161200ec159805d006e06345248caf0456113464781b1014103a6132806501d205e4334886b96123074524472d993218d2334c1c3011a33b40688adc84cb019415981c30cd20acc0e1826502ca0acc0e18cc10506098c3438c990c6a0594660828300aa1ae60e182b304c61a1c65e822b0cf70c7464f466995060d54133868719322b3c532435380ca0acc0e1805104ca0acc0e1805d006e3304141826319220d4a32ec22f193d18d66a68b0886a700ec1738c8f036202842268bf7031e0634584426595a20d54133868719322b3c55f4185831e061459d40e980a20acc0e182e301d22b440e3c355031e0c7439640e999aa33045398a83045e0472032c0511636197453b80e91596071c1a98b35030a099416180a5004a2e340d3822b0cd619a465c8635008e019414182ed07f603245b4435380a20e240e3426582d20e2459a41c78cba29dc0748acb014a2d6c58d8b63056a0d540e382650cf62cd2132c65d14ee2d6c5b182b501d22b2c05281c7004a2c6c0a38629008e18cc03383fb16d210a40c7803300b60144132844d14fe18fa132c0c50911071e58d8b5b0cba29dc0748acb014a00940288169166a0d4c02281c716362b2c115805102d22cd40628b5b16c60d5415a886b0d723244132828305d9071e5b1803310d62d8c0c78355056a016c35c86bd1902324431f8267038e003c27e814c86a72d8c31486b710d5071e1628b6f08aa11845b48be716d503a6028838b16362d6c0748b3516c62c7c32e8a770156) (q (ReplayFast.packedGroup 6 0x357a6bec2ff065d35ee16082269af3007410146cb8d96000400681c69aef07241124d7598e2011a6b9c5ed066531561208c549ae311bc6b7c2cb0b52172a651c377194535b60df822f042135ae23a81a30a8d2e4e0e18b929ad30edc57d4d679ace28f42de89e49acf16e42db89dc94b70dc41b988b2825b04b4094812f825e296a688c60507c52e9e1f88ba68e170d9414b8c288cff19fc3858a968cff0fcc688450b8c0a0cca1dac3b7076a21e20b4c0df0a15034e09180d302d2029c33f4d65837e0ae41084d63816e01ca6b0c24f052e15f40e582009abf12742884d5d834229ca0b7c51f02dd356e1b28386985f0744617467f830e19fc0464d5988da14342a34d578ace104c2d6476b804e02b402245c9839208a22e3c5c7013e17223b3c2c1044519c633886788ecb1dac3b384df0ec91dae27584db0ed5325e2c48c96952706fc5494d5589fa150a6a9c50d02b935460c380b115c1353e01f84cd0132025c5228546822713140894ba7974e0fdc5d84d438bd212e269fc3270e2134ee01f85e90bc6135269cc0ad046a0ab43698ae10c52000c0224d2387f22e9a68dc1c30e51189e1598626830b08c40c24b358c0a2cd2689ca9107d62a32663c01107b52a4e1168cc694af2a4c2178a569a230fec5d84d0d8ab616dc2b94d058bd2178c2684d038daa19e2680c2b91a2533d60c38a9e8d27006c3494b238a1e0572534c5fb0c25297e20a85ac94bb0c9c15c8ace94a301bc2254a4f8732100a0b6c18d1645059e0b38a5f149a05a452e416782ce29440b58a6882cf05b40b38a4e99e707942df857886ef004c002837695b700ec56d4cf199e60b62677c03f19db126c2684a638252298a56dc12d15b604ac0918a5a95b704b401d8a63023e297a096c131025a049456d4ce7843231d408c4bb5976a16245e34435880210d2524ca490629337604c808f0919335e31686cd07e20f540038046851706241454ccd84660b72663c2ad0e51329e0928d3e994718741094ca185020bfc1b04c9b837e325e15d8212991f12cc08246e39a0a1b8a25bcbcd096d1b1636286d6991b302c1f04c8b887e31ee1ce841e98ef062463d450b8a16058a637c4ff029931160c680d30231307601a81950c81301625283ab0bdd036606c82fb020130060478b97873a008a269c50d09a52e4e1598218971f064c08c4b8d881a06aa5c2c7170e02167a375c7010dd52e0601e80a08efb1e34031877c96f3126c5bbc6050bdd2dae2de8b6a96df156c2b84b6b876615c25b4c19b15d11b6e1b986da96cb01d40be4b63882a11221e1c3c30afd1b6e2e0806308731c5c36d8438961b103c22345018a3214cc2804ac180de0a8a55ecb0d158210ac55e4b0d885a10bc5864b5f8bd60c525adc6fd0d412d4e071817e969f156c2b94b4d804a01125a4c7170dfa15c25a1c7010b4118ce31985a086af0dac1ab4b3f8a66140a59dc2c703a2088a59bcc710221225e16081c90482088a442c897110a0ecc43d4b35893612cc26784d108e215121abc5bb04c21c84357835683af075c0ec85ee966717bc0ec8364965307241228222964f115c1cc83db1a361022592c45b073216241ed4b2381a62b82590c05f08b21b4a093c127022d2c7e0cf835d02b52c762fe8614963703140cd80a09633031458bc19d01412c2615f8297039609e2540cb09150208dc5b04b09846608fc53c4b07894a13241d385ee960b128c3244b018936311257dc55b0aed2be6216842b155d071e0e383d495df049c54f4aeb818e02e455a435388a20fc41a983d895d30b2405040cf819e034c5504ae1806a325a56fc2ab03820a141314add812a0152568c47107c929ae2358a6a959f061c64d8116959b0d746184acb8582091c1764ac78b420dd412f835e958b0df417f835e950701bc0c04a7f88ea2fd253dc5590ae51bbe37786f694ef03e418b4a7381ae056a537c49d096529ae1d183e094cb1bec3844a4b80de0a9a21ec43d090d0f0e1ce83c2949317ac2c24a45893a12d2435c49d09711fee30284d48e63126c25b472d83f60c6235cc7170e02168a35ac49b09691a3620a85148d130f042c2467b8c0a0cc2334c27106c919762b085ac8caf1054287464f8c0a133a324c1570a2119162b280228a0b14cc282463783ee035231ac5650ac6008a319c6f10e41187e24e850e8c3709c42d745e18ac216022afc2f906bd14e6179835a8933072c13d448b8ab6168a23dc2c906ba33321e8c0370d9e32b46358caf0016084a1e6c05f08b61b4a1bbc3d706a7348c0244323833a031c693429d806a131438d8c1102310a2e157837a84cb0abc0f3c6410d7e0dea0e3cd23008d06ae29e81a98946143a0bcc0951a8d023618f811080cb0304145405183260c9c088404b8afa0f12016c051005a01940258a7b071e04c459b406596ee0194046802c829315a4245408d82623432032c02d011a01946a78a6e81a30c9c65d408d811a00b402880d114d60e2415981c3038d03460628cca811b00b40328a7716ee04c459a407b874e0e942f7406580a200b4025c11b0d7500b6028802d0096019453d80ab071e2cda033c327159e31d4108406580962c74016807b00fa01fc032805116ee2cdc05380b3159a2e04046806701a22d341268c2519aa0a741c580f91a3e2de41968d3910e503460598b8100fe03441c58b7881a3) (ReplayFast.packedGroup 6 0xdbc46a84010ba537ee29988d50802233c2438df788fe2ee247cc8f912f314cc28c85f70e422f444bc85a31be610044f04979868e0cec3f9c9790fe627d46f7c0fb1bed20ee0ff8507185a112423c8def0edf1dbc41d896b867625aa6f7cdef1bf60dbc19d89f5117537ee299851900c217dc38b87210aaa32a42d1833b0d0a2f440d2837513ea29a41c8859d05aa0a4445d48f986de23e26f7c33b068e27d43da80fb0975141e2838a1e9afb0df46be4dcb8bd215942b18dcb0971141e51a8507147130de234848c907727345628177107612e41398bcc8a0f30dc1e0850706de23ba283cdef067627644b884010a3a2734562814304be141a6f7c5bb11dd30de19d8347186d27d64e68ac506fa05d44fa4c3792e21fb4562837d036a27d641d82bf072123d623983e683ff07fc2368d590a8e22de04d81a3186d07fe18481fe8ba714cc46a8dfb11e907fe0ff8d7f11fa174c380c33b1175168e28c85a283ff07fc45b89f51afe16ec1b785f707fa38246f785a38e421b9c38b87010a66141428081430bb6175c2d1872f1bff097c6ff4e098a3237be4b5833b145527d66bf85d2916f35fc2e989f5116e0cec47849f59afe07fc2e9836f0b7637bc2fb87170e0225c41fe833b13e937be6bf8e088f630d1c3d845d3958a174c2118def0849382650f851d13b228e42e98d23867625c22e9c3c10ba6273456281531076024c04f8273084e0ea42468e0896a70df456286051a450a4e2fb87130e2e1a7c3428311052601845a94e1588fe271a0ffca4303fe280651a84eb140138360f28c0883ff290c0ff849d146a0cec27a89a90c9e254251ec9e50b8223e20ffc1ff1485289e1ce8424937f0dbc47d41ff8bee28d40ff8873147a0ebc513851911f20dbc38986fb19e613d44df4a3d946a12cc19d84910bca17b41fe8a270a6614043768737189a0dd4706897890e728f42df88f883ff07fc2118425013e008413d8ac507570cec4bc41ff87820cec1a2834710e612e41d585850afe3854213802103fe09144bc8e1786fa0cb270ac3c1013e0254231883b08962b1403880fb0f6921ce1e085d30bd2127c2c28427013e20ec562887303de2f321d5c3c10972174c2f585650756309c21380d7013a118c704815c9c272b141be8c2f06592746291851913a138461b788109353137c27a89a89c1f0dbc0f28ddc941314cc504485b83ca078c42d49d593aa147428c89da93ab288429189d49c1b348c1af4e0b8a6e14cc50b4847908e288428f884a908f146429288469c13008c1ce844b02ee12e2613c365184e0d82703c9310a3224da3d9c3470f65381619d896f0a3225a2701c5df0aed380617f8b789bff0dd41b14dfd8bd60d7a6eec7130aef1a7c37d83110aee0ebc07184b89b4724ec2928820906f368c41b85231095368e295852513b527d66ee8a329077368c13d48399072146428f883a907327d429288389bf716e46fccddd18ce37ca422c52910891e9e1a087a69bef06d40c04da38aca368a422c51b0a4221126fac7371be717142fe86129be30cec45b49678676259a6f4c36f1bd10a261b78288925f146c290892e9bdf027c010827a9bdb1c4c34f86fb1bd70c442ee85729bd307946e94de7898a2ada6f2c6fb14f50a2629382888c8b19142c04de386762562485c4f512153786562837d1a4730bc6be48b58676256a21bc33b11690a261db85b90bea1c9c3898d990dba1bec21b82891a45377e26d84eb141d37762ae85c50b3d273617f837d06c120c65eb8292905f20c44e6882f0a4620ea4e6c5250a562732418c5270a4214a44184ddb83f20a826ecc3ab0ad5375e12e8d63054d37561d1846b0841374e2ad85b71ba3301c2b94b858ab616dc5c24dcf88c612326e6cbcd096612d41ce8dcb81ea008a6e4c33b068a21d26e3c5ff0a6e1cba504c53514110a6614c83909b8b0cec4ba4dc38e121bec5b74a1389ea138c5094dc1803a007c140809f084d36fe00e81629b7b1f9c19c896c8ba7006c2e94d8b85ce0a9a375c4a50045122e2db848a8d73038c54145d5829e05f22e9c099084d141e35c85d30baa168c37585068d731c8435c86e71b1536ee0ec81cb0b0136e619d895c9b6f13ac6dac4ef137536ce063848c9b63050c1b04daf85ce07e415349c38b8a270a6d6c2b9194d28c62e28a309337137c27a899a9b57129c2f744d9937a136450b47fb894e1fea6d4ca370a6628a229cc3690a71369e17482a69b4b1c242d14da3839616126d0c84f01ce2812567c035159d241e40f836d120d270627484eb1381367e0d283909b3b074416382809b3713a427584d7135936662db855b0d71365e27584d71259365627484eb12291b6e29586da9a8308dc6a0468b815e1a2a395c0a90e55335e0578cd6994f08dc6534d69816a0b721a9c0af06a50a760ca829c80cf0ae40334cf9855a33e2312c0af0c49348e2db8d68974f11e45d3416f86da05ba671c02719c531be1f98d22832306446374d9381922df258dc2c3163536460ce854880a70324029408d83260232282c5190a091c8e22b87228e3b0adc38e471b80721c6a6acc1a11ab1354e0d08d5295f716dc57d4acb81822b2a6c7c2cf045118f6060863c82d306840b44bd9858e2f626c6c5891945362e2ed85069b13055c2894d878a2217b41b24d8588ea360e16580a09b0307941494d7f82ae)))) (q (q (ReplayFast.packedGroup 6 0xdbc47d8df311ed12c62998943125a24fc6c4852e89230ffc28c80e51b860a242f985d9028625142588a1b12ca238c2ad82f10c0207941b7871309222f6a2ecc5330a32370c2f9836106ea266c39987350dea25141b788fb117a238c2ad84970bb112c628c84fd1b86125c258460f8bb6380a276c3af09750ffe072828909da006449a83ff16a625b21ffc4bd06720ffa00cc1571852309c1b28c2f003113b60728e1d14550a264e880e509d60a22149c4df09f21f6a144c0e51c2629dc3eb40e580b228fc5028dc309da039451b88f112760a4c1b782ff12e61804177855b0be60a2450589f717b50a262f6877502ae14541fe82891c3e276a149c0e511e213b449d836f146e370c50285f30526282c37a87210e661bc44bc8a32852723c40f2836f146e370c2f98157139a0d841b28c29184e25cc1ba8c2f05e2180414980190926285a072c0e511f9176617886010e0900660ab836503b200841b08381160a128c29e8515003230cc21040e5940a13b42ec82ff05de14846e185f3128a0dbc0f2860f0e421a8c373831101c603943dc8c1f14521fd447681b51c311ee60f2836f0be6183c351831101c6055c70a817b04be06d41b187b906ea0a4a2ecca050a4213b46e185f30bb236644a18a2906de14cc37a87210e661b9c4768143139a0d844bd8375189136664a28c1f8be614846f445d98a42370c2f98157139a0d841ba85d9128625ec0f282928bb3055c1b2825f06c20dd42908dc30be625141b786f51c2a366439985d907fa307c30b44ed9472281417c8a7709da1fda6e1c5bf0b6e23ea149c1570c020bc41b782930e5e097c2968d8698cf319c2d0492b867624aa57dcb531bc518866e18b32896317cc258855b11f628a41b78bdc896318841b787e5096222f2310c7130e4e386c376852f12d912c670d86e88927156c2f984930c421bdc34d8afb09620c4270fc4110f61387624e8648892312442bb4e1b85e2180c3824e19828605ea2ebc5d717a521ce43985bb0b6e23ca5eecbdd0a5d38560f282929667156c2d048b79666309a324c1570c92145445b87a0980f301c5b74e098a42146448e4b438e2e156c5a14c23807e308a219c401086537ee2f98de89bef01ec1f34dd38be6374a6fac4cf09a211c42a34dcb812a15226dec4f713411f5e4ae83410fad108e2368422936326c450f4db5894a17ba02ccdbd00b2372c4fccdb513f1372e27a805909d6267a6deca3900b2366e4e584e91409365637385029b131bb46fa4d3b8dea1ccc3094ccf89d636e2616c46d0841307e2968d88967f12545e949d782f605fc05c807491db125459f48d391da16e42dd88d291db275c2e088ec89e313c43ec4bcf89d613bc27987c69773165c2c044f189da13c44de4ac7860a0d7a51ec97309d22552505c5210a3628824fbca21092a27ea4f6c9ed122a24ec274892493db27b4485cd95121527b648784ef123d25664ac84ef12991f663f787cd09d21f624cdcccf189225923d0c46d0a91136626c8d9b13361e824dfc7b106bd006600c81db04e6028248bc91709b326fc5e784d893a714644fb49bf93da27ec271899c922f366c3e187a193e613744d0478d86761e3221cc5350a66282a02cc9d30f42016424e8d7f02ae1454236843880b301643d083bf078210944a28917187e2d4c4df49f589f2249e27a879e922f121c2a08939124e245a4f3c9e709ea137449649e7922a243626f890c8f4329bc3d049d385f2274607f8316922f245c4998941122610046fb49278a6a14cc49347a180b21e8424d8c3f097203fc4a289d1137f26fc3d449d19c02126c25c80f50aca158c6e58c0b012e151c69d49bf8682240a3d0c059097603ec07f89450f421e9427389288f4313e426f87a08f7f06d40c087bf00e926ce3d88360931f1e7427088e28f8713e426f84f50f851f763ee84e709f6268a3eec7c709c61f723f3c0950a851f96473852f11c51efe05b81388f630c1418380228edf307c26a45d3889202f4246405980b212740ab85151afe11b421c84b28b471d6419c87488a0f0d1c3db4439878207fe1ce8420814f0cec3d8405983fe016421c8541187e12f42838745014e174c4f485a3136613dc1ff45a38bee10043f985a28ba7174c4d847458fca1fd427b89c88ba7174c3df443997e630b202cc76f07820164053ca3d0b7216ec46a40598ede141c0ff898f00b2029c51543ff8fce30fc50640a7878217dc053836f1bf5029e2d18401078227a202cc98f0ede0f0428381ff13a228a41e08487075e17dc0b28533137e1c845e886e713a6385421c85551772016403080a7034a0ffc0be8181028603ec28185d70e5e184c15e81330e8a31da4e9c3c113cd263e3b783c10a0e07fc24387e5131e26c627a89b0931f14cc3df836f11aa10045dc847f119d1efe2fb85a308021efa4bcc55d0b8a2b1c58e47bf89be13e427a898f187e1efa3f2c4f909ea26a461f87c88edf1dbc3f288f9948616ec47e47e58fca1dbc51548bb987e36f241dc3390fcd1f963b7850703fe1f943f9c36f11f91f962fb87e51486168c20089e88fcb112425984bb0bd217b40bb8c290d111dbe28381ff0fca1fcc3b78a3d0b72274a3b7c76f08911fce19d83470fe627d42248a3d0b7637ea3f9c7f30b7622ea3f2c507107623e43f284df14151f9661f83470fc923e647c89790ba7) (q (ReplayFast.packedGroup 6 0x158c1ce858491ff0b2414048fb8b3a098a475c3a9083d1f964ac84f50fc91cd630b8c490e691f9e04887e68c0717fc30148e18a1619ec46dc2cd04451e863d08514919311c41f048c7899a136245ec411088522ee17b8b76917304946a048b78956055445b8c2d0a2922de28785110842055460548b5814220ee29f81510a211f964a4894d09d625523eec39b19191f6e1cd87b88f871f0c3ee47d989ea25fa3ebc6051b551f565af858081e703cc01147c1919613ac46347b985f60bf401147ab86021eaa3d9c8d111e213a446e47ab8606008a3d3c46709111e8e167822289e713cc3e084f9133913ce27984eb0f8d1e7e01b8d388f3b14d450644f189e21f646de89fa8f1b181425383030bdd1dd65e6802301ea12d230cc619163a28942998a328ee301bc223476f81f20c623a7c5ed065d1d1651e895e8e6b17f44bb46cb80721b2a384c06902f91c1625585108037158413885af0e0a006c13885610b6616bc2378bf515811c160ab8d870ca20d8a00dc2710ac216cc2d7846f0dd2107c00d870106c6053c05082e3054605d41c8470186fe2ce2374c06905d20a8a324c36f1c19183e24a851b014d180e2fe8a188bf323dc0f2893e8b4707940f188608b3f0e6c1f144b18ab6167a249cc8704b5122e69b831487ff0dbc0f28492852723f4144c1e51289029e6ca872080b3125424b89f2803300640538059145903960ab89cc814f0a2414980e505fe0be42f680a7003201643248e051c0d0a4e1498289851230fc02c80e505fe0be405380190b450a4e02c80e510e60bfc17c85ed014e006432482890be2122c14985a301f606d42fc817b0c06050c5ee42898032016407280a705fe0be427584b081cb0064072877500b20a2428c8a228513384c144805901ca029c00c83ff187e168a1ffc28900b203944398775014e00641ff460391720dbc48042939256258a072c29316a6029c00c805901ca25d42fcc33b1279168e2d187b31201168e19d87a6896322d449043ff941217c424583ff1279122e4b4833b12610ffe19d88b912c60dbc3c640e580b200640538a7701ca0d0427587d48527016400c8293014d0eae30281d68527377c26f89ee81cb13ac4ad40a78032016451f401981ca00640538a388033029c00c82ff1a450396053801905f224e2053c0190bda029c07284b501f61d12072c019014e039414982ff07550a4e00c82f91282029e00c82ff05de17b405383ff091612c42fc8293187e183a258c3ff014e006417c84b10b45108e211876e89170ffc053801905fe0bbc2f685f90c0630fc0ab851507fa2c14296860f0ab616dc0f2836f0aee1c2439a848a8c070be425845f98032029c17f8ccf0b47006405382f91215122e2458dff189912c661f89f48527156c2db82930a3225aa1ffc3ff003217b432480a705fe1c042f984b10a3237a21ffc01905f2279a149c5f31c1d029e1ff8293014e039400c82ff05de17b447e855b0b6e17cc0f2836f0aee1c4c28c88ba87ff006417c89448527029c072801905fe0be4183830505de17b46bf81570a2a251461f82930e9e3732149c3fd0a5a156c2db85f303ca0dbc2bb87130a46168c01184111bf2278a053c0e50ab6006417f82ef0bda17cc3248293117a238c4738603092e1c1437484e10fca029c3ce42938be6006417782f905fe156c07285ed0c920a4c2db8307060a07941b785770e2614644ea877112da008c1dd84b901f620ea149c905125a180c49a84970e0a1ba4270852f0f56029e0a180fb19a500661498a350bf22d4c00c85f9187e1e7c14980a707fd17e63cf855b052600643ba805910e60ffc6918ac504be30bc6be85f90f46237c47288eb0a6e171463386128f470164439879f07fe0a4c6918ac504be07942ad8a310b421c2437d8b4e8f3f0a4c51c478d892e1c9c6e386ed06ea36c42814019852628d400c80e507fe0a4c4f88afb0f3e146c6fd878c8f3f2d4c4b34019803213623c6cb531be11dd600c8e1c87ff0ffc149893887ff0ffc1498e1314ee25c41a087ec8e5f24a4271890e8e0f0eec25c43ff85260ffc49d45dd878a10de010820087ff2744072429387fe0a4c28c85dd09be13e427584370a661c1c4708799187e236a383c5fb0be616fc0f2836f0e5e1c4c39383750df61bb41b081430a06176c2b9443787fe13ac27c85dd052614646fd86f10e0e30fc5a984368e0f2d4c3c646f189ea137c46444ed81c613b2307c3470f1917761ff828909f213ac27a89e70f3e30fc491449186821ea2149c29316a61244149801912d60ffa248c29316a60a241498019092230fc3d183ff068223fa248c29316a60ffc144829309220064258c4f50676252a248c01909d62472149c3ff0512124470e893309be0a4c07d833b096a25842f28de089230ffc25883ff0512055c1b285dd0922055c4e687008923097c248852102ae27346dc45dd89be365c48d45d98a42248a258c4df09d627aa248c36f03ca16fc0ab85f31c2a1c4c2ee86fb0ae50ffe14480e507fe124424d85191b8617cc29989450962050c47e81e506de1c4c39386ed0c1e2f4a258cdc30be60d841b288b706ea097c2fc86170e5e1ccc1b7870711f623dc2e28b3289230ffc28c84fd01ca370c14485f309222b144e68c2f028635f42f285330962176437687e517a607941b785db0bbe37722ecc7370e4e) (ReplayFast.packedGroup 6 0x131454f42d9955608ec05a82b1196e2cec16c8285155136ee04a8db580420f826cac1c90486088a42cc45d1b2a2ada3e9cbe90a63092c55c44c385aa045455d80bf00760f2c167824b1676088c1138b2915520c04552829f050a2a7c11c84c310b21334298867a822b36d454f806515561f4c08d8115154e092c663c0bf00a90456158845f045a162419082170cfa1a0460786d1198e04523e9c0bf17ca320c3e98ab49b7309f46dac4c3153d36c605f803b01422a7c0ce8de69b5702bc0244bcf87122ab23e9c7d3179e2932644c1231911346e02e8d1a9b4f017402f8aa91566118c5744d9f98c62ae2116c22d046a2ae45528a4d1836318c55a4c1b84660aec2c48a9f064227c460d82169b3302d415d82351b2f0fc45ed41ff887607fa6cac4510ea22ad20c7c197031e2adc2868aa09b1b2adc6c4c195153d27be4f78a9e9b0f1944556818f1ab22a826bfcaad071a2a8a6bec23b154934be1218d2e996f2aac55c8bcf856202d411583f117b62a9c1228aa5005218ac02447d3856208ac05a824b04a22a9c5528589192a326a30cc611155918562c4839508be0f6a034c069030117ee25a8c3d14e513c627884f389e62f3c27d84f50fa5132630a85fb0c31131e26384c918a117262e4822694c704d45314af3815632da2e4c5c904b928f63d5867a885f28f4579842f156928f6218842b15651b8e05786e3147935a609081168dc310ac51e859d0dc21b542024d65846e013251ec42b1479350e59d8897054935061ce83c696972d2c11e8a789003148429288009a7303740ad46db8bee1b6a69bc3f107d22a32069cb2b17462c545a280d315a92e162f98b849a4f07dc3b74b6f803e12a4425c51516de143a41ec83d0a42212a691c1b501f62a0a4d9c02302b226ca690c3bb0822112205dc0bb00e5341e2b281f30d1133e61908b3899af153c0c581ac99a70b442d748a188de351a3e5c3410f9521962868bfe90b713d444a41e190ca24dc0f088ae83bf216c47481df114131b6186830f1bca1c4a603c271158915c66368570969315645a44a2f8b6e301a4e0c9fd138228ba0a0c44102812d7e05a8b5e999f0bcc130835a998b0b3462b822103a60c52655c49d096a324e28a8d5d0a1d319e13683648f8f0ecc3e34c61817e06ea62fc3c1096525ce4b98022930711d44c14c49970608ec6784c2f893630ae30284d08d8b14cc53443b9872e101436283b89853126c3274c1f81ae036c2884bdd8596031a3a7c5e50e9d2f6e22f8d8c96c30b2c1404b5196a208bc11c8b6096a32d441198b4a8baf14cc5e886e70bae184a5c1c02917052f4e01480469743075c13c4b918d320b5a5c1c23b00892dde1ba8d9e83ff118c0ff42f585ea0d625b7c1a102b52d7e1588c5f13e12d4e5558aa519a22aa25a7c01f07892ce60c38b389687061c0918b399a420442599c28518c12c762318448963307441638220960b02446434729848e0152006c00d00261ca257dcb9f04a929766788048947b113c241492d8f72008c077831691c30bdc49688e0946717b42f384ce94632e845c88ad318620a1c5bf4a2383621e9e1c283908edb07ec06a46b3836a0e42281c6b30a051da62f98b4289970c8c23284ca84eb09d413480188ec700cc683475b98a208923a8c0c30076068c693427d88ae0e641ea41d984fa09e40ec85ac8e9706545c1474981861e9a332c5610b5d14d6056804882df1dcc01d816f027a14d43b684e10e9114d601d813d09be13e43a1416f802e05bc0828107007628620b7c753144614d43b187510eda1da4071803d00760cec1a387550e860cb46be80fb027e0dd43ad874b034a31340b786650e6528b626f87729447026404b854914461d8e3b984df0ee613743b14a23893a1d443b68a230e9630f45164a23893a1d44288801702ca288c0804a2d868e1d0a3b0c3fd0b591d4e3b987770ea6137c27a87609447288c04b803b002e28b41be815b036a03ec09c4a2d807a0cb2512c2f306d20d62511c33b0ea928861f68baa8a6b1dcc29a85330ed128660da813e8ea71ddc3a9860506761d5a506c03d0bd6178c1994a099a8616124fbc61b04e237f24fac6f3040527c61588d6893df0c8467c484580de1122258c5b7096120e6422883893d716dc5b749e7806e29724eac035192509960c482648ce70a5c33949d1863a359238ac589164a32ac10b41c787ee00ac02340118242335c1f88c0f0e2a004400181c682db016c0b649cf8be61bd24cec2e905c602824cdcc2b0205263e0fb8314818f031c6624983858a2c624bfca430b7227a24bdc2a7054a0b8c14049798a6631224bbc0691b4d25d626888c9099d25ce3d587d692db0f042bf496b8f62008c076815312d3129c0704967816e01d24b2c56312c70efc2bf49618bd6178c198495f843a076a301c5fb0c051f9628785150356068405047458fca1d124adc49d0942058a4acc56503e616024a6cdbb0501252e0cc8162929306040be80d702091e76705879d144122de45b8022928727fc2e28a02926b008c0a989b2926712941d649318c0a36d2496c1c90a1524ae4c788f08a4f149c4fd8523139d149e290852713b5248e6df8278923b1eac48e49218ac60ef42bf470582aa1c1248ec4a316ed243e15f82c50b5d242e15f82789203067c0b147d98fb2260427789828fb313ac3ec4425884a))) (q (ReplayFast.packedGroup 6 0x33c0898ab697b30dec09385510c521a445e88a4d016a091c1218aa315562a945e58aa905560a1431d42dd85620b725e8c127157209241228aab154a02b45c1437b824e0dec3e9c24515710dee0938aa506f61ca655586b784922ae21bdc7d3149a00a418d8551030602b402286290d6e192c260837b155913060cd819f15461ca454f437b815a0abc624837b05060a1426047d3824e02d412387a689832aa41a88bd886cf0f94558412797a21f4c54f85510306026c5268aef06ce02ac2608127181e18b40228dc780522ae45948aa496430494526478182462a8a1b3cb211546066c5568199154215440e981d115520d9c1aa81b10f011306526855101362bbc2608ab7034206745508aa3157202ac59487d3196636fe0148aa49aa7320c5264d3195de29322a8c22b012201542a84cd784562f4604880548aa3026c5268ab916521542590c09b044529a60988aa287b313141ec47d38636026c1134729982a2a82356c29705d91a5e3eb83e68cfb0c6c114466b85560adc5558abb019211a468a4663912e154611e8aa48a7302bc2a843978456092c1248245149a2aac552839715622c8429c45518262335a29cc2cf0b9d0e5e014847908e6151429c8aaf0b360fdc6d586290d061b0c56f8aa91ae22acc217844f072e101229cc2cf08e6172a1a5c24b1b8d085605a8aa3024600ec10a858915762ae416d8ab30a72030455582ad069635b229cc46f05a202840cf8aa10d2e35c45544215837e08541a5cd530cf9069e0d380b51546048c0c387d3154e0d2c33e8c0f022e044425e84c51b7e033a1a5c1bf192e35b455d82a901d105c6060872880cf019c55a8171034f08ac11c8cd9155505c601c80b51546061c091845101662f24553831f1aa634c43298c990d7e1ab43358d2f069a0d2c0d681a715520c2c2a7855103a205c402d863f055e0af45558abb048e1e8a0b8c1710cc62f44357853906f60af45344d31816a2a8c0c38039022e04442628009019e2adc31f81a1055e0af45558abb018234c26a9c0b5154602cc0918187181e19b408b8111034e131406680cf02ca2adc6a98ab305b62ae25e4c31f037e08bc15c82110cfa32f46078caf00120442033c31f016a2a8c091818717922a9c0df822f05720844033867d1542303c08b84bd098a36fe55b81a1197d2f260618375179136c61238390979302d4394839096d30c7c54f4115897a152205fc611157502d655c80bf1562045455680b50987019455540bf817e130c5538add84960152261c0bf17f22a941048add155a331c115831d13a219f460786ab153e2ab40948193065a0d345e48116816b130c55380b5198d045608a8abb1b622a9c663825315562da42348dbf156936c605f853100a92b7656e8b6898ff0f841cd8aae97bb0b2c2e740b5817e2fe4552822b13a232f434a867d181e094c555831d0572045455d80b515520b2c5ee809d033236c463f4bdd859602fc01d8bdd156a36fc05040b5822a2aec05f8bf9154a0a1416b80b5186e2ad25b4c0bf0076066c5b48ab1022a2aec16880a098ff378c5504b69807602fc5b48aa917f22a94663825315560acc0df822b0412066c6ff82110cf2324456f8c7f1576167460eca6b15652b7660e8aa704962b7260ec46b08ca11c4226803b017e066c63f8abb183a18f45554c1d857602fc5fc8ab300be2adc55a8233016a2a940df82091bfe2a7c1088c6b183937fe5538df386422a7a673c193006a0c9c0058caf196a32f40078218801700240058ce69be30b346ddcc1b154d35a615482c105862a9c55681c3064e33fe10c8c75188933365fe8ab6853f0a7c142823b10a92f4e1558cfe83830704159823104251c960608a4d0052031455180c9156a028c0498187024237c45538725089e11446f98ab31562088c11483df04560c6c25e804518e235a2392c0a3018229340628aa31be22a9c09081870052017404a809317a62ac46dd8223045208ac18d80450e4a18a415a864b155a045c194832b097a37da5e9c0c5154603045268121030e017401980c9156a028c1f88011098a2f4c55b862919721b4c69782b7199a2ab26fcc09507c137ce227845108a62acc5588ab7098e0f7a6f8c1870566329a6f4c2ab050a31223fdc01f003a0b3411481470ca21fea6f3c64b17960c6c6f2c127153d378e6228a9e9bbf068c2d485150a9537766538aa69b9b166c1404dc795ba0f82644c03b0182028263bc31b19122a7a35ec35102ca056a0c4c18900ba0ad431f8c770d7a059465d837b15420d440ad4d2f80ba0ad46574d1d855a0acc5558d1d15512d7e1d08022890b00f45c18045154a0724015802307422aba16dc039089e017c059848507d22abc0328aab1b8633d4369869105ba0b6c119823905062a9c552857d1a5d12160328aab089e02cc01c805f1b862d7c55b818b09092d7e67a8b5e999b194455d4b5f9b86113c059803900be1b4c3488b5f154a2fe40498d95199a2a9a5afc03900be113c16a81a504722d7c55d86510721370e15482ab055a2aa455381d10496088a6dfc2ad016a11d42378ab71566017c22880391b730fbc6dc8cad1b1232ba590c3ef00722aac05a823b005201243148dbf154e0ab46cc8abb08ea11bc55b8ab31b122c826dfc3ef155602d411d8029009218bc34c86290d8e0b6455d847508de2adc559827d1b7b) (q (ReplayFast.packedGroup 6 0x13063eb88f487b30d44042831b010e033454f83d9149a02d4551812302221934640848108e611c455d8ab7056e0644554835d1541120600f83e087b30214181801f00a20f6455a848108ca2aa41ae80e1094e0f9a1ecc087010a2a7c18d80cd024a0444607862d18860ff400f83d9028e2aea1ecc083003a170c15b865d155209c41ec82051b7d021600a82a9003a08a2041c015055200740418abb05622aac04286b70441021600a808315760adc5548d9d057a0df45564083802a0aa4066801d010611a4239847508de2ad45588ab7156608a418d83ef153e13143a58c1104f9020e15485d0802b0aa455382bb157600542e68aa705662aa415c8aad01060d7400f80170f62005415d8abb00a2021455b89691bbe12ac2a54085954e0acc55482bb157616a4559859b05722ab4041835d15420d441568aab002a005c58d8aa309822ad40458087019a007c2a784ff0322198436c86c1081214ec1cc84bd11ea2ac2041caa7055a2aac02882a9002a0ae4556801701420acc554801d05d230c200ac017154e130455a82ad15560ae455682bb157601fc15480cd00a211d455b8015070e0e2418d8aa30a9e2d0c54f401585762aec2378ab308e62ac41cc8475156e005c1598aa9055a2aac15c8aad0116021404180cd003e0d443d8835d154213fc0c8865b0cc21b64204859b0e162a940df8015005229340328ab889830aec55d805108d23472240c66b05662a9a0eac481098e2adc0ea81d100420f8455d8aa9012a11ac55985b50b3a130456e8a4c898315341fd89b8890300841f1447d857613142c48cfe87cb1c6455843d9815e0fec023431d88aa0af46574037806e02bc11b831d193e32f469783a583262a7a029c2bf00a50dee11a8534864b16245538249167508e622f8039056e017411c819704c7062c556423987e202bc22f8039056e01743698629047216245538897154a00a433180488473017415b845f007202bc32186d107e20f6454f418b815e0e24551818b18f214e210ac2c104920bb4141846d04162acc68486c919222cec111820f955206f415b88fa841702bc028820b149a0fc41078aa70582092444b8b3b1702088c1768aa5155211d423681bd050600a455d8ab3056e16741318687197208f4024420f8416293405785891576194455682b9153e064c653420b80a202d455182db156611b468a8c89154e0b142c48aba8337066c11c8aa483372fe40498b2904662a9a0c1c05d1665044e0618bfc816723241cd83a3157202cc067c63d1556370c05a8aa301620e8c559805f07362abc55a8445085e113c2a983f509021d7436f8cf50da502ce224874880cf31ac5c940518306044c5538bd1156a02bc02880b3149a02d45518067156e068c0d08a9f155a2a8406782b9064e016c0cd89d508fa2ce20cdc0b3149a02446654067816629340488ccb153e2f4455a84530166293405a8aa3015e019c5588113154e02740cd819f155a0ae419383e514d612f4559805f159d066e0898aa7016629345508bd1156a02d4551854f08a6019c5588183013a353432a86c107ca29ac25e8ab309fe14ea059c05117a22ad40338ab1013a0fdc63f405182262a9c5e88ab500a2114c55b81a3155a2a7c193819d1546068406780af0aa62d0a028cbd1156a02bc0598aa300a22ab454f812303462adc2a7819f019e044c67c8aa680a32f4455a80af041601445268a9f02262a9c5e88ab5015e066c0c182b9064e335c33b419b97a22ad405780671562044c553809d00be016c0418ab315420e8c0cf8a9f155a339c25e83e680a302cc5518bd1156a02bc0898aa70336016c00080091542067c54f8aad024235d4028419b81662a8c5e88ab5015e019c5588113154e02740cd8abb0a8a2abc10782b905662ab455481a30e5235c455b81c7085e153c192420f97a22ad4057820b02262a9c0c18d1683372f4455a80af00ce2ac40898aa7006e060c04e8aef057632bc65c81c7008e2abc001839b07ce12f45708a9e81672f4455a80af02262a9c0c180b50336293454f8dad155902be05780b306f5082e1058a4d016a2a8c0338ab117a22ad40898aa7013a02441f083e514d60e6c1d284bd15661114643805f15f2046c54f89e7155a067c0d18aa10a2e2adc27f89908417019c5588113154e060c04e820b07c229ac1cd8ab3155e017c01582370ec5082e0898aa70572083c1058aad0e522f64260406780ce2a7a0b6c2371945019e5e88ab508a2044c553818318922a8c0598067098a2adc0d181a1155a2a8406782b9064e016c4ea811b02422c14526406797a22ad46248aa3016611440338aad033e2a8410a812302d908560898aa7055a2aac0338aad17a22ad46248aa308a202cc0088a4d02262a9c5fd8aa5045e0c8410a406797a22ad46248aa308a202cc0088a4d01222ae45fc8067154931265e88ab508a2044c55380b5033206740cd8a4d15422adc55680af098a1c7a029c29700a52f66638804c8e53066c534412783ae0a02089c113024e2a8c05a8d30824f044c0918a9e8227049c089872897a30274048848c8227044c2a8c0b1015a0dee55180b51499044e5ec864b0aa21a5465c8bd1149a044c1bd8ab0822702d416a811307210dee1bd809d013636d4114455186f615446248aa517962f4c5544c498392363c16e8aba8227060c0cf81a3153e) (ReplayFast.packedGroup 6 0x88a041ca9f01a20434087800b156e02fc2408ab1006a0054066814d08ea18fc607808281bf0074298822281a32a7c25e800b156e02fc00a80cd003a037c0688187032635fa14ec4751b21069e236886481bf002c55b80431542014402f8ab308da0376286854281a319f44ea404b80162adc05f8043154212045588a9f006a0054066801f002e00740288ab50646119c55180a1030e030c526812101a212f42a184fd0a1a2acc02f839917ee18e436a802b0052100c5578aa50852012c55c40d180162adc0218aa109022ac454f8015019a2b84365805f07da2acc557850d17c502fe00b8051014602bc05084671569002e00e800b154e02fc166867d00162a9c05f82cd153e06542408ab1098a010c55080df01ba0054066801d01a232d402e805f15522acc1ae8d9d045216ac19585ee81a300742a882b6817f002c553801d056a2ab42408ab1019a2a7c5b4874b1932002c5538195098a00d400a8cb51a5e2aa4163814d017d002e6f980d11556120455881a7157616241ec8a9f032a131400a80cd053a002c65a43d989022ac454f80cd057e0b0c5548aad064e15343a541a781a22aac54f819509022ac42628015019a0b14260814d196a069c19381e7979e2a8a0a6c0431542007c00e805d00be2aa40a68ab2834f034455582c509822a7c0ca84811562131400a80cd07a1034654f819509022ac42628015019a15440688a4d016a2a8c0f38abb034e0f460918ae0834f007402e805f15522acc0d385a916c1079e2a88a9f032a120455884c5002a1624116800c834f010c550848115622a7c066835106ba2ab4193874b1a8a0a2a068c55101a1053623785a90502056421340d1953e005403fc195194d00361e8800d07b5010e03f8043157619545538a9f031a005402882c5098203446448ca7149903460218abb153e063402d8481156200d400a844d08de11d4234864315662adc55a86d1073213141f783d480ff2a7c32a8aa706422aac0688655154e12045588a9f002e014403f8aad029a1134228885901422bac526871115450536555855100862aec54f818d00b612045588015019a014465a84bd098a2adc23a854880ff03442a88043157619545538a9f031a016c2408ab1006a005400b801d00a205345fb871f034e079c64086d5097a13145548351156e01fc14080a10b3616a45598399081213f43f3414d89022ac454f801700a2113422880a1156a030c5758a4d1a7e2a8a068c55100862aec32a8aa7153e06342408ab1019a014416882cb155a2aa4193835501a2069c0a6845d09fa330c55b40438caa2a9c54f818d00b6120455880150b12117c1ec847d1556154429a8043149a0c9c2e88aac88fb0f6404f8481156219545538589153e06340668051057e0b0c5548aad038635a41aa832708fa12f438e8ab70cf232046aa814c87b312045588655154e162454f83d906420a721ecca9f0caa2a9c190804389022ac422f8a9f031a005402d80350c861b443208c6b0caa2a9c2c480cd13aa19dc10c822d002606fc55583d7154a010c1ec429d89022ac454f80cd002e014405180af01422ad42338463156e0a745594655803a195415ac55115560b0415a46558286196c54f8655058e0b345548aad063e069a32ac6551576016c54f818d002a00d40a1865b0c7e303c2408ab1019a0074028822904460c6c1818115196a1d2c0708ab5097a2adc25584670a85195602d8a9f031a005401a81430cb618fc60784811562033400e82cf04520c6c32a465b89022ac400b801d00a2113422f845d15762adc167822901420c0c07084ab094e1f9a0f3ca9f00b6063400a803503cd069e54f805b031a005401a81a68cab1d2c55b8475010518f62f480e08ba30b0c1648aab1552154411a8d1a8b9b345455345a7846e2a9a269ca9f002e01442694481803e12041f044d3960603245568d15064e2a9a241c02b015e1b8c2418ab30852134a240c48106362a7c00e809f045216961908aa6890312042388ab7153e11340ca8465156a02bc066801508d62acc02f89d5023602546438b208aa715440e38c7e86f708d41bd80050421153663a8b928a9708a41f3831b097a3112068c65f0d7e034229dcbe7156d14d62a8858915262a9460d8d9f1569145e1f78bdb1499064611b8a4c80ff1134066801d08e611d42378ab1156e2acc27f8191073201fa260c01700a2028c05780a108d22ad21eccbfb14990af60288548834f190435f8cba822b14c452680858d6e32da03fc40906a2373200ac2a9003a005403f8228810701443a58119022a2ada03fc30306360af455d80851562020c2cd8015011601fc154801f002e0074111822b0d6e2aac15582af15522ab42d385a9065617bc5598a9f179a037c1cc8aa107b2293405a824b04862a8c55285e118ee193436a81a7078e101457c8ab487b304946e38cb2857b0054154801d05620ade55582b58d6e088a042c083002a021455982b7056a2aea15bc01f003a363c2d2830309810ad6154801700a20214559846b0142005400e82b115560ad41758220856b0214559846b01060adc55485ab003e0c0c34b4085802a021c03f82a9019a0074042831b056a2ab41ec8a9f057a2aec15b82b115522aac5848aa5044605c41158a4d024a00a46708110857b007c3fd88f4856b0c0c041801f057a0ad455d8aa90b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc5548b39154e0c6c58c4113898601f455d8a9f016a2a8c061812302262adc2308c63154a061c01a803b00a215446e18be904962a9c1908d6d179232f45568da7195d05362a881ac823311ec1c84117879605c4555819b00732ac46dd80b515460ac42288039015e14c44f88699153e061c3a68640822b2ac455382ad007202bc2268c1b157611bc23a8ab3156e017c6dc40df957611d455b8039015e11340e481d1154a2aa41558d89030502fe05f8473157209240ea822281bb11c405f83fb08e200cc55580dd07ce12f42638a9f15de154c31486311972192c37280df04560454114854b06362a8408b8089090631fa08ac0af059a0b1c1678aad15522aec0c9805d0639037e112822306360b3408b8193155903761fd80af00420e4c1cd83a3155e2acc22780dd04562cec3d18aa90dc22aea06ec39b155e00ac1d18ab307f61b8a05fc051010a3452055c13119ea02ac18d80330016014405f8aab0312037455a86630d1503760648051089a345205fc2d516ed022e1a8828a810b225c5528ab904922cec5548725153d020e557802b07f608d43718c1c810315842c2407d88d230dc04985ce80cf27bc526404b88d2010e064848c802b10ec2444013854e2b32008c39908b61b1c1eb8589154e09f425e80390d861a0c02f800b00a2004455487230b3a13f40098aab0582092411181bd04ce0d441aa81631541004e34180510aa22b7c3698aa5032e2ca455b809f0a8500461cc845b0d8e0f5c01c805f064a2aac2a883a50da5003652680810112022c0088051001a0b146944011807a3772006caab15462934006844d0b9d003616782d1154e34fc556400b89022ac40218aa10016117422b8ab71ab22aca005c04315422a7c00a80cd002e01440058ab70026019c0068abb029a11d40508011156a2bac69a80c315462aac52681211aa10046033800b156e003455d814d017e004c54f8015019a0044551818707a100460088067001a2aec0a6800b156e02fc009804b154e12045588a9f006a005400b80b513060fbc5268aab170e01f436786d118d618c41bd810b009901f62408ab107de003455d800b156e004405a8a4d153e005401a801300ce02fc0a68b8704fa361c5594011801a2aec0258aa700162adc00b822b00222a8c05a8983149a08d4555401180ce003455d814d00162adc05f801309022ac454f8015019a061c008808315c100360058ab700ce02fc0098043154212045588a9f002a033400b805100fa2aac69a8ab5001a08ac0428aa3030e00445268c89018211b46418ab30236017c570408580ce002c55b807d1556004c54f804b154e02fc00a8481156216246738bce801b019c0058ab7002e010c550807d155634d455a84811562012c5538589017e004c54f8015001a061c55180b50a2d01f62408ab100962a9c2c4800b156e019c05f8013153e005400b822d001a061c55180b5064629346cc8ab480cf004c0258aa709022ac454f8015010a019c06e8abb0b12339c55682c305922aac554822d1be2189c55a86810da22c9430a8ab317c62aba033c09f0026012c553800b156e12045588a9f019a01f40578551156a2aac26982c5057e046455d8aa90ca6162403340dd8026012c5538a9f002a033416882cb155a2aa40c983271a490216009804b154e002c55b804315422a7c00a80cd0a1a2acc02f808501ba2aec1688aad0326343a06ec08500862a840058ab70a1a2acc27e801300962a9c2408ab1153e00542c48ce7164e2ab42ce82c91551021604f801300162adc54f80cd00fa02bc2a88ab51556134c16282bf02322aec554864d0daa0212009c04b154e002c55b84811562014425e8013015e154405f8ab51556027c26982c5057e150c55d8aa90b122e4c6818084802712045588a9f097a012c553800b156e005400b8013030e2a8c05a829d149a2aec06e8323156a0fbc11b8bda81bb027c6c84013953e012c5538321153e12f40058ab7002a033406e80131576053414e878113a9004e06e804b154e002c55b8043154212045588a9f006a005406680170b12037c65789d50cee32b465e811b045a08645558013037e34d41eb8aa5156a0fc46128a4c81bf002c55b80431542005c028805f156611b428687e7014103760058ab700862a84028809f01be017c06e8ab281bf037c555809300962a9c54f8035002a033465789d5197a046c08a8abb05962aa464f822b046a354a08ac481156200542c4822d042d037e0258aa709022ac454f8035002a0b1415f8abb1552162402e8c651725020e08d80571499012e0058ab700960b1c55482cf1576017400a82c11556154454f8035059a2ab40c986430db2021404f80cd00a2020c5518d2b07a102160218aa109022ac427e850d0e462aca041c04b058e2aa402e801505822aac2a88a9f006a0b3455681930c861b641678abb013e002c55b8043154212045588083097a069c5ff8ab309fa1c8a041c0b5149a012c1608aab0aa22a7c1668aad03260b1c554805d059e2aec049800b156e010c550848115620054066801d196a2b8418d811b044a2fc465b815517ce2ad2025c00b156e2a7c00a80cd003a014405f808300962aec0a6847504520c6c65a8193155a1fec2a4404b810a012a068c1250099021606f8a4d09022ac400e80850445020e0258481156200740418abb022a) (q (ReplayFast.packedGroup 6 0xfc401b82ad046a154401986d3195e2e1c3148cbd009a08440878a9e8073004455381c300ba114401a8a4d006e0ab411a855100660e946578cbd04220c9c54f4011806a293401b855100720aa41678abb058e2aa40088ab501562ac41f88053154a2ae416a8cb700922abc015823f006a01fc52640ab80222ad401c82c715520b3c55d82a9013e00dc01a8a4d157215145578a6b00560fdc55980ab032d01fe0a6862f0d3227c2029c02904760a1452e4011957200e41638aa900ba0b3455682cf15760aa401b8035149a00445588a6b1566116c2ce8053048a35dc18d8a9f0326188a029caa90aa200d45268aa504763342008c039058e0b3c0088053156607fc1ce843b0cca0f12029c039058e2aa41678abb006e154416a859d00a608ac1228b5280a700e41638aa9059e2aec2ce8011006e154416a805316a601260e4857d13ea35da008c039059e2aec1668aad058e2aa415480370aa200d45268aaf00560fb4055807f15660044314823f009102ae2a88035149a08ac1228049154a18bc1428b9080ff00d45268aaf07da00e41638aa9006e0b5403f8d77053e2a9203fc035149a2abc1f6802b00720b3c55d845f058e2aa402e82cd155a0aa401b80ab154608fc2a88035149a1d8c6c4818f0a75014e01a823f149900e601e8037006a29340288039156a3274559823f00722ad46668039156a00dc03e8abb1b120ac42a88035149a00cc1e6869105b900e655c8039156200dc16a8035149a01445948aa5005208ec0a6862f0d320b64029822301be2e02029c039156200dc16a8b29154a00d4526823b00520534317869905b20e5c55d4039806e00d452680dd156e114c01c8abb03aa0ac4114831b1b1229ac559805f0c462a7a01cc051184500de555803900a62ad401b8aa7058202fa01bc035149a08dc0298ab5155600e401f8035149a014403f8aa5015e2aa405980a1058a0b0c55d8aad08aa00da059c2b300ba014c55a8aab007200d45268033089a11c401b8263156d02be0598117155501fe0298ab5155600e401f807f006a293402880ae8167014c55a8aab007200fc03f8ab9006a2934028822b049e09245528aa7015f02bc3148c850382326c5548abb08e63462057c035149a02bc5778cf680a72aac5f5803980a612340298ab100fe014455a8039156602cc5548d191a2a2a9c54f8035149a3424368863107e202bc0b6862505722ab41c48adb1ac905b60c3819303cd02ce01c8ab315622ad402980510b9a01fc01a8a4d1a121b3c63582370c4d00e655a805300a234545538ab100fe02cc55d803908a200d452683f1015e0acc0b64117857e1ab2059c035149a0aec11b8035149a02bc6cb4099806a0642029c07f156202cc04f805305da00d4526838f15460e2c11e8237155a2a94553829718aa02ac554405380fe2ac401a8a4d00a62ad405783f1013211bc5598d090da218c4026838f14d102665588035149a01fc0298ab501662aec04c8ab308da2adc11c8aa9022e0a5c5528029029a0e3c3168aa30cda14e208bc09f05d902662268ab100fe00d45268053156a0fc405783770c3a2aec64b8aa715720ff410a847680a701fc059844d013e026455c8035149a014403e8d2908c62aec1768ab71566014c0158029155e2a942be859880a70a0c0c18aa7022e2a940298aa90b3a1c3a08bcc9b0ce2045a0c1c399006a29346de83db0d921b346488c0f03060c6c6c48de4830731f458c820e822f0a0c0df818b03d102ce04f8099157200d452680510456093c1248aa5154e00a408b8abb19361a0464286d10c52053455a8d2908c602ca0a6c3f11b55045e01a8a4d005201f423a8ab5156e36f41a9407f80fe0534558407f80fe2ad46c98bed14d6112203fc035149a045c55380af030611c42398ab715760aec03f8a9e830700d45268ab90312093c5528029022e2a9c11580510a8a2abc1fb8dab0c5232144e88aad0586060a0a6c117154e0624172814d156a00d45268ab9049e2a94014822b07e2082c6d58ab70c5218b4642866d13a214e40f341978b3a11e422d802b07ee10bc1dc818b8ada164a0c4c117154e062419a82ed1576027c15f858915522ac42a28aaf07c229ac1c98ab303162ad42248d928317116c01a8a4d015e0fdc3704189822e2a9c171814d156a0a0c55c8035149a164c2b68189156216241f88abb03162a9414b8bf50b8e11bc32c418b846206fc0148dab03d219d43174189822e2a9c0a68ab500a229ac0c18471031211cc55d4189956e2acc227805f006a293401982bb031618620c1c03f01410536028807d157616241f2411795720924160889716760a94176411398a2088a067cd950126015205ac0c11a2902ce5598ab70e362a7a01ac0351571022e045815a806b2a7c0898ab5015e00d41158253049609445558aa7154a370c1908c951ad900d60898035157602cc55880cf028d02ce05a8aa3153e048c54f80b51546044c55a80b3098a2adc25e803515760b6c559846f057902ce05a8aa3153e044c55a80af19b22aac6e1845101662b3c18d80550126089c2d240b382262ad405a8aa3006a2aec16d8ab308de017401ccd6f155100d666c8aab006a2ac40898ab5022e2a9c1168038806b044c55a845519b22aac6e180af016a2a8c54f8187006a048c0598ab70a9e053433786670d321b4c4f8805d0012) (ReplayFast.packedGroup 6 0x1704031852b106100de0768a82806b09c42d9403396c60eec015c0230ad209dc014c4150b65004e41e85290a4a27ea008c023179a1c1a007ca0b13a627ea006c443089202f4038400b8bea183a004c79d0c25001e0948135025d00162e385cf08de16ca001c43f00e9000601a80030002001c0028aab01960ac40294005800a00e455340058006000400582b905662ab455480051542060458f4005953e0c8400082b31552001c1568aab000a00d45268003154604840518cb3005600a45578aa51ac22ae2002c035149a169c01a80051499000e0008007006a29340628aab055a2a9c0018001000e031455582ab15520ac455d82ad154e021c54f8035149a0024558800d0c52379c25e84c5053a2ada006c00715d600d452680c51556002455883f1153e028c068400980020abc55682ab15520ab45538087153e001c0518095006a29340058bcb06520cac6fb8125097a12146f3862880032a7c00380a3006a293400080890012003c5754009800200d4008800701960024559800d00fd002654f803508b611640044003800635f2008c00101122a7c00380a3006a29340648ab5001f37740068ab1006a293422980dd156d003654f8007006a114422f845d156a2bac004cabb001a2ada001c007012607241158222800300d45268001154e000c002c22b047e08f45558aa503921d9a001ca9f006a29340928a9f000602fc00180370c5e1a6431486c7153e065455b818d154200240008aa7000a003c555801106520cac0198ab100822a940228aa903a2004a022c00701462f4a020c00715d6024c0478035149a002c0e48049155e0fdc1ca83d5044612f465b829d157500ce0038aeb153e065455b803501ba2932008c00700062a7c0c68aa1001200045538005001e2aac0518035149a002c0088aa91bd22a943e98c56802306dc58f4003801200045538005153e001c0518035149a00cc62e800300522754552831b00bd0016003800b00ba016c5548aa103a22c7c566838d00d1000601a8a4d153e049404c800701460044555862b0132001c0518035149a011401b8001000900de0038a9f030e2a8c57580a3006a29341fd804c800b00445558099153e001c0518095006a293401986d3195e31743cf8629197a001425e804d04260f3c1b34011953e001c0518035149a03145518187194d003e54f8007018a2a8c0c380c9156a028c04a8035149a00cc3698c5d0c52000c015804d15c22abc1f8808480132a7c00380a3012a00d45268033155a064c0048aab0192031455a8aa30242003c5538327030a2ae401b8aa4801f002401c8aaa8013004401a8a4d001208ec11a8067154a07245534009800e028c01a8a4d00662a7c5568193001232bc65e8c990da6199c3148095008e2abc0288aa7064e34041bd807d01060104007814d171e021655884bd19f501460088035149a01440148aa500bf072400380930451014654f8aad032600d45268033000e028c0048ca4808f00d4526802b00a100260088aad153e001c0478035149a002c02e805f000200245548ab3008e2a940e58b97155e019c02886290c960494046407d864e0842033c007012600d4526822b046a08845534051800e028c01a8a4d00ce01145758a68808f2ab401a8a4d153e049401a8a4d00122a7c0c9800701460c7c0284011955a0044553807d008e2abc005805d1552074402f8ab31802001a028c11118e22e0a023c07d0012000418d8a9f0326001c0518035149a014455580c9018a2ad455183f702422cdc023405180fa016c550800906362a7c0c98007006a29340058051010a2bac55181210222337c32981650d7e022a042c31b153e00d452680850c9604940884085806a2934314823f00cd020e54f8193000e028c01a8a4d0066002c0288ab515d603245518aab182a099455086bd15e501f654f8193006a293418d80390c462aaa024c1c916bd00e60428006806f00dc36989d50c52000c0e38047155e0fc42a28ab0806f001c0648ab5153e028c01a8a4d00ba002455481111ac2303c557862d038d0046104832c800f001c5588049002211c46c6401180722ad40038ab1006a293401b8011154e1514041406780560fdc6d5403980fa001c5588465007e00d4526803700222a9c11a855100a202cc0578ae915522fb4557802b00ce1b5c65c8cbd008a00e464f4067800e2ac423283e1072602ac5598abb00a200fc05980af15d22aa42ce8067080a10a45be40bf830e2a8a059c03700222a9c156855101562acc01a8a4d00662aec1e68691046a0b72057c3a5155902ae003807f94d62ac2003c00700cf02240244007953e001c00885a48073042c54f4007809200e455a8035149a00dc2a88011154e0ab411a806700fa2aec65183ed155e001c03f871515660056231801480ff043454f400780222a9c01c8ab500ce00d45268037046a0ab410b8c850c521a0436880490aa201140038cf507b62a8c25e8a9f032a2adc2338d9080cf1624029c07d1575012601b8011154e00d40334039879600dc0088aa7055a00d452682350aa201446cc811507e2114455d803915520b2c0508a9f00921ce401986d3195e1d8c5c38629197a0014026810f042101260c98053155900e60088aa7006a293401b8d99157600e45568049153e014e0ca8651156d01260088aa7038601742288035149a))) (q (ReplayFast.packedGroup 6 0x96435d825687af26dc26f89a687ab0dc41b988aa800f001c25b43d1800e361215dc00705750ad600382b4856f001c15b4267800e099a109c00704250f360038c4a83ff001c0ff41a7800e069a0f4c00703d1063e003818e8267001c0994087800e021a033c00700cd031600380c48797001c64e4011800e00421dcc00714790ed600389b28763001c31a43a5800e26fa1ccc0071339031e00380c6872f001c2654395800e24b21c9c007116d0e26003893486f7001c4b54199800e06621bbc007172d0d9e003891c86bb001c3804353800e1dd21a8c0070f710d2e00387aa866b001c3d8432b800e1912193c00715d10c8e0038322864b001c5ef431f800e2f82050c0070141008e0038022863b001c5e642c986ea289211cc06f054900ae1dd802a806b09c46fe80348067001c01942358ca216c2015c007078a1a340ac802a838f17bc0a4c00702910616003848a82df08e411a41079296060207fc3bb096503ce1ae815e81bb001c079408f81ba294a01dca6702622bf2003c0070076023c1c78046812f04940918a70811f1d1c003803b007f0e3c09f400799ba001a00bc3870721001e00380171a9e005c003816f05920c5a00bc7770ee6001c00b84f5038e1dcc27c8740802f001c04b808f007605bc07f80fd0376011c3a340078eee1d943bb8773000e13ac3af4007800e005c01f803b030619fc349807f862a00f62f681c2802f00ec00b810714320412003c03b027a01fc01f803d0076001c39d874104b60954349818280ff1ddc1a481850eca061419f807f0ead0bd62cb857e80ff0d1401e807f13d90616516831d0e860bd41a28a0d030a1cf218ec1c702de0cfc07e86f30ea9071e0e38d4e830b00f40c288ba85eb0cfc3ac83490e7d0b6e0da82da85bb13f420f41c781fa071a16dc0f902710b660db870885af09dc1b240458dee1bfc357868f0d460112168c81306e222c2121c243152e28845d842cf96ba08dc53e42cd812a173a165c0fd18760b262f684b4858f237c27188ca858716b42d982cb1741090e5d38d37152107262b281c90b0107864f58a650961077e0ef81e08447244c0e9c33b12a505c64fc8a3881a30e6c11180cf0076090c0b882c31796167c46483e114d6027c04e8229003a074c068818d1ab61ad409b839085870e6c6fc8c868487090c02a821d073632342cf82c1894e23243274243873637e2067c243019d0af6284846d11d50aee30284d11a0a17b415b42b98be617d44fe42b7926225ca15ac4ab0952008a065cabd01962afc2188b128567136c275889c855300d4237861a853f24ec08b8988853b0db41b48820852b2f2c12a428b8ad209bc2d7428784e20a8a142c1f7063109f60ea88350a4a2762111c24b0696008402a80930445099e2b38569034d09965d68b7b0b3a2ea2105c20b1805098e27784eb119509161b4880a8483128c267423f8ace10742da423d97122b541438b988477026c04882ec847312f43e189bd09c21f3211ac7c30fc226b427b8a1682d305a46ae84b480e301c422342318b7e16f446a422f84de15a44af422d98be17a434440e186060382113c56903b508862cb85e0843317cc51742158a3e26ba109c7ab004615a45bc420f8bd618f2105c8c91a0908262948145092a140c17a41e98f5607a20ffc1eb004502a605482d683d318146348a3c814b02945a641e79312149441341d58a4614ac42441d18a4220720e3c75319dd070e2f384d0838329ac26641bf927a371451f41ad920e0da41b88824834f03c401141358bfa04d2041c303010506762088b6e8337115c52740ab82e602aa0ccc4a30fc9065e6268734832b0aec38a41938b6e18820c8c51b11d9063e2d685b308e6360a0c6c49b187e2c8a0c5c1b1072106261ce843f0789061e1ae80910126240449180d700d106162f28d728307060c1f983ef07d62a2a0c1c18307f20fd45474183974a0fec54340998bc617ac04c4051833a0142053c51f028a029a0bbc07d078905b61738dda82d704545e5835e82bb15cc5ad811682b729042e28a42829b10441de8448826b15742e2858c82671f9420d88b4825f0dcc031852b17ae0a52094c5b317ba16b2090c27703b5045e17983690621044e1988333059a044a08ac2cd045104461be82ff0cf5043e2df81e50df21a746f5410d893a105464984b8821700fc3ed40df82b605840d0850e81bb2a2c2168a8881972af458540c98192032c44440db803a040a068c01d004219141e340cb910a03241d8887e81930ed444240c581b61baa05fcdb1065902e60dc8c4e8167087c1c1832c815f035c0ae40ab81ae06640ae40a3817201ca04cc07b07c502362d982a508de322a045cb4b046e08bc53a4089804209e413f82cb1aad021e31a8582810b16dc3b4408386fa0cc203fc2f70a1501f600f810080cf11b458b405d8872287a02dc05d01ae0cb402d815d03320e4444b80d50201016e02e8173065a0e440bb80d7007a013402d821d04822e5c06a8c8e80b70cb416089611a860bb4048805a80bf0664630405d80ba0134302867b099e0bfc18181a102c5017602684b507be3564463405b96762b140b1801d003e088c3d1809f0b5e109a029c3450f51014660b8548809b17942f68330809303245fe40478266298a022c2f30b6e0dc40f28ccf04c236040b583108083126c62f403986e6) (q (ReplayFast.packedGroup 6 0x121c3228880844b165c243824310f6220c275887c8403165c18a85ed0bce1d6c54087d50193121c1e48223019218e45d540ad859602b411283190e5a0802112c0ad0596089417d831304aa026e08a809b04510896165831518a608060f6858f0bc902b616580ad182e0e44662859709ed02b624382010632089414181fd0b32088c6bb8a810c722e645b88a9715ea0ab40568cf119c5089618b82fd0632165c2ee843707c20832100c20106260bec17c85e7090e10e42158597044a022c6768a6b0736116c21782230c722e645b88a9716560ab405688b90c8508061658315040207f42cc8d7709ef2a0427b822284030c5407b8439093608042cb85e30c960f841cd857f086d192e2cb820d0bbb2594192420d8bba1652047ca79011e0832176c09f012a0bb2322c67f1a960fe2321c3f714cd083610689468c8329ac0a3865c8c7f31ec09445958b2a121c31ec24304450fe631e83f907ea2a5a31eca8d07f62eaa31cc8a308fe223227bc4f70f1213d43c244f789f613dc452463581aa30341c3463180d6123213dc2f9184e09ec05743f7962a0fdc587462f90e20ecc4374627873a12ea2f2c25b0a12045404d44818c4e1fb21f2c41701410f7e1f2888307ca1f341f283de867b0b3c2f2833f067a1fd2065c0cb059e1202065c99701961f2221cc43909b118ae243867e88071e1c06588890ffe21dc443886f0be6100a04dc09b072118a64e189c688730b2c0b7c43902dd189e23f87d08c4b0eec21544398f8610e2311c4470c43104c295461d891a11a46ab852a8c330d7430c419586420652218cb15161e10c4561461b890e012c6ab4619986216ca30aca0509d228e22fac7fd10f6215443c85f5025d0f3600285ae840307342f783cd0ac60802106c20d1329025e1738dd68077025c01d460f83760e422fdc951067e27222f2c7b50196255a104c84d1406262c1048a288ba310dc1e3452986da14a204dc093013506ee2d58bd118b2123204dc09b0375173608a82568b93095c08a83908b77303418c8c13002f015404980910182005a167c2cf0b750fc61bb839d03ea0f1a11bc23716ce0fc45b842cf846e0b3c5ba859d16d9009e11b8b74804b009c01280008b772a5453e859d153914e66378d1289cb2edc5d7859d16fd10e621c84f709ba1f8221cc7ef09ca285a0c2c539096612d41dd80f706a2061206ccc5518fa0c5406c831880bb10e402e45b188fe27a202eca150a6e01722d5c09f19610b1616285ca8b5315f426183148b4f305c6d945a59b6e05c44cf42ff87620d2c5bc42bf85fe06741a54127949608e415f81268b27292c5608a510ee2072c1ce837707121c146e043c18782341c00341b383fa164a034c1b300d1164e18a85eb05fa0bec2c2858d877a008a2c1c4f509c6284226dc4db1236137c48f432b92420c94195451f9082147c50345698a3e1f8a2b2c5970b0d157e07a83b08aa729441bb8770896307e415082a717962bea1cbc09f072d043e1b7810e833f0dac25840f3833e03ca15cc5f10571154624f87068a9f17dc636454d850628c2046c08d0b5d04ce25181328a97256c2fd42638f661f0413184f511b11186230837306d6208a230c8c106da2042210c45b0842027453984608a872e7c153453b92e214844ae452b86a214aa29cc5ed0942127c0c24531867e14c229ac369068e1e3a0a8c09102a114c66e489028a570e5400e81848a53125c29b80a68997132c404836b102d145e42484df1085136e27584db1251100e1b684028a1b367412d45098b92096a283c80510ba018c44540dd8a0e07b406e450786a20c52281c1a3099903761a880dd062d134e3be87ae87030be4606849906bd09ee04d827b0701133e0d8813e87030e042af44cb86e60db445444b7896e200444a44c7898e23142dc88cc898f16ec2e08996898b07ec3b744c3877e0bec215449189860cec24844c38a0e240a260c49b01fe069c35a44bb86a210ac18b44898936143c28a84550a7e34e21eac3d5101a0dbc40c42d185a212241b9881e896f14a4290880289630dcc1b78816894f2e7c12e4493843e124a0e8c1d11036149448f448b894e11e2244c30906de0b4215ac2b50a1d12160378dae890707bc0114453812601ca159c2b308a512063c180cb10f105c627a817088fb0e1419644798c0a25d20e4c5eb0bc60722195c587077a0caa0e4c3330662072446d420b8ac6082a239c4f909be1f7a233cc350f19118e24d84d488c3357c236845a82a306bc0a88b6488bf128c41d41d983b216c222cc45906de0da4429445d935226e222dc49d19251166431836b10a1115e0488dca88ab12742f744539122137c44a4451863a12d425983bb034d113e07d80108877127468541d18a520742217c0d702c1036e06d82ba825f1704097442b81ee008a20fc0f5004510261ae83a4880b10742d643c580de05f2111c9cb078a088a201c1450a3e100a1e2c953080a0b2c3e54125878a01bc0924405939636dc4cf44038e421abc664427f83ae09fa1f6c0fb0f7d0b4e10f82d287d7097c01443e785d60b9405043e587ca0d0419f878287cb1eb41a4886c87bf0cf44aa4101983e04021edc3db0a5614944c943db9056148c414414f829e0e62092ca45096a128408340cb81960494047c08f14ae10ac2188a54820f041c0bf43c5896a12ec24f83c487b3) (ReplayFast.packedGroup 6 0x179c2f582fd06a20124165804f0572012c1ba84d118e6042c1ee8a6b088a18644178263007a1852025c18b09a237d4535884a809300145fd8d2d190e316c1c8402f8872001400b825103da08ac0678bfb1982304c062839106ea01242f1822300960b2c02780ef072a01b463983dd14d612fc1ae8d470c32212c47f82630e8a08f401783f504c901b60028bfb198210e428184cd17fa01b41e483f100e101b61ba83ad04c611b41ae83270a9a0fbc11e404b982633045f28c87012a351c02583e1003e0e6c25981028097088c036804b088e18946a0404b844612f44cd86270096120427d808a80db112c036848100f6048c5a083e9167901ee58783e9162101b658a8b71168a2b54190812309a5012600b843903da03141898049072a01ec2684049800a005c21c81ed018a0c4c2f78bfb18260e44128822b019e33045f28c87012602540bc804907c21342024c4bd00f60e84602856708861264111804904ca13941f4804a80932794218804908fe28d2024c0491789005e0028c0d0632304c00b8315000a0c6417d8c130b1e17242c78c0d04460c54002831906a20bec2f585e70bda304c66084390182242c1728c87059628cc2688d5d14fe2ff408583dd14d632242da81a301a618541fa82651401012e5e28b1500932dc45dd81951761010e0858584800b001416d84f1000a2c0421c402799fa19fa006c96f130e23a41bc836b06b1001601380d5000a07c431b84390c0a0bdc37980c50225001621c802701aa2384013843905ee0354002876d03da010c024860507a60adc6ec800c809310e430282f70eda0f4c379800d14d6188406d4043804e1db406a81ed08720bdc379800516f203dc0a48dd90ad60eec006402f88c22804017403d94020d5c3ec402f9b520822013c02f004e00145358043007a0c5c08580490b2e0cfa024c2850019010e535846517da174a01ec03d14d6110c1cd84bf07c207f404a8070807b29ac21c831505f6042c084839507ba174c221402f800a00bc621831706a2067401e8049087100f601e8597015900be0178027007a00146bb859700862a0411188a709de216a024cbf30999010e21c859709e2010c02484cc80873354077863d07e2111a01ec027000a10e401e831518a607b42c784f10a56012c12d850902d6045404f819d0085012e21c803d062a0c5c62984f10a5607b44c782e505d63354025806d0c36188a036c38104f62e341ae404b98aa0bac2c7822b04462c240ce842f00da012c30e81bb010e05c40ad83f3176d00f601e843880db163c05640438316151c2664027800a10e403f80270b2e29ac021806d062e042c398406d887229ac07b832b00da0f84646814b012a07c4038406d877610dc1ee8443089201b42464043859610e4606831502160d441ee84430b4e010c307407f85960014013802f1aee0f7c2cb8439093619fc2d3808f17de011c024807e811f169c2cb803b00fe335458e804280ff2a043c3402f80fe10e2013c185000b10e400280d5004e238417b84390c0a01ec06a81ed05823232013c005004e03544708438804f001421c80d503da0aea002c487013600141728027011e00bc1278645044500be18a802f021629242c7408f81360014013808f03da12ec1cd824f090e0cfa047c4390936009c18a810b0965009e04d800505ca121c013808f005e07ec1e4863c811f026c0028439049e163c18a831f0385009e04d8005090e009c056408794fa29e4536811d150900be18a825905f608a2013c43909360bac172824f0b1e0c6418a85a90bce17ac04083511266108c20b80a10a7e118a002c09b000a165c013831918860c5c2f582fd005e042c2bf8317063210e4278845b06a20f7409c81b1073100be5848cd503ba35ec2cb82d5019607f417682f507e21964162802f0bea0b3c2fd402f8b2e121c0168237059e2a5c54a8a9114b22a7453c842d0b12277a016c597090e18e456a8b891776021c5e24027813635ec2cb800505aa121c01681dd19aa00bc53584f101de02ec176845b064a2fd41cd86450cba17d40478629004d02ee21c81f1191a0f742678398805f07746bd859705aa02ec07780cb03fa0bb45fa802f07e2197406f80d90be9037e2cb862a805f032c2cb8487005e090c11280d98c52009c54e40cb8792165205dc4871336060c1ef402d8b2e0c5401685eb0b020322045c9e908fe28e2043c59d0a0d00b618a808b05f631f2002c09b090e10e416580d90b2e021c18c8c43062e335458485e70bd60bf42ee800514d6116c085848905c616cc1a88d6707ba172c19e8402800b021c62183190b2e0c5c17e85dd04460bec2f5809b1612335416580d90872126c2438595041a0ddc171867301be0e3c00280bb059e08dc0168a9702ce20cc52c40bb8c721e1c54b81311689021e2cb80f701760ec406583130986021a065c597062a258c19240bb8b2e026c16580d9090e10e405d85e705f60c4c111842b011633b41cd863916e22a5c5d583f7064218ba05dc09b017603dc2cb82cb01b2121c21c8315040229ac22d829703e232341cd83dd074e2fd409483f90195116e176843707c108062cb8487015b19fc111409b815a0804243809b03f60f242c7833f87f2088a04dc439062a097412a85ed0bce0bec2c7809b0a5629241cd84d085f30cfc3a24201815a08042cb8d771502)))) (q (q (ReplayFast.packedGroup 6 0x75438986fb0072080427a803f005e163c0278077032e07940d48a7b105904be002803f0b4a1f0c24d81768073276401f802f0be2075438986fb04022124118803f005e169447785f103ca33cc0978039075e0ecc16a825f14de088c5118ac5135e062c4c08529134508c61a387970f8e33ca100c00503e107261a387ce835307940318ac8809f013c175825c82ef12d40bb84b280f7127403d4187803e122a036c56700d903fe24f80fe829f17cc2b84101800a342a053c36d014d03ce0c380f2814704045224007875e001a048c271006a0d8c4fb846f029d02361bb82b480e7170c3b040659426117201fc065007e01cc17382e90aca015411b83bf06a600740d4407380ca00fc0fa8091046e2b2c06e403f80ca00fc0fa807303ea00142d28099007e072400281bb0b4a01940fa80a305d60b9424385c703fa02341008541047a0dd411d8231014211f40d88247027d08ee2c382490e9e12ca118c59f144e11da100ccab148a29bc1ce8420811b0b54562825f04fa07242f8808c83fb126c6148c2f11920efc25940a3807e00142d2806503ea08ec05180db83560d1444084f51145028e118820b1c0101960fa85a500ca028c150820103fa0efc1a980db0f86126c1d540db944603ec0da854b02f5028e0fa809187da1f0c06d86b5077e028a032c03f03ea02442d281f5000a019404cc1210f8501962d2803f03ea001451181bb1c2607241188065090e171c02b8541047a0dd41c8842503720cb410f80a108ee02642cf858480af127402b4231985e062c6ea8caa8393234c27a84c683530ec45dc407385ce0ba4171859700e616044ac82a50bc60a0404183b0833f132c0cf83710489028e07a82fe80cb07d42cb806481230a9c6b182a10146367404840a381460a9a0c5c49b0c0a37d2090c49b0d6a01f423c40a386fa028c1c840af86fa23fa048c2550b2e25640c5407f8fba30aa032c1c90b0101366ce88ff065d00fe0fa8561009a02041df834b16f21f0c03f85e100ca00fa046c7170d0a065c0cc829100c6145a03fc1f50ac2013404083bf06962de43e18a230462178403f8c3d06a603ec2cb84a1043a0484046809080ff07d42b0804d01020efc1a58b790f86288c11880050bc2088431f809500e6362c0dd80af00fe0cb41ba81a9047b09f402e8ca8815f273470b80af049604f2118cb79093a08c402bc54b00ad03761c5832c809b158404081f501ba136461588c70946013415e8d6b0cb908de50c84f084672cec196423186fa2b1413b83b4830304140c04225835e1e9a029c0530f0d04660b682e7096206d408c8c40841b06ac61f8209924e1e92100c1fd077e0d4c13682a107160e920fec5850abe28220fdc45f12ee012c099839904d60a820fbc0050a6221d419d886683eb07d4002833b03e107d64b884f512a507c649c84f5122507b60f6837106de1de20f6c78b06e61dea0ddc3d509ea06ec407836f103906ee1b981ba838725041b88e11128106ee1b888ae83571cbc27a890c835306642e081968333266427a89d8832f23bc27a88ce832b105452f8129018611a4038418b92f6114c140418584e61022046c26f0119051e0a3892a82f3201c447806310c105c64f085bd147505ae44984eb113d059e2f485ac828f051c27c84df0f29051e3cb84e711bd042e08588fc824721342928a36823b290c2db8a3e822b213c2928a388227205429288f081a70f3c069407f843a087c03f4049809227a2085c5c113d102260a48089004504260a484050045041e2c783d8820711d409440f98be62d2207bca6b0c3e23245838ad081df1dfc29287ee81bf2e3420a812881bb29ac67e85ac805b00b447e40db869e05ba06ccdcf089102464eb810700ea02440b140d38ab2162c37785728197030451f40c98ace0226044806c8187024c16640c18b7a27a205dcd63052902b62ac809b8be63742047c3e1028e29ac04f81d880f7007c03d408b91fa0dcc4274087833a008a004c603001101fe13c83cc80f71074425406d882616ca02bc7a10a21012e20d81aa80930edc502404388be0f940cc403d871e05f2017c23111e617044ee400d801a1e6a016c5bf147d005e3ce8bc6801b16fc3f84005800a10e400680d505ee18140678332801b001400b800d00ae11040da80f903010036002843901ba008400f802d14ee06d462382cb01f21dbc2628d2705de088c0ee8bfb0722183c0c083751862259c0bd85ab028624046a3823f082222f443981a9075e14b40cb87330df21ac42bc800d09ea2702016c0dd003e00145cf8d2d190e024c04882eb072218d41c3817d03ee00640ab818702920f3200bc005002e00bc02b8441059600f45fd80cf198e01540fe81f50722024c04a80c3072a007c2b185971a8e0cac2bf83c30cba0e6c24c802d13960be4440402d8b2e00b403682f907de056c5db403d8b760012017c43918a607ec18f85e70bd6010c2684017800a10e400b802f00ae11042cc82cb00922fec0f88cc700aa0a8c1c8847b072a088c0258a6b097e112401e406d973208cc5b8404b812a02442cc84cd1832336c208803c8093110466c82a6805f00140fb898f05ce0a1417d8c130722163c2e64017800a330400b802f00ae01542cc82cb018617442258223007b032417c8614805f001400b8bfb198210e40f6802f18860c5c11185ed05de) (q (ReplayFast.packedGroup 6 0x15b4423802d00d2077403288fc811b07741878065116501fe133819480d317cc38b86fd14f603b449f4039808601a401c407780ee126c398818700fd01a62f987170dfa010c53d806911ae0ecc4684073906e21ac1d780438be6010c5a488f680d307942b7891916d62452008c11b045600342b6831b01f600441418069036a0b9c691834d02f61e9c35986a906fa0e0c34a895b014212e45a78d491202023423a8139021223fc1508bf902b62e745a380b105bd004607d811b000a08ac006856d063637bc1a686a70daa0fb42148551069601cc102801d039e072c0088455005213f44358d1102b6171c2c78189176e066c5df407381f60fb4006811b04560c6c1a686a70c8e30fc0b2856d00e615043ce8011019a163c5ab81c515ed01ce07d81b502f60554227821d0b1e037412b40658a8215b43ce858f05122d5a021c5f3024a2d2449f4039938a0ecc4f1400d800a03cc02180d501e600e4021856d068e0032021c043007213ca021c039016601cc021803901e60d1c0f6806501320d1c0f2812501da0ebc071854f0e6211cc3f4406580ca15a44244073807203cc03980e7007203cc1a380998f2e13d43c8407380860264039820c813300e4079834706de079404c80b50249026603287e30a3a072407f87c30d6a038c07a82130fd6384c2ad815d0f79019627a85190f89014e1be82331589010e01c80530072026453783af148a00e4079856d01ca031403281470086015c06d80e78f1613e445740db868e14d410c8798818b03fc10087c306ce08740e7810680cb039452280e314de0ebc01c806501670824039c4f9127101961a381e519e6049437f86a3022e1ef429187ba80af03d430280e5093a084c0a4841d0585010e0218347115e148c45640438f2e148c3c94039800a03cc03280390b7e098a01cc057008601940e880f3037604440cf803913da17cc39086e7139e1ccc1a2810f02d60c3c6e98c09013612bc2ab85db113201cc44a403981e606ec088819f0c0a18240e8856d040e00e42f982410a5a34ec65487170b860dd437e896114be27b41a2810f0166215c07387f881670d140878cf31bf612bc44c40ab83ca03b2032c057166a036a02bc0f300ae16fc13180570b7e03cc59a86f1058d015e02b89ed01e6010c02b806509b202ac0718111033e20e407681e504c502ae03b813b03620662032c4d90c0a02cc12080b90a7a14fc0504057808603cc59a805700ca0df44e680ab065a08740678451007101960798b350086015c2f9819f018a01940d540c58de2212447288bf0a52237a032c1e500ca302405ac4ed01d90196032851f1092138c10a40658a4a146426f883e80af15b453783af00ae2b1412f8231007200ac12280650b8a064a02bca4501e229bc02b8cab08fa08741bb40ab827e02ac09e4043808603cc05a85bf01aa0d1442f40b5808606d40798609028206ec088813b01c602d406289ed021f15b41a2845901da077c0f284eb10ad03b62f98dec818b03141a28202818b05ac28c851b112902d60da813b01c62864302845f048214b429e80b506ea185c39989ed021e098a05ac391016a0cb2021c23b036a136430280770166286409d80b9017e03b406283850046010c6fa423b81e603ec1f68451148a0074008c0fb036a05ec008821d08fa385c0b141258b7e192203bc30100ed03ce002812501e60b9c02940f3824a014c07982a7024a08ec25340f3824a014c1738249024a15b40f580f300de08fc0638949122e119c0ff84a50aa618141cb8db2847f07ac100417183d60e34696823f077215440368173194103ce124823b024a13cc0f58251003e091c12c839106fa05c416c86e9018603ca0b8c3910706181418e822502e237d212cc225036e124c0f581710c0a07ac18e8df481e703cc08488fe84a307ac1a9424f871a181419883b918421542124c12509e604940908247824a1f0a0a0c1b51bde03ec0a04125809e08ec09285a4833318140c38df5094a008a092c2e704861144173856d03321acc07d837d0249066659a827d007207740cc81ab048a16f42ac809b06e2145a122c58307ad090e10e81eb04ad08fe10f82e104b505c609980430725001e0ee81eb000e05c202ec54100ba2d5a029c05306920d1c43341d1896e0d140e8423d86960cca034c0fb00d108ee2b6858e80db01b41dd8413053611220b8c56d0aea15e42ac8170846f08140e58d1e8463072c1024103820616b2111c4130045080e4978e09123d031e03780c71291080607f835283b3027c20781f103b107de0a980ed02f507c620784690885075622f8b8d07cd031e0db81af05ce2b0413580a1081e21143b880c71aae0f1a048c091050d06ee159834509b506a6207835c832f008410141778dd20d720acc177071102f620a8caa806705140c8402b893a195c346802b02b22ff405e803282ef09dc1d2402b893a00ac247412f8516130206ac5bf116101ce36280730a0101160228d0c815b35241024077843a142a01cc03900ee0354027c0ad009e0d140f840ad91460d1449c4077807207da027c4f5110100fe0f2809a807300fc01c85a5000a013c27a84df1222269419d8b35129d013e49b89b50676138c4b78b35141d00e601c803f0b1e025a01cc0050376080401f803909ea013c01788c507b607940568994809f04bc01f802f0be2) (ReplayFast.packedGroup 6 0xebc398886b005100ee025800d0075012e000800d114d00ee4a283430fed00be2ec8938804b0364243400782a60522000c005001a2514003802f007600341b4800106fa2632000c371061a0da418582e7050608ac0068391131a27340ad85c700ca05cc0ba832d15da2bc45738001055e033c395802514c100ee002800d128a001c1b4802f180e00344c6402f800e00140068945005700343f9402991ce2054461852911c500464928117130900263468657034234e41984007800e00442784007805600340038009158a097c0ad80851485007e03e85508013001c0158011003e0024002812080130044006856d023a17cc0ad86f50e66002424e8a4519260ff45c28a370fea138450d401f801a15b4003811d005600442f9831b0e261bd43818733003e00ec00486050936119c014890102c6016c1dc8bd10776110a014c56d0b1e171c0ad8c331662321c01482e70a1a2b02014c15b0b8e0014115856d04fe04042648b8b16b20d5469e85f9026a262a004c15b0011007e0398007802200340038005024228e43fb84e11439001e0158011001a15b4003838300520e340b78605093601b4052801f06522a0c07a81c680530034008802b000e00a42f9800d01821bd4399837500220014115856d0636121c062858f099200e414182e7071a2e645a282b10c761a54354834d025604c40348a9703ba150a003c0070ada05bc302849b014a163c036821f003e0b9c5608a4b02e20e42003c5f301821c4c37d80050ada163c01c82e7072206dc643825d03ba001c0718068805300a41c1849d02de18140258133014a351c01782d902aa0422017c057148900a624e8029005e08941738150805f03942f980c10e261bec002856d02de012c24380c50b1e0f9c01c8ba3012e0e440fd8611034a077400380e301a900ae008800d005600bc00785270026039402682e71582292c6ce81eb015e0cb2026c013001e03942938005009a18142518b8d03aa117c02f838300a2028202fc3910b8e06dc13f82d30141014661981b700d605540c0404d8026003c072860b000a01344a188dd124a27fc4f9860303ca034c4d0404d8a4224ec51b898911e2285c179860307fd00be006808d005600bc0088005001a15b401d80ef009a0144173858f0486119c043837d139a0e4402f824f04b90146302800d1b46048c24e856d1bc209fc21d811303ce079404c826115c6047c57f404d8146115c0288c87008d00ee24e80e502de18140ea803b00de049c5608d2103d60d2c026403b83aa18140728165093a0014115827f0876171c0ad858f173a09745ac8b8b05562e7c1478ad8805f0034045402b80220034015856d000a003c2938013018e00ba014c07f00f600a2017c0e501920f1c017402b801a00443fb856d02de181424d803b108e20dc20a86570056324c244819d12c207a41c6812d0ea22e7c223403b8c0a126c052858f011601b410f801f00de0b9c6c582a3019e05c401d401f89361814044801f0606020c3c680f5041e023c33d84d504f2356411a408982923804044406d8c0a126c0528005020e0814036823c814b0c0410e81cd03ae089a04bc487018a163c5e280c30926173a046ca390a3228aa045ca390a4627a203fc0df00f71a340aa814880ef104c422404583ca011201fc5bf007d01961b8884e80870a744848371104d005e00b88b306d6242200bc36f06d2230a008c00d0022005a017cb6303b218c424740179b3628e2008c017001a00442b6804305ce00bc03280cc80e309b4562406585ce288c05a8c0700f6062c3ce8541090e03142c78bc08087005c006811b04560c6c1a686a5190a1a9c36a801100e2010c2e3815b166a10a4071822b0ada0c6c2c7806509fa0afc07b8bb703362efc208840d034e06f410e847d16ea0f9c10882ad173901c600b8011001a010c0718b3500fe0196002808b00c9010e008801700f2003408d822b06360d34355862d106e15b4016811b000a08ac24380c50b1e2b5401c80a5033e2a5c1be8137017d005e038800d0ada005c17380cd005f163c1218450802f00342b68071023a046c115831b069a1a9c36a8011000a00bc21485510d6a163c2e3815b07c62edc00b84fd10d6066c1d781e10386048c0214073801a15b406640718b36003408d822b06360d3435486950d4e1b54008856d005e10a42a886b500e20b9c6038a23069602cc011831d01c2057c2c784fd0cae105465f8549089a11d42038bbf172a27c45dd4071801a15b401786b50aa2046c115831b069a1aac31686a5190a0044002858f07c600c42a0879d15ee02345ab807115360934067832d046e2e6c5b988a1055a2ed410b40718ed602945cd8cd515ad00c624e8657082a115c5fe8070805f004401782e70506003408d822b06360d34355862d0d521a542b68487018a163c57a809717321dac54b80cf1ac62dc456a82ad015100be0088487001a15b4062802f00ee163c3ce8541178100be00680c5090e15b4017811b04560c6c1a686a70c8e12b4002886b015a163c0398af516aa296c186803101d5035638985550d3e0a7a066c5c7090e163c0ad8bc5018b28e42d889ca816b03c40d381ff069608ba00bc541002d02ce0f5822e8163127413380288133156c0f2860b093a324c0f383fd05e609842bb8da48053195c52f80290d1a115c0d083d080cb))) (q (q (ReplayFast.packedGroup 6 0x184c2fe80de800f001c044402580ae0b64077809f00ce11b40be835d05320d8a00dc09b0036027a008c06f000a0f140bf805705b200f40da838d0022164c0408361004a0c1c056810480c309c40378ac107160242007c00f01ca0334030846d00fb03bc07180e100fd0186072805705b20284014835d014617b42f58307060a0d8c14d80ef06ee161200dc0e701d20282007c0df001e006c06c85c700c2121c06280dc80c3006c06c80bb0aba003c067807d02da36bc12f8061018a168438680d30dba10d206ec5971789033607280c30162027c1d4807e81870394079409d809e0372004c09d012a002205fc0c3018202fc36d80cc819f146428e80ce813f144404f40f38a26027a077c515013d03b620d809e81d7107404f40e98a7a027a073c53f013d03960ab809e81c712a404f40e18956027a04dc4a3013d00de2ff803680c717dc0318a46807313a401c4027819214940634021804e00e200fc021003d004e009809a80c7004c031407d802601f206fc013148103760098178802f004c00b40c58026031206dc0130215032e00980ca805b004c01640d98026056a02cc01300b1035e0098e0a81ab004c50e40d3802627a2067c01313b5033600988068193004c42740c7802628e2061c013111d03060098860817f004c43440bd8026281205dc013148502d600988fc81670f74205893281631c1404f40af88822fec6754031806200e2056c3bb06a502ae287809e8153357c04f40a781260612052c183007101460028050814706bc2ea409f936228aa04dc36f000a21a204cc3f30071025e1fd8038811f004c149408d860a0b5a039c1ef04360952034c2530721005606185c708d200540944065800a01c2027c0050456013c115806480a7014c03987f680cb01c4032806880c7246441080631165022e20781f10b590226154827102ed021e1118442810b15142664083987e016e009805b0fed020667482a680ff008c19a8c6680fb04744bf800f11f1007600e8b4e80f70dc410c407789ba00e200ec01d08a234ca01fc559007d01ce19d80050f5101a6002806880db1474036407180262512036c5b9086501a602788a680cb000419b897c803f130400f405f854209b4011405d8236016e0298339068200144a24053800a000402984911209014e02d834700a5016e00087b680af09a41bf8362808b0084102402f800214ec0228005067600ba029c00112f9004e00081f48023019c1918770801f003c2428596801f248400780111506035c1e2401180220e3c5604011802206dc490895900a6015c04f805b084e004c278405b891a1dc202bc94d071a0e22029c06f0ac206cc029896d002225241c781b7035e2b0413580a1081e2c34074865c80a7014c54183c501ae015c11c808104de163202bc57d00ee00ca029c38f036e06bc5258ac10afa09ac42283cb14a100460da8010804f009c1fc4051800206fa026c1f512f9012e27e8540809306dc050404382da36bc17381f9023202ea01dc1a3064d00e601c8005122500e64e5800103a500de24b8537051900ce0f9802280630fe40a585388057072c002820480530d741b0401380de05341e08d07083d00464908037001f25640114001801e00044dd400f8022004c0074011801e000426f89aa801f272c000c00f00020044009cb350b4900462718a14801f13d4000c001147100362ae86328003000427484dd140a07f450e4001800228fa004c46b031d0006002800d128a00a4004803b000200342b6800f02222b141be80e50a821acc3ce8297005616445ab400f807600a40048013036a0004006856d001e1834060811d114e28e4502898d00de2a0c0f182f302fa038c06b83110286052434d86e70d5e06441ad83eb1455003e01d80290012004c0da8001001a00c4293800f007201bc54181e301c600442908989053e0574350855b0dfa00cc51b4011930a00440ae86a10ab61bf450180338af20ebc5b14031807600a40048013001a06d400088a7131a078c1b48c0901da1ae40244013836a31046918031063a01c4009403181f60004006856d097216646a480c5090e27d457a830f16a9004e5ea895a801300a4000800d0ada00c400980c1023a229c51c884f140a368460381e3131a045c34d86e70d5e135c50e8605006628ac20a84a30a2a00240a182c880270004029800d0062004c0008043114e36840f180ec80630034014803b0002012c08a8030809715b430680c1023a229c60381e3017a2634179884f147228ac0a2853300961a6c18880e30d6a16642a08b57165e35e40b0404b8dce175c29785c3025e2872018c001001a00c403285f301da026c60480e30bb60ebc029873110d61e74025403180020034015c1e3114d00a60068945005200ac00680010b4615b40168031008b28e42908a0480732294290889a806303b460484af140900a600689450002014c000803b028200c40068017000200a42d18045002e15b401682070b3200e2022c1e7024601144274031800200ec0a0800d000200c401d404b931a213c0538a2a807302ac09280e3075e21ac39885410f3a2d5a018c56d0b22005c01485a3040e005c2b6802d0096038c01c8847106e1ad40184039802e15b4016812500720ebc1a7810d00b9012e57280ed108e20dc59a80b08053168c2b6802d0be6044c0768c0901c6) (ReplayFast.packedGroup 5 0x15ec2be80fd00f233940038055012602541e685cf01b2027456c400780020d3c2be8c3f008203c41df848300f2027452c809701322b540a58ad2800308b41a783bf093600042f389748003017402980c5090e0d3c1df820b01e2020c000813f036206e400380090142008c053816919b630b4110890f00e5002623a847108da197406c8008800f0d3c1df80f1093613340e08cfd0c8202ac0c680d9177a2cb427f8bc280030174029820b018a121c1a783bf075e03c40028083004e00046098d6300160254605805500860b4406d8063001a1334068864103b6097c003400d88ea03a4236865d0e4e02ec36e806d01a5002e6b180c5069e0efc1d78005010a008c027800b19b20a9c05f400b841602e4464858100d2092c281832703b500265d980991531000e00b800305a1001e06f80bb01b20032001c01300120044032836f001e035c02885bf0006050c00580bd000e0c2400c801b008a05bc6f7823702b201ac0d4401b80120044032800f01ae014402581e50b1e2d5a009c001009a01940078007067213641f68052801f016c61f802f002201941b7800e8023001c05a400981ca0042001c9cd000e0064012808d0022000c04a801b005205ec5b280df045217f4004836106ca0e2c01a805b01f607dc1bd802f029202cc1de858f075e0144015802d04ae2d4407c8013018100d600380190c0e00dc0a48023038e0e7c045400981be001c2f682ef0bce17ac19a80090116040c1d783bd07760144016855909aa01640a74029836a016a00dc095000e0064207841916ca0e340ac4003800e00640128011003605f401a843d000601ac05b82dd07460e740524003811a000c03a8029060e021a01ac0070032009400d8007003200d401bc1f700b500d60a481288023001c00c8025002203b406180ef08ea059a012c27506ca0d8c2f58cd28023001c00c8011011a006c0be8389066a008c1b280b103ee00ec02980b7008d006e0d780488023038c07580ee801f014401f80de800f001c072807d001e001c072805705b2006c1ae846d01521362007c00701ca0d842f68024800f001c01b80bb0022033c00380c7001e2734026400f81a61004299800f00a2156c2f98601006a177c177850106c21bb41ba873712f100460038061002100de138866906c617ac0444007818e003c02885f30002001403880070176156c01b806f007a09b4563838b010100f600780510be6050c000800500e2001c05d855b006e0804299804d017a1804178849518722cfa01bc0bb0a3214cc026860105e200d60698401051a00dc24a80d5010602f2003c5330286001c01a89f707fa170c28286ed0e6e)) (q (ReplayFast.packedGroup 3 0x16c1a78007000600340f583af000a020c01381dd00020144228800b00123022006c49b096a001c0008005032e000c2cc8071010601440d381cf0396003c01883af001a02ec2d780150041003e00280ae801b009c03d80c8800f0004003800500b60d3c00e83af187e007c01386b500a2000c260800d017608640d6833504da0d7c1c5805e801b09bc13382a5087e16ca001c001000a016c61f8027069e0ebc0288003005a023c604400780b60d3c0028c3f00160024003400b8002032a004c07106e20322003cc3f004e0ebc000805101f2037a000c6b500b60004078834f077e00cc0008c3f008203c41a783bf0906) (ReplayFast.packedGroup 0 0x63807701aa000401c80bc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23905 : (runProg 6 (evenMask 217) (s23905,get4 s23905 0) p23905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h56 h63 h64 h66 h69 h75 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4911,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u66 66),(R (R Z5783 u56 56) u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1879,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5135 u56 56) u100 100) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1075 u69 69),(R Z6837 u52 52),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2052,Z3506⟩,⟨⟨(R Z487 u66 66),Z5321,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1276 121),(R Z7209 u75 75),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2316 u61 61),Z3784⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5525 u100 100) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1582 96),Z7673,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2608 u118 118) u122 122),Z4754⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4950 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R (R Z5821 u112 112) u124 124),Z964,Z964⟩,(R Z1920 u69 69),Z3321⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5172 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6885,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u121 Z2119 121),Z3568⟩,⟨⟨Z551,Z5376,Z551,Z551⟩,⟨(R u28 Z1349 28),Z7364,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u62 Z2360 62),Z3873⟩,⟨⟨(R u71 Z746 71),(R (R Z5670 u100 100) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7780 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2741 u61 61),Z4790⟩⟩,⟨⟨⟨Z156,(R Z5022 u112 112),Z156,Z156⟩,⟨Z997,(R (R (R (R Z5866 u56 56) u115 115) u120 120) u124 124),Z997,Z997⟩,Z1963,Z3388⟩,⟨⟨(R u71 Z366 71),Z5231,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z6912 u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u44 Z2196 44),Z3613⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z5412 u56 56) u120 120),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1404 28),(R Z7472 u52 52),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2448 u112 112) u127 127),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5696 u100 100) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z7846 u52 52),Z1755,Z1755⟩,(R u62 Z2792 62),(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5071 u124 124),Z247,Z247⟩,⟨Z1032,Z6747,Z1032,Z1032⟩,(R u7 Z1997 7),Z3449⟩,⟨⟨(R Z436 u75 75),Z5281,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1209,Z7076,Z1209,Z1209⟩,(R u44 Z2249 44),Z3690⟩,⟨⟨(R Z650 u69 69),Z5473,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7586 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2538 121),(R Z4478 u100 100)⟩,⟨⟨Z877,(R (R (R Z5744 u56 56) u115 115) u120 120),Z877,Z877⟩,(R (R Z1814 u100 100) u115 115),(R (R u57 Z2948 57) u61 61),(R Z4874 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4921,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5790,Z917,Z917⟩,Z1897,(R u44 (R u28 Z3081 28) 44)⟩,⟨⟨(R u7 Z315 7),Z5142,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z6857,Z1082,Z1082⟩,(R (R Z2078 u100 100) u112 112),Z3522⟩,⟨⟨(R Z492 u66 66),(R Z5338 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1288,(R Z7259 u75 75),Z1288,Z1288⟩,Z2332,Z3805⟩,⟨⟨(R u7 Z713 7),(R (R Z5570 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1640 96),(R Z7680 u52 52),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2632,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4991 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u115 115),(R Z5833 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,Z1924,Z3351⟩,⟨⟨(R u7 Z337 7),Z5194,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z6889,Z1129,Z1129⟩,(R u121 Z2126 121),Z3583⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z5383 u112 112),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨Z1378,(R Z7386 u52 52),Z1378,Z1378⟩,(R u62 Z2367 62),Z3877⟩,⟨⟨Z780,(R Z5676 u100 100),Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z7806 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2761,(R (R Z4796 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5039 u56 56) u112 112) u120 120),Z164,Z164⟩,⟨Z1003,Z6425,Z1003,Z1003⟩,(R (R Z1975 u110 110) u118 118),Z3418⟩,⟨⟨(R u71 Z370 71),(R Z5249 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z6957 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2232,Z3644⟩,⟨⟨Z621,(R Z5444 u100 100),Z621,Z621⟩,⟨(R u28 Z1414 28),Z7495,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2452 u112 112) u127 127),(R Z4042 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5703 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1764 u66 66) u100 100),(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4845 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z5086 u124 124),Z287,Z287⟩,⟨Z1051,Z6764,Z1051,Z1051⟩,(R u71 Z2013 71),Z3470⟩,⟨⟨Z461,(R Z5292 u112 112),Z461,Z461⟩,⟨(R u96 Z1222 96),Z7101,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u44 Z2253 44),Z3737⟩,⟨⟨Z654,Z5482,Z654,Z654⟩,⟨(R u62 Z1507 62),Z7618,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 Z2551 121),Z4590⟩,⟨⟨Z887,(R (R (R Z5750 u56 56) u120 120) u124 124),Z887,Z887⟩,Z1819,(R u121 Z2961 121),(R (R Z4884 u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4933,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5797 u112 112) u115 115),Z938,Z938⟩,Z1902,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z320 71),Z5148,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1100,(R Z6867 u52 52),Z1100,Z1100⟩,Z2083,Z3545⟩,⟨⟨Z514,(R Z5357 u100 100),Z514,Z514⟩,⟨Z1313,(R (R Z7276 u52 52) u75 75),Z1313,Z1313⟩,(R (R Z2344 u110 110) u125 125),Z3830⟩,⟨⟨(R u7 Z720 7),(R Z5655 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z7716 u52 52),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5005 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R (R (R Z5844 u56 56) u112 112) u115 115) u120 120),Z973,Z973⟩,Z1937,Z3359⟩,⟨⟨(R u7 Z342 7),(R (R Z5205 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z6894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2154,Z3591⟩,⟨⟨(R u28 Z563 28),Z5391,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z7397 u52 52),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2403,Z3881⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1723,(R Z7825 u52 52),Z1723,Z1723⟩,(R (R Z2769 u118 118) u125 125),(R Z4806 u112 112)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5057,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1012,Z6716,Z1012,Z1012⟩,(R u7 Z1984 7),Z3427⟩,⟨⟨(R u1 Z392 1),(R (R Z5256 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z7003,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2239 u75 75) u108 108),Z3651⟩,⟨⟨Z629,(R Z5450 u100 100),Z629,Z629⟩,⟨Z1447,(R Z7520 u52 52),Z1447,Z1447⟩,Z2469,Z4278⟩,⟨⟨(R u65 Z849 65),Z5728,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1777,(R (R Z2877 u115 115) u127 127),(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5096,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1058,(R Z6791 u52 52),Z1058,Z1058⟩,(R u71 Z2021 71),Z3489⟩,⟨⟨Z470,(R (R Z5296 u112 112) u124 124),Z470,Z470⟩,⟨(R u57 Z1239 57),Z7144,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u44 Z2257 44),Z3757⟩,⟨⟨Z677,(R (R (R Z5491 u56 56) u112 112) u120 120),Z677,Z677⟩,⟨(R u62 Z1519 62),(R Z7625 u52 52),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2581 u52 52),(R Z4642 u124 124)⟩,⟨⟨Z895,(R (R Z5758 u56 56) u120 120),Z895,Z895⟩,Z1825,(R u62 (R u57 Z2966 57) 62),(R (R Z4891 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4940 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5809 u115 115) u124 124),Z943,Z943⟩,Z1909,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z329 71),Z5153,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z6877,Z1105,Z1105⟩,(R u57 Z2100 57),Z3550⟩,⟨⟨Z519,(R Z5371 u124 124),Z519,Z519⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7314,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u62 Z2351 62),Z3854⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z7725 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,Z1950,Z3382⟩,⟨⟨(R u71 Z362 71),Z5216,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z6899 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2187 u110 110) u122 122),Z3608⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R (R Z5400 u56 56) u112 112) u120 120),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1397 28),Z7438,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u63 Z2415 63),(R Z3927 u100 100)⟩,⟨⟨(R u96 Z801 96),(R (R Z5689 u100 100) u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1735,Z7834,Z1735,Z1735⟩,(R u62 Z2780 62),(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5064,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1020 u92 92),(R Z6729 u52 52),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u7 Z1992 7),Z3443⟩,⟨⟨(R u65 Z421 65),(R Z5270 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),(R Z7036 u52 52),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u44 Z2244 44),Z3670⟩,⟨⟨Z644,(R Z5466 u112 112),Z644,Z644⟩,⟨(R Z1470 u61 61),(R Z7566 u52 52),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u57 Z2509 57),(R Z4362 u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5735 u56 56) u112 112) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1790,(R u57 Z2941 57),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5127 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R Z6816 u52 52),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2030,Z3500⟩,⟨⟨Z478,(R (R Z5307 u56 56) u120 120),Z478,Z478⟩,⟨(R u121 Z1268 121),(R Z7182 u75 75),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2261 44),Z3776⟩,⟨⟨Z689,(R (R Z5503 u56 56) u120 120),Z689,Z689⟩,⟨(R u63 Z1566 63),Z7654,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2586 u52 52),Z4734⟩,⟨⟨Z903,(R (R (R Z5771 u56 56) u112 112) u120 120),Z903,Z903⟩,(R u44 Z1833 44),Z3018,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4914 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u66 66),(R Z5784 u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,Z1893,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z5136 u100 100) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z6850,Z1076,Z1076⟩,(R Z2053 u56 56),Z3517⟩,⟨⟨(R Z488 u66 66),(R (R Z5324 u56 56) u120 120),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1277 121),(R Z7221 u75 75),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2318 u61 61),Z3787⟩,⟨⟨Z705,(R Z5544 u112 112),Z705,Z705⟩,⟨(R u96 Z1584 96),Z7675,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R Z2610 u122 122),(R Z4756 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4975,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z966 u115 115),(R (R Z5825 u56 56) u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,(R Z1921 u69 69),Z3322⟩,⟨⟨Z334,(R (R (R Z5175 u56 56) u112 112) u120 120),Z334,Z334⟩,⟨(R (R Z1126 u94 94) u118 118),Z6886,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u121 Z2121 121),Z3570⟩,⟨⟨(R u28 Z552 28),(R (R Z5379 u56 56) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1350 28),Z7377,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u62 Z2362 62),Z3874⟩,⟨⟨(R u71 Z751 71),(R (R Z5673 u100 100) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z7789 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2744 u61 61),Z4791⟩⟩,⟨⟨⟨Z161,(R (R Z5026 u56 56) u120 120),Z161,Z161⟩,⟨Z999,(R (R (R Z5869 u56 56) u120 120) u124 124),Z999,Z999⟩,(R (R Z1971 u110 110) u118 118),Z3390⟩,⟨⟨(R u71 Z367 71),(R Z5233 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z6915 u52 52) u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 Z2198 44),Z3620⟩,⟨⟨Z599,(R Z5413 u124 124),Z599,Z599⟩,⟨(R u28 Z1408 28),Z7474,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2449 u112 112),Z4014⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5699 u56 56) u100 100) u115 115) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1760 u66 66) u100 100),Z7847,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2825,(R Z4840 u100 100)⟩⟩,⟨⟨⟨Z267,Z5074,Z267,Z267⟩,⟨Z1046,(R Z6749 u75 75),Z1046,Z1046⟩,(R u71 Z2007 71),Z3451⟩,⟨⟨Z440,(R Z5283 u124 124),Z440,Z440⟩,⟨(R u96 Z1210 96),Z7083,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u44 Z2250 44),Z3691⟩,⟨⟨(R Z651 u69 69),Z5475,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7599,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2541 121),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z879,(R (R Z5745 u115 115) u124 124),Z879,Z879⟩,(R (R Z1815 u100 100) u115 115),(R u121 Z2955 121),(R Z4876 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4923,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,(R (R Z5793 u56 56) u120 120),Z924,Z924⟩,Z1898,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z316 7),Z5144,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,Z6858,Z1084,Z1084⟩,(R (R Z2079 u100 100) u120 120),Z3524⟩,⟨⟨Z499,(R Z5353 u100 100),Z499,Z499⟩,⟨(R u28 Z1299 28),(R Z7266 u75 75),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2334,Z3806⟩,⟨⟨(R u7 Z714 7),(R Z5582 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z7687 u52 52),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R Z2634 u52 52),Z4768⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4995 u100 100) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,(R (R (R Z5835 u56 56) u120 120) u124 124),Z970,Z970⟩,Z1925,Z3353⟩,⟨⟨(R u7 Z339 7),(R Z5196 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z6890,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2128 121),Z3585⟩,⟨⟨(R u28 Z558 28),Z5384,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1385,(R Z7390 u52 52),Z1385,Z1385⟩,(R u62 Z2368 62),Z3878⟩,⟨⟨(R Z781 u32 32),(R (R (R Z5677 u56 56) u100 100) u120 120),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1704 65),(R Z7810 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2764,(R Z4797 u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5040 u112 112) u124 124),Z165,Z165⟩,⟨Z1006,Z6469,Z1006,Z1006⟩,(R (R Z1976 u110 110) u118 118),Z3422⟩,⟨⟨Z386,(R (R Z5251 u100 100) u112 112),Z386,Z386⟩,⟨(R u71 Z1171 71),Z6965,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2236 u108 108),Z3645⟩,⟨⟨Z623,(R Z5446 u100 100),Z623,Z623⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z7499 u52 52),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R Z2453 u127 127),Z4086⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,(R (R Z2874 u115 115) u120 120),(R (R (R Z4846 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z288,Z5088,Z288,Z288⟩,⟨Z1053,Z6773,Z1053,Z1053⟩,(R u71 Z2016 71),Z3471⟩,⟨⟨Z466,(R (R Z5293 u112 112) u115 115),Z466,Z466⟩,⟨(R u96 Z1225 96),Z7112,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R u44 Z2254 44),Z3738⟩,⟨⟨Z657,(R (R Z5485 u56 56) u120 120),Z657,Z657⟩,⟨(R u62 Z1509 62),Z7620,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2556 u115 115),(R Z4594 u112 112)⟩,⟨⟨Z891,Z5753,Z891,Z891⟩,(R u44 Z1820 44),(R u121 Z2962 121),(R Z4885 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4934 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5798 u112 112),Z940,Z940⟩,Z1903,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),Z5149,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1101,Z6869,Z1101,Z1101⟩,(R u57 Z2086 57),Z3546⟩,⟨⟨Z515,(R (R (R Z5360 u56 56) u100 100) u120 120),Z515,Z515⟩,⟨Z1322,(R Z7278 u75 75),Z1322,Z1322⟩,(R (R Z2345 u110 110) u125 125),Z3833⟩,⟨⟨(R u7 Z722 7),(R (R Z5656 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z7718,Z1659,Z1659⟩,(R (R (R Z2715 u100 100) u115 115) u120 120),Z4773⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,Z1945,Z3372⟩,⟨⟨(R u7 Z343 7),(R Z5206 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3595⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R (R Z5394 u56 56) u120 120),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R (R Z1391 u75 75) u92 92),Z7405,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u63 Z2404 63),Z3882⟩,⟨⟨Z795,(R (R Z5685 u100 100) u124 124),Z795,Z795⟩,⟨Z1724,Z7826,Z1724,Z1724⟩,(R (R Z2770 u118 118) u125 125),Z4807⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z5059,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1015,Z6723,Z1015,Z1015⟩,(R u7 Z1986 7),Z3428⟩,⟨⟨(R u1 Z398 1),(R Z5261 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z7020 u52 52),Z1177,Z1177⟩,(R (R Z2240 u75 75) u108 108),Z3661⟩,⟨⟨Z631,(R (R (R Z5451 u56 56) u100 100) u120 120),Z631,Z631⟩,⟨Z1455,Z7533,Z1455,Z1455⟩,(R u44 Z2472 44),(R (R Z4302 u56 56) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5729 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1782,(R u57 Z2935 57),(R Z4861 u112 112)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5098,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1060,Z6800,Z1060,Z1060⟩,(R u71 Z2022 71),Z3491⟩,⟨⟨Z472,(R (R Z5300 u56 56) u120 120),Z472,Z472⟩,⟨(R u57 Z1242 57),Z7158,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u44 Z2258 44),Z3759⟩,⟨⟨Z679,(R (R Z5492 u112 112) u124 124),Z679,Z679⟩,⟨(R u62 Z1520 62),(R Z7630 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2582 u52 52),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨Z897,(R Z5759 u124 124),Z897,Z897⟩,(R u44 Z1827 44),(R u62 (R u57 Z2970 57) 62),(R (R Z4898 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4942,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z944,(R Z5812 u124 124),Z944,Z944⟩,Z1911,Z3317⟩,⟨⟨(R u71 Z330 71),(R Z5155 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z6881 u52 52),Z1108,Z1108⟩,(R u121 Z2112 121),Z3563⟩,⟨⟨Z546,Z5373,Z546,Z546⟩,⟨Z1341,Z7326,Z1341,Z1341⟩,(R u62 Z2354 62),Z3861⟩,⟨⟨(R u71 Z739 71),(R Z5663 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z7730 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5014 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R (R Z5854 u56 56) u115 115) u120 120),Z982,Z982⟩,Z1951,Z3384⟩,⟨⟨(R u71 Z363 71),(R (R Z5219 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z6900,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3609⟩,⟨⟨(R (R (R Z595 u75 75) u92 92) u108 108),(R (R Z5401 u112 112) u124 124),(R (R (R Z595 u75 75) u92 92) u108 108),(R (R (R Z595 u75 75) u92 92) u108 108)⟩,⟨(R u28 Z1398 28),Z7455,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2423,Z3978⟩,⟨⟨(R Z806 u112 112),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1743,(R Z7835 u52 52),Z1743,Z1743⟩,(R u62 Z2781 62),Z4815⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5066 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1021 u92 92),(R Z6731 u75 75),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u7 Z1993 7),Z3445⟩,⟨⟨(R u65 Z422 65),Z5273,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z7038 u75 75),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R u44 Z2245 44),Z3675⟩,⟨⟨(R Z646 u69 69),Z5467,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1472 u61 61),Z7572,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u57 Z2512 57),Z4386⟩,⟨⟨Z859,(R (R Z5736 u112 112) u124 124),Z859,Z859⟩,Z1791,(R u57 Z2945 57),Z4868⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5128 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1072 u69 69),Z6823,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2032,Z3501⟩,⟨⟨Z479,(R Z5308 u124 124),Z479,Z479⟩,⟨(R u121 Z1270 121),(R Z7196 u75 75),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 Z2262 44),Z3778⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5504 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),(R Z7665 u52 52),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2596,Z4735⟩,⟨⟨Z905,(R (R Z5772 u112 112) u124 124),Z905,Z905⟩,(R u44 Z1836 44),(R u63 (R u57 Z3019 57) 63),Z4906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4917,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u66 66),(R (R (R Z5786 u56 56) u120 120) u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,Z1894,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z312 7),Z5138,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R Z6854 u52 52),Z1077,Z1077⟩,(R Z2055 u56 56),Z3519⟩,⟨⟨(R Z490 u66 66),(R Z5325 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u121 Z1279 121),(R Z7232 u75 75),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2319 u61 61),Z3801⟩,⟨⟨(R u7 Z707 7),(R Z5549 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1585 96),(R Z7676 u52 52),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2611 u118 118) u122 122),(R Z4761 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4976 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u115 115),(R (R Z5830 u115 115) u124 124),(R Z967 u115 115),(R Z967 u115 115)⟩,(R Z1922 u69 69),Z3326⟩,⟨⟨(R u7 Z335 7),(R (R Z5176 u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6887,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u121 Z2123 121),Z3581⟩,⟨⟨(R u28 Z554 28),(R Z5380 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1351 28),Z7383,(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R u62 Z2364 62),Z3875⟩,⟨⟨Z758,(R Z5674 u100 100),Z758,Z758⟩,⟨(R u65 Z1700 65),Z7798,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2757,(R Z4792 u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5029 u112 112),Z162,Z162⟩,⟨Z1000,Z6005,Z1000,Z1000⟩,(R Z1973 u118 118),Z3412⟩,⟨⟨(R u71 Z368 71),(R Z5247 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z6926,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2207,Z3635⟩,⟨⟨Z609,(R (R (R Z5415 u56 56) u120 120) u124 124),Z609,Z609⟩,⟨(R u28 Z1409 28),(R Z7481 u52 52),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2450 u112 112) u127 127),Z4033⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7848 u52 52),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u63 Z2836 63),(R Z4841 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5081 u112 112),Z268,Z268⟩,⟨Z1047,(R Z6758 u75 75),Z1047,Z1047⟩,(R u71 Z2010 71),Z3452⟩,⟨⟨Z456,(R Z5285 u112 112),Z456,Z456⟩,⟨(R u96 Z1213 96),(R Z7093 u52 52),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u44 Z2251 44),Z3696⟩,⟨⟨Z652,(R Z5479 u124 124),Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),Z7606,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2542 121),Z4554⟩,⟨⟨Z882,(R (R Z5747 u56 56) u120 120),Z882,Z882⟩,(R (R Z1816 u100 100) u115 115),(R u121 Z2956 121),(R (R Z4880 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4925 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R Z5794 u124 124),Z926,Z926⟩,Z1899,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z5145 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1086,(R Z6861 u52 52),Z1086,Z1086⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3531⟩,⟨⟨Z500,(R Z5354 u100 100),Z500,Z500⟩,⟨(R u28 Z1300 28),(R Z7267 u75 75),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2336,Z3808⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7699,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R Z2635 u52 52),Z4769⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4997 u100 100) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R (R Z5840 u56 56) u112 112) u120 120),Z971,Z971⟩,Z1928,Z3355⟩,⟨⟨(R u7 Z340 7),Z5197,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z6892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2136,Z3586⟩,⟨⟨(R u28 Z560 28),(R Z5388 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1388 u75 75) u92 92),Z7391,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2401,Z3879⟩,⟨⟨(R Z783 u32 32),(R (R Z5678 u100 100) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1706,(R Z7817 u52 52),Z1706,Z1706⟩,(R (R Z2766 u118 118) u125 125),(R Z4801 u100 100)⟩⟩,⟨⟨⟨Z166,(R Z5052 u124 124),Z166,Z166⟩,⟨Z1008,Z6713,Z1008,Z1008⟩,Z1977,Z3424⟩,⟨⟨Z387,(R Z5254 u100 100),Z387,Z387⟩,⟨(R u71 Z1172 71),Z6976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2237 u75 75) u108 108),Z3647⟩,⟨⟨Z625,(R (R Z5447 u100 100) u112 112),Z625,Z625⟩,⟨(R (R u28 Z1419 28) u32 32),Z7506,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u44 Z2459 44),(R (R Z4179 u56 56) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z5710 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1768,(R (R Z2875 u120 120) u127 127),(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5090 u100 100),Z289,Z289⟩,⟨Z1054,(R Z6777 u52 52),Z1054,Z1054⟩,(R u71 Z2018 71),Z3472⟩,⟨⟨Z467,(R Z5294 u112 112),Z467,Z467⟩,⟨(R Z1231 u120 120),Z7127,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u44 Z2255 44),Z3739⟩,⟨⟨Z663,(R Z5486 u124 124),Z663,Z663⟩,⟨(R u62 Z1510 62),(R Z7621 u52 52),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2560,(R Z4614 u124 124)⟩,⟨⟨Z892,(R Z5754 u112 112),Z892,Z892⟩,Z1822,(R u121 Z2963 121),(R (R (R Z4886 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R (R Z5799 u56 56) u112 112) u120 120),Z941,Z941⟩,Z1905,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5150 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1102,(R Z6872 u52 52),Z1102,Z1102⟩,(R u57 Z2089 57),Z3547⟩,⟨⟨Z517,(R (R Z5361 u100 100) u124 124),Z517,Z517⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z7285 u52 52) u75 75),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2346 u110 110) u125 125),Z3837⟩,⟨⟨(R u7 Z723 7),(R (R Z5658 u100 100) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z7721 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2716 u100 100) u115 115) u124 124),Z4775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5009 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R (R Z5847 u56 56) u112 112) u120 120),Z976,Z976⟩,Z1948,Z3373⟩,⟨⟨(R u7 Z344 7),Z5212,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z6896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3596⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z5395 u124 124),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R (R Z1392 u75 75) u92 92),Z7417,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u63 Z2407 63),Z3883⟩,⟨⟨(R u96 Z796 96),(R (R Z5687 u100 100) u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1726,(R Z7830 u52 52),Z1726,Z1726⟩,(R Z2771 u125 125),Z4809⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z5061 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1017 u92 92),Z6725,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u7 Z1987 7),Z3430⟩,⟨⟨(R u1 Z405 1),(R (R Z5265 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R Z7029 u52 52),Z1182,Z1182⟩,(R Z2241 u75 75),Z3663⟩,⟨⟨Z632,(R (R Z5452 u100 100) u124 124),Z632,Z632⟩,⟨Z1461,(R Z7559 u52 52),Z1461,Z1461⟩,(R Z2478 u64 64),Z4334⟩,⟨⟨(R u65 Z853 65),(R Z5730 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1787,(R u57 Z2936 57),Z4862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5099 u56 56) u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1064,(R Z6804 u52 52),Z1064,Z1064⟩,(R u71 Z2023 71),Z3495⟩,⟨⟨Z473,(R (R (R Z5304 u56 56) u115 115) u120 120),Z473,Z473⟩,⟨(R u57 Z1248 57),(R Z7165 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2259 44),Z3763⟩,⟨⟨Z680,(R (R Z5496 u56 56) u120 120),Z680,Z680⟩,⟨Z1553,(R Z7632 u52 52),Z1553,Z1553⟩,(R Z2584 u52 52),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z899,(R Z5761 u112 112),Z899,Z899⟩,(R u44 Z1829 44),(R u62 (R u57 Z2971 57) 62),(R Z4899 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4945 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R (R (R Z5814 u56 56) u120 120) u124 124),Z945,Z945⟩,Z1914,Z3318⟩,⟨⟨(R u71 Z331 71),(R Z5158 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z6883 u52 52),Z1114,Z1114⟩,(R u121 Z2115 121),Z3564⟩,⟨⟨Z548,Z5374,Z548,Z548⟩,⟨(R u28 Z1346 28),Z7337,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 Z2356 62),Z3866⟩,⟨⟨(R u71 Z740 71),(R (R Z5665 u100 100) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z7732 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5019 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z5857 u56 56) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,Z1954,Z3385⟩,⟨⟨(R u71 Z364 71),(R Z5220 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z6909 u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2189,Z3610⟩,⟨⟨(R (R (R Z596 u75 75) u92 92) u108 108),(R (R Z5405 u56 56) u120 120),(R (R (R Z596 u75 75) u92 92) u108 108),(R (R (R Z596 u75 75) u92 92) u108 108)⟩,⟨(R u28 Z1402 28),(R Z7466 u52 52),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2438,Z3986⟩,⟨⟨Z811,(R (R (R Z5691 u100 100) u112 112) u124 124),Z811,Z811⟩,⟨Z1744,Z7836,Z1744,Z1744⟩,(R u62 Z2789 62),(R Z4819 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5069,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1022 u92 92),Z6732,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u7 Z1995 7),Z3446⟩,⟨⟨(R u65 Z430 65),(R Z5275 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z7047 u75 75),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u44 Z2247 44),Z3677⟩,⟨⟨(R Z647 u69 69),(R (R Z5470 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1487,(R Z7576 u52 52),Z1487,Z1487⟩,(R u57 Z2518 57),(R Z4469 u100 100)⟩,⟨⟨Z864,(R (R Z5740 u56 56) u120 120),Z864,Z864⟩,Z1802,(R u57 Z2946 57),(R Z4869 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5131 u100 100) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1073 u69 69),(R Z6827 u52 52),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2035,Z3503⟩,⟨⟨Z482,(R (R (R Z5310 u56 56) u120 120) u124 124),Z482,Z482⟩,⟨(R u121 Z1271 121),(R (R Z7200 u52 52) u75 75),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2295,Z3780⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5506 u56 56) u120 120) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1580 96),Z7667,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2602,Z4736⟩,⟨⟨Z908,(R Z5777 u124 124),Z908,Z908⟩,Z1871,(R u63 (R u57 Z3029 57) 63),(R Z4909 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4919 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z916 u66 66),(R Z5789 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1895,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨(R u7 Z314 7),Z5140,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z6856,Z1079,Z1079⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3521⟩,⟨⟨(R Z491 u66 66),(R (R Z5337 u56 56) u120 120),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1280 121),(R Z7242 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2320 u61 61),Z3803⟩,⟨⟨(R u7 Z710 7),(R Z5566 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z7677,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4977 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u115 115),(R (R Z5832 u56 56) u120 120),(R Z968 u115 115),(R Z968 u115 115)⟩,(R Z1923 u69 69),Z3328⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5190 u56 56) u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6888,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u121 Z2125 121),Z3582⟩,⟨⟨(R u44 Z555 44),Z5382,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1358,Z7385,Z1358,Z1358⟩,(R u62 Z2365 62),Z3876⟩,⟨⟨(R Z779 u32 32),(R (R Z5675 u100 100) u115 115),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1701 65),(R Z7801 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2758,Z4793⟩⟩,⟨⟨⟨Z163,(R Z5034 u124 124),Z163,Z163⟩,⟨Z1002,Z6081,Z1002,Z1002⟩,(R (R Z1974 u110 110) u118 118),Z3413⟩,⟨⟨(R u71 Z369 71),(R Z5248 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z6940,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2226,Z3642⟩,⟨⟨Z620,(R Z5443 u100 100),Z620,Z620⟩,⟨(R u28 Z1410 28),(R Z7488 u52 52),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2451 u112 112) u127 127),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z7852 u52 52),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R Z4842 u100 100) u112 112)⟩⟩,⟨⟨⟨Z269,(R (R Z5085 u56 56) u120 120),Z269,Z269⟩,⟨Z1049,(R (R Z6762 u52 52) u75 75),Z1049,Z1049⟩,(R u71 Z2012 71),Z3469⟩,⟨⟨Z459,(R Z5290 u124 124),Z459,Z459⟩,⟨(R u96 Z1219 96),Z7094,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u44 Z2252 44),Z3733⟩,⟨⟨Z653,(R Z5481 u112 112),Z653,Z653⟩,⟨(R Z1499 u125 125),(R Z7616 u52 52),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2550 121),(R Z4562 u112 112)⟩,⟨⟨Z885,(R Z5748 u124 124),Z885,Z885⟩,(R Z1817 u115 115),(R u121 Z2957 121),(R Z4881 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4930 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5796 u112 112),Z935,Z935⟩,Z1900,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z5146 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z6864,Z1088,Z1088⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3534⟩,⟨⟨Z503,(R (R Z5356 u100 100) u112 112),Z503,Z503⟩,⟨(R u28 Z1302 28),(R (R Z7270 u52 52) u75 75),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2342 u110 110) u125 125),Z3823⟩,⟨⟨(R u7 Z719 7),(R Z5654 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7712,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R (R (R (R Z2713 u100 100) u115 115) u120 120) u124 124),Z4770⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5002,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z972 28),(R (R Z5841 u112 112) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,Z1931,Z3357⟩,⟨⟨(R u7 Z341 7),(R Z5201 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z6893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u44 Z2151 44),Z3589⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z5390 u112 112),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R Z1389 u92 92),(R Z7395 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2402,Z3880⟩,⟨⟨(R u96 Z787 96),(R (R Z5680 u100 100) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1712,(R Z7821 u52 52),Z1712,Z1712⟩,(R (R Z2767 u118 118) u125 125),Z4802⟩⟩,⟨⟨⟨Z184,(R (R (R Z5054 u56 56) u120 120) u124 124),Z184,Z184⟩,⟨Z1009,Z6715,Z1009,Z1009⟩,(R u7 Z1981 7),Z3425⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z6986,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2238 u75 75) u108 108),Z3649⟩,⟨⟨Z628,(R Z5448 u100 100),Z628,Z628⟩,⟨(R (R u28 Z1420 28) u32 32),Z7516,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,Z2463,(R Z4246 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5715 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1773,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4852 u112 112)⟩⟩,⟨⟨⟨Z293,Z5091,Z293,Z293⟩,⟨Z1056,Z6787,Z1056,Z1056⟩,(R u71 Z2019 71),Z3473⟩,⟨⟨Z469,(R (R (R Z5295 u56 56) u112 112) u120 120),Z469,Z469⟩,⟨Z1235,Z7139,Z1235,Z1235⟩,(R u44 Z2256 44),Z3756⟩,⟨⟨Z675,(R Z5488 u112 112),Z675,Z675⟩,⟨(R u62 Z1518 62),Z7622,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2570,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨Z894,Z5755,Z894,Z894⟩,(R u44 Z1823 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4887 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4938,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5800 u112 112) u124 124),Z942,Z942⟩,Z1908,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5151,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z6876 u52 52),Z1103,Z1103⟩,(R u57 Z2095 57),Z3548⟩,⟨⟨Z518,(R (R Z5370 u56 56) u120 120),Z518,Z518⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7301,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2347 u125 125),Z3841⟩,⟨⟨(R u7 Z725 7),(R Z5659 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z7722,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z2717 u100 100) u115 115) u120 120) u124 124),(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z5848 u112 112) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,Z1949,Z3378⟩,⟨⟨(R u71 Z361 71),(R Z5215 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z6898,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2186 u108 108) u122 122),Z3606⟩,⟨⟨Z583,(R Z5397 u112 112),Z583,Z583⟩,⟨(R u28 Z1396 28),Z7428,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u63 Z2413 63),Z3885⟩,⟨⟨(R u96 Z798 96),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1729,(R Z7832 u52 52),Z1729,Z1729⟩,(R u62 Z2777 62),(R (R Z4810 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z5063,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z1018 u92 92),Z6726,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u7 Z1990 7),Z3441⟩,⟨⟨(R u65 Z418 65),(R Z5266 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),(R Z7034 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u44 Z2243 44),Z3665⟩,⟨⟨Z635,Z5460,Z635,Z635⟩,⟨(R Z1469 u61 61),(R Z7564 u52 52),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2507,(R (R Z4358 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),(R Z5734 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1788,(R u57 Z2940 57),(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5104,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1067,Z6812,Z1067,Z1067⟩,Z2024,Z3498⟩,⟨⟨Z476,(R (R Z5305 u115 115) u124 124),Z476,Z476⟩,⟨(R u121 Z1265 121),(R Z7170 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2260 44),Z3775⟩,⟨⟨Z683,(R (R Z5501 u115 115) u124 124),Z683,Z683⟩,⟨Z1565,Z7637,Z1565,Z1565⟩,Z2585,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨Z901,(R Z5766 u124 124),Z901,Z901⟩,Z1831,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4901 u56 56) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4949 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,(R (R (R Z5820 u56 56) u112 112) u120 120),Z948,Z948⟩,(R Z1919 u69 69),Z3319⟩,⟨⟨(R u71 Z332 71),(R Z5165 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R Z6884 u75 75),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2117 121),Z3566⟩,⟨⟨(R u28 Z549 28),(R Z5375 u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1347 28),Z7347,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 Z2358 62),Z3868⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2740 u61 61),(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5021,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,Z1957,Z3386⟩,⟨⟨(R u71 Z365 71),(R Z5228 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z6911 u75 75),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2193 44),Z3611⟩,⟨⟨(R (R (R Z597 u75 75) u92 92) u108 108),(R (R Z5410 u115 115) u124 124),(R (R (R Z597 u75 75) u92 92) u108 108),(R (R (R Z597 u75 75) u92 92) u108 108)⟩,⟨(R u28 Z1403 28),Z7468,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2440,Z3990⟩,⟨⟨(R u1 Z814 1),(R Z5694 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z7842 u52 52),Z1746,Z1746⟩,(R u62 Z2790 62),(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5070 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z6733,Z1023,Z1023⟩,(R u7 Z1996 7),Z3447⟩,⟨⟨(R u65 Z431 65),(R Z5278 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z7062,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u44 Z2248 44),Z3689⟩,⟨⟨(R Z649 u69 69),(R Z5471 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7582,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2521 57),(R Z4474 u100 100)⟩,⟨⟨Z875,(R Z5743 u115 115),Z875,Z875⟩,(R Z1813 u100 100),(R u57 Z2947 57),(R Z4871 u115 115)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5132 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1074 u69 69),Z6833,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2041,Z3505⟩,⟨⟨Z485,Z5319,Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z7203 u75 75),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2310,Z3783⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5522 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1581 96),(R Z7671 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2607 u118 118) u122 122),(R Z4749 u124 124)⟩,⟨⟨(R Z911 u66 66),(R (R Z5781 u115 115) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1873,(R u63 (R u57 Z3030 57) 63),Z4910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23905 ok23905)
