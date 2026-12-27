import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s42080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053928081825431563) (lf 999889283538518052) (lf 90117)) (node (lf 1279039888305586188) (lf 981868289704280088) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1044953874296258696) (lf 981901273039798324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407411994799) (lf 891813890416492552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 110510650499205) (lf 9060679732) (lf 972891880533131312) (lf 110510650499205)) (node (lf 1026915284114751620) (lf 918820091662532636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436448841) (lf 109963645730888) (lf 5436448841) (lf 5436448841)) (node (lf 3211535) (lf 972870987395973132) (lf 3211535) (lf 3211535))) (node (node (lf 5436088337) (lf 1026932871938015243) (lf 8560289163674697580624) (lf 5436088337)) (node (lf 792728653582860428) (lf 981894675969933352) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410617757850) (lf 954875279242330188) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342661) (lf 999917874464931860) (lf 3342661) (lf 3342661))) (node (node (lf 6715326495144419672198) (lf 1026904284635398168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161600707) (lf 8633977040986658373676) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 6493920521460625080328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408249) (lf 999917874867585050) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204359) (lf 126452897726504) (lf 8191147093527231856678) (lf 1204359)) (node (lf 999887088878043286) (lf 819749700650762268) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 129207314800843) (lf 125352379449396) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 128655075131403) (lf 1071965575314260038) (lf 1663115)) (node (lf 1035927981531652230) (lf 8412697168098940895260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151171) (lf 1035944475010842708) (lf 5839151171) (lf 5839151171)) (node (lf 3162395) (lf 1071975467966119948) (lf 3162395) (lf 3162395))) (node (node (lf 3422724115) (lf 126450683002891) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 125351037157416) (lf 11879686289) (lf 11879686289)) (node (lf 122610177917086) (lf 1026937269984608340) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601))) (node (node (lf 119307817394327) (lf 102264782356504) (lf 119307817394327) (lf 119307817394327)) (node (lf 97926681115941660810297348) (lf 1026915279752052780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 8559964864919107715080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85770966892555) (lf 828755800662294560) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 2483134469) (lf 1026915279751708679) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 88521156264080) (lf 981870486713958428) (lf 88521156264080) (lf 88521156264080)) (node (lf 5167947789) (lf 981894682144096328) (lf 5167947789) (lf 5167947789)) (node (lf 974935) (lf 5903624713299868942348) (lf 974935) (lf 974935))) (node (node (lf 6346382602072256233604) (lf 125356808634375) (lf 936857579513495620) (lf 6346382602072256233604)) (node (lf 1342096881098178570) (lf 981879282806915112) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14497259730) (lf 126456320426086) (lf 14497259730) (lf 14497259730)) (node (lf 3309863) (lf 7674566191972782178324) (lf 3309863) (lf 3309863))) (node (node (lf 46732801122323) (lf 1053967666190827620) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 954857684640104492) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007363) (lf 119854821228630) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 7674737329858134196246) (lf 3490139) (lf 3490139))) (node (node (lf 7969822190145161576596) (lf 900822190256619544) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127007486173379) (lf 112162400469044) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 7453205256490795139080) (lf 15638257865) (lf 15638257865)) (node (lf 900803493189845003) (lf 118757993775136) (lf 900803493189845003) (lf 900803493189845003)))) (node (node (node (lf 1122439) (lf 112155286732811) (lf 1044953872215113770) (lf 1122439)) (node (lf 15235113123) (lf 918836589034569756) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1053958873251922004) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 7674521151578461880332) (lf 3326211) (lf 3326211))) (node (node (lf 1302663) (lf 954873077803057159) (lf 972891882009526342) (lf 1302663)) (node (lf 8633913991695749628042) (lf 119858981978152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564262040) (lf 1053952271081717832) (lf 14564262040) (lf 14564262040)) (node (lf 3391797) (lf 999900282278887444) (lf 3391797) (lf 3391797))) (node (node (lf 702645114753925252) (lf 7379400274593406222360) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416630936) (lf 100067101835308) (lf 12416630936) (lf 12416630936)) (node (lf 15369781412) (lf 5460866824533992112136) (lf 15369781412) (lf 15369781412)) (node (lf 3391851) (lf 972865490777276442) (lf 3391851) (lf 3391851))) (node (node (lf 120407194820755) (lf 918817892639277080) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729796874249) (lf 12483231796) (lf 57729796874249) (lf 57729796874249)) (node (lf 876589) (lf 7305658325498614562824) (lf 876589) (lf 876589)) (node (lf 100066028216348) (lf 7674593222366639472676) (lf 100066028216348) (lf 100066028216348))))) (node (node (node (node (lf 155659) (lf 12214140939) (lf 972888581192892452) (lf 155659)) (node (lf 88521223348365) (lf 1053925883742339096) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979607107) (lf 116556286296116) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040927409) (lf 1044936277747367944) (lf 16040927409) (lf 16040927409))) (node (node (lf 7379382255801213173892) (lf 109963377696840) (lf 108863999754308) (lf 7379382255801213173892)) (node (lf 1368103) (lf 8633995046589074866204) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 1053952276450590792) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326223) (lf 891813890684928012) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 1053954470104891403) (lf 1071984269159415912) (lf 11879456909)) (node (lf 11879702699) (lf 109959216431144) (lf 11879702699) (lf 11879702699)) (node (lf 6376087631) (lf 112158239801420) (lf 6376087631) (lf 6376087631)) (node (lf 3260743) (lf 7305604289999667413014) (lf 3260743) (lf 3260743))) (node (node (lf 819742003734659206) (lf 774702702281457688) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1017928978064261315) (lf 8043699245025388494892) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 131407143526599) (lf 7674512142180183867400) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 6493992592248802672672) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335435) (lf 94561490010119) (lf 909828290939273254) (lf 1335435)) (node (lf 2214830097) (lf 7822194192156302082076) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456714) (lf 109963646517320) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 12214952056) (lf 1044946176573243466) (lf 81000834017446539126980612)) (node (lf 57727112241189) (lf 8486529180390187106332) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916739) (lf 125356808634454) (lf 14295916739) (lf 14295916739)) (node (lf 3293467) (lf 972859992816402452) (lf 3293467) (lf 3293467))) (node (node (lf 10403094675) (lf 8053768203) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 1053962166686400552) (lf 3557187603) (lf 3557187603)) (node (lf 193520355377184) (lf 8412697198885266473044) (lf 193520355377184) (lf 193520355377184)) (node (lf 3391829) (lf 101165136642070) (lf 3391829) (lf 3391829))) (node (node (lf 88520954912905) (lf 981868287690702872) (lf 88520954912905) (lf 88520954912905)) (node (lf 47834058006599) (lf 8412697176895033917484) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498665) (lf 7305604282303086018568) (lf 57731273498665) (lf 57731273498665)) (node (lf 12483354635) (lf 7305703374689027883040) (lf 12483354635) (lf 12483354635)))) (node (node (node (lf 9463472261) (lf 1053936880133685292) (lf 1044953871946678310) (lf 9463472261)) (node (lf 2886000675) (lf 85769960456220) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 109963377573960) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7527046286980775231620) (lf 126456320548966) (lf 1071965570347876420) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 94566053412904) (lf 129204361732267) (lf 129204361732267)) (node (lf 14497259668) (lf 8412634141893413404744) (lf 14497259668) (lf 14497259668)) (node (lf 3195179) (lf 6125057704176870785044) (lf 3195179) (lf 3195179))) (node (node (lf 29139004465157) (lf 125353654681700) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 1035922479140732972) (lf 135802102669463) (lf 135802102669463)) (node (lf 8634112179769926238370) (lf 1053968763756265558) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408225) (lf 7674755344256643710998) (lf 3408225) (lf 3408225))) (node (node (lf 1269787) (lf 981886983549435928) (lf 1269787) (lf 1269787)) (node (lf 1035941177416278150) (lf 125356540198964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7449960523) (lf 8560009900915381501960) (lf 7449960523) (lf 7449960523)) (node (lf 981868290710913048) (lf 8191246169420499304480) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 1122313) (lf 9060401204) (lf 909828291610361904) (lf 1122313)) (node (lf 55528088969251) (lf 1026922980091658268) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448519) (lf 128655075131478) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 7305604284502109274124) (lf 3211529) (lf 3211529))) (node (node (lf 1695903) (lf 1026930672914726919) (lf 1044953874094161990) (lf 1695903)) (node (lf 24741897609229) (lf 12214796328) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275530) (lf 981894677983346760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 909808493555908628) (lf 3522869) (lf 3522869))) (node (node (lf 954848892909928580) (lf 8412417942723020161048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550815898) (lf 102266124812332) (lf 12550815898) (lf 12550815898)) (node (lf 61029942616103) (lf 828739306377019400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539307) (lf 8191102050933888303130) (lf 3539307) (lf 3539307))) (node (node (lf 8043492070650799079562) (lf 8633995044390051610648) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128107132035271) (lf 1026930672914726964) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639368545190641708) (lf 8560036922513145774088) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 918820090991050759) (lf 972870989006585892) (lf 918820090991050759) (lf 918820090991050759))))) (node (node (node (node (lf 548883) (lf 112155286634507) (lf 999917875538673700) (lf 548883)) (node (lf 86321998758028) (lf 900805692213231644) (lf 86321998758028) (lf 86321998758028)) (node (lf 113813212455107) (lf 128649974693940) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908945) (lf 936823494653018120) (lf 1908945) (lf 1908945))) (node (node (lf 1138699) (lf 116560447463508) (lf 122058139484228) (lf 1138699)) (node (lf 1324114368224616454) (lf 8486457122796149047324) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 114912724066449) (lf 981896881435787340) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162391) (lf 999900281742016524) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 1026937272333533268) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1026932871938015272) (lf 16040452267) (lf 16040452267)) (node (lf 778319) (lf 981896877006602316) (lf 778319) (lf 778319)) (node (lf 3457353) (lf 7305631311597431685142) (lf 3457353) (lf 3457353))) (node (node (lf 18143619768329) (lf 7527046284777389129752) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 918828890037256236) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 8781316786604770230280) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 8560027928508030550048) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 102266124468235) (lf 1044936279760633894) (lf 1597603)) (node (lf 270353) (lf 8486276978811053899804) (lf 270353) (lf 270353)) (node (lf 44535388921925) (lf 119859251167322) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 999917873659625480) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787525) (lf 112162668904459) (lf 1071971072872398928) (lf 112709673787525)) (node (lf 26940786647049) (lf 1035913684256079900) (lf 26940786647049) (lf 26940786647049)) (node (lf 981901281160872082) (lf 1026940574290968666) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3473693) (lf 7674539170375017906196) (lf 3473693) (lf 3473693))) (node (node (lf 12013723795) (lf 1035947767908483083) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 125352379449384) (lf 12550824099) (lf 12550824099)) (node (lf 6913040483) (lf 8634103163766457532500) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 1044936278686892054) (lf 3359063) (lf 3359063))) (node (node (lf 119307280490633) (lf 83570937200664) (lf 119307280490633) (lf 119307280490633)) (node (lf 56630687948871) (lf 8486529189186280128556) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 8781343808202534502408) (lf 66527500738633) (lf 66527500738633)) (node (lf 9060679691) (lf 909828290536620064) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 11074117765) (lf 12214239243) (lf 101166478819370) (lf 11074117765)) (node (lf 11208532131) (lf 954863187030343708) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1026932877441138764) (lf 1695823) (lf 1695823)) (node (lf 909407) (lf 7453151215494289850380) (lf 909407) (lf 909407))) (node (node (lf 1187979) (lf 128655343804522) (lf 1044949469739221060) (lf 1187979)) (node (lf 102816082649251) (lf 119852807651368) (lf 102816082649251) (lf 102816082649251)) (node (lf 12618104422856248672326) (lf 8043735289215570313288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3391789) (lf 6494001592850987663380) (lf 3391789) (lf 3391789))) (node (node (lf 83418980732527781374738436) (lf 126453166309478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986675685277862) (lf 900819992575541292) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7047258149) (lf 8634103167064992415834) (lf 7047258149) (lf 7047258149)) (node (lf 3539297) (lf 1071975468637208598) (lf 3539297) (lf 3539297))) (node (node (lf 1270064574753816586) (lf 102264782913560) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 57729259987013) (lf 109963645616180) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411765419) (lf 7305649318299359805448) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571944390680) (lf 999917875270238240) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 40134926016521) (lf 125351036878855) (lf 1044936280431722544) (lf 40134926016521)) (node (lf 29139809902597) (lf 7527172387765978988572) (lf 29139809902597) (lf 29139809902597)) (node (lf 14966972619) (lf 119858982223962) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 8781343810401557757964) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 1035937872303685643) (lf 8781695123058330501190) (lf 1140957193)) (node (lf 3288702989) (lf 12482953256) (lf 3288702989) (lf 3288702989)) (node (lf 12765570287405265141786) (lf 8634112164368642523208) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440961) (lf 7453376399873705295892) (lf 3440961) (lf 3440961))) (node (node (lf 10256777027746147745798) (lf 774702701744554008) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 401441) (lf 1053944578929672236) (lf 401441) (lf 401441)) (node (lf 108203214782563847118798918) (lf 972854494452875272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3285391) (lf 8781442897289941483546) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 954875276826345524) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927759) (lf 792708305771692040) (lf 7449927759) (lf 7449927759)) (node (lf 85770967367708) (lf 972874287541518372) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1138821) (lf 119855827861544) (lf 828755801064947750) (lf 1138821)) (node (lf 14966595743) (lf 1035913683047612444) (lf 14966595743) (lf 14966595743)) (node (lf 129206375243971) (lf 1053962166686400564) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857454665904) (lf 1071931485487398920) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 614411) (lf 125356540198919) (lf 936857586492899398) (lf 614411)) (node (lf 127005875364007) (lf 1026906483659030556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 112162669264972) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 7674737324360576057356) (lf 3293463) (lf 3293463))) (node (node (lf 7674638256168252833928) (lf 1053958868151468043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703017) (lf 1026937269984591912) (lf 3288703017) (lf 3288703017)) (node (lf 122610177917086) (lf 8634112166567665778764) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293515) (lf 8560009908611962896406) (lf 3293515) (lf 3293515))) (node (node (lf 101715094462613) (lf 8412490000317058220056) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 8486457131592242069548) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 7305586267904576503816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 7305658338692754096160) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1409359877) (lf 918828891312324652) (lf 118758396428326) (lf 1409359877)) (node (lf 725166411895472272) (lf 102265050791964) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 42336231399437) (lf 12483739768) (lf 42336231399437) (lf 42336231399437)) (node (lf 991351) (lf 8781650052977196253192) (lf 991351) (lf 991351))) (node (node (lf 95118293049477) (lf 12482953227) (lf 1044957171689521246) (lf 95118293049477)) (node (lf 10920940892388331929608) (lf 102266124468264) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 186922681647124) (lf 1035953271103864932) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162407) (lf 6493974571253223391252) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 119855828107354) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 100067101278252) (lf 169328347856932) (lf 169328347856932)) (node (lf 15772459235) (lf 1053958869091172436) (lf 15772459235) (lf 15772459235)) (node (lf 3359067) (lf 936831191234412566) (lf 3359067) (lf 3359067))) (node (node (lf 119309428072601) (lf 1026920780799967256) (lf 119309428072601) (lf 119309428072601)) (node (lf 98531217821735768226848774) (lf 1035922480349102124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 6493974564656153624584) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 100065759780888) (lf 1044936279357980704) (lf 100065759780888) (lf 100065759780888)))) (node (node (node (lf 73735) (lf 12483387444) (lf 1071957877793341482) (lf 73735)) (node (lf 11476983971) (lf 1035927980323160092) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 116560447062100) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 12483231755) (lf 130856380121156) (lf 1695889)) (node (lf 6862972516324592599178) (lf 12483739688) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311307448473) (lf 954873080219074632) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244337) (lf 7305703368091958116372) (lf 3244337) (lf 3244337))) (node (node (lf 86321931657349) (lf 6346382606463792283672) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 981884785868357676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 128108474425509) (lf 8634112179761805312100) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424615) (lf 720660607338283034) (lf 3424615) (lf 3424615))) (node (node (lf 102814874558611) (lf 8412616101106624823320) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259986953) (lf 119859250413620) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857655943338) (lf 8560027915313891016712) (lf 130857655943338) (lf 130857655943338)) (node (lf 774704906874748956) (lf 8781650066171335786528) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 79791760605864921497911300) (lf 126450682724363) (lf 7453376415266868084784) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 8486403079600620503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 126456051990630) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 109960491892808) (lf 8781650089261079969866) (lf 2214731785)) (node (lf 97318390292621) (lf 12483231784) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410684874907) (lf 8043735291414593568844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457347) (lf 8560181044298291658772) (lf 3457347) (lf 3457347))) (node (node (lf 87421443301523) (lf 918817891967893528) (lf 87421443301523) (lf 87421443301523)) (node (lf 5033730115) (lf 900814489246040108) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 5682263782215928414216) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391859) (lf 891797393312874522) (lf 3391859) (lf 3391859))) (node (node (lf 18143888187405) (lf 981868287690981400) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107668906121) (lf 1035940071326974004) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 972874285662470152) (lf 16040943791) (lf 16040943791)) (node (lf 1035913685262712860) (lf 936849888569327652) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 155653) (lf 85770967646236) (lf 7674737337554715590692) (lf 155653)) (node (lf 88521223397525) (lf 8486529178191163850776) (lf 88521223397525) (lf 88521223397525)) (node (lf 1044953874766045320) (lf 1026937269984591924) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1076488969238724782) (lf 936849886690279432) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 110511187370117) (lf 8053489675) (lf 999917876343980080) (lf 110511187370117)) (node (lf 125355399856260) (lf 8043699236229295472668) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436448785) (lf 981894682412531784) (lf 5436448785) (lf 5436448785)) (node (lf 3244303) (lf 8560054939110678544396) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 1026932874555457612) (lf 8781695128555888640080) (lf 5436219409)) (node (lf 96768634470540) (lf 1026930672914726952) (lf 96768634470540) (lf 96768634470540)) (node (lf 999919527894007962) (lf 1026932871938097228) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162439) (lf 1044953870738718740) (lf 3162439) (lf 3162439))) (node (node (lf 711652314142883974) (lf 1035911484024356888) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15235342531) (lf 900814491527741484) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 828743704423596040) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424633) (lf 1044953871141371930) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335431) (lf 128652189450280) (lf 8560081975002093977638) (lf 1335431)) (node (lf 1318945) (lf 837764099160244252) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 1053968763756265524) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 8560181037701221892104) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 128655075401834) (lf 936859785516154954) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8486484144393913319452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 1053958873520357460) (lf 5839151123) (lf 5839151123)) (node (lf 3195163) (lf 5903633724897170210836) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 126453166162006) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 126450683002920) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376005665) (lf 1035944469373567060) (lf 6376005665) (lf 6376005665)) (node (lf 3244369) (lf 8191102048734865047574) (lf 3244369) (lf 3244369))) (node (node (lf 101715094462601) (lf 900803493190074392) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115943860034904068) (lf 1035922479141011500) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 5903651732698609958920) (lf 1908841) (lf 1908841)) (node (lf 9060024331) (lf 972870988738150432) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 972891879862042662) (lf 4630618117)) (node (lf 1335331) (lf 1026906483658752028) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 1026930678417883208) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 7526974222789667537028) (lf 125356808921188) (lf 118760543928388) (lf 7526974222789667537028)) (node (lf 10994736873683535806474) (lf 1026915279751708712) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 118761551708308) (lf 128655343681642) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326247) (lf 972865490374623252) (lf 3326247) (lf 3326247))) (node (node (lf 29139004497941) (lf 125352379449351) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 94563771777068) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007331) (lf 1035953265466703958) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 972886381230080022) (lf 3539291) (lf 3539291))) (node (node (lf 7969822186296669536392) (lf 918836588766134296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 927851487757353094) (lf 116560447045684) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 7674566185375712411656) (lf 15638241481) (lf 15638241481)) (node (lf 918817896196046872) (lf 1044923081460056096) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 1237127) (lf 116557292929076) (lf 1071975469979385898) (lf 1237127)) (node (lf 8338730055520019054755) (lf 954865386053599260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 116560447340628) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 1433735) (lf 954873081225707592) (lf 8191291226307494019142) (lf 1433735)) (node (lf 1417261) (lf 125356540198952) (lf 1417261) (lf 1417261)) (node (lf 119311240331416) (lf 109959216545864) (lf 119311240331416) (lf 119311240331416)) (node (lf 3424565) (lf 1044936278552674324) (lf 3424565) (lf 3424565))) (node (node (lf 7822122132367603810436) (lf 7526974227183351070744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515672) (lf 900822191598796844) (lf 1515672) (lf 1515672)) (node (lf 15571132580) (lf 5682227753418909384712) (lf 15571132580) (lf 15571132580)) (node (lf 3441003) (lf 828753601236353050) (lf 3441003) (lf 3441003))) (node (node (lf 120409073901723) (lf 8043699234030272217112) (lf 120409073901723) (lf 120409073901723)) (node (lf 12101532530700077023300) (lf 918844280247222324) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827469) (lf 7674593206973476683784) (lf 827469) (lf 827469)) (node (lf 102265051471900) (lf 972868789983297572) (lf 102265051471900) (lf 102265051471900))))) (node (node (node (node (lf 286731) (lf 12482576395) (lf 972891879727824932) (lf 286731)) (node (lf 720662262378037388) (lf 774704900767809564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99739700883462732043010058) (lf 119852807929908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958097) (lf 1071957875511640072) (lf 1958097) (lf 1958097))) (node (node (lf 900799099506311300) (lf 112162400468999) (lf 111063023042628) (lf 900799099506311300)) (node (lf 56627600613411) (lf 918820093944234012) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448525) (lf 109963646009416) (lf 14027448525) (lf 14027448525)) (node (lf 3178773) (lf 909828289194442764) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 1053954472319729740) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 954875276826345512) (lf 11879702695) (lf 11879702695)) (node (lf 778331) (lf 8412697194487219961932) (lf 778331) (lf 778331)) (node (lf 3293511) (lf 7453178242589612261398) (lf 3293511) (lf 3293511))) (node (node (lf 1253401) (lf 819749700382326808) (lf 1253401) (lf 1253401)) (node (lf 46734143692867) (lf 8412634126500250615852) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526567) (lf 972858892499451912) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 828752502127362080) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597579) (lf 94567060111404) (lf 936849888703545382) (lf 1597579)) (node (lf 270365) (lf 774704903586414620) (lf 270365) (lf 270365)) (node (lf 8634058123378647646346) (lf 112162669772876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 972891877848776712) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 109963646132296) (lf 118761215950928) (lf 81000834017453136196747268)) (node (lf 26940786663433) (lf 8634103132980131954716) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 126456320278614) (lf 14295916691) (lf 14295916691)) (node (lf 3375389) (lf 828747003763834900) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 119854821228584) (lf 12550856883) (lf 12550856883)) (node (lf 193520355377184) (lf 8634058127770183745620) (lf 193520355377184) (lf 193520355377184)) (node (lf 3424597) (lf 891813891356016662) (lf 3424597) (lf 3424597))) (node (node (lf 101715631349909) (lf 1026904284635496472) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630151028807) (lf 8486484153190006341676) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 7453178234893030866952) (lf 66527500755017) (lf 66527500755017)) (node (lf 116557292929035) (lf 972874287273082912) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 10000343173) (lf 94566053412875) (lf 1071975469710950438) (lf 10000343173)) (node (lf 3422871587) (lf 102266796474396) (lf 3422871587) (lf 3422871587)) (node (lf 114362968260748) (lf 954875283403079756) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161192) (lf 828743704692031500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647185) (lf 126456320278539) (lf 118760812396612) (lf 647185)) (node (lf 102815948431523) (lf 12214239272) (lf 102815948431523) (lf 102815948431523)) (node (lf 47834326425623) (lf 8633995070778330677320) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))) (node (node (lf 46732801187861) (lf 1053968763756265483) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1053936877918650412) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 126451891093590) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 972891878788300822) (lf 3440993) (lf 3440993))) (node (node (lf 1270030489893355530) (lf 1026922979823222808) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1035941177349128326) (lf 126456051843124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 6125057697579801018376) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035911486239457304) (lf 8560181050895361425440) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 22541666164741) (lf 5771788299) (lf 936849889374634032) (lf 22541666164741)) (node (lf 55528894275619) (lf 1035930179346415644) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966989007) (lf 12214796374) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 7453178237092054122508) (lf 3227913) (lf 3227913))) (node (node (lf 1695919) (lf 1026930672914726923) (lf 1071975471858434118) (lf 1695919)) (node (lf 3020251173) (lf 109963645616168) (lf 3020251173) (lf 3020251173)) (node (lf 1558297154224275482) (lf 8486529204579442917448) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 936830091722784788) (lf 3350935) (lf 3350935))) (node (node (lf 954848893111279748) (lf 8486204919017992585240) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550750362) (lf 981886984891613228) (lf 12550750362) (lf 12550750362)) (node (lf 57731273252903) (lf 630578719186059272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309933) (lf 828759098794573850) (lf 3309933) (lf 3309933))) (node (node (lf 8043618172539944263818) (lf 918817894920978456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 114912455614601) (lf 1035937872303685684) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 6494019600652427411464) (lf 1957999) (lf 1957999)) (node (lf 918820090991050763) (lf 828759099465662500) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 548899) (lf 112159514787880) (lf 1044953871812460580) (lf 548899)) (node (lf 87971467526284) (lf 918820090991149084) (lf 87971467526284) (lf 87971467526284)) (node (lf 120410416455883) (lf 8053768244) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908913) (lf 118756383162376) (lf 1908913) (lf 1908913))) (node (node (lf 106507) (lf 12214919254) (lf 127555697705028) (lf 106507)) (node (lf 1324114368157466630) (lf 8634031075386093895708) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027432081) (lf 1026932877709574220) (lf 14027432081) (lf 14027432081)) (node (lf 3211543) (lf 1044936278015803404) (lf 3211543) (lf 3211543))) (node (node (lf 11879587985) (lf 1026937269984591883) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1035940071326973992) (lf 16040452263) (lf 16040452263)) (node (lf 6376087639) (lf 8486529206778466173004) (lf 6376087639) (lf 6376087639)) (node (lf 3162443) (lf 7674566193072293806102) (lf 3162443) (lf 3162443))) (node (node (lf 18143619751945) (lf 7822194189957278826520) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 954857684774584364) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 5903633718300100444168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 6494001599448057430048) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7158066364012550996100) (lf 102266125246508) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 88521357631641) (lf 8633850931400998748188) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436448843) (lf 125356809306212) (lf 5436448843) (lf 5436448843)) (node (lf 1728691) (lf 1044953869933412360) (lf 1728691) (lf 1728691))) (node (node (lf 95118293082253) (lf 112162669420620) (lf 122060287705182) (lf 95118293082253)) (node (lf 57727649128485) (lf 1053928082765594652) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 1035947773545726042) (lf 1744981) (lf 1744981)) (node (lf 3490077) (lf 972862191839690772) (lf 3490077) (lf 3490077))) (node (node (lf 14161207443) (lf 1053962168632688730) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1053968763756265512) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 1026937271326900308) (lf 7181492323) (lf 7181492323)) (node (lf 3408215) (lf 1071957876451164182) (lf 3408215) (lf 3408215))) (node (node (lf 119309428007061) (lf 102266796441624) (lf 119309428007061) (lf 119309428007061)) (node (lf 98530627489893313900199942) (lf 8634103141776224976940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 6051252706886319079432) (lf 66527500738601) (lf 66527500738601)) (node (lf 702645113813434392) (lf 936849888300892192) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 11074183301) (lf 12482674695) (lf 118759605223466) (lf 11074183301)) (node (lf 11476967587) (lf 100066027814940) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 1035940076695896140) (lf 5436465227) (lf 5436465227)) (node (lf 210014640652382) (lf 7674512144379207122956) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1187975) (lf 128655343566859) (lf 1071971067906097220) (lf 1187975)) (node (lf 129204361715875) (lf 126450682724392) (lf 129204361715875) (lf 129204361715875)) (node (lf 12618104422856248672278) (lf 8412670170690432434248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))) (node (node (lf 86321931657363) (lf 128651921129578) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685277846) (lf 918834391085056044) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 57731139018789) (lf 1026940569861783642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 8560289131788860375062) (lf 3391845) (lf 3391845))) (node (node (lf 87421711769747) (lf 7527172385566955733016) (lf 87421711769747) (lf 87421711769747)) (node (lf 40136939708425) (lf 112162668904500) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 7674584199774221926408) (lf 129207851638955) (lf 129207851638955)) (node (lf 83572212826136) (lf 1044953871544025120) (lf 83572212826136) (lf 83572212826136)))) (node (node (node (lf 40134926082057) (lf 125353386082356) (lf 936845484885573680) (lf 40134926082057)) (node (lf 55528894308389) (lf 900805693153017884) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 1035953270835429476) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 828750301761896460) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 1053952271081603079) (lf 999917878088810570) (lf 2214731789)) (node (lf 3020201997) (lf 125356808634408) (lf 3020201997) (lf 3020201997)) (node (lf 122610245066955) (lf 1035937873511891016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506497) (lf 7674737328758622568468) (lf 3506497) (lf 3506497))) (node (node (lf 10256777027746147745798) (lf 83566373699608) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 21475229728) (lf 102266125090860) (lf 21475229728) (lf 21475229728)) (node (lf 108203214782563847118798886) (lf 8559919828922833928200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309935) (lf 118759605092378) (lf 3309935) (lf 3309935))) (node (node (lf 18143888236565) (lf 8486457120597125791768) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107668971721) (lf 112155958018100) (lf 128107668971721) (lf 128107668971721)) (node (lf 1648378493627318350) (lf 7305703361494888349704) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 981870486713761803) (lf 8191147092427720228900) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204357) (lf 119852807553035) (lf 828759099599880230) (lf 1204357)) (node (lf 10671579287) (lf 1053928081825529884) (lf 10671579287) (lf 10671579287)) (node (lf 129207314784459) (lf 119854821228596) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 125356540198923) (lf 118760544862278) (lf 1155211)) (node (lf 819750800901554310) (lf 1035913683047989276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 116560715497556) (lf 5839167571) (lf 5839167571)) (node (lf 3326231) (lf 8560181039900245147660) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 116557293224020) (lf 1204243) (lf 1204243)) (node (lf 3288670225) (lf 1035944469373550632) (lf 3288670225) (lf 3288670225)) (node (lf 14967062686) (lf 1035940072535146572) (lf 14967062686) (lf 14967062686)) (node (lf 3342667) (lf 8781370837496880168982) (lf 3342667) (lf 3342667))) (node (node (lf 119307280507029) (lf 8633850929201975492632) (lf 119307280507029) (lf 119307280507029)) (node (lf 55531042021381) (lf 8634031084182186917932) (lf 55531042021381) (lf 55531042021381)) (node (lf 8781695141208057757862) (lf 7674521149379438624776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473791) (lf 972868789714862112) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 1044926379994939430) (lf 2483101701)) (node (lf 88521290514584) (lf 900805692213329948) (lf 88521290514584) (lf 88521290514584)) (node (lf 5436448837) (lf 918844287360794696) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 8781695088973470040072) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 119859250782298) (lf 1071978769453793374) (lf 112710479093893)) (node (lf 10920940892388331913224) (lf 900814488306286632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1531270608053633044) (lf 1053967669613379684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211559) (lf 828750302298767380) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 119854821228555) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 102266124533804) (lf 169328347856916) (lf 169328347856916)) (node (lf 15369789635) (lf 1026940568519524438) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 118757322686486) (lf 3391835) (lf 3391835))) (node (node (lf 119309428007049) (lf 1035927980054724632) (lf 119309428007049) (lf 119309428007049)) (node (lf 98531217821735768159698950) (lf 1053936878858616876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757233557544) (lf 828750301493461000) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 102264783036440) (lf 1071957877122252832) (lf 102264783036440) (lf 102264783036440)))) (node (node (node (lf 188423) (lf 109955995041799) (lf 7674737340853250474026) (lf 188423)) (node (lf 12013854883) (lf 1053942378832674844) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 981901279213862996) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 8781316788803793485836) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 12483387512) (lf 1071978764487606340) (lf 1302667)) (node (lf 8633859947400709554314) (lf 109963377180712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564360392) (lf 981894675970048072) (lf 14564360392) (lf 14564360392)) (node (lf 3309873) (lf 891813891221798932) (lf 3309873) (lf 3309873))) (node (node (lf 117108525703317) (lf 702645108243398680) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515702) (lf 1026920782142144556) (lf 1515702) (lf 1515702)) (node (lf 15571132642) (lf 1035953266674679908) (lf 15571132642) (lf 15571132642)) (node (lf 3457383) (lf 7305631313796454940698) (lf 3457383) (lf 3457383))) (node (node (lf 120407060603027) (lf 8633977029991542095896) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874309) (lf 125356808634420) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207784521898) (lf 6494001586253917896712) (lf 129207784521898) (lf 129207784521898)) (node (lf 774704900767711243) (lf 6494001601647080685604) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 79791760605869319544422404) (lf 128649974415367) (lf 7674737344151785357360) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 8633977032190565351452) (lf 125905692565637) (lf 125905692565637)) (node (lf 8781650092566125297862) (lf 128655075246186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293453) (lf 972865489837752332) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 954875280248963148) (lf 999917878491463760) (lf 3288473609)) (node (lf 95119232770189) (lf 918844280247222312) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060489244874) (lf 8412670172889455689804) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178821) (lf 8781541973183208931348) (lf 3178821) (lf 3178821))) (node (node (lf 100615582834835) (lf 954846689523728408) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033746499) (lf 8043681230626878980140) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 5903624711100845686792) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424627) (lf 8191246166121964421146) (lf 3424627) (lf 3424627))) (node (node (lf 1279039888305635348) (lf 1026904284635775000) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1044953874766045382) (lf 1053954470104891444) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040911055) (lf 8191147077034557440008) (lf 16040911055) (lf 16040911055)) (node (lf 1035913683047514123) (lf 118759605174308) (lf 1035913683047514123) (lf 1035913683047514123)))))) (node (node (node (node (node (lf 286725) (lf 85769960259595) (lf 972886382169604132) (lf 286725)) (node (lf 88521223397517) (lf 1026904285978066968) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663051) (lf 1035944469373550644) (lf 1663051) (lf 1663051)) (node (lf 1958121) (lf 118759604944904) (lf 1958121) (lf 1958121))) (node (node (lf 110511187435657) (lf 12483739783) (lf 1044953872617766960) (lf 110511187435657)) (node (lf 1026915284114751620) (lf 8412634117704157593628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416017) (lf 1026930678686318664) (lf 5436416017) (lf 5436416017)) (node (lf 3260687) (lf 972874285930905612) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 1044957173837004894) (lf 9731940489)) (node (lf 95119165653132) (lf 1035937872303685672) (lf 95119165653132) (lf 95119165653132)) (node (lf 1826911) (lf 1035940071327055948) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 8560289130689348747284) (lf 3211591) (lf 3211591))) (node (node (lf 819738705199775878) (lf 1053925882802274328) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161633475) (lf 7822338316140471222316) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 666607516205088776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3449251) (lf 8781650062872800903194) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 9060679720) (lf 101166210383910) (lf 1597575)) (node (lf 2214830105) (lf 7379472334386467536924) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 126451891093556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7674755336560062316552) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 12214919288) (lf 118760813297738) (lf 80999653353768227677749252)) (node (lf 26940786663461) (lf 8634058096983858167836) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107586579) (lf 116560715776084) (lf 6107586579) (lf 6107586579)) (node (lf 3244315) (lf 828744804740546580) (lf 3244315) (lf 3244315))) (node (node (lf 5570224147) (lf 128651921014870) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 8053768232) (lf 1466419) (lf 1466419)) (node (lf 23623090256) (lf 1053958868151484500) (lf 23623090256) (lf 23623090256)) (node (lf 3342673) (lf 8191120063133374562326) (lf 3342673) (lf 3342673))) (node (node (lf 119307280507017) (lf 918817891967991832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 1053936877918928940) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 6125012661583527231496) (lf 66527500755045) (lf 66527500755045)) (node (lf 9060122635) (lf 828759099197227040) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 4630683653) (lf 1035922479140667403) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 2617548835) (lf 1035913683047710748) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1035937877672640584) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046280383705464964) (lf 125356808634379) (lf 999907975236206660) (lf 7527046280383705464964)) (node (lf 1342130965958639626) (lf 1035922479140667432) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 118761551708308) (lf 7822338331533634011208) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457321) (lf 8191075026037589147668) (lf 3457321) (lf 3457321))) (node (node (lf 46731190542357) (lf 125353386246244) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 981879282806980652) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442819) (lf 1053967664244621398) (lf 15772442819) (lf 15772442819)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 954865385785163800) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8486430125394151096454) (lf 12214517812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 972865489569316872) (lf 128108541542600) (lf 128108541542600)) (node (lf 954846692946640920) (lf 7674737335355692335136) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1368199) (lf 116553870114827) (lf 101166881472560) (lf 1368199)) (node (lf 1351717) (lf 102265051070492) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 125356540198998) (lf 7449862223) (lf 7449862223)) (node (lf 3514795) (lf 828747003226963980) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 109960223178824) (lf 8560226107782356140102) (lf 1695879)) (node (lf 26941055131685) (lf 126456051843112) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 8412697192288196706376) (lf 1794139) (lf 1794139)) (node (lf 3473717) (lf 1071957876316946452) (lf 3473717) (lf 3473717))) (node (node (lf 954848893111279762) (lf 7822122132363240767512) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102816351084699) (lf 918836590108311596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 5903588682303826657288) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 747682205102555162) (lf 3457387) (lf 3457387))) (node (node (lf 120409073868947) (lf 8412634115505134338072) (lf 120409073868947) (lf 120409073868947)) (node (lf 12101532530700077023240) (lf 109956934729780) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 827437) (lf 972868788104249352) (lf 827437) (lf 827437)) (node (lf 102265050595339) (lf 8191102056431446442020) (lf 102265050595339) (lf 102265050595339))))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 8191291207615796346916) (lf 548875)) (node (lf 87971467575444) (lf 100066027438108) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291179273090748661770) (lf 125351037157428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958065) (lf 891787497708224520) (lf 1958065) (lf 1958065))) (node (node (lf 900803497552822404) (lf 112162400469003) (lf 114361557975108) (lf 900803497552822404)) (node (lf 1324080283297005574) (lf 8043735265026314502172) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14027448521) (lf 954875283671515212) (lf 14027448521) (lf 14027448521)) (node (lf 3195157) (lf 936849886958714892) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 112158239719435) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 112155958018088) (lf 16040468655) (lf 16040468655)) (node (lf 6376054863) (lf 8486484170782192386124) (lf 6376054863) (lf 6376054863)) (node (lf 3342663) (lf 8781343815899115896854) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768341) (lf 837764098891808792) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530236715075) (lf 8486421102795223040044) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 8191020976244990836744) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 972867690203217952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 94561490010123) (lf 118759605190694) (lf 1335443)) (node (lf 2214797329) (lf 8043555121041219354652) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 116560716283988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 8191291192222633558024) (lf 2023603) (lf 2023603))) (node (node (lf 86321394720901) (lf 112162668904455) (lf 999913478834339920) (lf 86321394720901)) (node (lf 57727649128487) (lf 1026906485001322524) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569923) (lf 128655343566934) (lf 14698569923) (lf 14698569923)) (node (lf 3391773) (lf 693635711039127572) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1026940571136852058) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1035953265466703912) (lf 12282388643) (lf 12282388643)) (node (lf 23622975520) (lf 981901275053113428) (lf 23622975520) (lf 23622975520)) (node (lf 3490133) (lf 118759605059606) (lf 3490133) (lf 3490133))) (node (node (lf 119307817394325) (lf 1035911484024455192) (lf 119307817394325) (lf 119307817394325)) (node (lf 56630687899719) (lf 8634058105779951190060) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500754985) (lf 7674539163777948139528) (lf 66527500754985) (lf 66527500754985)) (node (lf 9060401163) (lf 101165807730720) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 11074084997) (lf 94567329103916) (lf 8560289140584953397286) (lf 11074084997)) (node (lf 6644097059) (lf 900819991501799452) (lf 6644097059) (lf 6644097059)) (node (lf 13758972044) (lf 112162400550988) (lf 13758972044) (lf 13758972044)) (node (lf 25233924214) (lf 666609715228344332) (lf 25233924214) (lf 25233924214))) (node (node (lf 647179) (lf 126456320581734) (lf 118761215098948) (lf 647179)) (node (lf 129204227498147) (lf 12482674728) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 918844283200045128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260715) (lf 828752501322055700) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122309) (lf 126452897874022) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968320663) (lf 94566053478444) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806309) (lf 128650914381910) (lf 6778806309) (lf 6778806309)) (node (lf 3490145) (lf 999917874599149590) (lf 3490145) (lf 3490145))) (node (node (lf 1270064574820999178) (lf 1035930179077980184) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1646665) (lf 128655075131444) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 6493992579054663139336) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1035911484024225803) (lf 972891879459389472) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 40134925950981) (lf 119855827861556) (lf 118759605272624) (lf 40134925950981)) (node (lf 29140078370853) (lf 1053944577855930396) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040730831) (lf 1026940574022533210) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 7674539165976971395084) (lf 3260681) (lf 3260681))) (node (node (lf 7600842271574581133446) (lf 1026930675532202056) (lf 8560289158177139441734) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 112162668904488) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558297154224209946) (lf 8634103157169387765832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375425) (lf 118757188468756) (lf 3375425) (lf 3375425))) (node (node (lf 1237015) (lf 8633778871607937433624) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1026922981165400108) (lf 102816283967642) (lf 102816283967642)) (node (lf 56631493189671) (lf 7305541231908302716936) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162479) (lf 7305703371390492999706) (lf 3162479) (lf 3162479))) (node (node (lf 8043618171440365453450) (lf 954846689658306584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906183) (lf 1053952271081603124) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960551) (lf 7305676339897124077576) (lf 7449960551) (lf 7449960551)) (node (lf 954848891969896476) (lf 7305703376888051138596) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116553870016523) (lf 1071975469576732708) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 954848888546983964) (lf 10805829787) (lf 10805829787)) (node (lf 129206509478091) (lf 1026940568519524404) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638077617) (lf 999873890375729160) (lf 15638077617) (lf 15638077617))) (node (node (lf 221195) (lf 12214517771) (lf 130854232637508) (lf 221195)) (node (lf 100617059360931) (lf 954848890963263516) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399313) (lf 1035940076964331596) (lf 14027399313) (lf 14027399313)) (node (lf 3227927) (lf 891789696731480076) (lf 3227927) (lf 3227927))) (node (node (lf 14027071633) (lf 1035944469373550603) (lf 14027071633) (lf 14027071633)) (node (lf 1071953480082866342) (lf 1053954470104891432) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6376054863) (lf 8634103159368411021388) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 972865490508840982) (lf 3195211) (lf 3195211))) (node (node (lf 1261025489527668744) (lf 774702704563159064) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 55531042054213) (lf 8043735273822407524396) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 828744803935240200) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 900814488306286599) (lf 891803990382641190) (lf 1089541)) (node (lf 88521223381137) (lf 774704905868115996) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535388921869) (lf 126456320933990) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 1071975467697684488) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 112710479126669) (lf 116560715481099) (lf 127557845844072) (lf 112710479126669)) (node (lf 57727112224777) (lf 94561490010152) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734814781461) (lf 1053962172055240794) (lf 46734814781461) (lf 46734814781461)) (node (lf 3522845) (lf 6051252713483388846100) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 1053962166686400523) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 126451891093544) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6913024067) (lf 8634112170965712289876) (lf 6913024067) (lf 6913024067)) (node (lf 3424599) (lf 891795194289618966) (lf 3424599) (lf 3424599))) (node (node (lf 101715631349897) (lf 900819991233363992) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217785703672605851654) (lf 1026915281094344748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 6125039683181291503624) (lf 57731139051561) (lf 57731139051561)) (node (lf 83571943735320) (lf 118759605141536) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 738671712145571973) (lf 12483354676) (lf 999900283755282474) (lf 738671712145571973)) (node (lf 12013838499) (lf 981884784794615836) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1053954475205410892) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 972858892767887372) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 128655343837290) (lf 122060286967876) (lf 1302673)) (node (lf 129205167055019) (lf 128649974415400) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104419007622332438) (lf 8486457146985404858440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178801) (lf 7305658332095684329492) (lf 3178801) (lf 3178801))) (node (node (lf 117108257235091) (lf 128650914381835) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 954863188104085548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778560549) (lf 1035947769116541018) (lf 6778560549) (lf 6778560549)) (node (lf 3359079) (lf 6125039693076896153626) (lf 3359079) (lf 3359079))) (node (node (lf 102815008792731) (lf 7822320290746845429784) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729796874311) (lf 116560715481140) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139978) (lf 972867688592605192) (lf 130857656139978) (lf 130857656139978)) (node (lf 85764591550471) (lf 1071975469308297248) (lf 85764591550471) (lf 85764591550471)))) (node (node (node (lf 79790579942186610048679940) (lf 125351036878859) (lf 118759067516976) (lf 79790579942186610048679940)) (node (lf 55528894341157) (lf 8043681221830785957916) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 1053967669344944228) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 720652910756888588) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 1053952273028038728) (lf 1044953874362597450) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 126456320278568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122610245066907) (lf 1053952272021405768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522881) (lf 972886381095862292) (lf 3522881) (lf 3522881))) (node (node (lf 1252047977019793414) (lf 102264782258200) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1597507) (lf 7527172396562072010796) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 8781280757807751200776) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 8634031073187070640152) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013001) (lf 981896874993221684) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943847) (lf 7453277314084833198088) (lf 16040943847) (lf 16040943847)) (node (lf 1026906486007955484) (lf 8560081973902582349860) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1335429) (lf 125353386082344) (lf 7305703377987562766374) (lf 1335429)) (node (lf 14966579355) (lf 85769960357916) (lf 14966579355) (lf 14966579355)) (node (lf 120410416439491) (lf 1035953265466703924) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 7674737322161552801800) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 125356540518500) (lf 999907981276201030) (lf 1269899)) (node (lf 1035923583015338118) (lf 1053928081825906716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 981901279482298452) (lf 6107603027) (lf 6107603027)) (node (lf 3424537) (lf 999917873928060940) (lf 3424537) (lf 3424537))) (node (node (lf 1543675923) (lf 119855827861590) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227708629008) (lf 1053958868151468072) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610177917086) (lf 1053954471044661324) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391821) (lf 828752501456273430) (lf 3391821) (lf 3391821))) (node (node (lf 88520954929289) (lf 774702706844860440) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926090784102505085681668) (lf 954857687056285740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 972859992011096072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506559) (lf 8191102054232423186464) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630585349) (lf 981879285827190828) (lf 7674737338654227218470) (lf 4630585349)) (node (lf 88521290514576) (lf 918820090991247388) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535388872717) (lf 954873084379824200) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552835717) (lf 119859250413579) (lf 1071984267011932264) (lf 112711552835717)) (node (lf 1400875) (lf 918828887084204072) (lf 1400875) (lf 1400875)) (node (lf 186922681532436) (lf 125356808798308) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227943) (lf 720657308803399700) (lf 3227943) (lf 3227943))) (node (node (lf 29139004465171) (lf 119856096542810) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387137825643986964) (lf 900814488306352172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15369789603) (lf 1035947767908483158) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 999881586957123606) (lf 3440987) (lf 3440987))) (node (node (lf 6789122479188201341064) (lf 1053942378564239384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127007083520195) (lf 12483739700) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257893) (lf 720650711733633032) (lf 15638257893) (lf 15638257893)) (node (lf 900803493189844999) (lf 891800691847757856) (lf 900803493189844999) (lf 900803493189844999)))) (node (node (node (lf 319495) (lf 109960223064116) (lf 972888581595545642) (lf 319495)) (node (lf 15235080355) (lf 100066028093468) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1026937275487649876) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 675616914483101708) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 918844284206678088) (lf 8560199086184591867974) (lf 1433739)) (node (lf 8633913991695816810634) (lf 112162400469032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564360344) (lf 1026930672914841672) (lf 14564360344) (lf 14564360344)) (node (lf 3326257) (lf 936849887495585812) (lf 3326257) (lf 3326257))) (node (node (lf 117108257235077) (lf 819740904289173528) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416630936) (lf 1035927981396901932) (lf 12416630936) (lf 12416630936)) (node (lf 127558718603428) (lf 1053967665184194660) (lf 127558718603428) (lf 127558718603428)) (node (lf 3309929) (lf 7453205266386399789082) (lf 3309929) (lf 3309929))) (node (node (lf 120409073885339) (lf 900803496411463704) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120437257) (lf 126456320278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 828753600028393480) (lf 876645) (lf 876645)) (node (lf 85770967089180) (lf 828753601907441700) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 79791760605869320014209030) (lf 128651921014836) (lf 972886382974910512) (lf 79791760605869320014209030)) (node (lf 94569074278532) (lf 900805695434719260) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 918844287629230152) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 972867688861040652) (lf 3326221) (lf 3326221))) (node (node (lf 5435957257) (lf 954875276826345483) (lf 1044953874765250640) (lf 5435957257)) (node (lf 97318390243469) (lf 954873077803057192) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060489244826) (lf 8486457149184428113996) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195205) (lf 7674755343157132083220) (lf 3195205) (lf 3195205))) (node (node (lf 100615985504407) (lf 83568655400984) (lf 100615985504407) (lf 100615985504407)) (node (lf 97322144410151951708749891) (lf 8412616112101741101100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805726957799) (lf 6051198663690790535176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3252619) (lf 8781541976481743814682) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635340) (lf 83570937479192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 972891882211819656) (lf 112158239719476) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911023) (lf 8560081958509419560968) (lf 16040911023) (lf 16040911023)) (node (lf 1053928081825431559) (lf 999900283352629284) (lf 1053928081825431559) (lf 1053928081825431559)))))) (node (node (node (node (node (lf 548869) (lf 3489988619) (lf 8560181053094384680996) (lf 548869)) (node (lf 86322065875085) (lf 1035911485232824344) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 1053958868151468084) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040927441) (lf 999900281473581064) (lf 16040927441) (lf 16040927441))) (node (node (lf 684626317392527492) (lf 12483739659) (lf 1071975470382039088) (lf 684626317392527492)) (node (lf 125355869642884) (lf 8486421093999130017820) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396576851988690042896) (lf 1035937877941076040) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 101164465553420) (lf 3293455) (lf 3293455))) (node (node (lf 10805715085) (lf 1053954470104891399) (lf 1071978771601277022) (lf 10805715085)) (node (lf 96768634421388) (lf 1053952271081603112) (lf 96768634421388) (lf 96768634421388)) (node (lf 6376087639) (lf 1053954470104973388) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 6125012669280108625942) (lf 3227975) (lf 3227975))) (node (node (lf 819742003801809030) (lf 83570937102360) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15235375299) (lf 918828887755554860) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 7305577260705321746440) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473785) (lf 6125057710773940551712) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 8053391371) (lf 891813892429758502) (lf 1204363)) (node (lf 2214830105) (lf 7527046286976412385308) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 128650914381876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1666396739890462770) (lf 8560199052099731406856) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000833945388945089052676) (lf 12214796299) (lf 999910180299456586) (lf 81000833945388945089052676)) (node (lf 22542605918217) (lf 981870488727535644) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 119859250413654) (lf 14698586323) (lf 14698586323)) (node (lf 3277083) (lf 7305586274501646270484) (lf 3277083) (lf 3277083))) (node (node (lf 10134659219) (lf 9060679766) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 1026940568519524392) (lf 3557187619) (lf 3557187619)) (node (lf 23623090208) (lf 116556286312532) (lf 23623090208) (lf 23623090208)) (node (lf 3375445) (lf 8191147084731138834454) (lf 3375445) (lf 3375445))) (node (node (lf 119309428007063) (lf 83568655499288) (lf 119309428007063) (lf 119309428007063)) (node (lf 47833655337027) (lf 94566053756972) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273498697) (lf 828747002958528520) (lf 57731273498697) (lf 57731273498697)) (node (lf 12214919179) (lf 792721499911225376) (lf 12214919179) (lf 12214919179)))) (node (node (node (lf 4630814725) (lf 1035922481624170540) (lf 999917875672891430) (lf 4630814725)) (node (lf 2885984291) (lf 1053928081825628188) (lf 2885984291) (lf 2885984291)) (node (lf 13960323274) (lf 1053952276182155336) (lf 13960323274) (lf 13960323274)) (node (lf 16577773750) (lf 6272559594774731063308) (lf 16577773750) (lf 16577773750))) (node (node (lf 7527046286980976582794) (lf 125356808953956) (lf 1044943972181000260) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 1053936877918584872) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295908500) (lf 918844280918343752) (lf 14295908500) (lf 14295908500)) (node (lf 3162411) (lf 8560009907512451268628) (lf 3162411) (lf 3162411))) (node (node (lf 46732801155093) (lf 125352379449355) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 1026915279751774252) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442787) (lf 125352379449430) (lf 15772442787) (lf 15772442787)) (node (lf 3375457) (lf 8560181045397803286550) (lf 3375457) (lf 3375457))) (node (node (lf 7969822190145161560200) (lf 102264782635032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1035937878814244998) (lf 119858981978164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 8191075019440519381000) (lf 1925227) (lf 1925227)) (node (lf 83571944112152) (lf 972886381901168672) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1630343) (lf 5771788295) (lf 891813893100847152) (lf 1630343)) (node (lf 29139809902627) (lf 981886983817871388) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027448523) (lf 126456051843158) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 693631312992616460) (lf 3178761) (lf 3178761))) (node (node (lf 1433759) (lf 981894678989979720) (lf 999917877820375110) (lf 1433759)) (node (lf 26941055131661) (lf 128655075131432) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 8634058121173113978952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 891794094777991188) (lf 3506485) (lf 3506485))) (node (node (lf 954846693886673028) (lf 8043483061248158040088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550815914) (lf 954865387127341100) (lf 12550815914) (lf 12550815914)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506539) (lf 7674593216869081333786) (lf 3506539) (lf 3506539))) (node (node (lf 6862900449933387776138) (lf 8486421091800106762264) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119311039013063) (lf 981894675969933364) (lf 119311039013063) (lf 119311039013063)) (node (lf 630829) (lf 8191102041038283653128) (lf 630829) (lf 630829)) (node (lf 900805696441352220) (lf 8560036937906308562980) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 286739) (lf 109960491499560) (lf 8560226089090658467876) (lf 286739)) (node (lf 87971467575436) (lf 102265050693660) (lf 87971467575436) (lf 87971467575436)) (node (lf 99740291233317385788735498) (lf 126450683002932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040730801) (lf 909801896486141960) (lf 16040730801) (lf 16040730801))) (node (node (lf 900803498022609030) (lf 112162400985164) (lf 14497022020) (lf 900803498022609030)) (node (lf 10847144904496058220550) (lf 8412670146501176623132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027432137) (lf 112162668986444) (lf 14027432137) (lf 14027432137)) (node (lf 3227925) (lf 118759604977676) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 116557292945492) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 981896874993221672) (lf 11745452199) (lf 11745452199)) (node (lf 778327) (lf 8634058123372137234508) (lf 778327) (lf 778327)) (node (lf 3424585) (lf 828750302432985110) (lf 3424585) (lf 3424585))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 8633995055385167888428) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941383) (lf 8559955857719852957704) (lf 135805726941383) (lf 135805726941383)) (node (lf 3219847) (lf 8191093047033168429088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 100067101212683) (lf 999900283486847014) (lf 1597587)) (node (lf 270361) (lf 8412490002516081475612) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 12483739734) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743109) (lf 112162669387852) (lf 1044949475108126800) (lf 95117487743109)) (node (lf 57727112241161) (lf 8634112140179386712092) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 12483231830) (lf 14698569875) (lf 14698569875)) (node (lf 3440925) (lf 7305604288900155785236) (lf 3440925) (lf 3440925))) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1053967664244621352) (lf 12282388627) (lf 12282388627)) (node (lf 1859683) (lf 8486529211176512684116) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 999900282413105174) (lf 3539285) (lf 3539285))) (node (node (lf 101715094446217) (lf 1053925882802372632) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687883331) (lf 981879284820557868) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273269289) (lf 972862191034384392) (lf 57731273269289) (lf 57731273269289)) (node (lf 126452897726475) (lf 891813892027105312) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 10000375941) (lf 12214239239) (lf 972874287944171562) (lf 10000375941)) (node (lf 3422904355) (lf 918834390011314204) (lf 3422904355) (lf 3422904355)) (node (lf 13960323212) (lf 981896881167351884) (lf 13960323212) (lf 13960323212)) (node (lf 25233924200) (lf 7305577262904345001996) (lf 25233924200) (lf 25233924200))) (node (node (lf 1216014781417340934) (lf 128655343566855) (lf 999913472794427460) (lf 1216014781417340934)) (node (lf 129205167038635) (lf 112155286732840) (lf 129205167038635) (lf 129205167038635)) (node (lf 65426780905495) (lf 954873077937373256) (lf 65426780905495) (lf 65426780905495)) (node (lf 3309867) (lf 972867689397911572) (lf 3309867) (lf 3309867))) (node (node (lf 83417800140907063963435012) (lf 126451891093515) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828762948696850582) (lf 102266796605484) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7047258181) (lf 8486529214475047567450) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1044953870872936470) (lf 3514795) (lf 3514795))) (node (node (lf 10404368996933625331722) (lf 1053944577587494936) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 44535120453701) (lf 12214796340) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 828752500516749320) (lf 131407411962059) (lf 131407411962059)) (node (lf 1053925884748972056) (lf 8191291205416773091360) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 22541666230281) (lf 119852807651339) (lf 999900284157935664) (lf 22541666230281)) (node (lf 55528357437477) (lf 102265051349020) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 1053962171786805338) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 972862191302819852) (lf 3293449) (lf 3293449))) (node (node (lf 1187857) (lf 1035937874518523976) (lf 8781650087062056714310) (lf 1187857)) (node (lf 3288703013) (lf 116560715481128) (lf 3288703013) (lf 3288703013)) (node (lf 1558295504352788506) (lf 1026930674257133640) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 1044916484390289428) (lf 3408193) (lf 3408193))) (node (node (lf 1252013892092182534) (lf 702645112806801432) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 102816283967642) (lf 1035930180420157484) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244399) (lf 7453277323980437848090) (lf 3244399) (lf 3244399))) (node (node (lf 8043618172539877081226) (lf 8043735262827291246616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 119310502125705) (lf 109959216431156) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833871) (lf 828759097586614280) (lf 61030076833871) (lf 61030076833871)) (node (lf 954848888546885643) (lf 7674638258362913259556) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1106053) (lf 9060401192) (lf 8560289139485441769508) (lf 1106053)) (node (lf 10805829783) (lf 1026906483658653724) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 1035947767908483124) (lf 120410282221763) (lf 120410282221763)) (node (lf 1712305) (lf 1044909887320522760) (lf 1712305) (lf 1712305))) (node (node (lf 352267) (lf 119858982346842) (lf 909835988728627270) (lf 352267)) (node (lf 127005875298467) (lf 981870486714236956) (lf 127005875298467) (lf 127005875298467)) (node (lf 941365585509941392) (lf 1053954475473846348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3277079) (lf 118756651597836) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 1053958870097805396) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 112158239719464) (lf 1450033) (lf 1450033)) (node (lf 14967062734) (lf 1026932873280389196) (lf 14967062734) (lf 14967062734)) (node (lf 3244363) (lf 8191075027137100775446) (lf 3244363) (lf 3244363))) (node (node (lf 84122774184073) (lf 8043555118842196099096) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530236715013) (lf 8412670155297269645356) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870068535266394310) (lf 675614715459846152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408255) (lf 747685503637438496) (lf 3408255) (lf 3408255)))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 936839987327434790) (lf 872488965)) (node (lf 725166411895472272) (lf 100066027536412) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5167996997) (lf 128655344189546) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 8560289124092278980616) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 12483354710) (lf 130856380727406) (lf 112711552868493)) (node (lf 57727649128457) (lf 100067101212712) (lf 57727649128457) (lf 57727649128457)) (node (lf 186922681647172) (lf 119859250659418) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227941) (lf 6125039689778361270292) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 1053962168901124186) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 128650914381864) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 1035944470581657684) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 909809593067536406) (lf 3490135) (lf 3490135))) (node (node (lf 119307817394313) (lf 918834389742878744) (lf 119307817394313) (lf 119307817394313)) (node (lf 98531217821732469624815622) (lf 8634112148975479734316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500509225) (lf 6272613635771236352008) (lf 66527500509225) (lf 66527500509225)) (node (lf 83571943833624) (lf 999900283084193824) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 1105927) (lf 12482674699) (lf 1044936280029069354) (lf 1105927)) (node (lf 15235063971) (lf 1026920781068402716) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 112162400829516) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 12483354744) (lf 127557845188676) (lf 1433745)) (node (lf 129205167022243) (lf 8053489704) (lf 129205167022243) (lf 129205167022243)) (node (lf 12618104422856248573974) (lf 8634031099575349706824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211569) (lf 8191102047635353419796) (lf 3211569) (lf 3211569))) (node (node (lf 117108525670547) (lf 702645107438092312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 100067101556780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 13134550210374361710628) (lf 1053962167626055770) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408231) (lf 828750302701420570) (lf 3408231) (lf 3408231))) (node (node (lf 120407194837147) (lf 8043681219631762702360) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535120453641) (lf 12482953268) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 8191093033839028895752) (lf 130857656139946) (lf 130857656139946)) (node (lf 85770966990876) (lf 8560289137286418513952) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726516) (lf 1044931877553078320) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 8412616103305648078876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 125356540362852) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 7305631306099873546252) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 109960223457352) (lf 1071975472126869578) (lf 5435957261)) (node (lf 97318390292645) (lf 128655343566888) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610245001371) (lf 954875276960628812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 8191246162823429537812) (lf 3547567) (lf 3547567))) (node (node (lf 1252047976952643590) (lf 900803493189976088) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4765294659) (lf 7822320301741961707564) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777123) (lf 5534689829625983565832) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359091) (lf 1071957876719599642) (lf 3359091) (lf 3359091))) (node (node (lf 15944730714125) (lf 954846691940007960) (lf 15944730714125) (lf 15944730714125)) (node (lf 128107132035209) (lf 1026932871938015284) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 7674638242969750470664) (lf 16040943823) (lf 16040943823)) (node (lf 1026906483658555403) (lf 891813892295540772) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1597573) (lf 125353654517800) (lf 972874287675736102) (lf 1597573)) (node (lf 14966579351) (lf 774704901304713244) (lf 14966579351) (lf 14966579351)) (node (lf 129206509461699) (lf 1053967664244621364) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 972886380290555912) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 128655075131399) (lf 1044943977549987910) (lf 1400971)) (node (lf 1035927981061849222) (lf 85769960734748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1026937275756085332) (lf 6107619411) (lf 6107619411)) (node (lf 3490073) (lf 1044953870201847820) (lf 3490073) (lf 3490073))) (node (node (lf 1812111379) (lf 126452897726550) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 119852807929896) (lf 11879702701) (lf 11879702701)) (node (lf 14966964382) (lf 981901273039814740) (lf 14966964382) (lf 14966964382)) (node (lf 3178833) (lf 972867689532129302) (lf 3178833) (lf 3178833))) (node (node (lf 101715631349911) (lf 100065759100952) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681079912863791333380) (lf 981879282807259180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 8191029983444245594120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83571943604235) (lf 8560036935707285307424) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409392645) (lf 981879282806915083) (lf 972886382303821862) (lf 1409392645)) (node (lf 88521290481808) (lf 85767678754844) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436448781) (lf 109963377295432) (lf 5436448781) (lf 5436448781)) (node (lf 974951) (lf 5682263784414951669772) (lf 974951) (lf 974951))) (node (node (lf 112711552966797) (lf 119859250815066) (lf 909835981346619460) (lf 112711552966797)) (node (lf 58826892337187) (lf 954857684640038952) (lf 58826892337187) (lf 58826892337187)) (node (lf 119311307530389) (lf 1053968769125007462) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 46731190509587) (lf 1035953265466703883) (lf 46731190509587) (lf 46731190509587)) (node (lf 169328347742228) (lf 918828887084269612) (lf 169328347742228) (lf 169328347742228)) (node (lf 15772475619) (lf 1053962166686400598) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 1044917583901917206) (lf 3473755) (lf 3473755))) (node (node (lf 7969714099905612644488) (lf 100065759658008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127007486189767) (lf 109963377180724) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 7305631303900850290696) (lf 128108608659657) (lf 128108608659657)) (node (lf 900803497418096664) (lf 936836688792551456) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 581639) (lf 112159246352436) (lf 999917875941326890) (lf 581639)) (node (lf 12013887651) (lf 900822190525055004) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1035944474742407252) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 7453160222693544607756) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 918844284475113544) (lf 8781560015069509140550) (lf 1695883)) (node (lf 8633913990596238000266) (lf 116560447045672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311240331416) (lf 1035937872303800392) (lf 119311240331416) (lf 119311240331416)) (node (lf 3375413) (lf 118759605043220) (lf 3375413) (lf 3375413))) (node (node (lf 117108525670533) (lf 837755302798655512) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630936) (lf 1053942379906416684) (lf 12416630936) (lf 12416630936)) (node (lf 127558718603428) (lf 1053968764695822438) (lf 127558718603428) (lf 127558718603428)) (node (lf 3342697) (lf 7674566195271317061658) (lf 3342697) (lf 3342697))) (node (node (lf 102815008776339) (lf 7822338305145354944536) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729259970569) (lf 128655343566900) (lf 57729259970569) (lf 57729259970569)) (node (lf 876621) (lf 747672309497905160) (lf 876621) (lf 876621)) (node (lf 85765396856843) (lf 7305658340891777351716) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 84122371432581) (lf 128649974415371) (lf 8560181059691454447664) (lf 84122371432581)) (node (lf 125355869642914) (lf 7822338307344378200092) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465225) (lf 954873084648259656) (lf 5436465225) (lf 5436465225)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 981896874993221643) (lf 1071975472529522768) (lf 3288604689)) (node (lf 96768634470564) (lf 109956934729768) (lf 96768634470564) (lf 96768634470564)) (node (lf 122060489179290) (lf 8634031101774372962380) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227973) (lf 972891878654083092) (lf 3227973) (lf 3227973))) (node (node (lf 100615985488019) (lf 981868287690604568) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 8486403088396713525292) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6124985639985762959368) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375481) (lf 8781587012478017601562) (lf 3375481) (lf 3375481))) (node (node (lf 1279038238836817932) (lf 8412697165899917639704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044949476249747592) (lf 116554004594740) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407411994831) (lf 101164197117960) (lf 131407411994831) (lf 131407411994831)) (node (lf 1053928083772227612) (lf 1044936279626416164) (lf 1053928083772227612) (lf 1053928083772227612)))))))
set_option maxRecDepth 524288 in
private def p42080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ae10b80eca4d30944141526782f604e2364c6c90589447604f911ca4cb0c44301526380c201340455261854a4652342c0490b82022a067c685019d44b6026912ca437017490d525f87e2022a92ec11708d203b292dc11724b311ac0765257a36a02a2043c197010d49560768027030546de02c80cf00b246da929c09723c945f638186668cff033c8be867ea4a3016404c865f246d493e8a685a0a49b01941f48587079148b61bd922ca497143c69f51b9a372033a38ac78f0e29492604f830901d910a60508428a3770164067867f0f1a199c03c800524491c1e19080ec82e3033c8dd81708d07033c33f86830f1a1df4333870700ee001c1d952478212490a216c0a10859491664b85ed1929490e032830b01d9490604a812323c948d691a842ca47f152c140523d806e02a291dc66b0d9548de229805906f648da91cc059246f0f5c1da522981f611842b59228a46748cc0675235804a03b2919c6830cd601e2344c689019d48c602c819102e148be2de8282a45b172c207522b8cd61c8a914c2b707b2196e02c865aa44f19fc0675225850e0a3a3bcc7910ef2189a911c059054e00ec03a52218cd61b6290fc19101f24876155919ea393016401e83df00ed467e02c91c90e8a1b04146800f000a467a8e4c0590cde1a648e451b9a3720a4290dc123012e072c90192198d2a1a928d1c015019e468c32b46cf8e8a1b3a90bc127242906160318184a42b018c10f81828dff1df437f521384a60c0a386c6eb0e1948463a286a8a36b46d4067520f80a20bec906c25304f91a0634080cea34b033c8d281caa4171bc41b951eb80a647aa904c1ab06c5481e02c80f1014a01dc902c66b0ced480e091816ea403127c28384eaa31f01948c742c1812e0b028ffc31906e547f639286eb0cf919ee36787450cf547ee08482fd0645477604d810905fa4772378c7830de127d64fa89af180e051452349f593ea050c0a38a9293eb27d40a5896ca3f30c2c14d46c58eea1b128e2c0d501c247128fbc063024e0612332c6650e59463e185918ea3eb4564293464b8c72192a8f9c7970e771e4439d47838f0a1e0a343c687019d47c639b874f0f391ca63c88728a35f041c8d751ef88da03b28f6c46123291ae608286b8a3d7094413e519181aa036c8c851e985861b2606791a30d911b1e3c686c6a2a301348a851e7849215bc14946bd8efa1af2335c77d0cd5478602e82ab23c1479602d80cf237605da8bfc115047d1b5e19c917f0c9519d636b8674a3c71b2436bc6d7063944fe025913ea3c300e403a51df8f1e19d28cad1950639477602880c0a3b71e3c36451b9a3721af28e7c05d239d47660fa80cf014e46d633f878d0ce51ae604d80490181198e024804b0421197e38680cf0cc61a2232ac6b90d82195432f86670e1646d28ebc683019d196e067867f0d06195432d86670e0e46d68da8078a3ab0ddc06783b50d06474e3be8706a3a31b043a2870aa39f092414751cd86f613341dd51cb824646f28e4c075000605ba8e3c04d22511b5e3c786d6a38b012c04351c38142470623380eca37f46ec06751bda36e033a34ac77d0d2946ee34a91b98efa1a0a8dbc685227605ba36dc65f0db546d600383b4a367014413e51b18bda2d228d7c09b04124642348c78d0d2146b61de85c10b2d46ae0c58086a32701d43b8c0cf2326199a353c7710d4d466e8cd86b8a3531e3435c51a780c2021a351c78f0d451c0e3c68702a34b1a8c8d1c78f0d0107ae04e81eaa343035419146978d2e1dc435f519f82de01d48cec69123371e34333468d8f1e1a3289ac0a12269466632f86c08ec31e443b042878d82033c32f868684ff09fc00e8286a32f09241465195819e1b548c9c78d0cfd464602780c0a31f094414d408d80c202328c6d1170c91462e00f803104f9462623e844683df02740f7518784b6097431a46658cca1e228c2c2270a4d460e05a844ea30318ec2d58648a2ff1e04370c7910dc145f632a871f090d45ee08a823ca2f3190c1d684d0a2ef03ac28f517584ae00ca8b9c5250e521e443a45171875a43aa3bdc77b0c4d45be357872b8f0a1caa39cc7390f2a1aaa34fc6650d3d45b6393916b8f2a1ce28b4c7390f2a1dfa8b3c11306451cc63ca8730a2cb0da41b5833105b5458e35786e38f0a1b8a2a4c02d005e15228b0c30f05b5457e20d8446a2bb19248adc52522b31e0c3c2874aa2af126c25b515584aa094c1b6515380c2043c043515180c20fe4046514f82560582891c37f22454536050846f06fe10b28a5c12702c145265858d010b6633ea8a3ce2b07aa387a8a2c161005a0a0a8a1c31d0d721e3436a514181aa036428c43c380ce0f0a89fc061021a06a4044513d8e1244ee3b886968b070f142bcc5790b0618d289cc0df01ca00ca12bc25504ae18d289bc06708de0f0a89ac471085944ce0308115036e0fd4044513184321462897c50b0a5144b60868061036a021a895c1ad09c5090606980e1047908ee12080d5047544a603083f70115449e073823ca24b0184087808aa247028423784248a37086411b45178a3603a428b512188d6147288fc46907d60f0a88ec31105b9446e12c82d88ea71e443a95119880e13ba88bc77f0f271e543c951158c7a1932889c13703d1193e2db864ea22312a42558032a21f096418782a2a21b141c885c49f09d1) (q (ReplayFast.packedGroup 6 0xe4439584b6a6b318bc2ad535783ba4d5620d8500a6a70b3c1b653518a0a13f29a2d34509714d3e29c85d4a69b106c27d534b8e92149299fc1dd09f924868ac864c8f9b4cfc49089150c7219343c087890d5a1d34293934b0ff6056c11787cca69704ec04a809303fd4d2628584eca68f025404c8499094e13bc498492182764d1c25c849b12414d1e31c93458e5a4d0e3c4864ca683127439e872b09714cfe2878920a67b18e4326533b8e921d2c394878309721874326533983b600ca99bc15f098d4cd629e853b00654cce23e8524a66312e409d932f8426113c111847d0a594cb625384fa8e0f0c7c383532b82b6130a994c14b03fd4c9e16785d6a64b06cc1065323859e0d9a990c25305b54c7e3c18762a63b4c44357531b812a024c98cc22b03f94c5e9009315a6221cf2989c14b10f14c463c1864ca61f1274277530d80ba1c2c8e991992617475c005828ea613026422f874ea60f026c08380eca60b006c13e530380a60a0a980d1df0e094bfe1bd83d925fb0ed48be8078a4b3086408a9258a5f7016c266877b227a05da97bc03f00b603cc97b926f25f31a4433952f783f2029297ac03d01f60adc1ef8078a5e714fc2ea52f181ea10e40219144a5df00f41e983b525db45f403b52eba0fa0f4c83a52e98092030a973c21b025e079a27ac4f522254b962b385f2a5c718d412b80330a760a12970c0f7008610f405452df83ce07ac09b84faa5bb01341fc808aa5b7082411d52d987ea023a93cc54724f14b5e2728518a5ab11ac28f52d3805e04ac09683cb0b1316242c78634a5a30d0c1a4838387060e0431a51a5812e4692364c0970d91466e8cd828ea59f480c34b828ca59b11a41e252cb848a488c8cd828ca5930fbc04452c7806e0f7421e8077258b481405352c3843e0602960c43d090d4afe00d91a6a57b14e42ad528980964a2295dc1a322a54ae61868322a56f116433f526b80c649aa365c6cb0d2a480a95ac323256703ac24b46c78d421b1c0e5800f05894ac6195836ca55f14fc2ed52ad86ee0eca955c5f701d94aa60938188a54f11d41e552a588ea0f22951c5390bb54a863478676a47300dc0789238a53b03fc0fc803f25394a7e21e80a6a2530444894529d85ce48e294dc03105054a6623483c2a52f15fc1e552958d2e0a4a949d13b0cb94a462348496a51f199c8f0528d8e9e1a24333870d00f2001c1d9528b899a05da944c1af234d4a1e2b283caa50b095c142525f8cd601e292ec56b24af0ddc1da525188d20f2a91ec47701d948e6052867b058548b691d8078a44f01d48ce9282a44b116424351e385ca091c8f182c2835304340d492078096469a8f3c115092d47660938182a3a30fb41e446758cea02928e6c19125050d5e1e684e0869f0d3c3168356a37347441da51458126495a3cac05d24491e4602e91b88f1f03cc8ec458380ce160a3c6c45b24a1195602f86548f0b0264916477d80be479a3bdc45d23991dde04992068eeb014c8a2468580c21a123b9c06724bd1db6033925c8ed7115491c4765812648f23afc05304f901e602c807880eb016403a407b80b201ea03bc05900ed01f602c807c839702540e5428d80ba0a32054c093015102ae04980aa8587025c16141d1812a07421dbc05f076d0ed602f83b4814b024c052440d813210321d9c05f07650eee02f83ba8773017c1dc41cd812a0732149c05d05250a3e02e828e85230174148417780b605da0b9c05b02e505d602d81748817026420540a78126029a162c0970589103e04c840e839f02540e7408780c6021a3aec7850ef51d663c287588e6b1e1439a470f8f0a1c3a34ec7850d391c763c8871c8da31e4436846ad8f221ab232cc77d0cb11ade3be86b68d1f1df4347474f8f1a489a389c78d0ed91bde3c687128deb1bdc37a46e98dee1ba235ac6f70d691d363a7874c8e831d3c3a047378e9e1cda396c74f0e591ace3a786b286fb1dd41be475b8eea1d923aac7750eb51c463ba87108c4f1e5431347458f2a1d52375c6eb0ebd1c9637587248e031bac38045e98e8a17a237ec7450ee51be63a2875c8caf1e3c32b46618f1e1bf2313c7770c4d17a63b585e886fb1be41be40158cc2005232ec65d0029196632c80148caf195c00a519780ba465a941c12302df016c0b75281820a01248d3524d88d249328fcc06523f1458604f9160a29f014c8a7511f80ce447a212c0a10849032604d80c8818b026c062429b80ca0a6a213c0a1084d10ae050842a85470194151429f80ca0a7a14ec06505390a8603282a085c3027c17042d9813e0b6216dc09f05b50b7604f82dca237027c88d42df813e0b7a1e2c0670789060603181808313018c0c4408980c20222047c061011d030e04d80c28183026c06040c78136031a0c1c0630305022e030808aa227027488941e9813a07a20f3c09d03cd07b604e81ec878f019c1e343c980ce0f2289bc37f226d44960269124a38f04448e3510f80ca443a93fc18b23ed49f629d8388a4f7025408f81f3039549e62a280328da71dd436951e181f647820c3c063030d46ae024810500c246aa901c05d24050f2e03383caa423086428f46c1a4221b0293bc50f173d1c6e375871aa2a701348a940878096021a93ac48f088d1a863c686a0a4e70a1c1495271812603d41768041014949be08e818d02dd49b604e821d24b5) (ReplayFast.packedGroup 6 0x54425984daa8bf147c77b5455a8aa517c1ee8067287a4312950c1f9254139dea358f5b03ee39daa35c1f903e639a2a34c66522ad519e0d5823ea8cb019c0318f11031e3afaa31c6390ca5518620d85d4a8bf5154a2ec06100ce50f4710545b89ee1472a2cc0bf089d515e0dc823ea8ab0f5c1e780e501c2018428f8e14a8a706cc2704da386f6102a6bcc7811acb1b8419c4d639ac635ec6b081f51af1358e6b18d6503ee368a6b1c1f903e6358aa1ac0e101a6062c11f9434a543029c9508150a8a3510c70053ab8e524eaa97ec013000a4bf2a27c06700c216bc1d68e229d8f008400b816726ca008400b81670f661f141158ec6a89b00f403b944b873e51263308668a88b019ca22944787ae0f74773544580ce01846c2cd87079e3612a1ac06300c250d2a21c3d707ba4222a20c6670e060eca977c3d707aa38da80ec37725dd3f7e7ef82b1203950fe15282a71bf14886910831ca87b0394a1dc0e10a3d50e6330839ca86f01847185435a86650d46c1806300c236560c68d94a86b018ca1980611b7550cea19819103263a92a19cebb031e3c3aa18c2930d2e05daa17c1911f6d50b607080d3047d367e03180611b3e371c0c68d8ca8574d1c3a34dfd854a37f2a14c1dd0419509e370833a8fdb0bdc19147c58fda1f12763c06500c23b1c75b82af1af53f8619583589ba73f841578dd29e57019c03180611e5638040c88fae9fef1ed43e587bf0f8e509c1d68ff6a84f01940308ddd20360ac47ee542585560a9c7f55423854e38ba7fbc06700c238041538ff6a843019c0308e010556419aa0fc01700460a0aa0ec7310e8d506e1fc808ea83319b438483d70766001c03b54178ba2174c2cb46558caa0a3aa0ac2e128270cac1b45411834a060aa07c245051d497e92f8722a81b01240828088a817007c012802b006244442625409a2720f12a03c477078950162c393a6a80703a406c81a1047d50062ff853f0b2d4ffe06c80d70c054ff607a91d6a7f7461c14d4719881a17cc37e8718a7f3139c0e853f7824605da9fac3870c694fce18582f904b20b6a9f8c105011527c602985608b9f11cc2e78387084d218e43189f112d2051c54749f18286052c4f848639356290c0a28c028f8b1ecc3e2814b0f6d1fb643187dd028e1fb2431c1450286218a92ac06324a94fbe032829d005203b29f6c4eb0e7207f29f5c63b0c914946200925108054fa6025808ca793187430f93c8a7cf106c22653d98a6e4f629f2c41508954f8e28584e8a7c302fc18152af8142027c95753dfa12a382c1e990a0a7bb377481283d3204d466e8cd8078a7b71cc426953d98b7e156a730c0a1013a13fa72ed3d91cc210c472e53d9886a10e479c53d7a52649ba481c5e712054f5675d8eab03ea392a421c0a1013e210a9e9c33b0dd21e2c32648438bc6177c42192a310914f4604d8019013e00a49e7c2830609240e050809f0bc2179448153cd893a12e29e5c0a1013a4f0a9e4c4b906764f1e374872ea78b026c04e820ea787129c28045778aee18d297fc45b25fd242e00c80290505240e48592a312054f0628584eaa77f00dc03b92050ec939b60fc81f31cd939ee0fb8e7aa77b197c1d953bb861e096414e53b987be0ad42a98b02a76f47249dad19d02dd4ece18593a6a7632c64585839315f9186e30d862109a10bce37082f3067d097e12f82610c694ebe8868507275b1cec9d5c7490a4d4ea604b8686a74f094414e53a58ade0ee29d1c09908ba1d3a9d0c2b720614e7e07a80ff1ac94e7608482f901894e6e2e382daa733044c9cbc21901d94e5684783dd21554e4e23b83c8a7230c249c8523f85c648fa9c8c2f7271f094c16c538d8b564424824856f21d14e2e21a84311c994bb697683b2a3e747cc27553898e3600529c3c115020e394a8f1c5cb23c54e16273840aa707014c0b346798d4e19e4053522ba456121a9c0c6f50e854dfe90280a4a6fb03f42298170a6f7175c8a65379823a048c71f417180b605c29bbc1cb243205ca91dd23b05814dd608681b701114dce2a093718c8a18d2161c24705ca0b0a9b7c4630ace0ed29b6c0eb01b20a7400e808a920b11bc48251bfa37e05d29b5c2bd06cd4da608480c4a6cf0cac1b35365817e084a9a3c7930ca5253e24d84b892971d343ce493f8b6619220b5c12903cd05960b5801b02c924c63568748922b129c26047cd8f9a253a482c37f078923c608580c4908b142c29347fb894e130a3e6c7cd0f024cf23e6c7fb127e179442285e3120a1cec3e688f112621ab49b348f1812a02649a448798c4212da278c51309e11fee99e87810e761f349a3891510f21fec482839111e2177c4a5935d8a724cbe2e1855aa62702fc99747fb81324cf43c0873b012a1f349a38915261e24c43fd88450bc2252c465c53922be106c2ad86070ba91fee04c933d0f021cec04a87cd268e245498789310d5a4c4c3fd936511954c4e04a8093262607fa43cc099267a1e0439d80950f9a4d1c48a930f12621dfc3c987290d5a12dc24c8879120a4d744a585e1108a4d9e465936526361fea9b2c0bf26c70774108535d8c7214e420d84fb26ba175243cc7cd267a1e0438e873b268e245439484b70c4a1b8404c8093088612042ef88f10b86252c29c855d04ca0ce443c5347a68e131a9b0c4a7098d4d7e2878526a6bb17ac2828652a6b7))) (q (ReplayFast.packedGroup 6 0x377c6cb8e1728fe13342b58dbd1b1e37c4307859b123d363e2b582ad01fe1ebe98683bb0f4700340098794845b0f346bb846100ca018c030837707a2363c6d081b3099a51fc6e48de90c16019c03280610b361e8c02b856f0f961ebc1dd91d3045a475a6bbc06300c23bd4a298d771af613346c8818b09c13bc61ab8dad00ce0184700869d8c221a721abcdad00ce01841ab8e011ddf37fc1e78e0286af36b41ab4ee780ce01846e1cdbd1b860f3c6df4ea780ce01847538e0d1c3a0f6c7114ea79ade385c1e78e2e86af3a9c1ab88169db737c41e78df69db3018c0308d971dab0f3c6cd4d6f87aa35ba753c061288a36226d6c817079a019c0328eef1b5a409ca298ed49b5b3bbc40b83cd1b5a3a9c0338ef528a63afa753ceef102e019c76d947b1f5d36b60728dad01a60f3424b8ee7007a0f7c7778817019a019c1118ea728ea50847958607212e4282753c0f901ca034c24b806700c6015ca298ea71df2064430386151df63b6423282ab00ea199c9d1874f1de2024ca414dad9dce0f74777881700ce42646d68ef2a1130bb40544ee780ce3bbc84488171dce0d5e0d983569e9714dc2ad4eef9dde062c7a54eef87b20f5c1e980cd08c2019c032806100ae4c0c2668eef28e651d481286070c2a4f7c832856f01f60aaca3694949ddf205c1e983d707b2519c0d98eeea8cf03341e983d707b24c0c26687c69ddf3bac3088eeea607018c79c8f3f8c223cfa805c61520c93d2e1ab88169deb06e42704d8d848a0a32332c6650c95205e066948d102e402c77a8d8d01c2034ca3394869b1b402c7a5806721c236342918fc69e97019403183d720863d2c8409303292d205ea4680cd2926184440b549788c2015c26687ad292b03ec155874f02e2199c0018074902f0194031949507b2421482488171e9d5256033948a902f13341558816a927019c0308e1f0c22524671983d11c253bd603394911dea0f5c77f549180c2362a805c0672016426ca47c3d72155523603380610c2e184ca37824d228e388aa37d43d28dd522e86183df21d152261e983d921ad521e0308dc50a4638aaa37c06700c2451c719543d87ae0f6487e541f84921e52965c2a72595402e0308e049f9f0a943ca4fbf83ba504a7a3cfbd07ae3efa782c1b3035a3eda71dcfcf07ae3f2234ec69d1c11389628f94369b1b03840699466849b43841f090e88497093412586268b3f199432440cd80c2167c066943d1b19364603180611aee01946bf80671b0e015c30a86071b02364407f84630ade38641dd800d002205c270cc70923a644ec8eb800902e503362cf806700c203347008dad1c3d35be1e88e108f4738ec1e88e18819b1e8c06683628f4751542cf80611c061e8c3088e08819b51542cf80cd00ca01846b78e031bba373c3d18e090c0e382c2b78f050b7a507a6b7c59f00c206cca1e8e308f4701842cf869d87a237fa066c59f28aa0334030852b0e961e0c34e81950f4635bc70281ad1b7535be0d981ab1b891e8e3da864f0fa103362cf80cd1ade182c066861700ca019c2cd80610f4636b47128825129a16bc6fecdfd1bd1389603280670b3601849c68e331bca0aa44104dad83660d8a3d1c06500c237747058def048a118c2b782a501fe1e8c3ca4d6f8b3e184406643ab8456200a066d45500c238ac03094551c5a380c0d98e1106ee011c1e88e2f1ade03343098df6819b01840328de3048a0a9407f80cd075535be0308093012a1e7c6b78dad044e081c3d043ab80ae1a1c8cc828c819b01940308de300c6366c07280e100ae03341d5845b051e389435d86570246516c6d6478f812a1e3a2cfc59f1e8e0f34a29946e9e8f3d1c2d1945528f2402aa40d3090ccd51f638a86baa607018c7a580e101a6062c0c8823f1f99402ea3e83d31e8e167ca2a900b129a5204866860721b1402e03280230b7a4c0c412900b054e0ac48218615203d402e7f1900b055618547f8548180ca15bc3089042a8fb3d1ca2a80670c2243827a3c59f28de5154a3e94812876520403280670b36018c7a383d31e7e40ec868860f28fe41dc90f8fc29e8f0194033859b00c643948208f470c1e51fc83f921f1f9552160c8919ea9030f341ec945301ca0384033851f21cd51f62cf946f01c2034c033947d29020f7ca42948728ce3f1aa43c06728fe3ef2a42c3df00ce018ca4381b31e6a0644a42548787be019c86154858fa216ac3e55481879a019ca2990e8a8fb167ca3783cd07a60f64a2990d6a8770394a1d91049e0b51e44a6459fa8fa167c1ec943d1e09517e370833e8b3f0394070806728bd166e2cf86290b3551f6a2a94810b46019c77986151db2019476a82ab28f9520e2228e4ea90351541e986111dd551fe07080d328ad51f64129479a2b6192aa37d45500ce51bc76e8edb07b21844771546fa8de51e4a3dc1ad285951e6a2a806728f218448555479a1360f6485a546f80c651bc79583d328ef3ca40c88faca8df019ca379475a8ea0f7c1e9909ea8eb42241ec9092a8df019ca2a947300ca1854a3a942107a651baa3ac06100ce0f34a2a94730c0e4f7c07280d3092e038484b851f2121425e217806700ae0f4c01e8faf01f201d433386692612477c84b84450456029c7445473a13251c61e9908ca8df40941559064a8db4c3400683baa843019c0329027055e508430a909ea8d7) (q (ReplayFast.packedGroup 6 0x17d42cd43a989ee07a2066cdaf099e1a740dc818b019a047411683cd01ca034c03080571c4a3b6c7788d671b6e125c21784451ae637c46b580ff03f236b48ef83a89ae70f3407280d3092e1114217811d00c2015c02283d11b7a032c23183a923be36446b986071ae936f607280d3092e11140308ee700ae07e40798ea69b6f01846de83d11e21359e11684cf1b5e3b6c7788e250d3a06e40c580cd023a018402b8dc108b60dec6b38dbd1be203fc8de4d67823a01940308057008a359c6da8db902de46f4349939f0cae377c1228db7241e36ca6b3c045023a019403080571bea376c0b78693237a195c6ef80f3048a37ac6b3920f1b9937d607f811d1d29370603080571b82383c6fa83d101fe389c8de84630c0e38a27ccc0ff02e13e5e13e85609ef3113424b4f118c223722778cef10132018478884451c1e0f443088e269de3024c0308d6b07a23b9e3088d729db708b46d780611c4a3b6c267869d03720dc477343a98d260ea43404ea7823a1d3c345946a87530ea40b94e259b5e185c3098ea69b5f389411683d3099e1a740dc80651f2e36bc30b8e25045a0f4c06684cf0d3a06e40c5811d1de23e9a712cdaf045a0f641e980cd0316015c7bc8e250c2e184483b4f799b5e08b41ec83d300ca184481d4daf845a0f5c1e980cd099e1a740dc818b00ca36bc81b83d307ae015c7128f790c2641ca7bcc3d907ae39be1e990d09c4b03e408e91e10556199c3358691235248c41d683a9261536be1e980671e8d363e39484b68f3f07e40f98e6e899f08b4267879f099a249a3cfc22d0f3e03340c783d7023a01946c7946f2086184c77890809b1f0f64308943a9ae3088c29644cf845a1e7c1eb83d91ae21334267915c9ae303343cf818f045a0f641eb813b00c601843e3864b037e1e24111874d0a591e7e066822d0276018c0308d8f1ae206fc3cf83a90f8d1e7e6c78061019a04ec0318d71037e1e7c6e2822d1c4a36bca484e2580c237146f68e2a9b5f018408e80e501c218546fc80ff02e213347124d71845a524ca3780cd023a363c0308e2b08aa018407080d3047a35c402b91bd0206184c6fc4d71812602546b882051b5d3d2e1b9852d0e9a1bca6c7c061019a06346c78dc49ddf18ac31983588d3b1a74066813b2869363e0c5942c8d3b08b40308d8f0d3a3bba795c3cf1bfd1a7611680611b1e1a72788c3cd01ca034c24b4d8f80ce51d46c780fb045a0f5c309861120d5363e11683d700ce51cc0668d8f045a0f4c033806528ea40948f0900a9b1f019c6c794749df742ec85385cb20a9386e26681729b1f08b41e98065204a0f5c846866f0db6199c38991a901c6019c03080230c0e18549ef906508c615bc155831d239e17cc171939b20a108b6033822d1b1e510ca3a86112131363e6c7822d00ce386ca3f948a9c37363c11683cd00ce184477a8e1a9df33be41ee83df21c93be686083e1218d386e86183dd21c1363e11680671b1e3be47d480671c36184c7e54ef9819a019c0318d8f1e2204740328f99027608b4a328ef1a76a478274dc69102dd386e1ef8fbc9b1f363c70d8ef1045a03340c983cd00ce01940318ded207a3d0483d91e11d364382778cded1b1e08b4033861321ca0f7c8604e9b823a064c01c86690d1a51aa70dcd8f045a03340c980f901a6019c032801703e207e470d903d1d3203041718e9b23ba0be4801905b2446091491d4e9b80c6019c7a08065207a487483d4e1b845a019c03183dd1e6a08b41ee806700ca40d406681f1045a0f7470d822d019a3a6c1f083dd00ce184c8634e9b87c2064c07c80671df63bc477c8e9b08a6437277dc0e1004207a41ee806709ee148c8624ef9832603e40338ef11d361164229860521bd3bc604c921d20f13a6e08e819301f23a5602b91bc9c3707cc0338f789b7f18f426887372685363e11680cd079a039406984971b7e363c217819301f200e403386110c2e386c1ef82af00ea19a48ef8d911d29386e0c980391d3641fc6c8920523c1363e07280d3079a125c222819301f200e403380570c22185c3058d8f1c360f7c15790bf290201d270dc19301f2019c02b90dd20fe4c249474dbf845a019c03290350c220f7c8204d8fa1920f7c8784285854e3fb2116c06100ce018c6cc80cd1c0208b46c78dbf023a06340b986990db644ec34983cd050a38746f6c52328a90a1603080671b7e03940698497050a37b40228e0c9bdb10bc8ef806100ce018c6cc811d00ca378402b8d911ada38342228ef11c3637b41bc8dde9de3034c00b80c105c6019403380611bc23bc417c8dd11be60a9407f831c9b2307e46c84ef181a6005c17d80c0850b10bc8ef806100ce018c6cc8dbf023a01946f0813b01c6015c00b802303e24d946d68d6d088a383470d804506f2377c04c865d1bda091416d8dd1050a184495e4ddf812e092432b4dad807e364607980a69b1f019c030947f1c3d361e0a8881d8d1e1a9240bc03f01e64a82116c22d0c2208b403080671c46205c40e4d778ab6209631784c6903b20942d885ab103a3d2c410481780ce018471180651bc216dca2782ad129a37cc307859a86af18442ad422d80c2019c70e8e01045a387c0dc8dbf0a465172116c06100ce0f342708e1e819b0f340338061019a205c6d683571de208b4a298d86845b0f34033806500c601842308d77045a) (ReplayFast.packedGroup 6 0x506631e9344a71b09ec2b04873814200cc030806710e6217498fc48f0b860ffa772cee50ca23b828dfc21501d93f0e132833e9283016c8df49119282113c3da92e7263e4ddc9cf930b12223f0c9c653eb8ad638a29c6c60b091e185c30892c7060e156c31886290a6e498c1ac890509b60d6c0df8fa713aa27dc9c689f29f8724443da937726164c7c9cf844f1f864b9c23e81c9091e185c30892c7060e156c318862924c60d6426d835b1f4e06fc9f5895c9f8724443da937726164c7c9cf92e71f86113a97ec639206b17b429990350b993f0e305848f0c2e184496383070ab618c4314853724c60d6448284db06b63e9c0e189b1135a4e344d149118f6a4c7c227847d0392123c30892c725fa24447e185dd27d629a27e1d3eb14d924464888ec78bba2f6a488cc1f17da3f0c2d88c268f6b113c209841701420d944888ec7091e005c98580d300ca018c0308611258e156c314835909b60d6c0df94350f692176066885c9d8f0b2c0f28df50066045c13d83068f6b3b1c3da4911889e104c0509419122250eaa0cc44f287a11f40e484130142124c6fa93eb283150f62278413014221cca1dc4931be93f0e5238c1f17da08ac1ca8fc2a85b1e043245421867e052c536541b8a1e304276ecedd1d76148c77054198fea17743ff48e3819a238a488c9170bba24423e2c06300c206fc3e292e8a7fb08ac0fd53f184563f629f5c14b274b08ac296893103f54dfe1f9937ea73f096418782e0a737052c1158ebaa6ff0f9c2cd5377803a006c17080e703cd4c7e06b80d505c200b40f3530b825205a27fbc493089d25062098417088a02f405b89409beb0b1c0f180ec92830be417d84f912823fdc97e85630ac218c431485371bea0c4465185c3120a136c6508c7f19364c0e2f69170a5fb328c930c5dd193d47b660185dd180d3fde05081e506ca0b2c0f181690066018c03289170bba24442b185610c5214dc7fb494185f20bec05184f91282158c2b086310c5247b493092e71bea039c187816b06b208f42e1835b0116136c0de8fa725d2052c4af52e99d863bfc2918f00a4c3158c2b0853704c218a431880a103ca078c0b4803300c601947fbc359047a018c03085c306b650d40de8ff6a3db14dc13086290c62168c27c81c9014247b401981e5025e07846fa830f06b208f409485c306b6022c0de84db1f4e26828f6c7dd10ee4c64357878327d622024a0c2f905f6028c0e492e9128207948f68a6d0bba29a28f6c14b26521abc371872b1d7312e475bc625067525060b489409d6b1e0c3574ea3a63e192a4a0c0a105c625040f392e701c2085401982591d4617746bd8a689d4729b46bdc14b04563b047628ea31d723adc75a845700b6040c930494185c60b1c0f180ed047a35ec2ee89409af7019c032806100ae1fd44a2814b04563ad499d8d7b1d7e149c75c8eb7054e03ec8f6494192821ffc0a5822b1d6a155475e52e9a5d2079497252e9814221cc01982cb25cb2f6c2ee8bdea5a71e0c32552c7842a08f2439c8730bba21f238cc45f0e314aa607e9418a543024c9fe529f80ba475a947c46325c949be23b92d28f1b03f43c64e7b8c7a39ea79fc47d1e7d422602090889adf0f646b7523ba912522a90ec4632749486607b929ea3c3048c9bb44f1893e13c28c6c0f7258d1e1622d87848ef7017c3bd4777806e1dda828c25b20a1389e2298e26a2c708746f843a9843a0ea26c8c03f1b21458610c917a8d0b0414342514780b649ba3b2c0f10ec936f62bd8dbc9087179c421511b80924fc227ac21d09e9445e187911aa183430406150f1803a007c86fc2db01d6109a86ec56f0ca943460ee84fea1930774863c4fd0c660db2860c01f009e4d8421550bf81ae036416d8031084d42ee23c831101d9425e8b1833aa10304ec19f507f83ba3b6283cc251053541de1958350a0d70c2c150505b805a006c14146838d06000400692eca0a30d0414f503d84a20a7a81ad31f0c99402e318859ca00714e42ae4fdf81f619527e7c63306a93f2e8ce80769f7b061c95481c6818f042c0634655a5fa19527d4c24905253d8602981689cf7126c26a479f8f3e39ec7b04fa7a866381279dcfc11e764bdc74b4f3f87ae3be278cc6450a6e165a126c24d228d3c4e1268e329e232fa4669814b14ed0936a1e824c9de30e641ca8afa9c1f00dc7074ee7834a0fd4a064edb820a4ba276cc4a709f93a9e10e816a9d2b150c0194e298c7246343294e2786f210c42054e2584b24582707c0f126fe01d26fac25f0c6a174c17042859fbe0aac1424047808e0f6c2a9839e9be311c4a2d4ded8a8a10642ea4deb822608fa6efc0a100c60d341a591870c6a0e1c0194dc1859e0bfa6dec6290c5e461c6dbc30b05393686091850f0a1605dc90c81d09b37043ca0d4d93803e0f0a35bc0e101a606ac10182388d3b19243bc8780845b15bc14740cd80c608b4066869d0d6e0f4c79d46b780c601846ce469d80c60184066869d045a1adc6cd947f1b25366e1ec80631b3651fc3088f189b370f5c031947f1e251ade066822d0d6e0f4c1ec80631e7e36da35bc061019a018c11686b71bda366a35bc06100c6365c30883d11b4109de33b86b704ed36de0318ed907a60f5c79c4daf879e38b26d6c49d096d35d639487490a5935ce32991170c99359e1228fce819b1a740668362899f)))) (q (q (ReplayFast.packedGroup 6 0x5396017801f02cd4cc6998864a9967192c65987810ec251b2a71c13b0675536e05f9365041e04ec0e4833b0c4a13baa68c49101d9533601294cc9af70c5c1b9487390e635ec8f694c729a25354a6f94daa9c3482c32654df8c7202fc202850b0c9a1e043c4873b0e9a4d2429381c90446083aa6dd4d70bba34caa6ad4c729b653542ee8d28a9ab18e405f94d30c9a09943c0878b26620c1c37086f50c4a0c5c19d94d506e5536e2ee8d52a9a321cc6bd80bf298e47b420294d129ae34e4698850b29b64d249f181c90c4a0844107813b04460cec37394dd8e9a149aa6dc73d0f06192ca6cc5b31639535e24e84050a164f8c39e873b0e561d2429384b929ab088c09d9364a9a302fca6391ed1a5635446ab863929a2534e326878126621b843128338a9a309cc59454cf846603b28f6d4c723d95336072842ca98f02fca2c89ed08ce531aa22c38708594c4e60c9313180d4cc63c087890e521d3499851ed817e10148f6944529931274a54873d0e761cac3a49330a8cf1d043ce8652a62752a49a0873b02761d249895445983250862ee8c149af721cc6bd942129911a76299863b0d395086a3394210bba327ca3394210bba32c4534814b080a4d02a10cca328ce32d4a65939f14da052c24e914d198632eca1087810c96168c2d2859b197d50863708729288a5082a65c47306225302a64cd7b10e64b94a33d4c9299603ac216838728cd532e170946584c25192a64d4c305c203aca63c42d298b0e1c2ad54c384c2094c2ae54c185c200c421654bf8c7252f698a94a88ecf505463d475d893a14cc31f946d0ec61d9c3ae8741064a52cc98754bb843604bc0f454b98c9a3ae63c086e10e523ae28b6d10d22da253a6bccd790c9552de98e93fca96b07a41b454b383920da2a58c22b04014d069a094a8a1df144c8774ffd954a2aac50d850b04e63ff2877c3ad21dd4f7e2f693dea95f4f7c5df4d1f8a16143c68f54ada10619448434d7b90e615246bd53819aa612741b9938127c552aea2f8780a95312749f154a7893a4f8c8b4c63922d1525e25b84d1079e14927cdc50b1f354fc666e8ceb14ee143c7cdc5ed27e115262398411091603a406c80e50a923c4e17c844e849b09347894549859602842028619047a113c17d80bd006615242b085bd0b8618a49dd911b292e3e6a981ccd91a6e4c0c693549786660da4985812f292d521e5f78c13260630927cdc33306d24c2c097835909b63e3e1ad8f9a9c7730645238bed0a1608ac6e3ce3b1b8d152619982fb06d20ccc05185a303924c2c889812f27da152431a86372906521c6958a931a622c74115850b04e63e3aa43d489290e052c99486af0dc61e0c19f864904e62cda2a4c6290a9215ec34285c1292f0d6426d835b12c935eea4b8873085a0e1c6bd94a58ab6519e2b08ee185f627b26bdc2cb10e610b400f82831af53aae2ee8ee11a524ebca334ea598c236867558ea49af71014439842d004a00bc00f81691af60c1c05082c7016e368407650978bda3f626d0c30701460b2c163949d0446085c1b49415064a0d6c51f8da118c2519c2ee93af1a5136866d08ee18bba3aac55093af15313aae0a59097040136866d0814b1d4b2a949d78a9c9b433b847528da11d5528fea51948d14824ebc51f54a398324ebc60854a1820619faa4ec2cb058e50541ad949b293a31842ee8a8f1a52527e115850b1f6d5276a4e85dd2736295aa4ed39b14b5526e5e694998bba2f226bdcd7b292f0be4a49c617089d1bc61b986f10c9135ee439842d070e0b2c6bd830729263e9e2ad89ed8c22113a4b2d497037a3e9c4b289ed1f5627baa27c49b289d525e0de8fa7273625849cad3951c09525698a9348a927522c2165491a2d61d1aa46c5dd182a30347d5c22b275d3e6e0de8f9b1f4e256a7cdc1bd04563e9c7cd8dc51f560aac4b9548b803e0a0a6bdc873085a00bc0f4821504360d940e4801f02d20e1c1c2840505c6028c17d84450ac24fb46bd86350c6e520e2ee9489151e520c6945489a9124ca45508aad262a4c3aa44c6af0d561e0c8b5930f0c9a354a6bdc6351af634ac5499483a6321ce49a44d7b8c6e520c30c85a3290e35ec2c293baa90f2a94559930f22d345a43245483a4ca4dcc2c88d7b14b54fb6a4191ed0bba30549f68a42a907301c60c8a4727db1274115850b27d921ce49f8872a833126ca0c54818bba32f27decfbd038951ee01180e305c151ce0298306927f104c20b80a1127e244405f8211041e13f40969473003a3fdc0ac82e128eb039c11f5473a8a6059c1199260927f028420b8413122202fc0ed81d724c20b84a298309060e014c13d9459091e24fca2c847d26ca088c2ee8cbd15e632142db852d28df4564325493fa8b211f49b282231976330c57b8639127e51ae8ac852ca4c3008c1298707060d24460ee943c90e7244427e862f095e50f443984170142328ca359260a8cf17746905455875a15c2439c911287a13f4257862f09325154a338872a8db14cc2f685cca8cf105c050946728d74e34a329452a8cf17747639467029629a2a33d41919794d1639a84d09d8f2a646a3814b0c724d12439c4171d8e4e34439946584a61582a2ec39522ad5156488943d09fa12645ef8cad14da513c661545385c2038c019544f82965062a22c5550975167e2cf84b6a87b13f4a1dc63306d1) (q (ReplayFast.packedGroup 6 0x34123b4c14b28da1d8c3b486e30d6a50f40e4932901463f0c18354958a6e16f42ae548984565382a41cf8f1b420af42ef840517fa4bf45fc94818a6e16f42ad53f1895e079427e53ed88ce109a75bc0a3060d12ee75b84ba9f1f36847c793ed0bba178c67f53ed99f6177c69853ab8456498628793ab129d3e3e9308da11d563e3c863c5dd279e052c86393df8bc63472863d3c90c9a1e043708eb7218d4f3e2f18a889f1f498416582c71b423aac7c78d5d1a8a513c5554f8f9f1e052c9e781c927be505463b53dfa79219342ef87811a06126c86353cfa79e177c68b53cf82964f24a5b528986564dca930cda11dca47b660f85e317f545be1bf846f084d431e39484b9096e052c7fe8aab07322a227fec5dd1f1f177c5424ee58bbe17745fb4eab83ba13f486384af070a0b2c21380d901d244e405c8211041e056411f4da18a9243243e24c5b9aaa4f7c67449658c2647742b147c598b6152451f87c5080a0d9c1b5863106560ccca4081e9292a4c2c10d80e70ac2113c2ad91dd0b7a170c9d3835b2236136c4b28f8e98b715243e2840526ce368462d8a511f563162752c1c909d936862a487c5147e10147528eab1b413b1e10a836a9d57113c051836b03921774a44861d0c823b1a6d0c54926ce1f142028367064a28fc22780a31b4208ac52d4ea58a920d9c195949a927f0ccc1b347c58a9224fc51f80a1082e104c86381e503c621cc0308067263e005c985824109b61f12439c70710e609e417f493f8a92431c49f801726163aac2228ea49d57005c01193ce9d4b09040338061002e008c3e284db05060bfc30983fe947f111430b8302927f02842a48413218e078c0f2841712331c1c43982ff04aa0d9a439c70700661f7e05e83028a9315243ef94c70fbe152443991ed12325354a6b85dd1225246649a94d712311f7e49f854990e6152442b88b50fca02540a588d90f5718e4a5b47a5a6361f7a2a4c7a50f5615242338445085a0e1c7d345498f561e942a4842d070e53c23dac0b7089d1eae3d587a510e61524216802f003e05a4a4e8369064a0b1c1659415012610141118a3f1d563a923d5c7a506ca21cc04a8093080a15242168385070e4fb431a8637290624d4400891902964d023d2c2cb10e6025404980a1082e50f40f287b5017a00cc3d287ab0f421eb40a581ff22de253a3dac7b528793b7623384c10952129c2164cb3aa264984a738edd25123b94a8294eb27e2532c9cf823d09c232cc233842d00620e14263819b03660d3c19a86350c8e3ff42ee8c32a91b1e0439d910c9dcb035c06c94c099673b7493095132a0a53ac9f894cb273e45347728cb30bba16843228c32a8a704ec26353f1814209841c394529967101415e85dd299632a4320948d27e217746598b2d8b6e16ac5964cb38c921e0439d910d19655236a65914d19de32dca848d5a9dcb544c93094cb080a113c17c86191986168c772864a9ffb45341c385a10c8a30da772c7810e7632b48868cb49dbb4984a89928929d6532ca82840509b2123c227816105f60be411d86190b460d8c772949f291a1774654864b0f023b7439d8a69028644344ff4ee586c6528c7728ffd0286273a944d2612a26532c9cf914d098218ac31784a90b4210b406c848b089e0be430c85c509920ff49449514a93f1774a4f5515a166194485b5513a4c245a4a66950505965434a2c80a122225446263815b091e1382a87d4ab0c99543605091110981542e0ab8032aa1317b487754a585960284a6695052222131c260950909c20554a525509891e170c22782fb0ac545a616580a124c25334a82911122d152362ee948c9297252c29254a3948e26bc11394a2aa030584263549f955a527c6a954ff84563f42a46d48d148545a69309169098253fc11d81ad098d53fe1659505299a0284a8084e12a1253fc0195509858e028420884c7033606c4110950781da1c1c05b84930231541600f80bd2a0710b4245844eaa03123c22780bd28e653fe1998368a9fb08ac4b654fb8a4e53d68ac8648a2d30b2c93094cd014252048889168a9e3158417d844ea2d34984a40836505965334a789168a92b085411e81e901b200bc2165169a2d210142ee81c929ea2a645508aad0c7a5252a7ad4f5045618e432687810f121cec3a6934929f3149ca7bc50f1a7553d66a993490a1608ac9d654f1859602842638129294b00cc1c394a4a2d3520497281c9299a028420284c7027604a401983870c6a18dca7a916927fa08ac357931129e153d66a88aab1f563512a78cd572692142c9d65169954a29ec55993490b6245a2a40c01b003e4dde0f480e90859498605084a7082e104c27e94f1119e02fc0ed81d7266e4984a2952e5a5ca51ca467c4a709fa233c972c129098d233e25384fd29e202849bb81c9082e10bc171945328e60984129825f0ac218dc97288cf0bba53d4a4048cf9986233c64454f5918229a411594f3a9e61932467ca6d1976233c2d8822b0c9653ce3c087890f161ab43a686f527fa4c64296852706e6052422b8103228953c62098417014207740f28df5094e005ca39806500c61304263816103660d3ca77c0cd111153b606688f691eb033447a54738982131c26c81609beb079416584a71bea00cc05b844f098e045ca3954eb805a00bc17094e981d610b2a73c0e701d253029a5c73b2695) (ReplayFast.packedGroup 6 0x529c2ef8bf4a2db1f1422094c695ab2b54220840522da52fca8f516d8bba431e2f08ba89fb31f142a493e095ab110456a8fd9218e110420287c50a9202fc9f08305062e09942ee8d53270252a4111873d26ca1b8c84050c78c721f142a480bf060a0994a694fd9880a35d431c94bd0bba38ee2ef8d0a95ab110471d8ad49faf123ca2c4e3b888210143e280bf2992508256ac40515aa17746104ad58c722b54a5e85e317e92b5631c94bd18291d9e0a38aae8ebb11043ae87671c763aac215842d091611cc8a694a301d203640f88405047a2b540a593cf1aae45b46a64ad598322d2c6138c230456142c56a8fc91fae159c7ec4e3b8eba11043b3951702961014aa085e526822eb23b3c75d03e21104a66914d0f8a10a421580eb01b203a42338031005e0e1c0f4953d218e4cec2b09263047a1d9c9e78e3aa18f1014220875d03e21f148f6814b218e55069a08d509f37178c60f475d83e255043e28441229a1d74aa18eab085a0364074848b08e6528c11e85e117723e6c5d755438eba07c4aa087c52a3d1d769e7875caa8311043ae93cf029610142ef93411a2154fe0e4832506d954f60f4836a8ebb07c4220875d0f8a07c48a685e1168e2d14755842d01b203a42458473294646c411e822b0a163f623aec405229a07c421480e908ce11cc215802f03d2177c7728bf529462fe43ae82bd06d554ee72784cd1cad54e637c870aaa6f00748fc55338a1e194aa8dc3ad0b56546c32647458e8a1dfaa8dc7870eaa15c2415c63b17951106220882b2a362444a6a5529864a4daaa2ac5330bda5152a8dc82b0882546ca9485e11a7154a6220951b0c721784115864d0f121d34293850f1a49546e5ce8639045619343c4874d292f149c2878b929b431d3439b872d0c82525a415c4411b42546c48880a127e254a44159533156654d62f08a34aa6718e432687890e9a1dfc39887810e5254cc2f08a7b292e2a72a99c6390c9a1e243a6877f0e621e043948a251456525e24d850f292d54c650f85e1148d54a62e195290ab60774a97c63106d154ae322835495ab168c32585e10f162b5437a91fe905754ac415814b088254bc11585e124c23532a97c22b029649845d3552b888220ac5a685e1184d54a624785c3089e156c35c8631263e019c971482ba79e546c6d093f10882028441585e1179a21f4115832b2a5254ac24792e2aa572fb461191810f121d34a0d8526aa5314dc322832b06d24b4e27c86349057546c6d0844104562ce4415847d091e18442968b3d0ab61d2c29b878323022d22415c32b088220ac6d093f101424b8c26d8b3d226e2d0c287852721ce43ec3a583d525a54b8e2e1844f0ab6158c317862900a24b8a11bc1130646039c11b551baa361104a94952b122254b62f28a32aa5724445555529aa3611042ee89112a4f1784517552583ba0da2a8dc4412a32546c9e795239aba54862f28bbaaa371104a8d951f8bba54762f08bb4aa3711049e79519968e545e5a585e5183d53c61118372a9d717b46124b478bba2d1aa73c22b0ca2149a5a3c5e1168d535654985e1145136862208da129aa2e6c2f38cfea9ab368422085e10bbe2e12064c0510191527e18b86189b4336848648441293e535454485e7146553562208da12192527c2f094cb8bbe289aa60c5df1515527e220949f29064f3c87853f5870a4fd2a4fc441293e4f3ca5cc5df0bc22e42a51c5bd292a166c30c8f19231d527e220949c9d5700c400f8eaaa93b17842ef8b3ea1bf045c1914c038bba300a6d0c44121be3684a4dcbb31a2b1774a4d4bb3976617942f18b8e97672ecc2f38d14a93717842ef8b8aa9072d2c881c5e717f543c65dd85e71a39437e016802f21bd36868788da100623aae1c38f969b43109ca3291388e3b014406144418e3a368475584412206301c69c8a93122f18e432689170f15440e6d0871d08824d9c2ef8c4a922f1ba437a822b06ce0dcc1928317122e0ce238ecda11d561104881871d26ce296a38ec71d25fb4d9c63d471d8e3a3aac97e51038882368475591030bbe50f69b38a4ea20711046d09102a79f052c5575103a206177c9a1d36718ad440e38e85df0c724d0c115874d0a4e143c5f95101a7be35727c7d3cf155535d62ef85dd1a2d254e08580c28e3b1c7418b8443122f099417f476389b640b2220cda105963e3c22082bd1d564fc4a4087631a7233fc54989171a6a08ac99d8cd7090251ac8c047638ec623ee2ef8d008ec7177c2028cfd11f651b499d8763198a1e0c8c0472b8bbe2fc2220cf8f05963684755872b2906110468e8ab30296254c9f8933b045633d41c884811aea12f2557c63929711c760a593c92911110e0a593c92a1d11066d08f8f0e56520c1658eab080a4fc4a4084410ffe2a2455786390c9a1e04370871d0e524cec53d84430b56120430986170c1a440c3289100a67702842e1855b0ac60e1c13d8032888729ec1c88481088612dc0518625060e099419c4441a67650f40e4814b0c7219343c086ad0e5207fc22084bca677052c115933b0a4e143c68354839d56309c97ec63917f6291ca1e81c90ed308ac32687810f121ab43a69319087e14b2395cf8f1b42520c2ef9481057a3aac202872b0ed20bdc7e1c6130ac51cae5458d1b029651b43b1872b129e34223b4c76925fa2a1a3b4c14b0ed208ac99d85270a1e))) (q (ReplayFast.packedGroup 6 0x543a3e2c6b1122e1f142205169890214923e2c42b070a131c09d8387080a18e42ef864d2a1e1e0413286e10e76158419d87c51a15245e2ee8916958309d456050c7aa2628fca2c49178d62245c220935b218e5414a8980bf298e0c149448282a18f1ac448b935b088245a420293770c664cf43c18fd9218d4dde31c84c70bc2056c5d4864d13324dae2858789045e53728b4c63906ae4c7422791690c660d9a9adc441299a0284202935b2a0a544c51f863926d62a8499e87831fb20cac52b536b889e259417f826504f24444263813b2a1d4d6e3fa9310a687150c32291b0a63b3aaca748e10a3630a5c2d05169898e04ec103864d06da1e041929426922f177448b4e3b8c6612a4255937706dd34d607481e8922f1ac42208917085600bc1c38385003e2a1c69a46f184561bc269ac1f12a0213042638e3b0a1608ac7824a878ac2099469a491783e211045439169122d460637086ad089e131c051813b067654fc0ff4eb58c620d9a69ac4c71a2b04ec5ccc6392a1d2a1e0f884050fea17845d4822b275e2e8248cd1f50c991fd61ab8eab089e10b407580d901d23844060801b2a791f9e2d98adc8d63110425384fd039241fc3fa87e7150e1ac23adc5df17f91ac6a609481080a2464358875b0bbe346ca3682bd26852d262f08b4c950f1104253907f09fa251420984170fce1fd49f880a1150e53b44394a87a0fe54d425384c7027613f40e493fd04561ad43a885270bc2143c5d3487383c637d443947e78bc21104253907f09fa2a1c4a287f52902131c09d81c916921f9c3d58a31144a14cc31d85ed2a3628aa467d3fd1d6a46023f3c441094e41fc27e8413082e10bc0f181c927e20284467887300ae4b943f34b498bc21104a4084a720fe13f44a281c91a2a287c59e85e1105210bc5a491b11732460268ac441094e41fc27e89450826105c0f193f10142233c42e8872950f1fd468a844120fe10142ef9481150e18e432687810ec251b415e943c9a2b110431c84a709fa072498e8918973308ac3c0877f0f121ab43c9874d26324ff4a31852d007e34d2420d1370b351fd62ee87f52a3a1fd42208b991a2a2104220907f26231774a934841885e129c27e81c90bba178442092e5845618e4a794d3588ae03dc8a24d158fea34525ccc7f5168d2516972848f098e013c2274919a8a64ff23fac7f51732104c20b8441094e13f40f193f120fe32cc05085dd128a24623f3c017019a4b943f347f59732110483f8cb31a6a104c20b84a709fa078c9f8907f122e177405087f512314a2619883669a6b4d9ca4c4b999aea11045cc8d34a2db1364261503588e6186269ac441094e13f40e4907f0bba3ff431c876918a12e662ee84a709fa07249f8907f1ffa18e419584a7014208ac5cc8645251218d4213854301ca036401990c10e560c1c18b94e097330cac1b38639080a0af43b48639206a344a395c4a70a93014c26344418a921cac69c85490e5611045cc94811a6a18ec695840518c20cac81bd3111fb31cf4a599348973315243958d31173217945cd4b998a921cac69c85490e5618e45cc94d90c912e663c586f50f021cec37085490e56301c2208b991a5610147ec4b99888215243958d2b19fe10ac1c3842908e6119c603914d080a178c69894a30ac2156c69c8d3504ca168c31d86490f021b8439d88fb86721f1631293e286af119c216838706ad1cae22085490e561f1447d94810a921104202916d0bc22e645ca850b23da1e5c39d910d172523ee202842b070e15842ad82650b4623ec32587810dc21cec19c86250bbe4f8c67c47c58bba1f1249fc0a1082224fc01947c5888215245948d291a6617845cb94df0f893f663e28fd929b6300e18b94f0965317742ef8cfa8e571524594872b22da17845a04b298a92300a56acd4d221a355a3aed48d0c911d0637e870a8b9b0a6c2d045498b9a1d7422085490e823aac215842d01d6101456a8b2919ce31ec19583671c23519416d4ce7880a52fa594cbad18322ca46ab86390c9a1e0437086d104da0c64a10833901460c949b582f48e8310143a08ce70bca52fc5dd4ce78bca2eb22a4c4410b9a53348a684050a9245b4214842b01d603642338473006200bc00f838729464cec2b0855b274e168c309808b19ce1274a5494a70e7a34749ad8cf499cf343c5948ce7072212048399037055638422a4c4410b9a10143a0854927014c4e30b94588a93110420285cd0eba2b5498980bf0a920c1413294d72843355c31c94d2a70310142158031003e34342859381050640062a7855120014e06a5393de9a1b178c6874ad5954a52fc55947419aa252fc6ae45cd88822b54686914d1d5610b4239842b0916528c20285cd175652a428587410f3a47b42f08bb8975717845d745cd880a52fc2f08639175614cc2f6864d0f021d842e682bd26ce2d6286dc5e11689434e2e183fa9a1b2b5486d8d0d088253348a6840522da10a4215846708e600c401794a32676434ca54850b0e821e748f693418bbe346a8f6c5ed0c7e194a869cd551a2233a42f683910902434a686c441229a1014a5f916d085210ac2338473070e528c2ad85610b4609942ef864b0f021d846868d792a5251b286dcad5088253348a6840522da10a4215846708e600c4017838729464cec2ad85a323da306c5fe94eb17de142c1c890daa3db) (q (ReplayFast.packedGroup 6 0x2fec71dd4b921e12a1e4b28a869c5b056c708c4d9099132ce853909108723a42543cbfb1966177c2f08a87171132ce5438c23975a179c6874a878a1618e432687810dc21cec60f84eb03920da43198631150d307e24c8625119d2fee223844d0c22156c317863128420da25d9c26d06712b562899462947f16742cc847707852596050802508e2458c28e893f81ce459248bc50f1c51233ea7184c684af095c13e4769839213ba358c6ef06e50d5e287918483ff013c06040258d6207fc1ab8bfb1f361da435881ff06ae2fec0128c1908560e1c01780310852119c06c94cd229a4cec2b08bed24c6245a1abc1ff0d62233c88088cf03fe1ac401283571a1a35421abc02508561ac4202801f0062142c141893f20020d5a49fc64b0f063f641958c750bc63152467c769004a07fc2158387005e00c4214846701b253348a686b108824cec2b09263119e355c68e8cf5122f12042858907a19e438c1e98e2c919f10ac1c385610ab6168c1328385098e04ec3fad4ab0c951da60ff86b1004a10ac7558bb283ff1ac422081ff0ed2307c2f287f516951da60ff86b10882233c483876919664bf23b4c441004a233ca8289070ed21ac40ff8405196628fc263813b0c720d5c326950f0f0209cc8c08a1a920f431c467c1ff0d620094a9184050c720d5c2f28bad0c9a1e0c7ec832b16bd0d5e1ab8873865631d21abc639206e35420ffc6b1088200940ff83570feb544c9b38bcc86af306428583572902308ca6680a1080a1fd49bb9473005a0cc424c92e31fb230445f6873522f107fe01283570882113ca4086b1299a10140ff950528b225943b48ee5098e0bfc09d936704ca09e449f842d070e156c2d186470c6a0c9419e86df0dd245ac3c5864b15a91da6a6680a11c760b2c88841ff8fea4c749449376804b07fc3588025184e1ac4220907f148e2fec25384fd039218e43b440258d62110483f81ff094e13f40e493f1004a21cc88084a709fa41fc7c782e3039218e43b4890725c921ce22086b120fe4fc425384fd039207fc5d98025894e131c09d88731c2200c401289172676233a708c0a1084e039406c90c11b8e37d613d82790065371e2b189458c260c1a48bc3870ac209945cc4873894e131c755842701d638444398366919f34745598cf509024e92439c631066227c489c42d1aa5a2aaa0ffc4410d6241fc9f884a709fa028420b841305a221cc4a288f5098e1304227804f006605840d881ad0366066c89b81ff148e2fb4608822b0a1e371a0ffc331094e131c227804f014604ec0e488cf0a8618d431b81ff1bea0d9a0ffc91703fe1abc3c1864d2a45233e0f181c9094e233c3838df52a0e0bfca5e864704ad233e05180c1122e035c08488cf03fe180c30c86af0b461e0c325952090e7129c4a288f510e6520426384c1089e013c0198161066214f40d9819b0ac218d48f5834f0c8d0b4622084a709fa1ac483f894511ea4e04263813b08fa0724168948129824e9452354c1a74a245e5558a33122e2aca9c0c413082e02846fa8a3e85a3110425384c702761ac483f84fd128a23d4050841303c6124c0768edd082e07249f8938109c205740d9819b00660b4451f94bd295e233aa5ec295069d52be2f28b5e919f35745558d59119e33b29c0c4a7098e41fc27e894511ea078c24980ed27e221cc9c0815d006614f4168855b0ac2181c30a91eb06294e0683f93f102c21cac3088562968f142ca7b47c5840e0daa358cb470f8a35d43e286b1168e10a42398467270210ac0178031299a4534a51933b0bbe34446848ccd2a12346a9c0c6b1168e1f142158eab1ae92d2628591ec968f1f143588b4708822d24a898a3f28b228fc60d850b149238ec11584c7089e04ec0518527126208025a4c7c516922d1e5a390c727015296263946582b61382863d0c708814e065a384410f8a1ac49c085dd0c661ac43e294652a394e069c094730bba31daa39c35726ee0cc4a39538186564e04a39951ea91b19142a18634a8e74c74263844f040e0db25a3c5dd168d425e13a82731591316e027810901812d1e35887c508822d1ca898e3b26ce31dc2639367027628fc22780b72a0a53348a68405290225941ad82ff04ca09e449f842d005e0e1ca39855b011618143238635064a316c19e86df0f2645ac28591ed09d2127c6a54ee5a94a11025a3c7c50d621fd4a8e47c58bba1f143588b4708560e14214847308ce03a406c914d08823b94263815b047e5234a5185df17ea26945fc850b045e425aa46cc151356142c117852722b24cf29adc07303293b96358914d0f8a2d1c214846708e603a406c823d0bbe3b945fa8a3d294608ac285909717f12d1e358935b005a00c421680e909162d1c16594592a792d1e358935b0f8a52345a354999c4a0d9a8d8c62f0c5646c2a46c33128cb4c741b3535b88821ac4a6680a126b654148889465017e5434a88844ea8cb1104358935b0f8a544c2ee946526ce2f22a32ca3f01425334a829111229a520422784c1098e028c09d9367127e0d6c216802f070e5404a39855b0362168c302864b0f021ab4a3294b1148951962f694aea87b04a41b6535b8f8a1ac49ad9377168d509e05d844ea843081c263538188ce3b7421683852a214ddea6683571d564c74227842d017624fa9adc7c50d621fd45a347c58bba1f1248bc63904ea) (ReplayFast.packedGroup 6 0x16bc564559d8bb617e416c559b8a1e35caaccd5951ae556261969588aa430194a905597a16e56565b785ed16e1564eac99577177617b45dc55939c5238eaac8c35b2b1f05ec0df558d86c6062c3289015210e38d482590ff02064b2aab8c605269d553eab8954eab1744243289104ab130cbc019521b88d6125a82ac6030c31408682a902f1e5e486c7ba4dfb9bf6408415b8de69bf70ab41578dfaab0f0334406558586260a72ac1c50b19d1416628b850103ae147c23c846b0c313dde7bb90592066486c79955818ca618fc6604d738c7235ca6b3d06d215642948168ffb213642dc8598457020602646b3557f890214b2abec50f1a8155ee8168ffb054e3812477c5ad11dd55de3258e290f121d34abb8524aaf355840e35577a48a12042ef8c88aaeb330c2f68cc0aae719448584d678ade359aab8c2b1054a3772ab7c1d704660832ab6c60d05fd55ae7049071055640c2ab4c1d302a608cc1055567893e144c8bc4c319862194aab2c50b15c145ce888803302ae130a5fdcbfd1812306c5f78bfb22e5558e2828e28aac30d8c1ad817d037d557eaaf8ca4aa5b306c285952c9863142c618555f99320e44645555d97aa2f4c1c88bd0aab708cc1105559817e112aaabce051c1e3a3aaaac63306a1554e641851319012fee5fd8c1aaaa341b41b88fb4aa9f406ca128dee8d07017c341554d994a32dc64c91731915552e095812d0c6924fe31c893eaa930364074823eaa8f0cbc1a84235811608d404654cf846a533aa8ed51d20360abc6f75545819a22aaaa1c4db049a38cc3bb8e9eaa8338a4a9fc50f116d54d62d6864aaa5b38a45f78c0917fa45cc60d55298a1634b4a93cce92a1a3442364c2490d91548e1d6909caa1b1204a86552180c60d3aa8fc4af09f944661b19118aa3b0ab415b8ddcaa2704ec105550d8722433279cc539059e3cd62eb86050ab5365e79c8d9707ae3cd2a84c1dd0a0152be31584c0a3e70d8c1a74f9b8c8254325d6c6450b312e963208bad0ca524fe3208c6a90e71904289849f23e6194a42fc85f174a52bc439885f174a52bc6a2885f174a52bc49f8f9b1aa23574a83c63d0a0e542249fc85f174a52bc6ae86391a62351424d850f2a260cac49f95071aa1544e42f8ba518ea52be5d2885f295e0caca89551782b6131aa89c5e116b552bea578ba510be544c7cd85e117422ea44fc86392a11544ea578ba510be54942f08b9717422ea424d863913f2541aa57cba510be54725d2cba506561774a575511844647d274ac5411d295436398849f0a26134c0b68358a3e3144ca594bada3e2134a5d2cbad29d2177428586390bca2e94a84c49f2a0f52cc3265505893a52ce3c0873b296613aaa81c1010cfd54060e49316975b54942f285dd17594f6e9ed877ea9ef142c6a954f3aa3a3572a78c405088d53ae0e49412927f07741b48633127d53a62f285dd1775538e18c8b30a9bf040c24351898dee19ca56fc5b315bd302e8c48c0aa9bb1cc43bf54998656526483b54db8176084a91ac0a124692b061398ac0a9b30724106542ba75a443293bd42b0a4d27e6285927692cb142c28789f8927f077499f8501127e2592a6bc26f12e5534e1ca8daca9a306640cf820ca99b11cc9fa842c89131224a68523d80ce48f29e1c1dd2785432e1c183ca9d2f0e4486690cb086a3a5aa64c31327f54c5e31e9316a98f03a424b54c182660612a5ec3bd0b2d4d2e9a584e8a97311c42145173872212048b98daca64b259428051038c7e337a488c1b92649217e881885f03ba24441b486330a023aaca55c471084d52761c89156a907051c9e6485fa20638ec88193a52206520c42f455f8a6e157aa41d435262b0cac31c836903924c5242fc85f173551ce1178372a86b50d42f385df16bd50d662a85e116a55086353865ca78b0e446d6515ba2b619325cdd3c50bce177c5cd53c599fe17845c253c1a93a520a9b8c53726e14c5698a8cd4a74b308c2ef85e11711335624e93c095fb33542d585ad15f91efe0319435019a06f43df459f8c4a187c2cf4cd599aa16dc58d53818c76317a9bec53d04f9440e881891103ba24fc9bbd3450a3d4c0e26d93031a7124fe06d893ea68b11ac2098446a67745941b3531d813a0da297ecf2d205a3814836921f1f69440e28b9102a233060c1a74f978062007c29d8f96a207217c220844d088e026c05d86110ab618c429e853b2396038c87cc2db06cd43be2858c1898174804283934a97f7141c6094b4ba94a130242fcf9b10bd2596238851e90fb4d143a548778a1e142c605485f8a2e2594a408bfb1696170c2ad862f0c6214f429d84c706d210ac0ab815f013a00cc89c80e310da217c43e88770c06142c2f6840721f12d2e28b8bfb2902259487784e116961302877c51717f652044b2815b098e2d2e24c862f0c6612a42ad8369078e168c30281c91696309c60d8c1329d62fbc8778c249697192c3c0873b169652748814b4b96962cfc88c8b4497f700945fd52e586d20dac04f9164a5c7027404f836aa3d7034406d823f2789472e8b29181806607641b4516586620ccc01950f1813a026c10850cf823a02649be50c7841a0844083823ea183540c226503788ce10b2800c30905b525964b28f9b894e4f2c83f81dd0a0211c449f851e9f1f18e49e94ee58a0e4d2c8864a8780b6472a4b2c965150e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2a05ac0b506b502b6056873f0f8a1efc39f820511c654bc2b048e3840a0bec1b547c59e7202e405980bf2902026c2ad85630c6214ec29e82fb05fa0db40ec875a8f7f1844056873f1e7252043e285610c6214ec29e84db0172446c04d87bf29da00cc0ec836d05f24eec4719395284a2c22471c36302a6521a3dfc0b9017e0b8c88d809b11c6423c7028fb521564e5402c80f90f7e081c1b68f730c2618149dd809520da42dca12845923291efe7da8e05038e1efc76f803303261c444e989d513ae10c4a5f48e3a236026c1b1835b1fde04ec0a9803311c62abc42e4fefab1e06fc5ffc06300651f16056873f09b60bec05f911b0f8a2ffc8478e051f6a42ac9ca81c71dbe064c21d89d28f8b0bec3e24fed9c0a41b4155902c97ff4d9c1ad473f8e7e217a127c351016b069c1ac40ad8e7e2ffc82c824f290202b4028827d0a7a156c2d18fed016a167c20986130b46014413e825104aa483caa2911b1fde45c431584f909b6551404d92fd0c0a0c54076823326070d8ca8a52fdaaa20d8c1ad94d106b145c6128809b09fa075c076860506293fbe482825104ca136c28f80e70432087c97e86032ac204ec26d8fef195e55d4660917119153fbe32587810e521fd45eb894f17a93fb6028911b11e2031406a80d9020e04241e2851f1fdd02b6a40824f0e7e55145ff90592236026c2b085630c5e14f405680b50176167c209803303b613f4981862f03b613f431884db0a3e039c10c821f053a04e497e815306c502b6317911b2a5a0f8c27d84fd015a241421385cf040a03ac2338323053a3fb426d9553ab1a5542a96c5052a5a184c7f6c5a32b2618447f6552d88ea0f127f6d11b2aee3fb457c53038646039c28f4fef89b6305cad4841d8c961e2c37a8d670a1e320420e850f23fe2bc26b3c50f16d12ffe7f78bff00a21cfc82c824f290209f429e855b016a446c3088447120a10b489a80eb08e60c8c26d8d670ca2554c87f8e3507ba43626b3cd672aea441a974d50f10ed3fbe5ff80510e7e093ca4088f1018a041c08493ff0c32168ca964bff8ac2158c39f824f17fe02d4981873f0ac61584318862925d202ec127853d20b252043088feea90f56441b14fef85be18a43188447288a03ac89c829d2a8e0d6c26d8fef2b2d2ffea40873f0ac6168c30284db17fe521aaa6c50b2af92ffeabb8d1f0ca22ffc86c552d9c7655dc26d8d1f17fe3f041b89074a6071854191844701d65112974c60721df5334223473f8a721584877855a8da71cfc36982f4a1df483c83dc6050bad41ce29c934f0bb6094cace5059849e3e5a6fdc417088d37de211934e9acf38c487390d5210656641e9831915d5305e7e883712105167e3088446883b148c1b88df720e60f4c83d424f883a14e429e824f017202fc04d859f0e2200cc47a80cd0bbe23722cfc41d0a7214f431486310c5e093c05c80b3017e520488d809b0856167c2d1856305fa1c9c26d90590eb6305c24b860b01d60a74aa3835b2a29305e26d85a30c3209342f595852b5a560c6fd8b088eb744e4019849701c64152396c3d11c3d167e05f841d0a72093c21594812236152c2cf855905fa1c9c26d90b5210a435c87a8e3306c60de491d80fb031610dca264727a59a501c30c459f849e107429c853d0c5218c4a4085630b3e184c17f459f817e10ac05c80b301360be49dd82e128f6039c07583110066147424b83c509b6551c1ad8d66883b158417d8f350ab609e412780b9017e520404d841d0b46167ca7680330e2312bc0ed83e30dcb52ac280459faaee14141f184af2a8a00ca20ec265017e521c05f85a32aee347c2cf871087c713ec27e842703b644e2127c53b0ac20bec79a855b0b46099405f9481049e0dfc1c086e5074a305c1f1424fa90214ec2b0826505f60bf42ad85a31e6a0dd405f872d095a18441c48605083a1d6c26d86252a5a4c0c3938205040e13dc97495a90242435482f910721ce43ec8418045012e093c02f84630206468a393c4fd0a0a147c10c820d027612e48778726aa5b136cabb850509fa0814a93c6511faa0dc4843550d83ae13f2396c5a3017e1cb460bd4872aee347c2cfcbff0b3d1cb605f8c1709321cb260bc0bf071210a42398467182d521ead4954c97ff554c1c88bfb8a1e323a396c71117f60ce436f86e70f261cb4aba95812abe12dc68f475b920a168c05f875b09fa136c1028bff2a1a521c613550d86721b7c3c995751faa5604a54c52321fd2ffe26d8d792aee143c5ff8bf32a1a2f923adc5a30a0a55dca54875b184d52a619c86df21df1e4caba9580982f241420284db0e224c0c5fd83390dbe45aca5495268e2335e443b95768dcb4a9427d43e387c655d46bc957721de142c2f68c1687c70f8cade955e87c756f4a9683392b5e1b9438883e309023262adecd731af2142c5ec55bb91ca4c5c473480d819a509440655b9ab3e2aeaadbc5ad16fd56d62b78b34ab670754119817d044156c65848481162d28fe3158a3eab5f33d42ef8cccab5b554c6b955ab8c8a562431a55a98a1e32baaa7c5b70b5a321a7f6c31919163fb45f05425aa9e373ca128fdcab4f09b4ad2c31905e9568e1aa95a1826618d27f6c26d1fd93fbe8368ffb05ca414a7f6cfef1fda0f5c6e6559fab3e16dcad05573aae642b2aa3d54706b20d8c09794d0ab4316ac562559f9772) (q (ReplayFast.packedGroup 6 0x168c13c827b04ca0b8c79a8611013e4eec9c886051eee3a3c816906d00ba23d27bbd34f080a136c0c581f12ac207248b1904b1bee076c01980611eee5502825c64b0f021cec3c484db21b255746bc862509de329c64e8da1190537d624b861891bb062c20e82e3015a07c479c84db1b8e09ec46e8e8f11de0c0c83693bb205a017447a90b5055a555c04593ff0222186247ac0f50c221814855908f216e1164021843d228923be3099125276642d47029557055e40b246ec41d015a371c13c827b03160b8c1ad9561065602740ec88ef06064eec46e855b0c5214ec1ac80631be92376056841d2ac20b8c0c58f3909b6371c13d8279013a0774904851711de0c0c9dd82c706b60cac0f885590c22181446e91cb11ea0f2406c92631d433a847bbc6511eed3a868438e3520963a84707c2ab1c1d23d61c4847b0c56533c1ac81990425237603080cd11ea3ddc87b88e7080e2372477c1f10c26185c892855b0a76472c1e380cd2b0e23bcaa1520b8a7a1582904d4b9088142b618283070ac20c7c29e853905c137d6195931d1bea0cac98e83050ac20b2c9dd862f0c5242b401981d92257054c93350ad8656056402a909583460d62830d0131c660a9c8244fe9860a0c1c18f82e09dbb14ec7d34d95a86636ec6ca8d8295f3330464585af15f1359e25484c6883b520420e4ae18bce178464b49118bea175a20ec41d015a2444570844d089e3aac76e90c1094e5292570c9111c76244442f841d0f7e44ac570954f0bc22bda570d5770bce142c6484911815a14e47d38ae1083a02b429c85610ab607c430886050bae4d3c906815f0e5601341088213099224448b1954903723fa40c5954d215a381c8c68e9095c314e40568fa7267a10740568d670a7215842ad878b0dea1e0439d86050bae4d3c9dd920d080a057c39584c70426132448884990c5618cc111940306b247fc9f18ae0a09f2bc42db8c809acf4cf43c185390ab6158482786050bae48340af8d66a09f14e42b0855b0c0a175c9a793bb241a10140af872b098e084c26489110c5618cca0183591fb22d626b3c7890e9a084c1118b652afe2d8a20ec41d1ace217c5b985e11985359e95e80ad13da359a81ac3d32899359e6b3841d1fdf2dcc2f38c989fd3424432890949acf14e420e80ad0c2218142eb934f05ae3aac6b3952f0ac1359e04f94ed03e20844109916303b2077401984252a92062c2b0804d09b63fba57ed3ff0c3127568b18368883b52044ea841d1fd22bf442f94a8883b275442f841d241602b481a89d510be359cacc503589b6421474f82ed05ce404c97e90609fd3567cadb95b89d0b122c81a4e819d02413c74282e91fe1328665085ed19451076aa8841c9d033fa417282ed1d013fa673e82e71fd144aeacc850b16d53c563289010883b44ac4ea885f1e2a168c2de920b0c221814abb850509f612b41e384db10be55dc282951506c6549c0da841ca1ef194487b512b93aa217c78a85a30b7a482c0568eab2a5211cca559435041e084489592092a2950d642f94ab08e655dca8f846722de50d406c9263083950d607585610c6218a429e9139053a554c101954900aa50d40da8350aaa7084c025815909c6554aab0c20f241208424ead2bd13aa554605689ec93ab2754ab8552f80a648324eac9d5122216f448285a30a72482c05681f10c0a18442eb8561241a013412980530426084410a916303ba0b6406b823f0316136c20e8f7693ab168c2fb842108e214e4325878b0dea02b42b089d500a6084c11184db2a5e0dcc1788ea10ca23a72a97c7890e9a27e4293552d884e534629d855aa9534cf43c485e11912368465650d9a1aa194486c520ba4164c160569492a56b185c225520ba60653448d08317015a5204a9492b526b24c14111920b26794c1642f820f042604a40f784fb0a0a35cc92285e72b294ad6a68885f29024c1495a83170b46192c3c586f506e655dc32884db2951547e0ed951eaa533aac213530381d64c0aa68c5390c26156aa63c30905b13c562d185bd1e29521e1178fd0a74b0354a634f159c763c54abb53958436060a8d0c0e723414ad608b92b4a60b4ffc95c49d5a41a2752981c0d9064548660219218a5fb094c16f51718c62156a82cce8f2156423c9ca843d1999408601693049fdf54a47bbce9d1c6243548c690fa9e2b142c9d24ea9885614ec2b04d8b8a721582406c80d1d86362c0c88ea89b3b04740b949d58a72175c2ed85f712233aac212480d901a36740c98f14901b06340c78dc48eb70e14212473f8c5644440318354815b1d6c056873f0172026c406920f04f22d2c31984a722220db406694ed039256ea3adc0ad101a1d6c3198b4a901b446c04d85610ac618bc29d853d098e056c0af81570c260d8c019806510191d6e056809b00a2483c48882790f7e1f143ad8207098e12ac88880e103dd1f1629c8f348eb7244417e8279016602fc02880ad2902026c3e2855b0c5e14ec26381570eb51f1605689110f7e09e4302920f00a21f12471d11116951f1604d85170f8a13840ad84c722220194471491180a202b413e802d04a21efc488911b040a081c0f784c70992086c31584e1016a06f2488c0ad00a209f429e855b00a209f43df860504a2483c471c1f10a2e1f14270818b02b6244410681a11eee194481047c58992056c98147bf894e) (ReplayFast.packedGroup 6 0x147c31b864d10aa247c3c4874d1cfa19143bf8793019a062c31480e301a6005c0118d730bd621b440c883d0ff21f8c3eb91ed0ffe4c9c44287d8907b18a4315933f09f6232445591ed11a2106c45785e3265e230a40cc0e301a6005c011892f103222ec8f68933107a4c9c442c31904da0c8c13e8ff290db19343c4874d0efe1cc43c0873b093e4c5c886852509a602542298a8690ab18dc32687890e9a39f4316862b0fba215499f83692a0221b23dcc0e50f66038428f86370c9a1e243a68e7d019a0d74316862b11121f843dc8891110a126c99f94b3112d247e3c586f50f121d34118852b0f9f040c1b944a3823a128c26947b989b24cac3f047b3912618dc32687890e9a03341ae86290c5603940708645123e147c4728d730bda39f491885eb124a22dc3f884d9267e243c2ea8ce712390d763d980d301c208fc072806300c2147c3dc835d0f973cbca178e068f730384032802122311ece31b862b01ca038432687890e9a1ee43dd8e7d0c8a1ecc3e587c70a3e1f3c99f87c88f9f18dc314864d1ae61e042f585ed0e761f3c8869239880a1752918c06700ca411c87391bd123e19144494e3980ce0184710856f1c7145b630483fe8f53056c8b647a18f424cfc3d44125824a047425c52098bd635ca8dec56f27d523de033806500c2411c87390ad0f3a1d346d0852511ee460623e83fca1ef416407280e10a3e246c01080170fa2059c26e81471e0142b631b86530ade2294322894ca113143c285891ca0b3143c49350558a1e224a41ec93311764c9c41e504b89b2245280ac2650fe93fb619593229f87019c03280630c8a107431883589f4f20942b04f8da64e0b3c75a4f778c1a0c1a79ac5932b093c7e05f844c9e2b03d48444edd80b646f270cc05b1c313b3e1ee803d00ed1ac60c892a907ae44ec918801100064bb2179c04d22e90bc617882f30d613b1e2a083c28113012c0444ea1861a4e6273ec22b0a4d37de76f8e05031e3cb26facf8d1d9e39f497b8f1e9b8f175c88b85a09a2b026c050844c9817027405085008e5b48ec709872d1c652ffe48292cd088d2c3e315862d0271031608280c491c718c431483528e7f1a8c33445918b2218d220ec6450b3908d678a9014815b520405641ef894e12ac0f740ad815a107411a8bff0e7e42b413c827b11ce2c3ca9088e297ff0d8c0ad821303721322587d4ef083a02b439f90ad04f208d4473827b11c52be614e834e91cf43c442ec15b23d51cfe11a841d0e7e239c195931d11ea158c2ad826504f618bc29d9181098e217468a94ec91eb14f413c855c91cf1cfc20e94ef0ac6156c13d827918151cfe11a841d015a184c1818307013e4eec165827b11ce0d8c47a832b09c21cfc26048f5a9de02b420e82350c260c0c183827b013e4eec16588e72222138426048e782b613242638213034218ac319911103720d54a774441a73e11042cc47c5a9860b8211ad481046911062fa85fd05c108d620e80ad046a11043e290ad161e09e4989830317fe2be23e2c41d015a23d46e38b0f0f8a0c0c76e8493047e0754108836902564e0a3e2c2f71d8e37aa220c23506c610740568441215a09e458795490f8a0c0c4738af985c2035ca3a48e7846a110429c855b015a1074856954504f62c3caa491eb04f218149a788e71bee00cc908951e91cf2c3c212802f2706084446ec21503dd1f1620e827b011a0b8c05681f105ee4ecc309860d0f8a54b446e4441846a0d8c20e82e3015a07c479c8dc704f609e4046844106064eec1638b0f15f2239c0ee8211270600bc38848e7a412239a587c213041e04a49c14af9aa92479c82a48e789c60d8c2d1861111ce4162220c27b011a0b8c17b93b30c26183446e844108e254b246ec4e311b9239e27183630c961e0439490a51d1e3fb484784392aae2b3c58794831615237682990a5205a3a3c70290b70492172c91c4235815a107446e94ed046a239c8568bff04f209ec57c8303013e0b84075844d089e18442ad853b288a00cc0ed815304212ffe29c8fa6846b23740c5841d015a07c457c8303060e094c11a8bff1d4237d25ffc0ad083a136c04f94ed05924af4302934f17fe557c86c4e0f865e07ba5ffc47122c63cd211ac41d015a2be4183827b06064eec46e818b05c607c426d8bff03ba145caa69083208e3a7460b8e0f046a38c279ad4cf041d2be646e94ed0316107417180ad03e23f0c8928f350c26156c29d8617078e2be279ac27904f6184c2ad8c0b8c6214ec98e91ca95f32be4aa148dd8316107417180ad11ba239c856827b04f2302c181809f27761134227846709b62ffc7d3853b0a725114a3d93389dbb556430c8e850ba24992605d30511b923be24593e491cf062c20e82e3015a3ce426d8f3504f609e44778303013e4eec5ff8edd11cd2ffe0f88211041e558489f8fed2aad239e0e481dd03b2145c0198025019a239460588e691df0b8c0f8861711de2ffcaac4f35883a23d42b14bff8882458cab048f58c22516246ec18b083a0b8c05681f111ba42b413d827909b623d495e8df506064ecc477835b2ac202742ad86310c5214ecaa38bff06b137d69c882e101ae03ac1888df491eb02b420e88dd215a09e40c581f111ea3a8430983029d43136c17193bb27220b8406b80e701d60c4430892630a3e3a8247ac4db015a107446e90ad0ab2))) (q (ReplayFast.packedGroup 6 0xadc03e48979c0a0644796489385420a741a39186912300b40b04173824605ca444d54b02c1221612f82d8910313940f4486d8af618d2434c2b100e921561bd845b076920f601b8076903308740f34803843e061a3ffc45908c63a62380c18d1c9519f6380867c8ff3044496c47f1809a156c14147e38a1e269a3f0c217047d1f7612c830f05351f6683c804d01ae469a3ebd0c7042e08323e8c12f27291f26025914a8f8f11bc1bf83ca8d8715a4a0786c30dd616e23d1d30d0f460ed23ddcdbd276615823dcc5e10be51d063a085f28f6f119422c85248f6703ec91080788f63141c29347ad97222af42d685b3171a52045c547ab88a6121a332c49b0cca12e2329c63b0bda194a3d3c62f09fa14041c394aa8f4314fc2cc45158a2a033a3cdc7550f351e7621184fa8f2f51a499e474780c64b9409780328e7f15bc2b4909e8e6f0b54163885e8e67085404e8115238115b6102821503ce008498344cb80b248ca1d5d187053d0d76081831d090e1c9436e42618072047c0f980f9039e1cfc03b40478862011a125d0510796432c0188347053d090604f830f01d9080e22d837b0765049608f81ce81cb0b7416c82610ba9038e6c892f9228d034e1fa8111243503360858467088a030c00f8424816b14e42eb405781f601e200bc0e3002e034c0928057019a039403380650a1e35cc2f5835b016a18c419585a111910396069812506c6015a066c01701a6049402b836300ae0394070851f031606cc0dc850f24120334032806300c2143c6b982411e463e746f382031dad090603380630ade38e47e48f451dee080e07c914700723f2a0b3c6ff073d015e88a877f0c7a0394070851f00ce019403180572a4241543d38d731e5e4274817891f08c6132c8de824b24e5049606980e310d2049409d8166835714fc993416780ca018c2b68f8e824b038c00b80d310d20394070851f02ce080c0924167819a239407280e10a3e136448793cf0356059a101c06500c6224c7f0953e83570194031889306b218cc3d04167a67a1e243a687ad00ae422448e8d73123e1494a5f8459086619fa092c7c7024a544499e412580c6367c1178ec5031e3c5a069c0e3114a235c03280631fc1005e00b80e501c2147c033806500c6049431c933d0efe034c287943721ce411c7a68f01099646f408e818f02de092c94a40d3824a4cf43c08729002e0394070851f01a6018c030886902ce42243fd890f03561f1c4068147047212e40f884990f4106ae06688e5267a1e243a6806700c601840df8223230214b20b3c0cd00ce0194031806121ce411c7a68e311e0235cc8de8463077204740c78709227605ca092c01701ca038428f892700ce0194031806100ae143c320943721ce411c7a68f010f6200e4265818f023a1f440df8223024a246c3fd89390a4e1d243a3873b04964434900837b2526480a092c4cb0c82143c29387490e8e1ca4125915706ee4a4c0b7401781ca038428f806500c6008400b8023024a05a40b381f10316080c2879437208e3d3485981ab019a3f4407c921f2596420c808827d05c60bf43bb8e9c8407049409d8869121e2abc493412581c60494449806500c60d6419588b6824b049484480e501c2147c10180e501c2147ca1b80d300c60d743e88f4d032209021aec0e501c2147c859815b01ca038428f81ab0755080e10194370c8204ec070806500c6008400b90471e9a0d740f8816103d2062c7c092830d324664a8782a71b190d760318f4d01c2008400b835d02c207a40c58f8102464a0c34986a303950d760318f4d286e056c1ae819101f21f2435bc64110d90d7607080d3048308fc7e84203a86e190403188811e9a080c3ee815b0f6e064448c420383e20902092c0e501c2147c1ae82030249090612094fe840750dc25384fd01c6018c39986b710064cac1018f4d0fa206447e846b783e242cc35b83ab87563f42399d4370c82129c27e81c9027652dc03284a709fa038403180210e664cac0f38fe10fc11cce0318f4d0042005c0b0933f04063f440c887ba824b038c253886909fa072409d806500c604942b6c893064a0d621aec4a701ca038428f84fd039204ec287835d0f56249a1aec4a70a1e1e82092c33b0f421b9c35993fc81c71ecc071835d0f6218dc02b87b9024a1f5c48d84db09360f3426887330e6e1cd4394879d0e96455c32985270a4a10ec22c9502824b038c1ae87b30f720394070851f01a60194a7681250ada13643e8823f045e3e722b6c7b306ba038c07280e10a3e04944528645129a0ec403280631e461ee444087b1123643dc0c5834f28fe06cc7ce8ed70462050476e41258f660d7407188810fae246c452849b0f6218dc02b8645129a0ebc2b7856d0ca62e943cb879d0e521de43a6894f024a0c9c293814d27ad1f5e071835d0f6653b43dc84d901c60d7407280e10a3e034c3e8823f045e0d8c7db47b981ca038428f862b01a6019c03288f721ce411c48d90ad0f3a1d3473e880326561f4411f94868f67038c493435da0b2038e071908901c60d7411585050a1e1eca1aec35d01c51ece31587a18fe24cfc45b435d8c6e19343c586f506e61e243a6852d0206015c22b862b0a0a1e04356835d09fa0724066867f0f661e8421f93188f6718ac282933f2a7d1e8628787f086bb4c6c3d040e386ba039407087b30f72) (q (ReplayFast.packedGroup 6 0x3922ac1c3df1c995546aa88e48aaef03ac07386512aed003e02d943123ae479435e800f052550c6004800b28614fde149869727ed560618082e505622aeaabec2e5063955ae09895a0a597045c729956101de043c6b081131c824b2c72280d72afa393cab5829caafb044c720810f1ac2045c72980ef01b2035435884cd2aef147c72b556b806203641e5556188a61154aafce510f8e393a965c191259506060c58191030238f2aaec4cd2a39555e729955587ce3952aa9c3ef1ca955463048e58aa9f018408780ecaa93025c8eb5547833e392a389c45508ae393c3898e56aa8b0dfc88f5543854e392c1a28e44aa8300f4726553f9c9654e61a28e3caa6f0ed49b785650ad6396c7229585003a469aa97c6091cb554a62918e56aa4f4b5c71355218a463902a8ec1891c79544612c82510609540600e80311caa0fbca7fc3c301b2022aa77c3f7011d53b607e8078a94b52941da54c39caa06dc9d4c3631c951dbe1e78e4c8afb15f472281030ede474c37e846300be52dc2b293bb2752391aa5cc3451c9552de36c876aa953159c726918107a24dbca52d5390b71521ea9b808aa9070f341ea947fa26e393a3cac05d0d121e5438d8013081d507e04b941ea8f74b5472b5477855a0a941558e591c8635842be91c71ca515f636a8e59124e3584725857d1ca951d672a94698376392a493c10305560f5c493544b87a63932a1bc2191cad4a3e3038e5892e715a44b9919b8002002c8cd47b98132114c8dd4713843211d428f46d58daa0adc1598d611c96390c89686dd86e2390236ac6d50ace0f540818455063a1b641da870b0dfa1ee236cc3771c991b562b383d508aa1b6436a86dd23a61c4c392936f07724a3ca6f837506f6143c2e3842f1ca252ac72b52bb9c9646e60d38e548fff1ffc72c82a91c864aec72547ffa86e0f3472683f107ee393c3ff856f06ee46e43be5437821e023ca1ac1a31c9515f60dd91508aef15f42bb54338166084aa17d42f1c260f5c866542f879e0f4c715540f93324fae2f389e4a7ab178c4c848b7916e4f529f2c457090d4f5e9eb93e51452051c50f53e5828605145a053d7932625640a589889bff51dc6ff53bfa7163baa77ed3bf1dfa10e472953bf887a10c4728525f81fa497c3d55395832205d29c1c37726dd4b0622a92c0a67311dc79a859300620f2a986c11d1db94c1604b8edca5f3007406152ed88ca1d3a96cc0f1277d4b4e1bc92d28e431c8424352d388621eac2e587218e421c5420647ab88621eaa4b9c2af2375255e4b9897b0296255a958c47707954aa66a585b3164547f68fe8486a52b37f401247a18bea1e826e7ca911ffe40c41538e0895232a4415782a91b9d2a467ee82b51bb9291683587dd117525ae4b58a91028e2912949d51d2ad5499e6ec8dca9fb708bc7ed52659f0e0abc6d95231856a0aa46da4fdb8456255a6edc51d229603b26ecc1bb0ff1373609a81e69b9737646ed8fdb1b9637646ed8fdb1b99440e08880889bb7376415982b50552376a6e5c2ad1b9543de24f84d09c2f190488148cd8bc62dd2463c3d7079e385a424c1bb011d211e1ed90e09027211c40992e329022332409d0f70b5a211c2a592310b56203c46485df1025211e87b88c727a2169404f85dd0bca212445d8846918f49948be88c6a4cb207c00c802905060374068809b013e168c14d835b11ca0c14191523b8b46158a49bd055126d21669718858a46745f442c48c9891e47023cfc79f119148c64119055103d22fe45f88b3080e2352901c36306a54706050809b089146f604d809f06091bae31686310b2d16ee01b85bb123a1bac3384ef98b460f6477c4fdb855e0adc15a8fda9cef127c27548c39cee230a805c62d2015460672185531c9945f604f809d25614576050809f0bb5452e050809d226213fa8a3d1d3076944c606f80db0a3d43de04f809d11524ac446d50dd8b6609cc3fa4335806200bc19a50c7805e12b440cc501103213ea856d08905964cea844c03303ca4b9282cc539005e0b3c199932725460db423981e50849415604f80a1254541461678dc1060a042406150238a7a09e42b0413d865204f419d5011a4d6070a7fac7531acb359431185569fe713dc8984feb8aae188c19c4fe7a2fa080a7f0d17d00f53f2638186fa9f3b044c1834f8f81fa3b3a7acc02509f53cbe23c8596952b2a540a38a489e4719141ac4ed7859e0b5c1404ec581660c1a761c38509e610b2753c5011d4e13ea759c2cb06d93a8623c8ea09d5f106c8684e9988f211c49794dfd843a0da26ecce991bfa376274cce9905560a9c7fa4e999fce0ac48114e7580b2016c02f8d989ccf008c00e933a9c73142ca314d9f8c7a141c8ae40c58092031249ccb6d167609cc55c4911a5a60db245dc53f122122de49c88b71175339e222804f11e12e96094812d09f925362fa92f2927307e445d4933882e0e22497c62b2aa9249e23190dc924b00f41bc843928962476078807892370404344490f86220b8247bc4690791239646b8fff20e20a9481848d791ae0acc154901a91af3fac1568fdc91a323440fb81f31ce9234673381f91eb1230e4618e4e9193395475981f51d85230e75f81f51d5d22ee73981f31cc922de0fb8f56915f2cc456b8275159122ae136826f1841095e026825684ef010417682771e2921a601d8868914b) (ReplayFast.packedGroup 6 0x1748e8d3a30ccd460612f82e09c33001c72282af0196364c72b84611c32393a6c9c0071c8a087c10c8d931c79386622e8e511bb3555489b4d93a90a3902380c7c71ca10ede1f093b4854303fc07d81759c82530c6b04071ab0601ea023c217042a38f49418e3e800f001c0238d61297205d2023c00701ce011c0c595951c95011eaa08007042e390407c8059043e395c03880750cd6011c3ee8e4706e25524724846508ae396c3078e52808f52e4003c04701aa001c8e882a0800f001c72d807101aa39646c98e4f0ace1c041db4d9382ea54047978e491af7530c36e43b7854239640ba94c31c82001c72d8e3d076e3cbc72480ff1c310ede0038e5b00e20944a5442a1800e396c71e82a1076e393a150c0e72a0203862c3829c808f001c72d8e3d1ac21b6402380e0800f38f403880d501ce0a8414e80071e6a15942c08e4f0e0235840c88e41042a08649bc8e571af64a2a380ce59031638f4a6191a7011e390402683cd0e0239348c08e551bb20ddc729845529490a8606a801d05423584a348e411b2650daa34ce3d008f011c72a4d9384a2390c01d82591c8e025c12d80711c8208541b78d930c12183c72c8e5307c203f49dac4570995364e7238e431c920c041728ab89af71a4c34d91db0e1a35ec121825104b2390c72382c105c60b948b38e489af70a7479a85650b02393c72c846107b24e52070ce410432395c03880e1000e0bae3288e5a81c3390410a807101d2039c07080db04b6094412c8e431c8e0dbc4ba94cf141e080435986f305d62ae46bd8300808f35840c88d931cb6011c1b895509b2735840c880f92b6e364c00080031db9364e0c8807101f2364c03a80092769364e36c805900e203e48c9497381d203541f78d93011505d606a80e705360074150407181aa039c0ba8e3d12e601c4a34829b003a50d6a1a91a6a8d305d4a9f497382ea38f406a80e7031625cc6b091a7003a52e414d497382ea38f407386d91cb6392c4b9834520f105d6073946902ea358403886d9032201cc72d8e4112e6085410c8251274e4de472b8f350aca393c94584cd08c21a6c38683b8a8d30354073829b003a0944a34818b234e358436c89731cb551a6073829b003a035403882a1a8ea469a0bac17501aa0a842c085871cb6393c1db91d18316563404743b7a98639041db8e531c3203fc341c6151c910ede0808e1885430a5c0b68e591e5e39241598e4b1c860134acf417581aa039c9d3829d1c860074045958d1cb20acc7249511064501c60738d61076e396403893a727760a847218e470562550c04b8e491c7a18543418e531c82558407e821526f23b72038c3b71cb2160472d80711c7a087cadc4071876e39642c08e5b0b0e393c2318d6100e2395c10c86831c8101c672784cd0aca05d434d870d272a0eec038800d00223b721dbcd6101ce474415a82b71cae390c7258e4920f24e9c1a28341068e38f40238e41042a459c71f937905ee4a0c45d86930d464fe40e886511ca21394a668e5a800f039c14e85811cb23cd4727829b0aca035472a8007076e35841ec91d11cae1184a5c8e3d099a4e5489e8174a3a3087c10c8e3d008e39021dbce59234e01342af91811301001e72c80e7053605f471e8007099a395c10c8e4128d2011a003c0e7053605f471e8e59053a15940ba869b22761c3433694691ac20f6403d8007076d25ce72182b50562554236cce552a6e062c07381911c7a392c36c95951c891b66074818b2b5a25cc72c81911c7a56f472780f900b2086c71f809523ae474c8e884e1079a1b641da55bd87da13828e8c5650ade47447275227a44e39224b9ce4b12e63952ad6d5b71ca925ceadb818b01ce25cc72295ad1c7a56561a29594ab6f118c22c845f1c9e394c72895af87ce44da4b9c2af2b5a38f410b8e4101f2560c4b955ad832254de72082192b714e5626683b8a44f18547294683808e39646b080f901d21a0c72182b11c92392c3048e5b1c32393c2c3824a9c33118c70c84cd1cae087471f9379012a3b7270cce191282025c0068e47077615949dd4683808e39646b080f901ce50149d38e4f0aca160472d84632a6d011e6b080f92b5e396c02382b51c8656dc72786831cae08749bc95ac808f56bc72d8d6101f256f4721803b244e01d471f86670cd2087434886611cae4e540b784cd0022393c72a859327261f1c1f38e4d1ca2011c72955bdab5e396c6b080f92b6e393c1ec868300fa395c333821d0d22473471f55bb86e23922ad7cd6101f256bc71f821d2b73194472b55b781ce164c9d3468381f20f6426684610d0556be0918d612b5b4edc72655a1855e11a42378e531ca20f8407e87b89d87175c7615537a03a3932797ce3d2986043c1858e591026019414e85650c8a54dc8d3808b03160f34ad081c107ea0fbc7268e531c9e0ddc22a83b50e1244ec941817502de38fc266811b1cae00cc10e85411e5e553aad0c10f2b3f567c8d355378c8a38f472c801f006a01348c08e4b2b3254dcacfc1bb1ca954de7268e591ca60f6ca618e410202016c087808f1caa0fbc727845506ee54dc38291d30cc255241cf8e47085e3bf4a0b94ab2a5156666ec8e54ab2f15949dd95491c8d565614d802d0309564ea7682b51c86392c1a2918eab23114c1bc840cab1b0fe472a54a99c9a0ddca5446c39c86460436155878c12)))) (q (q (ReplayFast.packedGroup 6 0x1e560978e3f012a0d24075802f0f2a393c2b787908f2b0f2c1e18565079a46ea207ce510aca1f1a1a4c12f1c7e046c1a488030d4e103c23c847327f2395a207c8030d4e0d24366812f1c7e4b2c7228095026604c4013802d000e103c2b285890aee393c72c86c927ee391c9da851f0b8e174472b8e5108c2139c3ca53f7823600bc124941f239e074422d86bb09ca39448ed842d0b8e0b12364c007055a0abc724954f1ac1103e40186a706921b340978e3f2596391408d802f27ee520c2078e510d9244d427281d0881f00bc1a494832562393c366812f1c7e02549658e4500ba4fdc344871b06f6180c00385c725ae103aa41c3490d9a04bc71f92cb1c8a00bc09993f710061a9c08d8e5729064fe69fc8e50a9071b24a34c4fd08591b2602e85c70ba21b2472353f7a7ee395c2309437a562393a401c3490d9a04bc71f92cb1c8a017404a81330262033c401845508a6393c72885890f8d200e017813102660d240978e3f012a4b2c722805d0d9a033c0138021000e114407688031cae394c9c3925b1daf56ec720480388ae118472785892aae501a366c021004e001c077817501da11b472943498042009c0038e5b069203bc0ba80ed1ca611acadc43499cb61b34adc8e99005e4a9c7278e4b069246e44014349a59639142b7805d025e38fc04a8687233204cc098801b005a0d247d482930f2218d4723824528ee50547218e490a723b5c9c84e9988c6117caaf46cd9cb6001c2b294370c8a061c3668e5b0ca2395c74c93f7800e147a366c12f1c7e4b2c722805d026200b49da8e4704921b3416082c51c960b8c2e581a31ca235849fb941f054e408472154379cb604bc71f92cb1c8a017404a81330262046c017802d0c6a14fc9da8e4704921b3416285cb1ca24fdc06786a703a2139489a95b8a7ef00bc0108027000e114422c8463084e394c727848925311b3604a811b0d9a476c353868103a2118c22f84e51c9e453472853b586d20b82965d4b925954e8e2c685950c694e2e003818b030d4b3e016829ca59700b414d513d82ee44f41015283853a16462c58590a4e7148472b43b780620f2c3e392b1078e11d47288e5b01324a0c722922304a2390c72b81751cb249cc6b082b500760eda939d2731cad4a0e23a8e572446396492e8d6124e7530ca90525d8ad25682911c3ed1ca947be2e58e46a2db0fa494c4023805a001ca8e845902ea1594018805b0046391412c85871c8e396404b86870e9e1bf438f85f30b8e172c728846f084e10bca418486804705d412180290046001c8b680970132391c728830904a611bc721954f01da358408982a71c820a3c0c891a90cce488a8b6c05b08b205d41219272a28f13342b793f69d9f1164231845f1ca6393c72880a10ed93b0e02d817503223b0c333866b0e061a440b78009002236f472d93391c9e1154acb876a9d8705d47674dbd88b2475a02bc2ab00ad246e7268e4f06ee115402f80a1079a05d4003847122da396c48d8061021e490c9248e451c8e15bc8a3954892370284238916d1cb647bc7208e4f1c9a0f3423e80071ac20ffc48d85650ade39149d9830b248636f47218055277641ac14e802d25963b0c6ef8e3c92370ddc22a805f02ea40741da818b03221c3471e87d11c7e025448d51ef9c9e11547268175000e530c0898d61248639142b7901d23ab062c11f516d88e211f4003830d2a9e45b28cac30d23dd3f2e1d285eb0c2a166a6ecc1a122fd1c061e791d48d07025c1729194808f46647d440078e02001c0238e5307ba3932003c0471ca605d400384571cae087c10e82191c7a38fc72086831ac206448e68d93a27619b47674683808e394c00384531ca21a0c7278e5507de44da003c0070e0335843418e4f12e63952003cdd91c82011c7298175000e025400080091c7e086c71e86d983223f2c0b740079bb239040238e5302ea001c72286d91cb20abc6c995288db31b6472d80471ca605d438080071c8a46ec15595868db3011c7298175000e391402e86d92483475c3358ecf9d9e39326ecc0471ca605d438080071c8a530c10b82151ac238f471f9379012a46ec76e82ab055e1b64724952f1cb105d607e810102e91c062b286831c9e1c046b095530d06393c07483c88e0315943418e4f008e394c0038e4500ba1c044828e5101324e2c33f47018aca39543418e4f000e39141f68e591c9a0abc01e84cb01321c02424c3cf25591a0e0238e530d0638f410b8e41043e54a2341c0471ca611540038e4500ba39543418e41020221242668e57043a38fc9bc809523ae3b748e9818b032235846ec8e19879a0fe472c925d1c99376606a808e9093011c72986831c82115408086b11ac239540038e4501aa003c2b58e5907f221247254683808e394c22a94c3042a08646b08e3f1cae03f42669240808f011c6b095991c95011e0238e590d06376471e82170db937660238e591bb21b643038e5a9bb3001c72280471cb2376415586829bb3001c72280471cb2467c07d8682808f001c72282af1bb203e47208217042a38f471f8e19008e4b3c89d80050cda01c270ccdd901f6392436c860f1cb5376670c80071c8a0abc6ec8e4f0ad61e8e1ec87a29bb3001c72282af1c32376472880992aaa4a0c36c8e5b0f2215949c952839bb239440038e45055e364c72b928323923932941c0071c8a) (q (ReplayFast.packedGroup 6 0x1df46b081911c821b3472885830f191e560e88e3f026e04d401692828d831a8c1758e57069201bc71e811b0d8235843be8e5b0d2e3b723bec1d11c7e04dc02b8e4f00de00bc00d8021004e00b414d829d2b5615ec72c8f2f0daa3922360c06f1c7a0bac72b834902361b048db46cd88e23fca360c2eb1cae074471f8007013237c472846a385d6395c1a481d11c7e01bc71e811b0042009c0038e5324b211ac72080ed022235840c8851909ee394404c91b686930084013800701de05d4076846b1ca50bae1a48e45005a0bac1508e4906161b042c1c56505390bae02b8e4f023601bc71e928b0d2a0d2472284cd00b64794aa48e47061e1a5c17543498d46392402b8e4f0692396c2b7858300de38f4266811b0d8250c48f2458380ae393c0378e3d02360c24723858325150d263518e49061a0d2434bc1d11c7e00bc01680970132391c34b8e5086931a8c724830d0d9a0d22351c6a310051dce72a86f99c320232367c5d1121d1b0e2b786bba8ee1eba351c2a100de38f402b8e4f099a074471f802f005a0aac3d7856f1cb60d2404b80991c8e3944188869788e6174417081e508590d260378e3d00ae393c266811b23c907460e886a31cb601bc71e809500ae393c08d8021004e001c18686cd069203b4aa78113022e35847208e530322115476e43498d46396c0378e3d012a015c727805b08a211cc23c846d0d12394472b8e530e1a0dec266876f076507460e88e48845b11e428f41d183a20a841a48e450d2e015c727806f1c7a0084013800708a211540768e5302224e1c6b0921f1c81074615086a31cb60d2472280571c9e046c00380eb0622391c116869703a2118427292728d471a8c72482a10d851a8e36780eb00ae393c1a48e4500de38f408d80070612391c12491470efa395c35d86a325ae0742367c0571c9e0d24722856f0d821b0e02b8e4f08c601bc71e809500b61a24386868723320d24722856f02363b743c8829328ee004c1228e49076a390c1e68073224a3582360c0571c9e01bc71e811b0042009c00380ef02ea03b4729846b08ce395c97d8e50869300b41a486c1054236dc72446c183920d2436086c306161a5c72446c386924b3a360c0571c9e01bc0108027005a001c228846308c2396c72b8313054603b41978139095e45021a4c3491cb21b040ba82a1244d1b062b283491cb215ec2c080571c9e396c231806f1c7a025402d811b005e006c0108027005a001c3448edd23ca1c340c584cd1cae3954abb86c11c92496c8fc8d9b1ca656ac6b09111246e137c48d8e508d830d2472c85811cb6015c72784630d2f01bc71e809502363b740c5805b0d021a8c0e581f106e208ec72043498392015c727806f0042009c00385a306920c4c34b845108aa03b4354ce53270e045c76b469780de015c0e485a306920c4c366858b1c7a0254727805b023600bc00d8021004e00b400380cf22764a2c72b84790a4212bcad5829a86932c3c37585970c5e04e2156c4691ca50a3e09a81372745032e0c88e4080af01bc71e805b005e015c228846f08d23944729809902ea1a2439280cb078e0f343d58e4c8197015c0378e3d08a211a47298175023611bc72880991caa3b740c583bf09c1015e01783c30d2e44ec33695531ac2015c72280cb1c9239541f682ad1c99032e0168007051e0c2c1a44057aaa6358434b913b0cda1a648cc83cd00ae1aa472480cb051d1aa61e68005055e488c72c4005800a01e202bc2ab00ae0016002828c8d2f0f340378e3d023600bc0b783cb0aca554c6b08e5503220f9c1f68e411ca639643898175051e15dc72285b98b2618622bbc2af058b466c3c8428f80de38f402d802f0aee0c2c1848e451c8e025c16291d702ea0a3a2c1c6971f5115de0378e3d023600bc0108027000e03b43b6954f01de044c7298d611c8206440b78edd22760254000866d1c7e01dc09a8137079a0f842c18e5886933b3c72d859305390b1635e92871f510ab697a8e58851f555c1e1422d8d521b3c35286bd04920b0418c828c80df00bc0378e5b045a50dc1a4806f1cb60c4c722828f0622391c00d80d7061a39248cb82ab286a3582147c34900de396c1898e4500ba04bc71f83111c8e09241868e49054203ac04a811b005e1aec35e91db0d46475c16281d108b6171c361422d869201bc72d83131c8a0c447238249061a392415080eb025e38fc09981310aca16242bb8e4f1cb20ab49fb86c1051d01be1a4812f1c7e025409981310b723924184830b1c8e391437c86bb00de15948e787ff1ac20abc72c822d0af2393a116ce4500ba118c34081751f96394a037c6f90d760d242dc8e490616391402e812f1c7e0c24723824902620dbc04a8e990d021dcc727856f045a1ffc7258d6101f201bc720819f13991dce1a480eb005e0f2a37cc12f1c7e0d242dc8e490612391c1858e45049203ac08d802f23b61a8c16281d10b8e172c361c4e5085a39422dcc5b91c8a1b0c6b0802d026204cc37c8e4b025e0d24187813106de0d149c591b912e91be615b8e591c960d1414f858510d91b0e1a480d7003650d22dcc34901ae006c2dc82ab28ee0ab46b08e4f0ee639622dcc2a1005e006c016879508b2118c22f8e991ca6393c7288565253255148b683cd1c9a358472c92f50d8619bc36d86f9063a48fc2dc479585421e54401cd7b1ac1) (ReplayFast.packedGroup 6 0x1400388130046159406580631c8a0a449d981751c8600ec0378e4f0ace0f6472d807908e611e43338e511cae1c0c1018e4b099a54e4aae406f86160f2c6b082450559018e0118813000e15a42b58e5b1c9e0c3491e40238796358401180651c8a0abc4108023079635840328e45055e019c727806300e238f42d18005000e3f0c3d1919f08aa062c0c08e53008f45fc720402390260f2c6b08007008e008c15782b51c8a390c921918f08a201c4726806f1c9e40740c582870d4501be72d84752b71008e0238e5b10260f2c6b080070046391434c80ed00de0d2472a95b70aed0d261e595831ac1008e1dc80471cb6204c003924308a2008c72783491ca6119c72883cb1ac20dec035870d0ce202641ec80070d2e196c03d80f903161a8e6f58e4086930f2c6b083d91c9a160c01e870d0ce253b2011c30b10260014003876d08de0f047298e51069200d489c829700450d261e58d610616204c003876d1ca60f841a443b990260f2c6b080070d463914148830b2766390c0ba83b91c9e1db41228e528d7b461c14e43b9879635841ec803b08a2001400392ff00f2394433384710e06395c1dc93950d7754fcaae46a3808e396c40983cb000e1a6492480ed1c8e01bc8e791a90cce0f2c6b0958307963584aa080788d330f2c6b0845102ea1e8c92e8e4e82eb0f2c0388d60808f204c003830d008e03b2065c3cb1ac20abc15a8e452766390a023c0071026011c72983cb1ac211cc72884771c9e48dc386867123a6026422883e102ea4a7c72286972b2601dc71e818b1bd6032a34bc3cb2a823582344c3f10b0e4db41e4468388e60c34aa7458388aa0f3c92b43cba8ea4ea21dbc05f02ea114412882591c861a0c72342b39c920a8423b846f1cb6394414e825104b2390c72382b323c509169d98e43007609142378e5105d639641f082b50693497c72642eb876e0382122c245000e4fba149c175061e0c4c7238e5b012e36f20bbce5508ea05dc9528e4d07961f1c1f6803d0056394472c82911c920adc92f4291800e091492140218042392a0bbc3cd07c20a4472c402186e239241858097050e03e40328007068a05dc71e8e53004225049829379013a49b43b6953a8043045c185800708a23b3c92180211cb50a462c392a4850f0644a9f4245a0d6044c72081171ca607467258177868a3b0c71e407181f239040388e550372392a038c00701f23904077823e80df358407c8e4100de551c0028007030501be07c8e4102ea394c0038e3d00de062c8bf406f854239241858e45055e0c3472d85690612391c8e791a90cce1afc89d816f000601c2035c3d926dd015e00380650cce016440980ed24860c4c7248e5b05424c22023c117232900860028029003200ac05088131ca2396422d8e4f0afe0fa4a04400f800e114428f400580ae393c0e88e3f000a118422d8e5722c63942002c1d11c7e01bc71e811b0042009c00382eb1cae001400780471cb61a5c23c80ed00d6394c9c3926d022239047248d6103223e62035c17700d639020bbc177001e011c72d869705d6395c1a4800500ae393c0378e3d00b6530c3b7928d1ac105de0238e5b0b0639141758e570042009c0358e4129863a846b082ab1c9101ae00780471cb61a5c1758e57069200142c18e4500ae393c0378e3d00b6046c00d86b102e2475c6b0818b23a61dca023c2eb1cae003c1a4800503a238fc02b8e4f00de38f408d801b0042009c00380471c9249b4729806b1c821ac46b0954f021e11c48d38e51031602640b8406b80d6003c1758e570042074471f80471c9249b472980050b06391402b8e4f0ade009ca6193990ede35842389303243a0a9c728870b1c861bf417b91ef0be501ae00782eb1cae015c72785831c8a15bc1a480050f5d011e02b8e4f0b0639142b782eb1cae003c1a480050d75003e00285831c8a015c727806f1c7a011c0358e5b0ade003a023c0050b06391402b8e4f00de38f408d82a11c920c3418481771cb6391c34c856f008d01ae002806f1c7a046c18892531c8d00162c18e4505d6395c02b8e4f000e001415083491c9203ac18683090a32396c723856f1f5251f4351400580ae393c0378e3d1caa160c72282eb1cae016c08d82870522396c34b847923ae1a0476e91d30cd61af40c582450ad60eb41d78e5900d6363400286891c8501ae0c585831c8a015c727806f1c7a016c08d801b0516195c03586f91ac109160378e3d02363b740c5805b23ae1af48e985831c8a015c72780270f220a4c3648013048a39641da8e4300e61a268a88d6085230a1c2c18e4505d6395c0e88e3f00ae393c0378e3d00b6046c010856f0522475c76e879123a61af40c5947705263924009824524da0ed47218e5307ae454c6b0429185d6395c0e88e3f0042009c00380991ca211c427b914101d90a1e1758e5703a238fc00380eb050e0264a2d8e50850f0a1c72480d70b0639140378e3d00b6046c00d91d71dba1af40c582911cb60c4472391970556469c6b0429180ae393c2b7947705210a1e2c18e4500ae393c0378e3d00b60c341848e5b1c8e15bc04b82871f51160e1758e570b060c3c72383131cb6025c1858e49054201bc71e805b0d121c6c35180eb000e1462351c1d11c7e015c72784e509ee1e1472845838d460bac72b81d11c7e015c727806f1c7a00b436087951cb6))) (q (ReplayFast.packedGroup 6 0x358401e80048017003c00180d7012e00040058e470046390c1298e4d000e001433391a9051a41e472240078006035c1e58d6105560a6c7224005800603bc1e58d61000a001c0338075270e01ba011c00f079635841588808801f003c72280231c9901960b7919d10d1008e0118009000201f471e800301de0f2c6b080651c92045c0898e531c820f7436c40658046025471f80991ca2025c7238009000601949c386dc80cb0c5c03e8e3d000603bc06c83cb1ac211f41ee811900ca1c0c348816f0316392c1a08347030219bc33886db0e4a032c72c82b7090e0c7421782e3047642fc88b95250ba61d6c31a40cb84b2000c06b93bb01c2032a0c0c00301ae0f2c6b0806725ea0ac472c93bb1c8650140654065879635841ee800301b2199c38f92f51cb24eec725857b0c8a0d0431a94df09f210bc3ad4023800603bc06b83cb1ac201643a791d70cce474c03280231c92393403392f5056239647219405274e032e72785650b05019635480028047000c1e58d610226032a007c07d1c7a000c07783cb1ac20164007919f0556392408b8e530043490400181171ca601f471e80ef079635840048d9302dd003e03e8e3d000603bc1e58d61032239049c381131c920aac726803d00ce0f742658667001646a4146400380ca394c00780211c9e008c0018e450796358415582a11c9a00f41ee84cb233602642074067807a0f74a764065801e0084727806700460f2c6b082a100b2001c2348181251e204c07683111c8e025c03291d6830306047288099048a008472782410aca23da122c00f0046000c72283cb1ac20aac150879084830084aaa8e4e8303008472787c7000606049bf8e5483030084a3f400f9caa00847278067000e56dc72d800f1cae115c22e8e531ca20f9c8e185fd120901f6002800700f900860028007004201f695d818280c711ac90840578342060a010c0211ca6008c0018e450796358415582a100ae15940318e5b251e1e8c023c461008d018e01180031c8a38f40108e530542001c23186c3099a51ea02bc023000639141e58d6105560a8402b8e5b0ade118c3e6879080af00847298023000639141e58d6105564a3c2b583d90f9a3f7c9148047801e395a010c0031c8a0f2c6b080230556115415083d70caa15ac72c89270c0a396a001c02305420f2c6b0805900060c4c1878e5b1c8e025c0238e5308b2015c72780210aca1c0472640218796358401182a100060c3c72380471ca6015c72783d70302390c003903d0042390472594571ca9015e02b80471ca6000c1878e470626396c01182a10796358403e85871c9a24140318e5080fb000c1898023008e527a02bc0030626396c01180471ca60c3c723809700ae0f3422c82a10796358434b84ca80af0f2c6b08023056e39649118e4f1c9a0f2c6b080231c960a8400183131cb60c3c72383cd0302390c0238e5308b203ac02c837700ae40f401083451c8238f414991d3076613349088e5680af0f2c6b080590aca1dac8e98292808f000c01183cb1ac2015c02382b71cb20fcc72a4047861e391c1e682a1079635840038241048a199c03e83710316011a122c09705420f2c6b080590e9d09061898e5b061e391c12083cb1ac2118c22f84651c9e394472b83e91cb2393497a866706e239048b081f10d8e1b3471f42418796358415083cd012e01642e385cb1ca2393401e80790cce1d3c2318e4f091e45ba0c0c03b056201e433786db2af90196335818080af008c00183131cb6019472c83cb1ac20adc18782a100ae39341ef92f5048219bc36d8371063a39041718aeb004a217c8b042419176241458285671c9d015e01183cb1ac2000c0758e5100ae060697a8e4c80cb01949268e4e80cb0f2c6b08e4d07a60194001830f1c8e008c18b8181207a5604721418187963584001830f1c8e00847208e4b1dea3952032c0030626396c1878e47012e008c72683770aca118c15083cb1ac20164122400380ca008c15083cb1ac2016400380031ca6470c72880990482393c0c0845b06f60ac472193a70aca09168eb91d328960ed2120c0031ca60194003846901da00ac4098e590b0e0fa496641818006394c0328007080a060472b846b048203b47238813251e396c2e58813251e176441141818006394c01183cb1ac209141ec928f1cb60dec22d809905420f2c6b08059000a001c8eb91d303021dec35d83ba83030a841e58d6100b24c243338005000e15949d38e4310d2062c8bf8e41050e0602122c45b0132008c15083cb1ac2196c265856500764e9c721400380ca008c18b83cb1ac2001c1228e5910260adc1f080ed05220acc72786d51cb60edc23c84730546395c728953f099a44f410180030e1a19c403842919cb2008c23e8317052216e472742918aca0f2c6b083e100460a8400386d51cb611e42398e571ca248dc38686710a4622948ea8e40848b008c1e58d61000e09147278455052215942c085850af6396c15682eb0562390c725857d20f217cc1a085c70ca218d472b878d1ca211c4279923485d70f2c6b0954100e10ab61e58d610cce1c0ca5b4291848a393c01183cb1ac2001c9d38e4305620a741db93ee848b161c1754023804639220e8c3090fd905d63ee918f0609032e0e88e4080e30f5ca7640238046184c72c406f83023902031c45f07ba4b4a011c3cb1ac2) (q (ReplayFast.packedGroup 6 0x28667618a1d0b4a2862761c5a90b662ac2011c02301153a6685e873f2061396e31785d49cb30f4c956803d1fc1387e2e18e1e9caf0b3c05a4e558c5a18c42cc4e53817e430268bce531a2e179c5da4e538bca178c5c84e51a9d253ca727c5e50bc61eb2726c41b25e5392e36e85a09c93130431785609c8f4f1c9e6419f833e08ea722c10d24c5390e7fd906d054a40b2720c0a3263138fe23984249c7b05a40df4e3781360c0270fce1f0ab505a6017801f02d138d630092f29c3f4cd470cc27b0ac50fa61f4855a93df2ef4525814b18590c3e18789ef029626a20a2c145138b27144d04145828605145ea4c09822253ba54ace19152a05140a18c089c3327dc4b7814b1361383e3a68e7c9c173cc478e85531e5137c69e78a60948708ac5214de795e6177457b49c5938a298c0a3895e938b052c0a189c49bc7053c536814b194537662aa87f48a5307249a8443f840210fc2944dd797b6327c53493cf19791106318862d0c66097c2204dd3a1e643ec74e8e31086a4b6209ac13503d9372631e849f0a0e1924a6e84d09b7b127c28384d09b7305540ae80328f4718fc3d14db58c8254ca463c3d5118d36ce20b90c69b47086411f4d9388b2537a388c02d0e2128fe3178a3e9af70aac9d04d6188b6368a603c3e7180d21a626c8868909311544244d31821e521a003c1b1000d1a0e05086829a1f085c6ec4057842e015a3e4c09b248d065e0cb87c8907b03c441e491d806e2472092c1f30249132e1fa84ca85e701841794cdb865e568a613c63d2a351c4600d8710947f12b451f4c19865a5232596c5b1165930461c084c6980f11a48f34c058a1e336a600c05322e90d361a5834d07052fb602d868697bf13dc89a4bcd86221744990467581ea19d2587c3d127052a363158fce948f12342fd83bf29450a1ea178287218527cea289098935f18a4318867892d7057c0ab8e9492a708bca7e4927a8de4612436cb1d0b6634c20a7d41b1822309c0a7874e8d6f0094aac414f8d6e309c0a78c108d6f08bc4d7822b148e304435b8e2d17d91ade287822b148e08bc1188c270d6e21b460c491b82b63844056414f8a1e053a48cc52509d2243e23e94f0914b18bc997487f84563d2a43dd4d10ab618bc29e84c7266e542a3efc3650fbe45923a7d1f52229053e6038c11093618f443d887f0c9a24643c0877f0f1208bc11582310e521cc43a6894f22ae13442518525008a053c22a874f0d15046604280b30231225e25387a890db309c88a87891b42301c2538bdf03022f32434c15d0989208e9dd836690430a5c1314809a7b61922401c49d279a13ac09d94d8850f0a1c87047ff8e52253a25ec14b09791fb60a581fa8f5f3eec79981911c151e8e29985ed0ae51e5629c932f01591e4604b91e88f1b40847b0478585ae098a3bec45929411dee7ca8f2103223772243c455090d1dce021839d0cfa029a3b7c07d0c5e4d523b5c05f0aed1d6e00785988e3f087c28f471b84fe484c1414713a4f2176a36dc3db0db51ac622a86b084c3064c1304701894e106c75384c688ff11fc288947880eb14e403e8d8b27ce094c02882fb00e9186e321861b0ae91be60f381ed043a13ea36cce5d1e6d1b5636a86d916211b761c183c28db710f42a98cc88db34ec436a839116051b5677893b08d9725ac3658145029626b2365c9f302863012364c5c30ab90ad615a855300f651241d046c788ce1092361c45d270901c6038845528811b06107804f04191afe029805104211aee02c82ab23251aa612486cb05811a8e09481e88d33013c4a94697809e030a33cc383078d19be28592768cb7179c2f18ba88cab149ca4884e88c3b142c9d684ea8b7300c416c82df062237b22c2c54700f915f62be85851b720a9c7c9458585620a946da457d9f1236cc1558f868aef4e0c231865e89e7010c07981f50cf2073a265c1b122051146026808c881f0b3c18243cb870e10aa1ddc5e30bba343a154c3bb055249941e585231ba50f2e7f282af1bad0aa691882b50552379c2918de287770eec7c890170a46403a1ddc3bb07960a9c7cf852320990f2e6e485231c6d0eeea1190448773253445d9123282d06ae2fa81aa876f17e4955434980a601340e1431da696149430e94f4862700bc00f8160861f0c3c546814318010c3e0a2814714810c260508471272d0bae2878d3c85670cac1a942ad81f24eda151c32b1c1d0a86315863306a50a4eac285d6852343fc32890fa851b38c43288e34850f50bc1ee8e1e848b1f441a94241912e3ed20c0c32b01c105de24f91f081c34cfc4ea950881970b3c2ed407d8836176a03ac0c101ae042c8af82da80df44442634067888e1134023c10b0181008605d844c801f18c431483508017115c3a7400780964b22002c41525e5000e00280471c9e01f471e800301de036406b80d1079635840038e45001611642298e5b1ca20dfc00781131c8206448cf86c9252e3962007c005000e3914005847d00060f2c3898118801701f471e8003079635847299387022e390490f8e48800f000c35480471c9e0f2c6b0845708b2395c72d859302ed001603e8e3d000603bc1e58d6100b2001472481170226394c72081910041001600783cb1ac2001415882ab000e390c1288e44800b000c07783cb1ac20164005874f0cce003c0028e4c8047035c14d40058796) (ReplayFast.packedGroup 6 0x1352186c645061a1d6a7f9c7d106b13f9614b841c9daf076c76b4fe182ae01ba7efc17d01d93f561158fd38a1e1d3a697cd2f183a4f3c55448f18d8223c27e7c4230ba930162858c049f9702fc1074fc98fba2102300c5ff0c0203b27e1c5ff280211bc9794f119e224bca12fc25f05bd3ea61958dfc9f3f52ec1ac4f9988ea1b72675c5ad19d539be06b912697d3427c74990b9215e3cc4737909284df09b41378be89d1b3a34745ce8b086a10c47434e8ba11610f47454e8d9d1a428c21c908c848f091c1084f2589c21322601c26526ca300c6ed47d78fa21f5a725c62f0c66392a78bc11d1e49005e00b8f168f73005c3dc47f1802e1fc27c8c0171f210a3e00b828e9e93005c7a444c5802e1312600c017180136e600b8db89c3f005c70f496b802e25aa43dc01710f51f7e00b87de8e27005c3894309802e0c2274ac0171d290ede00b83b680df005c0374f93802e42b27c4c0172b553e1e00b90889eeb005c99a4f53802e4cea750c0171d413d4600b94ce9e9f005c8b94f4b802e5622244c01709113d0e00b91649e7f005c9724707802e1c1a79ec017260d03b600b80ec8067005c0194f3b802e444279bc22506e53cd674893269e4f141c3a74f1b89fe12b49f64f11a26e1682466c5e511993c2e2f185dd19953c0e96f84fe93b308bc4ec4733802e02fc9b294591e3e1ccc1084769817e3c7c10884050ed13bfe2f285dd1701371e29f8dc69de3053c53d93cf19e93bb605f8304960b16cc2d28b048b27005c9aa81e3269a106c8af84930b260edc16a85d89da302c42254ecf859e3ad40654ecb809e131a3cec0171e921e740194ec18c6a3a4600b92789cf30b2c05f88dd070a113246ec017239519ee00b90c9267e0b2c7a442e9803602e418282c18d7e014c123c8dd0425019607d8064808301041748247014a19ec1604e6f899a3b3a735c017017e0c146ed831f06424d9410887f10916556420a8471082639ac0128fe89cd700b416588dc975b0a5c5d64e5faad6060a72ec3770739200e28588029b033b446c082a71d9538be1e98fc49c4713942124df581320254785452b845e14aa6edc0bf060d36dea30862f269934c61588de499e70b5c1b646db859e0daa2d7c4a722250d9631a8365110916a636d949a8b4f169c2d48d5b0b6a33ca2d4c5af0b5233ba2d3cb091662169c59a4a878b2a38bc73790e4918f143ca7d459d8c6218b4319859d29921baa36dc5d50bb60c44442468998fa16c464945959e7e231c71145938916124c6ed42b3836e13220cec4350ec901fe03f911f078603ac06c80e908ea1a240ce85930c32446c69880230565157e2af81f703ea3b022afc00303e639e2159c593226e0a5c30c83c301d625349819415060906762c986890c32022c025801b1a620a5c88d8023226e25342ca855f033a07a499684db0892423c74790b521561b6c7fd419d8c32084c191819d05663fa23f8c09d237d0a4674981f91f7101fea7f801d1b6e397431994ff003a01fc88d85930d12008c14c829111760d9c7f4832325321862148ce5d29fe007414c81bb034606d40d78593150e446c10984c90c6616342c980230d12157c17183070c2e113c89b85d5276a13d43f88df51cbe3cec2a98f1107b60a4272fc0031dfe1b6c7764e5da9fe00749d183411b6f0a6c07583c2950f389489b92f28047013412880610116035c9d380230d123972423c3d1108d250686b90e9079e43f2011c04d04a2018404580d7274e3bc401147f19e9e3f4c74f92f71e05160e21e8043079e0ddc2c18fc9073d008e02680610116035c9d3825100463e1c02680610116035c9d38251245d1f6604980991cd515de04a8a86849717547c940dd9f6e3a440fa8f7480c31f640b68251009a397c81e829d01ae469c03092dd03763c6a030c2511cbe56149dd903d009a0a7406b91a7050602d40c580eb01ce03746db87d902da018479b8f1b225a1fc429d93350496046c2bb908720c643ac7ea809701fe3b74230851f220d15de1fd829d01d6039c9dd805b079a123c9f6851f1e96250479390e7210643542bb8fd09e4f119476e816f0d361c3479380ff20fa2c3c83a4f279f8e2c3c7e04941a10a44147e990e9099a119407f89409e4b133489e4f17813a0a3a3ecc2510fb23cdc78b8e5d04a20134030903d053a05ec14180dd266a1fc278dc8e30fe1397e79b8e5e9e2f3cdc1288f1707ea39741288f889e2f3cdc1288e5d1e6e3cd41f5848d04a236dc81e93bb053a5614073851f079a1fc4471912d1e4a3c6c3288f169e4b3d4479386511e493c9e7a1809700be19447a98f271e7a15de07f85769e6b3cdc12883fb1e6a186472e93b29e6f170c79b44c59b7213127c9d39f06053e4631a8f49895e12b40194e5f84a2397602682830a6e1fc2147c3bd051e00ca36cce5d0db23d2472f47d9809a469c06b93a704a21f64778c5810b161fc23ecc7d90d123e423ecc7d9009a469c06b93a704a23bc27a4c43d1e913bc677882829f2301348d380d7274e09442c687f09f1336dcac286189f0f094478c82829e97025c04c905c9e6f01349344f33819611cc9934f2f80a20a0a113c22714dd3ca606c80d50a3d3c762a382cd0bad3bd616783029de316fc78c4ed7895e04e2767c84926024b823dcc09f21750ade07d82b724424bd2157c2af07c21ee2761c0252659)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dcc04a8123055a42ac1fd83411f6a04041a58f2d077a4ce47a590b708b23b74120818d00963b7a156c5a3055a48242cb42ad9f6a3cb41f58e0504820ab48474ec789ba1d04162807f1d8e168c42a864504993b1e3a08299058a01fc3228813092a03b410f9202868b0e949d184990689336e1b387071c491d06162851f043e47ca38fc6450e3e0d62162c4dd06c60b1403f87410b46545499c83fa90ab16341fd474189ba0d8c16290ab216619140078cdb0a463ed41a7821722310a3614690d9056e52b2162c4dd06c60b142fa95148b970cac2c5c1e306d10b1631c864d0f121d3426e8363216601fc247847d079a1914763858b058a4e7c82985cb0c1e41b41b8852c8b9715942d190b70b2e45bc852908f0b960de421b8718858b123c1e686450aca168c2cc841d205a183c1f5916f20da381494990a501f61174162458b8aca18c42a093ed214a1174778939f0b1a162c829909b216e172c3a088549de319141a84ec78c8a0912594c42b0d1302f48604591a5020ffa1a2cdbf046b2bc42d98ca880ff01fc19583250c6618e411a907928a64f4a03fc07f0bd60d142a8c5051ae50d1603f85eb046a19141a285511ae61a242538591049d154603f85eb0aa208d24ecc4c10dbb12a474b4551922a1a246b9426f8a863bc203fc2350b4601fc319832b1caa1bac1a09137129a110413784750783145c28f8383843a1402137d32d0d123bec64485b715ed01fe11a86451026168c03f826f052e0e0c27083c108ea1542261d08b1e1633b21e0c5a30c8a09bc14b86dc8707168c4098383165211d479743839026168c1b189d907063e642cb43838c5e25ac261407f846a191440985a300fe0d141c183c1052e154499e877f0e6218e41d2913727464cb424c868909a2413a36ec8130dba15462cb862f0a8215421e0c645049d0e0e1a28645046a0e0c14b8b291026168c797881307823a5e6dc84c89653204c2d18ef10b2e0f0c436c4a909810e0e2d1859b0b323a5c7634345846a13841c189150d1101fe11a86450b4621b45948fc3004a01fc12783450916186422593f306cd0d1611a85a30c8a21b47e18ec30d1201fc594824f06d20a5c0128f7906a6500c0cd8fb7068a0dc423d861720dd3de62d18369165206e40d98345104a165a1a2c0e901b2204c2d192912746186479d85af042602e4981407f8b4619144368fc3004a08d45948e9700fe122c223407f852e168c3228fc31d861a24012863910264cf485990f30efe0d143988f4d00fe3cbe2cb8ef18c5e1504262407f831603641d2929127460f0487d849900fe36e42688e31219e3c0274bc8130b46166c2cc83c10c5e150c2624b2986c613841c189d920fe1a22436c2350c8a204c2d186dd0b2e4d0c317853f0a823b0c34483830aa336e4263438386c61384859434d94ca144c533424d86c60d4c10f8e5e846b08d42fa8551046a17ac6b986890bea0d341c185050bfa17ec409824d052e2ca46eb8f512a3e21b420b8033182f0564a6d486d89fe075c4364b29804a0da40f1886d81da124c26f4689980a16c45a344df889613ec0588f48869b4cf43c087290a0a1a24012834d0b6e16c458c8b11293a2c821a6c505180a43441a6424d8706136c11a85eb1ae614142fa85fd0bf6191440985a306a20d640be81a301da21b424984df226e00941268aeb0b66321226fc5050c8a1b7420e824d09bd21b626d8645046a17ac1a8838306b2068c6b985050bea17ec2d18689004a1b7420e872d09bf18bc27d8c04870719141b19085048b0cac1228368869b2ca443642358b46191411a826f09b6137c28b834d0b2e1bac317853f0706147c23584710c324c0c9a284db0d1203841b382f910da2ca42db85b11d2e2c42594d08b1de10e0e32285a309be136c11a826f069a165c29f8813043208747d48dd7041a05640a98e94869b11d41e1851f003e0d341c180d50432022c0e2c341038909be2cd859908ea3b1a11ac4db09be1914a8a90a3068208d41c190ac846b136ca8a84df21460d0414c86450b46165c29f90bb046a122c59442358b46186411a9459088e00946eb423584fe3894191823506ce043c49c824d04de2baa594c6450b46165c29f90bb09b6545426f90a306820a5c14c8813092603b430b8b291d02305c9cf4e8185fe3cbc1814c17892614fc012836903be3de405e8e94965314fc26d951504fe389411a90d91652154c88d81b51d02305c2878ba0a177136c86c86d50b6616dc8458ceca15b168c89b807f25320f0c30c9303088e0a3486c8b290daa0f7c17b85b306ce3212851c18b0c8a204c2d1859b1caa16641ac91370c5e15040bd81a30dba4a6427d8e9501d6036430c832305c60a3486c8b2907be0144843cc051ba5137e1b184df13b2428c28b8fbf210b421c83c87672109428e1b184df2a291d6e322875aa11b2abc0a58ffd19aa2a926ebcdd70b66379a344c6891bce177c2db8c8893b308ec7da8fdb0b6616dc4ec4551864a0cac99e87810dc241e419c8de70aa216dc6424b29a1b20a349dc823490db2ca4436508b9e16177c66450898c72142c8ad5087993e16c463f5085938216c44e5507d9802131a83ccbd10b622f6a835c5fb077e166a831c4690db9417631993371e9541360ab8c00a08b144c31e87930e62518c2b38dbca01f191424c862f0c6610741ac83a502da) (q (ReplayFast.packedGroup 6 0x1861b180610c8a168c09b86eb0b2e0d4c31787d1043e4c9428b41378b460d8c3ad829700fe005c31c80610442186418b864510260ef42c68137049a18cc19284c702764f4ca708fdb0b66290a110c6450b46123428b851f094e087c471859707ce1302030c07f06c6005c32288130b46018407483bf0dd64d0c1a981830036049c03741c59b2a25920dac62f021325ac263406180fe005c1b186451026168c3ad829700c2186408486eb0b2e0d4c317853f0a821f44a34927529361c1c0bf803307fe012c26341099026191403f80170b460d8c3ad80610c320c5c14b8639077a163408480d5234206640c08973044222ec16781d105f201540e2813b06a60c949e981b51341088603f801710260a5c1de858d033219141b18137048a4e7c0e282a1098e1dd40278304838b18e400b87d106963b641a28965036b08bca7041999e763e220c0c40300961322084c8130c8a01fc00b83630b461d6c14b8061077a163409b82990c3203b43838e5f06a60a841958dcd110a3b649bd81090b5104de82e863506a63cec3e88e5f042e1b02030c5a306c6005c322847d00c21bac1a987d11db20d52030c07f06c60f9ca8a4017802e1414904807f048204dc14b80170c8a204c2d181b501b212341df84711f8618642cb8517260618bc2a0850100c206046eb88130b4621547c341818c5e14040ed9559033202e474a40618c5e0a5c2d192c7040a06047f4806107fd06d6322807f048204dc14b80170a3e086410e85a3036a18648d081c50a2e0c5c31c82c50a7e22ec16794610b2e0e9411042c5802e3ea46eb41c59026168c10686c102a63a54a5e8032836b01fc12080170a2e04dc28f8219043e141432285a3036a14fc4a685970b9655141f381c5068906d603f8017091e04dc14c851f043a086414b8fa9282a375c30b8e8111e2083a0ccc54104261c440ac8e94826f168c03f80170a0a48248358e550e3d031e246849501d9005e12082df018e0a5c14c86390c8a204c2d181370332005c29f8fc3117617d4a30859705b218641d283170e0e06d4110c221058a45242f18c9e858b126c2878dbe844353841158a64802f04dc6eb819905be090403f86451026168ca8f80170bf60efc6b84017848206640da951f026e031c03f82df052e0a6432288131ea20c8c2d186190f92005a0dac17d0961005e40985a3041e084c0ac8e95002e165a0ccc13705be031c14b82990c8a168c0cc88bb0bea0ee416c8f130c31066609b82df018e0a5c120807f0c8a168c1748199036a03a42fd83bf0b1607ac30c86eb0b2e1044981862f165244e40bd813906a606cc0d78400836b0b7c17481370b4608d42f581b50dd6453422341b580fe090416f81370332031c14c881305d20884076817d0c8a0d4c2d181b503da00bc147c42d088d08862d1832302131864084844e83330ba409b80c7273e0b7c03f86450b4608842fd83bf0c324c0c776905b033108861748137018e4e7c03f824105be0a5c14c88131ea2460c076817d04420b1414783238bd608d2147c5a30c320a3c19142c58532204c8c180ed03a60a5c32290ef0b461864162832285d304dc03f82df0c8a168c1e582e91bad06d611081b9036a100a1e5c5fb077e162c1e5859685d301fc12082df026e526c0638297273e3a0414c864510263d4408c817d0442074c162860d051f204c2d186eb05d20a3a162d39f1d020b1430681999026168c2cb82e91d2904de16f80c7053201fc1208645065604dc0cc85a30a7e17d44a68597274613e41b441999026168c01283690b16078c076808503324ce41ff41999026168c66d8618826f0cac16f80c700fe19142d181990e8214fc2fa8597058a4e8c09b83688e8300942234315862a34ea0ccc2df06560da403f85a30c8a0ee40e4832b0482031c14b829910261d04ad981df033217ac1628d718b2e3a5442ac08307fd1d06012858b1026168c07680850e8207a400d828f07fd1d0608c885e8b1717ec1df847a82333d44076870702310b7e03f82410c7219343c4874d091a031c14c8813092a03b40be864508fa0b7c1aa84b10b46375c29f85f5129a165c1f39515068218d427c8d71044112c60eb955a86ab18e41aa84418a1e456a1aad08922b62d1c18ac5b3163d08d6acd823485bf01fc24680c70532204c24a80ed091e11f41208645065656cc2c585a307720da40e486390c9a1e0439d915b10ee423468f41998c7219343bf87930f021cec6b98199211a21da162c3bd09624e8a063c24100fe191440985a3018e020c162828da12a0d42063c5a3051a031c3068e54818f01fc12085a3018e19141278402851b18e42d1864d0efe1cc432287a1051a031c30c85fd046a403c60c91811d0209fc6e58de6858b402c1de8f4a855b06e40d08354851b168c322832b00fe0904063907706b2093c0d18402818f01fc24a85a320d609043228813018e166c80585fd1fbe0d62063c07f091e168c32287a1018e0cac1968e550882183c740949a8333347ca3140c780fe123c2d186450f420f9c1f58495048241ac409835106b205ec0be819901da17f42cc85431d2a031c383949a818f0c5406382df05c60a32063c737058e031c13f8054848301fc32285a3048212342fd83bf20d6165c26e885484830b14282807f0c8a204c2d1874109ba3b1c318834b06823cb428f8219043a) (ReplayFast.packedGroup 6 0x2dfc5ad85dd16bd2dfe2f085e518e92b2e00b8ad90b6630ca168d31105a1283600b8a0d0b66295a3f3c0170fce3142449c5e1162912f62479275122a224a1ccc017073216cc9e78bc887332b2c5718add073212f256fc01715be3172573c01718ea16cc5734b75845647fa5a8cc470bc22d4257ec5e70bbe2eda2d5c5ab15fa2dd23a0c74105fd16ae57e80170b6e16ac5724b75802e2b6c2d68c4496df311c2ef8c3a96672ccc5ba85df17012cce2f085e719952cb677f8b7d0bc233b2594d56528c52c9e2238dfb1643145c0124b139df235bc70683db1c392c1626381b309810f6684d83d91c092bf6a408afc94a329441a48c5896073d240f0850095fb2bf400b85b10b662b6a57ec01715c616dc6214af58c7a18ec60747ada7761eb2560c0b708952aa602880530425290e7a88212942305ec0a98ed6912745341fd48858c5218c41a981270306039c52147ad91260a722c6c4dd08050c5600d831524750d3667885e116fd0c562d194d11026156c317862920f90a4e2ef85e10f59067e0ab84c6826f4eec1494017833e005c40985a3069a284409b932f29a218bc314904d098d04de00b85a3257a0c545548a1104ca0d3400b819f026e168c409858d10be387c47a827b005e23722c6c8130b1a387c0178711110916362c693c11736051c570898c95530d340cf8e2d002e168c95e8a1104ca0d3418a8017033e04dc2d1881322e22aa470f802f0e22054c44281d906da483c108488595ea18e432687890e9a22145604af58c721934562c77f0f26053c43b91ed17b9221632687810e521b843bf83390c4a221421d8c91191e411464a4885896e32844424ac18a4a42242878ca69553217c2d4cae1157216b45b7458d8c72543c9e0434d833e005c1a685a9265e18bc3148aa90b1a131a554c5a322e2480a2d4c34d062a13742d4434d833e005c1a681c389b2070a1a6c315002e067c1a68a1101d64e9c2d1881322e2156c31786290a762aa470f817b06b12aa6246930304ae186453cd2b107fd290e29e829d001d284691d8016940734ac2ef8cf891270c2c17f434d833e204c00b834d1c3e05ec00d85a3062a04dc8b8855b0ac618bc31488e306b2224c50180d70185280e9dd93b306050d3600b819f062a0d3450185a3102645c42ad85630c5e18a429d902105e649440d3882306b1280e00b819f026e168c95e856304ca4f045cd844315c2288a4b9cbf30bce2d0a1a6c3150b46005c409819f22e218e409b855b257a158c31786290a76238c21382652042432c179817d07fe147c23e949925ce140c326878927821d34292834d08862e6a442d33d1ae61e046c78d1e851b03048ee8afc826f0a3499786290b46123c8b89203110a137409b8402910b204c2d18d7710f61632146d32f0c52168c247856322e22214201802305192216997848f0b46158c9ec8813110a238c0dd931f11e31f1c2234885a65e14f429d848f27b205ec0d28033263e01443e3844890d308acabf4855944a179c53844418bce2cf20cfc19f062a005c05686390c9a11043c4874d0f9216b466f834914f11f26508834915fd1636093816100a648ea220c6390b6e16ac2c6844116451dd6a5580248eb74e948bd47418e3a0c0a2c6c5b70b56120458941c38b465344409855b0c5e14f4262419f833e070c18a8017015a0d8c2d180170b96163238fce051dbe064c7da45cba6b213022d4c3630b1b08ec0b28edf1f6a1b2c2d68fda8387067c27041c1838639140e0419f862a005c2d1855b135e18a4318862f0ac609942c684db0c7202b4409819f1eea05ec1a985cb0b52022c0828ff68b5316a41a945cba67a1e243a6813b035e1cb4a878be514760d262878e7c833f0c5400b85a30ab626bc31486310c5e4af42b1858d09b618e40c580ad00a60144026827b0e5a0d242d4819f02fa172c9bb85168b97136c2e58c05297638c486a8e9d22b61e7c8c645cb89f613f401292e68b5306fc737889306b10d2602680531026168c1a481c702fa39bc11e916707962bf22c6c8130b46162ea688d770ab612c629e8db888030c2c44943cb8926122c0764315a902005a182c0d901d208f200bc3cb0656005c18283150b5a10046a191151f7e05dc6a74401802e0c1418a82c58b5a0b145544315802e0c141e5832b08020c5488a81771f7e2c9a200c017060a285c162c22b058a1d3c18a4305802e0f2c19585b30b4a0c142ee932316650f2e00b834b86962bcc2d68cb8869716942d98af4864719343c4874d06960c8c117852c86970d2c2964355a2b60b16162850f06290b1628782c4850300c400f8280869708ac50c43458b4a16cc2f18b12864726042d68a02862b2c842d68d42860b16942d985e515890ba676c847104dd0b7e68985ad16210b162d292a885332cb45828b2d19d62c0a072c0e50bb109be2538ea6849b2b0456842418c8a0d441a9829902fe4952042ce39062901fe337897e80c3129c31a401780fe005c03084d91026168c120860b010a05f412683fa810b01fc00b80610482182c2fd85fd09b2204c2d180ed010a100a126c3bd26723c8c31988691e950906030807f002e136432288130b46093403f8061002e090414b84d910260ef474b424d84de165a120c6451026168c2cc8e550c5e0d64434817b1d2908868e283fe826f4a0422740618c8a01841b182450645))) (q (ReplayFast.packedGroup 6 0x74203fc07f0526030c00b85ab27b205d45654181804601fc14980c3002e16ac9ec8acb0b46204c0ba85fb0bfa18347bb82ff017202cc16580ed11ba3cec1de84c70f5208820bac5a31026186418f811920d6166c38383bd0aa101fe2d593d915960a4c00b85a300fe05d48c783e9030239520bac07f0c1a05d20c0c60d00fd05d6149807f063e168c06185ab002e06d40ba9275164e092a0bac0c30b460a4c00b802300fe0c7c0da832106b616ac9ec881302ea0d542cd836722de0b2c0c08b1b053506061e68035030213641f7823b1b9e3f6c7d88fb31b76497c7d6407f8526030c01185ab27b2005c2d186190bfa1ed40e2905b0b4618642f5881300fe0a6c01882cb1ea501fe82d801706b6168c0c0804d00a61cac26c929300fd071600b82930186168c30c85fd0f6a17ec011835b0b56204c18382ff11ae0b2c0e29275016e02f415780ec838b17ac40985a3038a0a6c79d83330b12096c2c841c59db6005c1ad85a30036060402784d926c201fe49f823b1fb606146ca807e836b18cc31693fb1ca903769bf94af0b31030e06185ab27b22b2a061c5ab091a1254011829327b2030c30b860b01ba0e64141871b22aa0944103937f099103763058617102606d417f8307058e0b2c05c80dd018d030e14985ab0046005c1ad8617091a125424793d91026168c3a087dd058e0b2c061905b05060134029872b25260712061c813092a123c3a087dd091a0c1c46b869901863b6c9b0801b038b145c0e38fdb047606140e28fb6838f136480881c6855f00945938f431bf90a6e79d825b02c201ba12dc4d90981037640985a311ba3cec1de83890dd64a52042c96501ba429c4b18967080e25b2011c0230b5602147eb8292849700945ef836882f30d1416f85df165e16b46ac40238046020414985ab002e02144098e1f02f22b4a0e9c0170b5a30d20bcc02f0036076479f408195ce177c3f34023802e0a4c2d1802306b602142d588130aca020470f8a4711ea525400d802f0e22109c0bc831f06421c1c8fc91fb2ad2469c26e8e05214a40b485580fd055d05e62d582931026387c00d85a311ea291c00b835b010a18642fe829b0a2e08d412580b301da05e48d3929315b105e60e981792ab508d6017801b11b90206040860d077d04663ee829b04b60d9a040c3bf0bfa17ec2f58293004602142d580810b3a08d2040c5a31026046407680b3060e1c6c040858c8b3b005c40985a303aa0da42ce83bd1e8602e435f83068f6b1f7414d825105fd0efe00b85a3004602142d583bf0b460a4c30c85ab002e204c38383550b360ef4565855183aa32821aac5a30c320a4c18f80170fba0a6c12d8d1284170ccc1f440238526008c2d588131c3e1234a40849519d5008e011847d0c720d52011c617052616ac0428813004617ac2fe820b0aa230ea105c5ab092a12344098293010a008c2fe80ed0bd61ed411a801706b607548aa8d731d020a0c17d804d00a6082c119821709ba37dc4b247b5802e0d6c149808505fe1f7446b85ab004617ac00b893f03a319343bf87931651008e00b835b03a22b2c2d18023091a12541718399050609449bf8a0c8733007435f8aa91d021cdc3f841d185c6005c2d182ff0fba4dfc66d859a80470fac011859a810b0a4c2d58085092a1ed414985a30b56021424a832101b2035c30c86032902005c49f864d07321e02042c0851a320a4c2d185ab0f8a123450c8563265e18c40e8836715bd07460e882fb1d0a112250cca191a33005c04285a30b564f641dfc5fb077e41ac37587dd1a270d9c56547c5802e0a4c2d185ab010a1f146898175052616ac4098e1f005e006c91d82f71ea62b7a3e2c5ab0526204c6898e1f0036030c2d18017010a03ac0ba848d0c320c0c2f584790f8a4fc400b86390c9a1dfc3c98d73165216b41754d138526168c2d58085002e28640bac48d01d617ec835861905364be40ba4cf983c633e427f86331bf933e60f1850087331ca41cc43e985ee0d9a042c2930b56204c0428e1f07d233ae56f8b1b805e006c7a98f3f058e077c0764adf802e2b4e61a85ad15b10fa6a408084849714dc56985fd04960fa2569c7c50605021650c85ab0526204c2d18acb010a1c1c07685fd058e186417f8303091e1c72042c5ab05262b2c00b893f0c9a1dfc3c9835b15be2b4c2f5808495a70b8c2d18ad30c322c6c66dc3eb141b41b484782b71c090216a318505141a021258dcad307ce186256fc5ab1596005c2d1860d15a62c6c1de801706b6328410e9514941b00940f1943b0a050e6656f839914192c6e56580170b56168c56983e71635328640985a3194239541b44b1b959616ac2d1801715a60ef44098b1b19431f7473391f89637168c149801706b639546fe8367004a55cc17c84471d161f9a569c6eb0b361f741b34a19802e28642d685a515c5286669785b314322b4c9e78b1a95fb0f9c1c445a990264cbc18a862f033e3dd2175c50b05d50a4e149885f0b522bf414985ab0b46123c2b1942726fa4cba5dbc5a518692bf600b8b7e85272edc1498bb70b56005c2d1848f19422dfa572c5a50b662b92149cafd0b5a0a4c58a85e7158d332e52785df14b516a65db85a89943113c2b1828d80a20a3257ecafd0526346261dc0c703ae3c6ca8640858a1e02125dbc0170b564f645bf43e98a6e166c1f4861896ff) (q (ReplayFast.packedGroup 6 0x227c45080230c961e043c4878b0d5a1d3437a852d1cfa0dcc22b81030a0a1a048ef895d0292451463493191e4e07240e341c1801631540b68a5b032a053c9e78c61038231a211ad57f22b2193a0e0c22b1e4e445463787810f12129c356874d0a5255fc09d8e11188d05b60058c690c7a008c324878902da311c0e08da118c107060058c6902da311c0ca815b0382315411a8b5f0bca246c63a42358c7a008c9b28223118d070631e80230c921e243a682e882db002c0b6848f28b22d7c2f2871118e905b600588a318aa178c63a85c30ac6179c61b823516bd053604087f4827f34547d3856102aa05747ba400b829a0c6c0058195004604fc2f0814d16aa2ce45ab944f0d12288209fc64b0f161bd43c4874d0efe1cc43c08729085e062c3a3816d109e21445e18bc5146e253c1158e7d027e14b41b984572902040c5e58edd0b4e19fa0b6c74702da31649e78a5282db1d1c32587890e9a1dfc39887810e762944a279419093604eca40835b14b21a74192833713de0db426d8a4d1ff60eb40e0816d1cf50db62c4932f04f60db429d832314a90c6e0a6800b0046192c3c0878b0dc21bd42ee8b7f179201fc62e869f155e189409d8c030671070e2e185ca829b008c32587890e9a1dfc39887870eaa1e043708195001605342f0818b03862ce45ab882f1236520460f863d0f6a28845ae8b51045604f41d883ad0a5a13542428edc8387008c32587890e9a1e0435681950016345481186e50386102409d815502ba0c6c7ba8bc5202a1582204c8d71f4d0c6e31e8d15027605540ae84bf1eea1584132950f146e08ac2948f27178d070e0ad8f1f28b2359c9b09036829b002c0ca80230bba2dfc632864b0f121d340a6834914ad053605f815b0426088c9af400b8046254c00585df0b3a312c5e093cf155e293c626814d028204ec32587890e9a1e0439d888b111e223424d948118a61a741938c2b0386313c7939317221a49ec204942080171674171802312a619ec32585df19961e043c4878b111a222c5e086ad0e9a1bd41158e7d06e614b4282845715ba0c6c005867312ba05248a2931903923b644228c4e92bb192c3c086ad0fea3c54100467b8bc2177c447867b16a5254e2ee85df18a124ce7d3902311af09ec0374769a79a04ec3b44899a23637723f7d1bd0e0e3b1407647e79c3e02b2041c08300a91f662ef8c9286db4c5c8868d9f0392101423e836d05f611223e2c5df16c91ed6997848f0b1214f48d9844e8f534c6c3f74747815a1c46997848f0b1214f4a13945904f914a673e852927f9021676c914501091bae98e86b71b711b9668a902313b11aee3e383fc8d6f0cc416583668d3f02fc99845ef894e1b9476c42e98a1e45a2149c5e10bbe26420cac2e9032a0a4c2f0898a8527008c0ca8361052625742ee89b9047608ac2f74293832a17744dc85df0d7626da0cac02305261adc375864b0f161bd43c4869f0f021b840ca831905be3cdc51b419594422ce41128f370286065419f46eb8bc22ada35bc2930bc21a2642f8b4e85bf192c3c586f50f0e1b1418c91ff04da0aec0c987f485270b7c35b802306c208ec2f782250525065615881948bdf3ed43448fb885bf1adc011864b0f121d3434f85dd0bbe0b7c57188991136295c5e48527028614b422b85ee8d6f1adc011864b0f121d348f5867b0bbe08bc296847d28b22f043b38c4a8d773f5c05646b78046192c3c4874d0bba30cc2ef8639045e53ec2968c510a0a11f435b46b1a26a009234cc5df15791a262e184e08cf702b42e185891c3e23d413d8fe0846b09e405682351c3d17be0ca935b01fa19fa2d5c2b10f6516a61e98e088b4f0eb473d459d8bc2177c5a943b18a6617bc1d88570861b2b845b84027804e2c6a185c30b06190a6614c85a68b2319046de458d81f21ac22c4c5c30ac515462a18bac8a8304546d144bd805e1c42246c0950fb10efe02c9192856b00ec15a43bd81f61aea038c3d700e10e6693388e486ab4b8c7c34345a5c61d1a191d2e31f250c569718f5285d326f4634822f1fa50b7e4a985dd055f08ac1178968852708bc4ae426fa126427c1e790ae849718ac7254221803e1a22105c39319fd07f6137842701d205ac17441d38bca2d3a0e8c395072632320e3ced918dd071626e90b4838750a49b182230172149c282867a83033cec3d44179a79a211493d8cd482eb15041de84ad1265046617e9368810b07240fe408182764d8203fcc5d17924f3c52b40238b56008c04085a900fe168c04280c302f1021603f85ab004602042d4848f02f1020603f80230b56168c0428081018712f493a84d9089e1f1c2c8408180fe0a4c2d18085004616ac40980811c3e070c2b1801b0186082c56f40c3a9a218649ff91a714f1021630b80850b56123c24a801706b6030c38e807f00460a4c17183cd03a62b2c0e1827b04763f6c8d38fa51ce636ec7d680430f65021630b82930b56123c24a801706b6030c38e82650c72123401188130e820b2c16380c70232387c99781c3062a077c3d394450476469c037851723ee021409d92e90f9504662d5848f0101030e30b807f0c7216ac24a848f08fa008c14985a3060e1a5c2b184c909b20c8a03fc5ab27b22b2c03f85fd0bd6008c14985ab27b2060400b85a302321834061871b05060bec94440c3927e0d6c026872b2526) (ReplayFast.packedGroup 6 0x32fa56ec5e315b9293e527822b1fa6313265fca4f0296312a63acb8d185523364668a2e9597152c56547858a8e1e12581c01b16050b762a182dc9237151448d4241865e0902521d0f11485137e06884de8ed70f443b54b0381b62c0a61dc09f1cf11e76730879c856744fc159414583e205123efc09d0fbd0ad61ef82b4971f178c2858b88880310041ac4b8d859e414459c801f26c23ad4561c0cb1e66109255ecdfd0a3d2a762f58f8c947b178c42190dd0296289a451d137114528de55e8ac291871084012426f8a5206ec13747ada81e28dc9ea42e986da230a090d495024107161b181c482431624056812082b30cac7f98368810702e40ac808283fb17ac91c412198ea18e432487890e9a1dfc3988793024216246c585610a760ba454e85df1912356465f83ad0b2228f40fe936085d3158429d853d0c5218c41748ceb024216248be87ad0d32332254ecd59248a36d251ecaa5249639f234cc91526c219966dc84e085d331d46c585890c7219243c387550f161bd43c4874d16661a641748a3d171e2dd454442e985d2199251ec5e1170e51545c647e98692297a332c5e716f221a451541218c7231d432487890e9a04846c583370cca177c1a48a7e8ccb0d24549433799ee177c69241218c7231d4324877f1b162a7424d85890ac2136c29789af0c4e30ec3c0872922ae158429d858918ea199402287890e9a33ac195877502ee31d433281211ade177c51e8d2f066e0c9c3f587e9200a300c8044a3d869228f26b7c14f1a5e2a241748a7a953b2a742ef8bf3279e2a0254ec14f1a5e2a726accc8f0bbe32b26a7cca30bbe323261dcc3b0cca378c2ef8df117a530ee5328d2f17ad0c3e1878966850b0a1461d8dd096872d048ab8b4299f726bc2b042478036057c123482199f64d8216ec32d1041097e3228e2505ba447412f80eb1c9503160d880c49a63087c76c4d2f82964f2475c8648888311045f147458c961d143d14d27a99628ca449c10f060d1a664498699158d224e2f388929a33179c5674d139ff63814158906c99f70c4c0fe4ceb9b16002a281c0e903ce140a617d09b185e30a41d68c3499b708740764cd9845608d255fcabf0bce2c2a665c64700c133267cf83688d931b240564ca18c2a1122570c5e30bca2d4a55ec5e30bca2af23e2cc930bce2db2186c30d15c21f1263ac5a32006008a561cac30bce2c422cdc5f5117625343ee91230b3531be3968607050d202631e880898d33dd47c84c619932101c65b42638c6a098c79d4c55891e0ff2629c0e9084d311e48294070bb130ee1428de1054a37ca61bc53f1e21302e20a80ec98070dec9c48d609797170430c4bc58376372a08cc0510231213e6ba91008b7f16fc4274bc384563c9a1fdc7c707f506569b08194976f08ac55641bf9eea4cba0c4c189037d2eb62d192bd00452e167ed8fb496ff0c5c75b4b7d8792240a5afcd271a6e0eb466c41eb81d207aa5a8c22b14d12036271880c96734144027840e9657430402780470182111c06c944496530edc2eb4ae795ce4572593c03308461c4a58dc6e5013e3a447e780329627179451345318a6215ca573c62f18151aee35d844695bf13a48858ad3893a3482565cd7527bd2ade32d8d0a950f2414952932c94f3370c7a383dd1c5d296e247844e94ab039c87c4a53845625ba466c5e71509078648289bd0062233209cc1e10271294696a8446948f39847a484fc93df36ec4f78fac9283077425684230a01240e31586290711102631984088b7315142dc891a818b03140db8212919b15144c843d587aa2502421c8430bc617945c24847919a33242f38b7c87ab211c86683d52185210e5cb85e719f520e64818843107128de2f293ea943330cc5db8c38941b0edc37249f38a1e352a4f7c3d31f5d26f61e29407120a03ac072431b863636ea4c8d59d0ba9262e6d9914b0065246e20c85da91bf4c9427e48c38142026c74688de87630ec459b40039186358c1e988d10006246c0fa8eac92db2414a03934e92d3511c77583d31de525766c28d8892a73bf49df8ee892373af41e98ebe91af35f41528d7e910b14dc44243e187c2235c1ed83dd1c65235e71583df21f91db69d2876c918f17d44a68fc91175228e2fa8dc68b4f435c39685a71c65228689b9393269d15ae4b2856a90a30a6485a471190a2377226acd9709aa3b546cc456b8a2e44122b4c5170e21159e2b385690ad642822b3d0270ace40ca44fd0af212610f4749488fa07e40e41e79042911b22ec05a85c49117426ca478e0490a3409c1eb902a909f44dc2bf934e8f6b38546d78e208e23301485946e58bae17640508e9087c3435c86683e11c251a7634e943f1baa0aac7f8469da03e34c47f1468987a6410233dcde520720f74821431b86363eca327d06720ca0f4c6f745a787ba4a6487e459da5d60aac81c83d3207d14a65898a8689ab0f741e98f4086db27cc1b694711c051026318838887632c5c2038b2a838f071c847436da8863caa18dc3dd1f590a3e85090330ad642f20e3ce0507a6426a0e0c7450c9106567d38d151ace4304028806f2046030406c810b051d05b61958db31e9502069b98e951f11002e0e381c1001605b452d822b032a008c0a793cf18c204fc63482651e4e1fd40408c6e838f002c63a81c1085e002c0b68a5b029e17949e78c610456)))) (q (q (ReplayFast.packedGroup 6 0x22ec1c282d70a7e457406e8645065618d479d815f059e01844a685f5226e165c30894270992145c27080c50a96211c2f28b8f07ad0e1606e894d0aa2227c1c284231c022d2a44fc5510c8a14fc8ae889f20ba0184700489f8a7e457450c86450a7e45742fa84a7113e0fea2a8c53f22ba17d44a688bb28c210642a8889f222e28642e08c3694334cdc570489f8a7e3c7444f4551929a106429f85f528c245741a98551113f091c0cc40dd8a7e381445d85f5118e1f740a987a11caa03742cd862b0c32286444b80e1273a0d8444f8c2a9c0b17042fa88bb0fba2d2c61bc62b186d38062e083b90c8a166a6fbc27f1bee4d746f9472d87c24b343964df790be4bf26f9c0ad04fd37c69a986310195074e13c81d31b7224ca6f7c539059e4e346f2c91b0629378629f85d705ee09fa6ebc7810efe1cec3c981fc8aff15fc9c94487879e121a6eac6f71c4d37167e08fc707a63712449d2811126023a6e8c0d72565373693582a09ad33a246b483d31d0d372e02c805f1c01371e25f83fc9b87409c230902e920f179c5c147bb845614b23c8c2cb05b9092612487908abf157c7af855f1cda3ac23a0d3bb053a1eec06b874087af0f5c4834b8b8a162e2a3dac8f51c3200ca1ebc7b507ae0f748624dbf8c5e4e3479d4dbda646213a3cdc50f0f3536be06080510ac5368e95287c7078e0e0427d4d998f8e23dc22344b18b864cbc70894d10961365e2f6814e9033106c40c479b8c821e6a6c7c3cb08951e6e8f6879b28a936269c78b289b0b04fc0904d7f8a72518209bc251026d35f62858ce49aef0f2c2274d759566052c69c4d719a6e052c5584ac7973a052c51a43538c8a22ec88b87a084eb053c139827486a30d449d383531583039c0c14275829e09d45634969958225c4139898892bb25a44ae4d6f8626359a698d3f5085532fe3e88d31169d30c61ca8bf0981721b47a7815f09912f0e89b844c8f73126c287917880fb4d34a30807d26aa3ca410e87b8969f129c46f4ac184ea535a4c8cc2f10bd228e20d915f27ce264400e80468ceb07cc90040e5882a0392301c22d10bd16c6195808087f7228c4a643c5891e030a175d11b24c60976088844e849b0fec22342478172091a119c0e701d2180a02ac0bd02ba01520e9c91b08320bec226409f813e38da0a9c00b0c02054c05f81d31dea18347c641d38c02054c05f82e303e2152c119848f092630a42d886110c2e376c9f092630fba0d6c0e992931d2641c401a867484671804a2c815283a702fc38d8dda82a7002c2a58c0b091e054c2d188c70531054e300800b1816123c24981d3045a4b8c23e8ac10c2e182c0a98361011e382483883610a9609fc7ff82b1211209320a9cded045a124c245848f178608cc0a9825d078a18bc3188b4b13aa136c88490e9220a41242b782ea9583184460541538baa176439b8f5102a6305c7484233969e08cc5604c2fa84e2d645104c0b8c02002c0e9942716b218049718a2100152f0e29f88bb0bea25345a78737082a3d425acc419088d0b2616493e096af18bc74881db26a92d5620c8032845b4d5c317822c969f305c0a98ae48f3b547c3ce44918922460a2ccc5a107da16620a9c1d902a608325a0c15f29b52c0e79d8ec095cb37b42eb82d700652b062eb85d50e6e302a116c41b28c23abc67c822c949f00c4a454a219582237250cc15f26c11b762f28b66853f0dcc3be912e84bb0a7c9dd825d0bad096e26c86dd04b5180650c800b149e18042fa853f0356518451085e516b22f0c5ab4a218bca2882300cae50c0128663008a4f0b62152c6148a4b0b46002c2478a190bea186449f83172911103e167840f123602f418a46018c02002c5278b030fbf0b3c48d8f8d26460dac30687de96072c0c5a04b438c6207f25a0c6390c921dfc3c98c310f121d34a738a4a96071804527800b1a4a1c040058a4f1606123c8af4b03949e002c300841b129a34946d984db078e0d6c6174601949e180431c85e5160619243c4874d14422d6459ec50b1cf92c0e005914b094e164c5a746018c0218e432487890e9a1e0439d8729149e17945aa848f22be002a560c2d70629180631c85e50c921e043948cbf167a2d041ca8b42891314fc6928d59083636cc71a92f300fa0b340198b030c0212245604d59817a4f9a0fece3903fa4f8a692c41b1d9d33de20d84a7265a4d5410e937696ab28845aa8b5917434f345d08cd4997f28846978b54974307cc4224b8d894e51849a685eb2ac52e2e2878a9696a300bc0f44a4f8bc6293a56ec40527c528f656e8017024228f44668a850c721bc4649832b19ee2e2c18c8b1095bb23340908a3d18a11e161988784919b2e342f385df16a2048451e832b119a4c8c56e8aaa919b28f409088cd1faa2e825a8c121147a2d447e98ca8971b002c2f38a3d024232fc6928b8d16b534960908a3d186532fe0908a3d00fd2b760118cbb065633da51ecadd197e0cac2f180170242177451e949b151233de31c864b0de21e0418b86ad06d20c1c0e48e40947b28f465f85e50bc62e34589822b1fa62e1a65fc5e314c208ac7e98c8e947b178c51e8ceb0bba32fc5444ceb8bba053a65fd3cf19fd28f62f18add0242179451e8a6117a64f3c6464a3d86564c8c51b8a3d167d31d60a5833f0aaa12ea570c53f1f112b762f18ae115ba002c5e090dd18ea) (q (ReplayFast.packedGroup 6 0x2ee43d3879126ba1fba42eccc10f2221067f68c788fdf17946ad47ed859e1f5e77693e120b6183430b94271e691e9e0568d5b0f4e17945dc47a78f22330416785e31a364c4c9f047919abe4d046af87470bba356a36bc363125d1b0e0598f9d2865193e25388188bfb0b1c18145fb83ca2c9a2e7c0ad0b63170c43d45ab839233522cdcc3902a630ca2cbc50f129636d22c0c37908721b0c8c480a68aa30074448444189ca145a215cac71699100620088ae883b057c79d4401880222ac84b8b4c88032cc44558bb4870b1ca43708c74866b2f941c28cdd066a337c64084010bd617b467080b51cae0af45bc8ce3015a29cc57f826d2a6a0c643c0878b0da21b8437a82f5067e07e48ff44019902100461f832b066a385c1c28cdd19c602b400b8e2914e619243c086e1067e04ec0a58ccf083a331c0ca88cb180910762ef8ce10bce4c8c5bc4401990230fc2008371065609941c28cdd19c602b400b81211c52192c53987810d5a14141c28cdd06d2072460287ed11963b0c6674401987e0cd470b838519ba338c05680170de229ca1c2cc81070a0cd466f8ce30b4a17945bc8e1715fe09cc36b83bb864a4c8a19ad48119ba0cd42fa83858bba338219ac385129a22ec89b83350b7a210478c87dc866b0cd41c2cce12902177466e433599ba17945bc8f8d1901079e0bf85c303ce048464581e71b16158429d877483cf05fc2e1833503ce11041c2832b177d0ea613d832283cf0cd40bf85c303ce33341d4832b070a241a1d4c17f0b8631240f3c17f0b46170c3258781066a02b40f38855070a0cac52641e782fe170c37083350ab209942de8339067e0c9409d814b070a2ccc09b81e726c22ddc2f38cc4870b0da4991836fa2c6009219ac17f04ca170c05685bd080a0dbc52f8c8719162baca9a87810dc20cfc09d814b18fe4d8419a436f82fe170c5e843358dc21cec19c862527c6320a153ca7b0bbe29c20f3c1eb02fe170c05680a11d5610ac212853901d603640748b29054e079ca09938e854f3aac6c5842a83d705fc2e180ad0b7a02840f5836f0ab20a9c8c580c90d8e10ac21280d901d2498c594920d00a60d6c482836d10aa0c1445b42a786b60e140bf836f03d6170c05685bd120a002c19a92630e3a0a9c1d48c2914962b641b693dd0c9e35a4155846723ce36ec0fa8da68753182417b80b4866b0e14005817f0b8602b42de80d501b2109401783a9066a191c9fa43a9859e54f21c2c17f0b7a170c482838501b210942148eab06b60ea43038f8d18710ea62e180ad07523b6c1538c38870b0dbc0bf85c324c616f4482835b070a0ea61b68c48870b05fc2e18467092d07ae2e180ad03d60dbe6c58ea883d715640f381eb005e07a40f680d50e3a0a9c1d48024854f395c1678609060507ae2158425158607aa0f3d18b204234d4212417fa98a05fc95e842a82ff05fc0f386190b9e156a0f3d4810ac60a9c8b194c50142079ca8f81dd27220ab498184270a7218342eb42ad84f609e401941e78ac6046415384f922c653140bf81e705c609ec19182f725ce183405a916f06de0ab42ad436f86b64ecc5f485671869079e2b182a706de468481081e686df0a9c8b192bd00490b9608e816e855b18a4318840111c50a9e2ad85390f4d092622b824884bf3d0c1b7417fa57a097a09cc17f0271097ea6293ec844b3fe4701902b213242c415395b4820f041c38e41ef83de4cbc2e1853b0a724fb41ff41efa90224149ae916e833f06447c7417d80be026422d91d682eb0a946c64109844a49c2062c725090d018601085a31026008c00b853f117625342fa80610f42165c12c837f018a054c1dc40c5894e4cdc0cf803280c3008401185f5002e22ec030815f02ae054c0628b1b059a393a062c0210046168c00b81530b35018631584c6804301840058645018a4d842a5806100160084062817527a204240be81ef0f2201ba0f7c061004203140ba80b904be08420bec061004205f412f86be82fb152c0308a4f004205d408493d111ba097c8aa410980c2002c0848021018a05d42a584c927a2091c0be84c700de18cc0f78297055a08320bec10900c20084005851702fa556c12fc1c90bba178c1dd93171a0d05d62a5949a821303140108061098e4d843198d311e4a145c3eb864b06c60f342e090b91e621dfc77190a90bba178c1dd8f170e62164468340c580c2002c06284c10952056c0af8363125e0a5c8f58f4e818b055c0af8061001612fc0628c1910ba25ac01991ad28c90316030800b02be055c25f80c522fa16c2062c15b06c617ec2fe84bf0a9603140188a4f05c2042406a87ef23b2152c1a785810c1a415c7ff907105ca24e2084c15b02be469c3068b4b079a1704704909320ae3ffc838803d05ca16aa062c4bf02b647ac0af896b1f1100860308021094e4f2c99b800b018a3e240ba8b4a818b00849e5896b26c10086010862f11ce0422010c021018a123c5a540c5a382008499b854b00c2054c31a8f89064a359ca2c813b0c961e04370833b2a310086030854b0c660084a1391c102a63cec14b80dd24ea031206ed4cd249d0316a1391c11e76556442f825f04fe0b72010c4a90c6601842479063091610b401080c51a2a3cea062c15326860a5c303841c80c314fc45d915d01ba19141c282d7065618d40308f3b018a38042479426818b) (ReplayFast.packedGroup 6 0x40b47908041204e0fb40988057005e04cc2bc83c680830ddc1cf854b20b6015a009ce7f087a010c0848019003601347ee810b2062154c02081852036239478a82770cee004c0b34185830a409c1f7902c8083062c0204185887a010c0088f95074a0ddc2c1839f205a159c37d8ea10e0640bc42484cd022f015c790410b831602a404783f9205904260c5810880f3116422b90331d4240ba008c18b015200446ee80791e4206349038ed2821302a48d34079802237740c580a9205a4afc90a902f00820fd408240418152023a008c223031601a40c9877b1da640b4093810b205e0104008818503063bc407483c907ce0412008c04100d2088c816810b205e064c769877b024e03e40c5902702123d8c08b801102ca12cc76c902527ba00f41bb81610626013c73f81f50b021dcc21e9029085e1b1c815401186d2049c034902527ba0614497950d09ba3d8c6e1902f0446083c0f880e701f201640e684b3204e0ddc01e80f900b201a495680110e0a1c340ce88770cc219c412983a100f209cc7ee411780d2088c3d3410980d2088c08b877a808301a4111902d021640bc0c98ed30ef603e40c586330c5a18c40848e7f006e0d94195832d204a0ecc02090271b860f6c07c81f5205e01640e6827c8083049c0c187d101b63d8c0fa858120520dfc3e39137180216647ee86cf008240621d9d025006e01a41e693dd07ba44dc81592990fa240a41898f6303e216021b2c0690446064c769927f0ef509f6812809300b2197c956410980d2088c08581931da61dec07c80590316042413e91f68023409c80c91a52a9200448e993dd076509f610d8f63012a013c04d902f024e0cac1968f4b02c20dd40f88a47039a329c273902906fe409c6e193dd277907362898095039a1a9c28a419d85b20be4095c37120350426318862d0fdd02a6794902f01523e5408481058a4640aa054c0d901aa035c79e81131cfe406c0548ed3020a1a9409583651ec607dc08f81ca8257041433b80d501ae036479e8e7f021240ac9709024820b02a476980d501ae036479e8e7f021a37740ce81050cd620f40c78f21026240b2054c0d501ae036479e8e7f021a377401b819d0c5a18cc082810920560344095887b015209546008375050609f42a582e3204a10f4970867d073d02a606a80d701b23cf473f810d1bba00dc089901b021240ac08280ef284a3f7448e82ed0cd2477c3c880a890f7044c80d80d501ae036479e8e7f021a377408281092056014ca128fdd204a2474176920525c104c6098805690bb148c81741cf839e048c79047ef8316397c3bd4365833a18c4316863301ae0b8c17383652031092e9088f9482173e540858ddc833b3ca4084902b01b2035406b902f08ae148c7ca902d021a3cf40898ddd1cfe406c0ce90270fde21741f6857f0792092c2bc485d820a042481580ef245611923f7c0d501ae0364084902b205e148c7ca8f3d0f2239fa0cec0d501ae0364084902b205e148c7ca8f3d1cfe1e440ce902901aa035c06c81092056148c7ca8f3d1cfe024c0868ddd00b2044c80d81050fde0b8c17682e71fba40645e6877d20651fbe06a80d701b2042481585231f2a3cf473f810d1bba115c08280ef23fa1d920cec1092056148c7ca81132036035406b80d91e7a39fc0868ddd08ae04141bd84350fde067433b867323a61bdc10188418a0e102a3f7c109205610d408280ef01ae0b8c17682e71fba406499085c70e411e4621e902488cb35ec48e43db8fa23d8a08bc18b0fa1041681681092056041481883db2049041623283cd0afe40cc084902b08b211941e680ef01b2035489b902520520f0c1ee8099086200bc00f8ddd26ea043c08294111f2a406c73f8f21022e016c8da4465821240ac81383cf2049045e78a8d911fba3b4c0d8915082130424088c60b2065042e0c5877b0326485c76941098f2204547ca810b1cfe04446ee846501de045c80d902d204a0164950866b25ea40c41f980d50fde4f74084916d226e40a497882e323151fbe6ee8f95107a1e9e0c5877b0326476476941098126377402c868123be00dc80d94251fba04241df47919e5240ba3a8c5c301591bb605f93e68973077436d41db83b612bc9aa42ef84f209ec634416980be026460140c38dda030c3c88c251ae22ac411582ef0f4e34dc6608b350972099413d833f0dce1b8435986ef29624ff41b980a303920c5c181941306d23cfc9dd835b0c6205a49cd8ed3265e39141558d828973030c3c88c251ae22ac411582ef1a6e33043f7872f0ea24f3425c85271aaa12642828f588fdf08ac37a86b506e62dfca5846ed85de210466040c38f4e1bb43f785c3091e4af406147ef8dda0bbc4a889330f222ac411590231b7e13043f792a517fe2a1c6b7954d1e091fbe66086ed05de25444998791156231e4195822b204636fc26084e113e6162c09f8db91e0a15641c4841115791e9e6ad8cc105de1bb42ee87df1abd1bb668d86ed0bc6356a376cd1b05de33042ef8f391abd1abe0dc823a85df30945dc879115621bb46b887a704030bc410086af0d661b8c379833f05de0dca3d3c79104562ac2376cb3517721e445588b751772309413687911562254437786ed0dc2179c5d9833f1a360c9463c813b028617945038d5b0b1604fc6a581950ab204dc03a84c71aaa18ac7cd479190ba))) (q (ReplayFast.packedGroup 6 0x406c0988776808740c408580371cfe001c0f8902500260f340088043204e0ddc81684cb1bba20f43bb866705c61c0c9b790330c1e04b480d404387ce40b201bc007021600dc812801319ce082410382e31f2a184430b8f632062182c80d8095206603fc15b876b0211001e01b810b0152001c2228696800f042c0038ddd099640b2003c10b0c22004c73f810b204a001c0438043002601a40858037091e07bc82d408780260f34008883d0cce00bc818870300d2042c01b8467204a4a4c6e7848f03de183c21390331bc22c3c3e39026800f01a400380871ec2373a043c10b204a004c0038f61008740c41e68e7f1fba154c2478a3d0b7500de812810b00260f3400380a9205200dc09380871bba40b41f9819b206206340b1804f00a6010c73f418da04a02a401b80871bba00f48148013079a00440f8818d1cfe20f407884392589063601b902d024e066c90a902f2052042c00983e7204e116c1f990310152021c6ee9025002208241038f951ec613fc07c84e7203a25fc2b3860f252500de0858013006e0fcc81640379e4240a401b902c80873f746e78553124900de812810b00260f3400884cb07ce3774813845b031a00dc1018e591cfe1c249498dcf2276010c8ee418d8216004c1f3902708b6132c6ee903101324094266902f08d6092c02d8011030b03e43b891c882673774008807b107a4a4c6e791dd1cfd010e1038042821740b48158011021606b40d8819b1f2a37747908133204e40947c786670dee148c817818d030a3d8a0c6c47522c60874a939028830b00447c786670d224732099c10b03363c840d68f95205606c46ee858d099a40bc0808013079a004405490251f1e199c33886910e4a4b0473f91cd1ec6081c8b184470d2d042e00384dc814b08ac4b0408983620222009c763000f40b4009902b096602a425f902502161364052842f000e481c6ee4007800e004407e803d1f1e19a433886610e4a39741ce83a3204e0dd41bc83ed205240c405087c7244a154c8198fdd24de163c600410b826610bc0854133802640ac8128007096600440c281b102650616009902b204a001c259801101520224099cddd007a3e3c33486611cba0e748138379226e40a2003c0a9079e0f7481380071bb902968128013205612cc008810b079a04cc813837702ce06146ee803d014a3e3a0c2c4d90152481a0b3c43b204904ce26c83cd204a12fc259801101520fbc1f68ddd206203f401e8f8f1026199c33486710d4219843928133087a10c473f9029009e1a5c891837f22de1f1c0f8820702ae13945708f631db24b0c0e74133802227ac1d192250046169481985f513cd042e8128013205612cc00880a90216409c00391371bba40a41ee803d1f1e10c41bc80a482174094009902b096602a41e7837709c2056c0cd81ad03621a5c7908f951bba39fc01e819f087a0296a1c8668802702a4009810b014a4a4490d902f265a40b426593dd18090296052902c8213409c1f58ddc814b042c25f84d902120294996410ba04a004c2598011015202842338497205a132c26c83f307ce37740f79031204e0ddc15a8fdd02161b1c9f684cf00a612fc00880a9197e0d3c3238c01250a009c4d9410ba05a132c6ee80110966409400980a908ce125c1f9903107ce409c1bb82b51fba014c0f7929a8213004428b8965205d02961c192d4808705cc7b140379fce20f2009c42f002640b40d68f950966132c6ee9025006e0f7c3089030806f03e401b803d002201dc33486611cba0e748138375253100de01e8011079a0f9c03b90270cd2198472e4013891e440c6ee8011204a184430b903125260f7c4bb4011a05a00447ca818b0476042c0f880431cfe04246ee803701e201640498013205600447ca818b0266181c30a90332036059c05286730a824bb4817416785c60bb46f98fdc826704246ee903102660f7c8124133821607c40999033002640ac0088f95031619442a0902e8267010c73f81091bba00dc0788013205600447ca860f08da406c8f38465085e4b12085c0431cfe04246ee8037002640ac1e683f307ce042c307901b25261ecc098c2e3025b0b9c17690191bee3f72085c0132056123c812902720620f340f880431cfe04246ee803701e240cc2b38463161e1c14385870d23be1bf433880a7014a247421c82e3152240a40f782810be6171c9f64109802640ac0c587f9205901e60b28161025a1302021c0111f2a010c1048ed300f237740c78f21205a004c687902a80f3004c815818b281a0fd4816404380223e540c580a9047246ac6ee80111f2a062c10b8f21031e4b6c769401380223e540c5823b002600447ca818b0152082476980431bba063c3f08f20808746ac009c0132049010607b91fd014d004e0c580a900260f341ee808f1bb9004e73f80111f2a062c009804101b637aa020c0111f2a01e421e80f700820b8c8fe92e0808300447ca8079087a03dc02081f123fa4862020c18b002208dc7ca40138026377473f901b00861bfc0098ddd203639fc0208043887a19dc38b87230eca3c546c982e305ce3f74819901904a62f3418882db2052171cac84041a036377402c843d0086024c8e9866b123a119497a9425008204248138059205a0fb43be857f206504261bb8455076a3974424839f0c861ffc3ab877d0a6101060088f95031e) (q (ReplayFast.packedGroup 6 0x103427285c701e240bc2738f6301fa07c41028e7f007e029c07a80ab0cae406c1718243057e400480c40fd806e3e5410a83cd03d2006c9ba902c81e33c8402b807b0d26477c07e80f103e2041407f8f62820b07c401b8f95000e3b4c04e82051d4239fc80d803f01ea029a07fc01123c103f6813801320520dec22d805700f61a4c38a840d0b9240ca078c0371f2a0864054823c80f73c840038ed30022367203bc0071da6004403d40639e42409c0099029000e3b4c008806327ba01ec10140639bba015c7909027006e3e54266902f0432018c96a871080c7001c7698039002640a4813845b0022018c81580fd245601da035cf8f01fa01aa031c03700c63e5202bc0071da63c8408e80132052409c22d80371f2a00440b3902b204a10e473f805727ba0444031902e80f71c2489d8d9c80af00dc7ca8049226640b201bc037020a004c81480071da600448128045205a015c1e683f507ce377481380f900ee19ac0be405780ae12cc3b14057800e3b4c8128045006e004c814801100ae3d8c08f81f309ce03c40a84057a04a004c81480071da6004403d821b274a3c8408e80571cfe04240038ed3023a016c2178013205240941bc803708ba026400881710d021c54420407ba05a01ec07f84da821303e444c40ff800e16bc263407ba05a00dc1118013000e01ec07f9361098e18bc1098ee70c162a342ea800b2a9901ee0038ed3204a01140099029006e117404c80110152377407c83bf00f60f7c9ee90312522185494c8f1f2316509207fd02d204a004c814801101fe122c88d8e7f0872042c0d289de81ff004c054849722361132078c81d024901ee0099029006e001c769801100b200e407c91d100ed015e21c8816806f40b48178057006e03cc07c88991cfd00de0099029006e409c22d837b00ae409403d805f01321a0203dc715002640a4054807b205611ac24b842f0882102a03dc7150882389a02bc013205200dc813845b00be0264008902500ae0fd41f98ddd030a40c202bd025002640a401b9027002240ac080843100ae0fe46ee8f8f018a19c202bd025079a409c8188013205240ac08080071da6015c218804506f61c8c37f854f073d015e00990290862121a01bc0132052001c0089025006e40ac0808057079a0fbc6ee8f8f00d719c439287aa80af11d41e18381000e010e26384da806f11d41f383c31822136a009c0071da640b40218f95006e39fc0fc80412b5e00dc73f80431f2a001c76981f900824094022902d0022042421780ff1bba4f74009403780ae111481580431f2a2174035902700863e5481680071da644dc01b83cd07de3d8c6ee844104c100de10e803680d7010c7ca8057088a40ac217902500d63d8c04a83cf08aa017ca81406b80d601ec10e945a80f7015c222902b008604c2035c057088a40ac0218f9508e2217202bc0571bba3b6c0358043000e458c106405780ae40ac812806b00863e540038ed300223e3c33386a122c649ec7b1406b80863e5402b885d2055015e0218f95205a56bc0844043800e3b4c8128045205a01ac73f804308ce111460391e7204e0f341fa83f300be40c4305903326fe159c58784630f9a377400891d30e1a475c33880fb00f6406c08c8a908087409481680a1002202a481580f11bba03f408b8057204e11bc3e3913707da40c402193b71e41010e0d08217030e010c9354057802240940788ddd1f1e19ac07e8059205a04bc79080571ec6025422a91d6825f11548168117002240940788ddd1f1e199c348866b01fa016470d902f22c63d8c04a91d6822f001c769811b023a045a078c06b1cfe40b40db928080d740b40038ed301e23d8c0fb804101ee01ac1e6913727b901ae003902d1da603c47b181f7008203dc6ee9025008a0044009842f00d503de0db87f881e3024c812902d000e3b4c00880571e420474366902f01ee04bc8138dc31c36133434d81710e1a03c407a92ad1bba406c1e881b71b3640c2097d5af205903de81680571e421b3481780071da6047402d8093204a0114008902b008203dc0f8812d08ae409c89b83cd07de0fb43b88132825b0f3c22a81119c36133434d870d2559015e09780568147047c0f98d8724f501068168111205603dc0038ed3007e028c020902707de44dc8148435014e19cc37b812c826321747ca412d87de44dc814902b002240942248e2709ca145c81785230a0e3e540db89e0808340ac0038ed3007e1154812843d079e0102088d02b002237748c6902480d7001c7698f6303ee37740089025231a40ac81684672b5e479c81393dd07e60ddc41e90310cce1c0c0358110825704ac0d0902c8257085c054823e8217001c76981f9007e0044790811d02161a3c0a884b3205a0fd426d410b800e3b4c33b8d910872409207fc42f080a111407f90251cfe19dc8ef809301e61a540958f632a8a042a095c0071da611f4008811f09e63b940b98f21034a1fe2085c10b043a13dc890410ba04e017c6e186808213119c054810b02123772085d0270216199c38184670152409424b83f320622c3c819860f0255042e07c80071da600e4034801127ba01da084c3f5092d03fe0038ed3085e11146c88e7e810f0fbc0db808e80870c2c00b9293130d00de23a945a802720f407892c4800f001c0f8810b00260f3400880371cfe010c1fb86151bba) (ReplayFast.packedGroup 6 0x25fa098c987267a1e0403d82650dc2090c19f813b099204c42704243930e25ec1258243014d092e99e87891b4225f2121c97d130e18f4125897b04862eb432487810e52253c3a3895684bb18f432487890e9a4d7c48b850f0be2540c2924243930e04844bc824b09ba18f45d686490f021ca412194810b864cbc29d92512502013474f91a7087a125487e424b825e24545d6897f1b3e372423e83a521a5090e8ab897a84731cbc39486b50e9210fa078d05501e105f60be877480770ac401d4139895e04e211bc63d0eb908c6197912a843b11c44614219a2ba2ca201fc039007d085e2a18fe4841b345449942099a2a162a002c5ff000908160c5880c840709bc1ea41f98f3a0f8a053c0a715f607e42ef8b0683f3029c57d85e3039e179c55d8f3915d5029e58481f915d6004c58080a7066907e60fc864b0f121d343e481cf0bca2aec4078aeb0fda177458341f9802e2b6a0f7d3cf18fd076e0e781ef136a076c2d187511892293449381430a162e646148c4104ca004c09041ef839e07bc2d187511892293432593cf0f021dfc61e86e10e761e4c6c282650ab20ce419f814d0c4a04ec62081fd032a2dba0f7c1cf03b72b6c62480ad06b618e40058a4d2006231c1158c45207a16b400386f11f720aac7228e08839f073c6698c8518860cac0ed801303de3394677950503eb005c32541ef990a004c6be41cf988633bc64281cf11d223b447580170c961dfc3c4878b0f261d3437a81db085e004c6728e390bd62cb46f6829f044608ac53b8b411441076e42381cf988632141959323190a33bc31c80170c921e043bf873b0f26504c0e48ced0986004c6728d7d09da172471c41cd88a2224a0e0c7290e7601aa0dac4a726c24f9c380820726a9068629c90731d56109407580d901d236220cfc31f0bf903c60788d8a833b53443da419ba81a09740474193827e15840c7c3631109063609081879c9204fc27041858bea3c7201fc03f008a35aa0b9c0c7179504be09884d9025e28142e193d926ba28242ef83c513d504be26c813102e625bc4fe85e30bba27ac5049275025e10147d58a0082e7136409887d30b6228142f185e513d63f5c4ce4163885e2332098c131175a005c26c81631372169403089ba82c704c45d6801709b218044dc413182621624132932f0c5e192c3c086e109b2131c840807a8263136409889fb02c6192c0b989cb1f7e0cac0bb89fe82e7192c3c4874d055e4d7a0b1c13109b2002c9ae89b88263136409881530bc626da098c4d90262058c93a81731ade05f42ee89ce82fb004c358417382c6123c09884d928b2217c0b3c5e51319058e09884d90bba178c4f441318c961e243a687810e7613640989275091e470467b840512ca058c6178fed02ce443473e896682cf17944ca4163938e04ce3c0873b221a2722098c4d90256152c26c8fed0f5904ae2f189c280f704cc4d28131136201ec4d585c327b21f8c0954133936201ec4d59481175a26b4325877f0f2601ec4d589a70fc6566c05386530bd626a46bf814e826301ec4d580ad1362268c31c892110d2256a095c9ad175a4af46cb8e2880f733ac03d812a825f4f9c2539361010e4d52095c5e5131104960f285ee823f1024156411186563322085d125050d042663781b906d904166308cc281ff287403b8284816340842b04013820a0424195836901fe0414088801d002604241958a5506d2452c058811f0c06111c226848f0c22182c6d793671c4a0494528810a824b28fc27a84db0532562a082c41b020a33e4528410980260422058c0d701aa02c46bb411f894e13049b0811f009e057452d84e0823f452c25385930223004c301811100cd04662b38e98822f030c59283ad16110446012914b0836105c5ef8f4306d104168a5841b020a36dc67c82d70c16137c1db410ba69a3d62084c00b18f617845b0404392d2010a082c41b15ce1dbc2c285d90bf6078c2fc83b707963b4207fc4f70049004e009914b01fe041408580bf017a042427a83c082174d1408241098a0218cc7598f488027104c08284f708360284084860d063e1c1c3098dfd28260dac0da835b0fba002c3e380070026030a084c109082e041427b80a1021645541568033017a1cac740844f058e123c30883cb0c1637f4a0981b509b60d6c428410b860e0bfc05e82cb0065042620b802d00360d52082cd25004a13ec2568e6101fe02f419140ff99f2112c95a85fd079503f68fb94c1098d03de27c911281eb08c43e7852c81e314e4065827904f641642118032815712746eb40a9894e076c5c693371d21029e31e8bad1b3e243c3ae4087809e04a4103816080f7267c7f689a080ef2a7c1d68a7c80d712743b440638c7607042b9403b81f60b0c01d922c80af02e41814043933226ac13689808083002c61c40378d963b7a009c73f051d00464e2833e800f40b400383cd006e37740208013205200441f3902b00d64092003c04100ae0f0c1c08007008640b202bd025006e37740208013205200442348475205640bc1ee8f8f066a199c2838dd4806f40b402080371f2a02a40434041806e3e540959027006e3e540548f2100c6015c266902f205a06dc28d81f1250200dc7ca8e7f01ee010202bc06300ae001c7698f21023a004c814902706f6116c02f80371f2a026403b820300f61a4c38a91df1ac2))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc090844b0a721ab4364846300264c6c3f94463884e215a22ec73b012a02644898901261e24ac00988c488b7178c22d845d0132025439d930f0d5a024c2f3883f105a4ca441788311f7e1f6a22ec099012a1cec22d930f085e118c132845c88c7112c1fb8121147a24ac25c88c488bb112c22e889b1e72221a22ec45d089621d479c885688bb0fdc22d8099012a1cec98786e10d5a112c049876726520ce4192845d1256231425c87f688bb112c048827b1e7204ac21a87e5142206fc056445b8896244c2f3883b1e7222d2225c44b08b611742f1890888bb1774225445b8896177404a83f7001607d43c088d30e76026400993491269112e1fb800b089602540fa878111a61cec356809926924c6c49a8fbf1001112e1fb80231d46112c3e6845b2902177c4804455812a026422a445b87ee002c22587cd2902116c3c081f488b7025404c873b08ab231400993491255112e04c809728d911261fb863d1129109e35680950126109a21ac73b012a026421a88b4887f3aac0be443990621cec37080950132099419c85e10bce189446988b109de41cc20d88bc886b4c3c45e4417812a026420b4427a6521f92212c82d10764ca43a387da882f2194987886e88170d8c4f74409916203c448043f787ee201404a931b0d5645ac20584091275102e46c8013121a102c4a384170bbe255220bc90d11b203c42f3884a8817236400985e312190fde46c840b12aa0fdc4258fed114d102e2ee85df128e1d1c4864409a40224a21fbc88307ee24ec04a80990126025c4139349063209b436943f791b23efc45343f5897a1f9a1f9cfb106e241a21f7cf851ed215bc7bd43ed9cc615bc3e38e6887c708bc42243998bc617940a98b530c020f8c1ef81530016239c5a582478c5e12ac25384a907322b0c123803287d72f4c59f84b917e90f6e98b83db22190f7e0a983df0bc631321efc60100160f8c1ef83eb0c02054c71685e3189e26dc1178f2687d7239c1da43df8bc60f7a1f1c15307c616cc2f18b0d222a1e0439481530b66153c8ab8b0a87c7178c0a985e516a60f7c5e0800b0c0212e4325878102a60f8c6bc8325189a541c62743e3927e054c005854d26460c943bc8c4d0936312a1efc15318550f6e0e484051be10f5643c855687a3192c3c4874d0a1e45a43bf8731122e164411b9567074f0e9c38c43c58a9609fa1dfc73707950ed6253894101c24cdc7a140e581d603921d9c447089e02ec1c141fb83f61ce473b43a384562a2a141c39905050c5618a8b5106d50e869098306873b0d6c7468c56873300c42a382cd0701094e129803286370c6c4f78dd10ed90e0e0508b548703175c71f85da82eb0db46ca80a481f703ec8a1817486f708ac50e4365952a3aea1aac22f14a50c4614e93a724150c3e40980a1117e42a2185c6b710bd094e12a825306cd0bb627a84c085cf502c1e342dba1ce23dc87d42c39792052c52b42b78b8a17d444642b59ade2caa152c50f0a1627e42f08d3e8527360446b82b105563b22147c22f04562562142c22b145108869758df882cf0654724805304ed04ce33a87b08257271c4e8828504421e243a6812b0a1e004448b89cf0bd64d3c2028237139235fc4e1817f22d2170c052412b93960a1411087890e9a271c4e8850f002239f44e7895f02ce04cc376812a826727444e3850f04421e243a689c90266127c42293172112114c40481010aed0a164e880171365088632589d0826312ec09d8e6b04ca3faa03cc61f002e192201bc12f09c100462ef8079138601e42ee89cb0b8e008c14286e1051e01e403d8639026200440ca948112be273409d86f10a6617b403182a5067d00462e38079051e008c14286e106c608ec098864b0efe1e4c0b2801104ca52542c484e3006e42d47da822123da148c60490aa8023004403d427d8b923f6203cc29300260a3c2ee82850bc21ca42e38079133209f414f899327ae4f3214fc0131ade06540be8b2b13e2019a03cc293002617742e38023056a171c147829300f2004c011829f0b7a4f64271856a853f171c011864b0efe1e4c098828f052601e403d8013050a1b8414f8265067e1b2c2f68e39061d0a7e2c4889309c60d8c110c1650b8e008cabd803705121d1203cc0131ade0654a40800b02fa4d9c110807921824eec2238131241e0be4308839885270a3c2ef85dd050a1b842e38023052628f44f287c312c6099413c807b0c964f3c19c877f13be26dc19287931b7e4dc44f385ed23da38e42828ec313c50a3e2ef85dd0b8e008c14f885f056e27943e180ad0b9e387c14789df0c960ccc4f182bf8a16541215bc29f0b8e177401180130e8e0ad64ff850b0c9638a43c185c91fb20cac005429f8bba0a7c3a389ca853f177c4e1428f897a47ac70f42858c72171c011942c84fb17844cb427780f21322052c9b513ba005c098827d039e02944ed80ad0c7225844e086f1063209da13ec0a513b617944c789c11fda26d213bcfed131d0296052826f8bba073a052c0ad13ba171c011864b0bbe274c3c586f50f121d343bf87930f821ef44e0801313ae029414f8e3884c3106c1e0934c84971d4c1398d648487129c03e4131848604c44c085e312f1090e4ba8987026226040a985e512e20cac2ee9323130904c64c3933d0efe1e4c09881210ac2525429c8983130a194c28589750026) (q (ReplayFast.packedGroup 6 0x40c22b81b4884b002c1ce440ba7961a62204c1172b6243821fbd03b0d1237a21f7c4a924f90436086828687db0d6c7de438980260e221edc013290209fc7df8a3c878734bc25b839114bd0ef66468d2f14c10ed682a8d1511aa177c459439f88a215821c9c6dd193d0e2613f8a3c870f2d8c5b983950f2e2da21bbcb6306cb17940e742ed95e6179455c40798dc61e0c03c83388003000495b425d8002097216ec00126190ae60008bec854700041de429180021df2147c001234509a60008edc845b000433f41bd8002197200ac0010029033e00080ce836b000434341a5800219620c8cd95037a00da0b8c5e318f9059e84985a9213d04b614785e5055d043e2238611041104360d9836c81e7052c723833c81a70e4c61840c186322c7a052cb950bca34a204ccaa5279e34aa04bca67279e327204accb50bbe3242047c37f070e1682025c04b021a3ee4087837120e1012e000911b1d26023c045818b00963b8c04b90b9012a427c23090b5034a06dc7988fb9023a13340798170812b022c00f80950785025e047911b0116012c04b8ee301320a4204bc08b003e029404b83c3213d025e88d8e93011e022c0258ee3012e42bc04c8fb9216a06940698f31085e038a052c47508d6427c04b90ae813306dc85a40978002424c1bb805f0116012c77192631ffe00d4047911b1d2610f490c83cf0cee029c37f90b5073e06947058269023a196204ac47708ea42f4049c6512171024626e8ede80e311ac66d4037806e282403885dd140901c601b807113d61d1c1aa80630e8e08ec0b381951ade520409793e9014a2ffc2054071806e177c5044037825600dc4f585e30bce281479c899c806f04ac0388795140a00dc16785e5133900de038803706d60d9c4df81d5054501ee3a387d680e301c44fb87df133a01ec2f28a0480f735bc29c9481265e15845ff80a505d608ec1aa840a80e325bc03d814b006e28049e689bf0e5e0cac374833f264601c44ce406386c6018a038c26d130d00de095801313d600dc2f3899c80cb1e5442f40378256004c03287d301e20fd400980f106c626fc03194131d8600dc17640658256004c4f585e31409018e0b2823b06aa0d9202cc1c128b21d249994047825e1322006c5110be238a2004c05d00b20ae2000c3f700021e040fa83f700021e04004400180020fdc0fa800107ee0026224864c80030024000822d0d5a20b404885e50f4a173c43a40098012000439d86ad08960fdc3d284b910d60f6c437400990ae00060068001045a112c02382650012362c4624009845a00040068009008f1cec370844b012a026419c8625036a13bc45e400d80020fdc116873b012a02640068887002e22e4278814d1179003600083f704ca0484462800984e6202a000c22d0e761b8404a8099084a00040068265067e0ce409d862526c200242f384ef11fd002604a809900110036000842507ee08b439d86e1024228f460f800d081217942f18836801b112c04883b4800308b4370800104ca0cfc09d83390c4a10943688093012e4d84006883f2b4a206a006c73b012a02642774001845a112c21286e10002362c60f804708361cec04a80990019011e3708c1f0e76025404c844d009e4d84006c4090bca0026277883e80030244370822d082e112c0008031005e12a44368ded083215141c48b03088e163c1f38d9880030244370822d082e10943c387550896109c03182d700de0244225841700c60b5c0198f3b0012025404c813b02ae04a4093833f26aa0b748d7804701821ae462d919101b200047ae8df51b563dbc0c880648003049c094844b07ee003400080950ba2174c2b0954b0872191429080170f8e1f3421a83ef025a0fb47bf8f0d1efa36c47b884cd056201c2096c61f0c4604b42ba4435812a0d1c7ab83711ed504b6004809507de3c1c7b28da51ece3d540c8812c87db15bc6d48f5b1e12487c7b642dd8122112c16b8033025236e404a8093091a39942e885d306c239c40cc954b0f9a0d1c1f640638c460b7422580911b1610e4031943d00650b7631183f701223e9c037843500c70fdc00b844b012200b43c2854705ba2b9414487cd0bd6018a213c3f7045a1e1c3aa873b0dc2112c048833b02763e9c213862f09563cec57282d70f0a17ac1448439002e0b743e6863b0a62115221cc3f7086b054c44d4427845a1b844674425845a1b842259323082f18cc19288ce8813025404c84ef125508b6356844b08b608b420488fd116a349420b89130e8e1ea220bc40908b623f4212822c8813116c116873b0d5a112c1fb80950132024c04b930f081210e4213892b082e10d499482cf02a61fcc00b80bf27c2184c74144278896349442b844b1a4a106c78f84268873026404a873b261e1ab4225809311fe218499488b109721faa212c44b07ee10d47f681528813026404a873b261e08b4212854b0896102447f44258132025439d930f0d5a024c3a3842510de4ca43f944259196112a116c45d084a0994231822d0132025439d930f04ca1b44049809705ea0c6440388111036004c21c44638da2024c04b883b05ea0c6440a445d88ba118c2f2883a88c711742f2822d906e20b404c80950e764c3c41f86ad0896024c9948831045a1f6a212c6ad07ee02540498121084a1b44049809708c62194ad3881488c7026404a873b261e) (ReplayFast.packedGroup 6 0x364182834705c21c74931810b02ea06cc6b3403f807e0b9408e869322761a3433681511ac6157c7c788d082eb0f1c01781ed11ee145c173813b0272374c09ec67b1e9a417c3548f80827321dc3fa954c8217136c71e40d7800e1d4407c801101fe09e42e18611027a136c09c82870216446c93180d705c20c0a09ec61101fe0d8c008827904f6170c6df83ef098a0ba403740d1800e1d4407c801101fe156413c827b0b8616f47a48f91004e240c20584db027203449d292d51e0503460689263050d04e619a8c8b222a1e24153874d0691009e1e392a5079200bc281400781f203fc2ac827904f6170c2de8027000e45f41958f9102720c8c6d189028273087455e8024820f3474684879b1999034679484fa800f16f400880ff0ea203e42e1835b00160cdc00391c7223639142128fb31f5a24140f383cf1f5d001e07f80f9001616f400882790ea21d041ad8007066e04e417e81071f4a03446dd413986b6170c2de81390eb61094482836d03cd04e6005835b000e22a419b85c31b7603447d286150636079c21240d185560892013c5bd002203fc13c87510e8203e413d85c3004e035406c8321085203441ad800b000e0c5419b82fb084a471c8f3817481a3184407f85bd002209e43a88741282652ec1a783630316009c06a86a304f60c5417d80d90b8603441e480f90852450413282e300de136c09e81391c8a05ec43b954d08862e2a0bdcf011fa23a7497b8f4c82730a1c84340278b7a004407f82790ea21d0407c85c30e3a04e406d80e9274a10a4212802702222df41564139802203fc3a885c324c616f413c874101f209ec11e813906b6002c003831503d60cdc17b81759b763e94155828a8273184407f80f922fa145c01280110ea21c740cf80ed0b8618142de847b078e00bc0f4941281f33ce400880ff04ca170c2de875101f2030c09c8c99191629bc43487490e961b8439a83390c4a32bcad4917882732f8407cc7510022170c2d180f8821f2f4c5668a3919b22f4207cc64b0f121d34079c0f30fd20cd2079c0f314c20d2464740f3a2d221a404bc50f14c9004607f8ee1002203fc2ac907a80c707d43c086e1067206b2008c06301fe099407981f5021e1d1c3c4874d085e09e413d85c30b7a168c31c80971b66102c6d1914b13160bac7a584db1e9200443fa80f9027202461b18165012104e66d1863902f639d4ac78ba50a0a456c23e8287066a09745f540f9844639bc182852d242211f427e856d089d004626d914b027604e446f92e701f2141427d84130022563c7378f3d1aed004609d823b13ea081400840f983ea1e243a6852722b6088c23e958f06c605d204bc0630b7a03fc13280f303ea1e04370810f0e8e1dfc3c9873b0b86168c07c81ad06720cfc04b86251bc6142c71c85c909d106b656281f481f3145c217827904ca152c68a820d1b7e13041758d99027613843fa818b035a36e40d9887706ea381c7db9091213a03e481a410f81e6018c0fa87810dc21d1c21780ff04ca170c2de854b00260cac0be840924c60eec0e984db021e13820e9c51703a621dc19f813b05b60d8c38f896485b70cacabc958f2969074e71890b321e643547e880f906c60de40c5944d07ba0f4c16d406381e61d1c07f85c30b7a074c009832b00c60fcc411817d09b6102428b954d24c60eec7e88e31208e0dec1559083063e47ec65041d38b7a030c2e185a31916330c3cd8cae81e703cc02085c301fe09ec07983e90e8e168c82a83f503a6138413b43f5949630b46978bbc87d330e4079cdef07d20c9400980ff0e8e09940058c7100c62f3c0798b21021d03ce52e80f318c50fa600980ff0b7a40f41ad80070e8e09ec2e18def00160cdc031818b07e605f41f4836929764c2c1fa84098926111a1fad263047a06421f4c0d50466498c1dd83e91f7636ec7d68fb11f4a117c01e82a282fb004c0be8025082237f428c43f3821e2754012406380c635bc0be859e877739bc18287f106d103fe4a285c30b7a15844d780ff0b86446c2de83f3088a184c1d88287014e0eec34e43f38b3e03fa1ddd3bb05fd0ec6270813f09b50ba60d88db903660ba2112cb170bbe2cda07fc5c30b7a1844302861305fe02b418393bb2236048467d80c301fe0ec411294250d5e08ac2be4225ab620dec08b82250d5e3f121d8c69d08110cde1158a5c85170ec41f941db83b62efa0cec74707e9064e19b8d43032634141458cab1e72177c6a44193981e0cdc6a187471536064c69193cf0185064e0c986e90f1632ac19b8d430516248c10687470776158c104819d229e04a41b443bb8b46192c061419385160cdc6a1820d02760cfc633826503250cde19b80c303ea1e043708c0f05162c8c13985dd067232ac1dd8d48866f0e64061428b8516350c2f28ba285172e8c0618c0f12460a2c2e7833718ce0a2c0fa87810dc2178460f8d490a7201d46eb8d3c8517348c14593cf15350cde2f38d0485171e542f08d48827b04f43c081f5086907660ec87e6827b504c21c833703ba07949b382bd29020cac79c917d04ca0bbc31b842703ea005c3c387890eaa1d3409e8cff1526387c4348cd6827b13943b086e10bbe2fc45858cfd14fe543c29987a3051617b4a36813d029205a42b84439824210d679c8426866f0cac79c842703ea0cdc0bb8a02884f34042ef8d38836b))) (q (ReplayFast.packedGroup 6 0x14c04c80c103de037c55085e51fda28b206fc1f50f121d341158fed26be34ec2f28b9e818307bc0fa87890e9a299c11580c081330264533822b267a1e243a680c1a6be329a04cc0530a7207a49ae856100d6099499e87810efe1e2437087310e9a0ce479c862529022eb404c8aa3152e2e2c8bc40998c7208ac73e86f126be03044fc405383d2037c0c78027087e03e4033809900a6178451640f981f2014c61140f9954a177c5414067804e10fc14f819502ba019a029c54b279e17845ca81cf032a019c02980f8831f002c5338cb5279e177c2f08c9d19222dac0ca80070ab608240c740df804608142ee8aa50456492c06f4205801607d43c4874d154208aca7c41e997b208140a781e90bba009c60a4205948208ac5ec8bc703ea1e2c37a83731fda2d1418c8ad083df180463641eb8c0251ac0fa41e9a1b6053a0edc5c30b12123c99793d90a720a3422741cf8b8e177c5c48c91004e342a0dbcb13150906c655b865b0bca2e220c9c2d7251105c6a7d93e50a5904f6229843106f21c82098c477252d04661618c5c822306c40db911b116d01662858058814f04ec399406b822201ac0988119039e008c09e81f50f0202b43708b33085e029c2f0883529020d3412e8334814f073c0a78b8114f64f3c0538cd704da42040ca413d822201ac00541318232073c03580270262177c63e80070e8e04f409fc5cb0412138209ecbd103260442098c027191104660358111001607d43bf87890f261d3408c842f1dfe1774479813114f60cd42878db526be14943db8229045904c6005814f085e07d43c087290dc21d4c01180bf027a335c5578131266104f6479802300420cd412e8cf082333c2c035c119039e04441cc811906ca01ac0e785e3022218e40fa87890e9a1dfc3c98017027a20d45128b63108e1bc4115801316f604fc71c413d827a04440fa87890e9a08ac9af8334827b3fb452f4103820608b2035c11102320d940e7813d02e2076c03586ed03d101ee167807a83d307d43c087290dc21d4c00b8be719a2079e5578107026312d4098406b885e04440fa87890e9a1dfc3c987810e761ca403588e10a1638e4844891f0f6e08b20edc11103ea1e243a687810e762ddc0ed8b7b03bf1274285891883b7180c1bb4171835a0ddc05f88ef03b24f440e9817083b30c7c1644171817e13840b88c0b0c2e0e820b8c4e12ab2106c0b841d382b6290a0d6c32b25c605d61b48367185e07541df417186c615a209ec119039e211c7f681708233044408c81f50f161bd409e82e3015a05d405381ad16ea21520d6c2e30222362c81080ad035a004c3278192835b04440fa87810dc2029c5d986250a7206b46eb8a74835b04440fa87890e9a301473e419383de297a0baca3b0bce2f445f1885b03ea1e2c37a87890e9a1dfc3c9801317ce08ac71c8373027f0a44897413d815a044409a8a251faa0cd209ac007257904662a581da82233124645832b022204640e793230bba33d208ccc8b18920cac991802682232e0c08c8a7d045604446748bef014e47fc48386ef0de63334370873b0e9a2ecc897862508fa047ea7893e2823304645c180ad06c9046664588f902320b3c79c807b039e178c6664119991633d4013826e812b001c95e8094822304445c185e702323332088cc8b02220cac62441198026322a088c013199a4c8c2ef8cf4821f445c777410b866233ca083c0170d3d012e0dd804a820b43d488284e71f0503fe2f08bb3029d03e62b0813f056a3e9a079c63b270220ac6978a5881bf51bc29340db94da178451140d794c2298c5328a5f07221e5a068c17f20e5031e0318027012a07d43c4874d0efe1e4ca4080c703260d2453540c7818e32b41a48a6c818f177c5fd865280c7009c0314095804e010203cc00711ea0254073821f00f203440059481053a031a068d481012a03a406d80d107924a9c0178e1e81a3001c04a8233018623d4073829d043e01e408c835b018f0d64314855a812b01e4013800711ea145c898851f25aa03ac23a84792946067414e803f0c5e18a446f92e706b2010203cc631007d009e00380270a2e004c03c80df004e145c009800726b201e410e850103ca0254318862905de158a04ac1e5000e1574a6882ac80f34d64a9683c0804f001c013855a807f001c2ad4027804a18bc31886290a7614dc98e836906ce0b1c013803f1c3e07940ef86bd0222031c03c809505f635dc1ce40958b1200fe013863106ce0b1c29b853b0c5218bc35e803f00f3002c08880130752048201fc00711ea386406183c7068a0c8c1ac954d06b631aca918c48804f18c41b4931d03b1001e07c80070082001c3a880f9002203fc2e185a3076a009c01f80639986177c64c403f880a099432587810dc21ca439d810f0672189401f93e3012900fe0a68d4f07860ef2013c0d10ea203fc00380f9002209e413d82650b8616f42d182e30c660c941978f4b023e23dc95283c9004e03ac06c80e9060a01e418882e10e3a498c88c8063031604d40618c8b020e32cc1a1810b027a1b6425981b3007e254a068c75101fe001c07c801104ca170c2de85a301a2145c06b80792122429c082864b0efe10dc3c98c9723da325203cc8772a9a01e43a580f281af03443a880ff000e03e4008827904ca170c2de85a305c60d8c0c580d7078e0f24968867901d6) (q (ReplayFast.packedGroup 6 0xf6062928114b500ee01e84470832031422792811a2a00ec26084c7009e2b8406b83ff0c0a1b942eb812706c6238a01dc03d088e1064062844f250218bc2eb803b097e03da01dc0c5089e345401d805100de094436b403b889e18bc01e85d71a2a111c20c80f3082a171c2b08047018a0f342e3844f250200f411d812d06c6183401d40478c5e011c31580c5089e4a0468a83cd0922509c03792b904c60d8c14a8dcd045e00ee7d08f8b1b7600ec7d2403d807a131c255862b018a037408783630489043e16c8ac1021d037612c86d6807b111c2e98d15089e106420a80c52502013c06e84c115c2035c1ff8123018a4644058804f025e46bc94084b3085e0f3490781610ac2046c1b1812d1bfe00f47d74123a77603149408d150922030490785610c260d8c086d42505d9037622780c5250212fc35d85c10805031626c8e2d1c220554260815d0c5618bc31980dd22ba2c0c247844f088e031416985d1059a1ae48c88c5b02e61aea062c0dd091e113c708815d09b221b426081551c5a1b9406286b901ef371c0988402818b037424784d9117609342d180c481bb136471684c11c22037424786bb035e065c15040dd89b2412c68a89d9098218cc317862b052e037493a40c59c5a38440aa904b09b221b426086330dd607b40ae818b085e03dc0d78197035242d47b9908f1e5a3ed489483f1024605bc855909b0d36040406240f7891e1aea079c6331d963d2a06bc3e711e100f66dd803d1e1e397437d86912516145c3e540b1a3b2060c25584c6815701ac22391370219022e2df88a0807f002c001c1cf0a7200fc0e78003015a022c03a8053016216f42d180f30c9214e405580d7039e02c42de8d8b231625b400180ad011601d4029806b0b4603cc32487890e9a1dfc3c987870eaa1e0439d842f0a72317c71c87b72112375c42285eb079e0f74310888d269e15d4906920f080a017401a804d1ada1e3c9a440d7839e02c42de8003015a022c03a80530b4603cc324877f0f261e0439d872901ae36b42f5934f080a443462c40d79c72014a058d2bd039d022e0e781210a7201ac95e9481000e462c4b681f3039e5204090853900064af4003918b12da02c4056878d00d6136c0458189073e0d7c0e3408b839e5204001864709b6048495e8007231625b405680c90f1a41540358c6f009a39140458257241a035495180f70f3e097c06b4189a57a01ac446934f241a10840268287274a479c0c44003839e01ac106821d0b7a002c29c8561231625b400181f713e21d7c906825519960e020fbd18b0a724d840f9c381241a0134084835b06d9042630386c7269d000e0e7800b043a16f410685390ac2462c4b682650c72168c056806b00ea0bac029821f0c8e089426484c7093219243c086e10e760424907844f089a11f4202800317160c72001c05309d213bc43b81c9067e000c0fb81b91ad1042628b8053254602d4202860702120f5c4ae8a79171607cc2774225a042462c29c905513e2300490684bf18de02d210fc06b06be13840e3421d839e4af4005420d812a073a0f7d11b06d9079e3c4874d0156142c73e8a14839f0e6403f41b1a6c2014a03fc07f00d62f246198c65222a1e243a687810dc22274005850f1cfa45a452b8c51082e05d20d6cc650016566c54e8c3280ff01ac03f81ad18664cf43c087890e521cec3a68c5d16b6179c628801300a621141118802835b30cc99e878118ba1ca400584b900a64f140e08c5081e3004c65440ed8c961e243a687810e76037ea5f8845269207cc54740a587b242d204ccd2501e1014e052805301be0264005879518d9029606f8399013302642f0809900a602940768cb10e8e073a052c0a500a602642e3832b0bba073c0cfc17d031f02fc0cf832b22fa4ad46c793e1074207549da40ed8bba0262052c0990b8e014c42f8b6a813302640528b6b014a014c07687950bca32c2076ccb5014b0264029885f00a603b404c80df03ea1e243ca80a5031e17940d881ad00d6368469d41ad80a645f42478c2e831f014c3ca8ba90bc62e240d6805281db026402981e7031e45f419580ed10be014a0c7c09916d617940f3818f1961079e02989370b9d063e029809922fa0cac2e78d5100a6173c076c17503610266076809900a6079c07680df00c2063c0f48cb5039b02fc52d81d911de074c27080bf03b223bc0e98a5b27a201ac6058f1d074217140e6860f07c107a69e8820c83cf014c07681e903de4f440f3820d80f60816195817d1e3d079e06f81f50f021ca43708753002e014c5ec81e7193907be029892d1aa201ec65841e981da02640c7c18f1fda34320c7c5e31921026604c8d5081db001c07c92bd1969037e06f8d1101da178c6a940ed81da32dc07ccf39004d03b60298065196d037e65b8053127a037c638832b02e9037e029893d01be217c729885f017e067c00f94590c2e122c1e593e103aa30ec7e582111ea22d2ca7240df9fae217a060c32b06ce0da416a81d501d902667f68cb080a7014c5538c1b04560264696814b24c2350204cc0990182014c553822b196e306c06f8c711fda2ebcaa682f1296224c473e40df98362a9c0a18037027614e4638832b2902131c2648fa70c5604dc12740c18132014c65b8d57004e2eaa04cc0530132354c2ee8d568133014c6a98cb70bca2ebc7f68c7080a7) (ReplayFast.packedGroup 6 0x1774a2f8de30672004c312805302a60cac0fa94b300fa0044000815303ea1e0439486e1171631d468f40d980fa0044000815303ea1e0413985dd163a0e1450d405f81d2017a054c15303ea1e0403e80010bba09cc3bf87930e7600dc1c280a9093a2d0c50d40a98f020e1450d9323141d02465779323163901f67eb8036805b054c01b80911fda00b4095405f8912016a000c0d919d6054c01b92330002106c00980e9129a356402dc16d1e924d5403e826125ce18a407586bd06b100060a98ceb006e014c0fa87890e9a1dfc39887931fda000429f8dd7093e2f5a000c0531c7221dc2178af50152211484481010002016c02f84d710cd03a6166858481b300dc67580bf02a607d43c088ef1fda01845ea810703821264130805280c300dc2a58061039902a60298bdd2ace2f5a04ac4fb00a500de01b860103ea179404a8a2304561e243a6935f16d100de04a80370bca17745b84037806e179404a85e316c900de1cc80370e7602a42478011012a07d43c4874d0bca2d9c0ef915f00a502a62f285c70732005c04a806b10660e1c5b380a900a60f445b440958a9602541cc85e501b203a402985e303ea1e243a68013036e1eb41ab8b8681d304b40fa87890e9a211206cc39922fa036419580950a9603a40ba87ac81d303a4029839926d607d2074cfbf073103661cc81f50efe1e4c00b854b0bca02542ee885f1466266c49386511c72014c009949a818b1dfc39887930f021cec56a851301d1025604a80d9018a18040fa87890e9a1794142949681b3031406c83c5147a171c008816300261794035860103ea1e243a6877f0e621e0439d801701ef014c4fc8e2901d239f451540e9893e16448bc83a72215036606280d900a618040fa87890e9a152c59e82d081b303142a58388818b031404a854b073217940fa832b1086180c0298177172503160ad90f10732217c9b0832b02ea0e640fa8053065617942f18177170d025604a860103ea1e243a685e50bc6031406c80dd9cfa142c04040d98c0207d43c586f50f121d343c08729002e152c07a93110026014ca6994a71b5a035e09e9088818b289c9e78b3e812b0e6404a80bb9f7e014a04ad3150731021e04a935d025e004404387ac812b04bc00882470981021e02987990e7a4cac24c862f03f902168fa81f480a301ac53194d314d1011e6108047155a0144699814b01290146042808700a6011c0284085808e02140238aad012b351c043805329ee31dc5db8cbd29d607ea043ccbd008e2edc63b832b1842021c00980851a2d021e0238aad0402004c6de8bb4810b2ab40a58d330292050c09d82e30456021c36f86e722d61acc3a6808500a604cc6a34085940a250c3fd84d91a8e149c296806b0a0a143424084850109021e556814b1a6604ec9b08cbd00a62ab40a58d330456105ca7b8d470c824c8c24f866f1aba172432a40519a2e39440088bb700d6351c283849f0caa149c202874b129a1cd48bc80c2808f252465e8c7706563efc1b4836700a607240238d4710e648042f587430dea0dcca3980511a2e39441118a0505ae37b460b88dc808f011c028ccbd18ee0cac028819f109d0206009805280a33fb463b4047a9c62ed2020c28707fa01aa01ed3611bae014a01dc1f5007d00de3c081f5073100c68f68a6a805b05145318147147100460088041007a03f4016803b27b2070c323812f06c208ec0058539257a0fe46ca89f1111100b601e8037008200c4016805324ea10146578227275d00f601e8e1109b201040088a5b0d7246bc8c883ec807b00440168d1504b6408c020803118720f7c01e4041807634542d8403b806200442cd4031805a00ec0188d151ace010402380bf1442217a023cd1514424302020c4911c5a02eca6d821103aa08fa018c03b1a2a00b40ab815f0062302c20e803314b602fc42f841916b23a4457e403182be00c402090c105ae3792020c0bf040e042c42f403b805a145c0088d1500765534020804704b61adc0c98e50808f0d841aa823b1f6d0106008809503b500f65a38a5718ca08ac3a7403b80220f7c68a802d00a649d4202800b03264d7412d82af275e3192016ccf70022004c0204011891e00ec68a844f018a5164940803d0d76035c1ff85a3025e02f4008802d00de0a6c09d8087024e0d8c11d8dff008e2d3c0738af8808f145c3e5954d168e376443b402d818a00ec2279281007a1aec06b83ff025e111ca2c855126c215440168d6f017a4a041b1823b1b2a060c074842d0706181478e403d807a00ec22780bd088e3454a2c80c51ade03cc023853f030a0662023c2772502453421683ff01d211cc0588047098e46c40374047897e0d8ca95857b1f1100f601d844f016e02f468a8447018a129c6fd8413183200cc1b18240807700ec9e58dfb26c2296c0278f4b24ea104c8d780c52502004c48a812f22be129c21783cd010e51a42829217169e46440ab808106c6035c1198dcb0f5e55d40fa87890f161d3437a9473052214aa01dc0c5007600f40288a5b24ea45342168c5507fe4c7c06c812f04fe037402784bf03fe055c02340dd818a00ec93a8051085a03a405884c706c60a82028cd6714b621b409784a9003e00bc015803d0076031493a81bf229a0a041ff804786c6168c8d7813b02c2217c30980471bbe0432023c5170f962d1c09c85dd04e9)))) (q (q (ReplayFast.packedGroup 6 0x1e043c487f5029a1cec3a68053141e04cc57840518e8e02b42e18aed0bbe4af457b40379fda2cba010c1db007d00062f18000801304ec0d840018002016c5e9805b00a200040048037191e192c3c4874d0a1e39f45308021192a003402f88b3048e1e2c37a82e32a2e131c5a5812b02760f34a39852b21ba0d7202fc05b0002177464b405b80b6014400080090016017c32587890e9a1e0439d94130392177468392010a1e014c73e93c31511017e1b7941280b700dc7f6839880a3005c1cc400980120e6200ac78b0dea1e243a6822b1cfa1eec1b984570205002600480510a96016c485801480b700040fa878100a2178c2ee80370e521b8402d805f18ea3fb4544405f86564c8c0a7405b97a600d600b83bc802b18e400b81f50f021d4c13285e30bba1e2c37a87890e9a1cec39486e1000200dc02d80f5006a2f4c3b383391fea517c09588ad192e0c94194832707360e3c09d8015037a1c94353817102f2088c0298a112ade084c554943305f6283202dc03703ea178c2ee800105c60cac02d814f057e0faa02dc32b03ea1e0437083390c4a3efc029850b296501462ee80370002178c67f8fed191900b625c80528013002403580370002152c02880d30daa09cc0e88fed0059014601b800100b600242a581f50f02005c02884db00d6435c30986110b8a0c1c83a90cd0d0a120470982b11615016e004806b03ea1e043948753002e0e5401a805b09b6435a02dc0370a960b8c30986110b8a0c1c34284db20ea01047098587056203ec81c4009806e000451e805b0bba178c272800905c6018402f83eb029d018658a84b915d9017e01b8001147a46f40fa87810dc209cc86e833902760c947df956f0d86284464b83b71e3a020c58d405b879a000402985e30bba016c0fa85e30f161bd43c4874d0f02005c0008c8d17a62bb4a53824b01ea035a02dc5dd006e07d41958fed0a16541467f4009806e00041b183cd002e016c2f1805f00c20c5c30b860d0c2642bc85e8459002e07d43c386c500121e2c37a8373020208b2030c30725021374689405f92f21d9c567405b86c600dc00081f50f02005c02d85c10c260c1c17f9281277650942f18b0a80b73ffc2f1855517e2092c58540519fea178c5f84035872a0f52016c1f50f02005c0008ceb1fea0e542ee820b1fe9000601b815303ea1e043c487290e9a017c035802d006a0cac000801302fa014c0c794d30bba2cf45494001806e00d40a9805b006a00040a981f50f0200dc0288ddb27c2099416380a728bd014601b803502a645f4016800103ea1e04028826528be04ec6b39361098e430425580bd04a5014601b803502a60cac8be805f002e0c1c17f80bd016e0b2c79d805109820224332806b06264dcc0d98d9902ce18441b6405b8656524c17c8366806b177401a802d195900d60a981f50f021ca402f806b28ba00b4000854b0bba328c01a813b21ba379a01ad36102a607d4016805300be01ac21785dd018a32b2016c03702a6152c000802d20b607d43c0801704ca517c09d80351fda293c02f806b00b6193c175809109b6169a02dc0370a9600b4029805b05f60bdc38d804d13da152c016805f149e015402f806b02a6005c2ca908880b7017c035803702a6152c000802d03ea1e0400b826528be04ec7fa80350dc2293c1ca8397071a171c3c4874d0e7610bc45d82b7188e0ce43128329064e016c07380d5274e498c1fb85950e5a01740f5852509c20694284818b0e2e103405184ee80b722ec5278c471216016c74083031e3a02dc1db405b80d6449418f83cb0a51014668a806e806b0764399402d806e00d4028802d017e524c6ed4051806a0d8c02f806b00c235bc0cd805100aa016c30a84e10149016e03584e1111501561e3913712990146270823b1a262e1201ac03700a20bfc01b8153002e07d43c0800100be00d4030805100aa0b34223809f08320c1c6dc80bd00dd015604f854b0e761b8402d82cd13b201f4202841b0832014c6dc8c1f00de13bc274805503922e2c0dd811080fb027c2a5805b059a25342e28d9900d6113405e911b1e762c140b3405b813e01ac48d830111760adc62380bd22361114389816709562c12028c617006e014478988ba80a3054c02f806b002e152c2e28d99040500d60a98037006a4c4c7f6805f062e054c0fa878b0dea1e0439480370a96016c02983730456014202dc41b01d22b9c4a6805b017a4ad201ac05f0002054c0fa877f002e10bc01b8ddb013e370404880a900fa13946d9841b01d2016c393863909b6006c01a901321d243d440c826b0a9a05a424c83290c4d01f602f806b000200dc6e0815303ea1e04394801700a6534c066807d1ffe404c57793bb178903360a981f50f021ca402f806b00a6534c000827315dd02a66ed894d0bea106c30c80cd060d024602f800102a607d43c0873b0dc2152c2e2894d0a7e101420d805311f609cc0f3405f81b200040a981f50f021b84247805f22be0ce4312805303ea1e0439d811e80fb014c0fa877f0f261e0439d86e11c720ce42f5862515ba176202fc0d90b8e00dc52d80bd013601f4008800102a609cc02f82f9123622ec7a580910152014c99180e900b5017e0a9803714b6026c06c82651b8202f403e80eb00be014a075c011000209cc0548aee81b3036403e80110002054c0fa87810dc2) (q (ReplayFast.packedGroup 6 0x2d4303860918de223c2ce8e4524c6017415d80ef1e5201140d1817b06e23e8c1248fcc808b414c747929d1f6900a613280230016462c9ae896d029a4d74035918b0a720e044fc8517241a156c026810907ad008e014948104fe52040008045004601fc0058a3d117617d470085c10fba1e8472a862b01c230ca022d4810002008c03f800b00224cf43c0873b129a101420d8053168e2b7a01ec053168e13ac73b8ad28053002c0d59481000230cc011d48103ea1e043708023065600a400588bb0bea3934029803d129a101419286330f121d3439d8001008a0bdc024833b17b50126000813b1cd6131c06f40458052008c197800b065a25341c1803d017a17d47268053080a0c940fa87810dc2005ca40823700020c1c1328339181900f6014800b0bea39340298023065e0cb44a68383080a37b445d853f22ba0caca40827f06a6445ca63832f065a002c01b86110766005c000844f01e6013c02480ed052500a6011832b290200043e2800b007a00a42fa8645002e01147e190bd2422024a022c0230052088ca408001064a07d43c086e1006e1704309806b008a099419c823517ed00a6005894d0bea008c322853f068200a201ec00b004625342fa92af06560c9431981f50f021b84322948100be28f401e83410f42023c3098ae101720c1a01ec645007a011202fc00104ca0ce45ed4045801625342fa92af00460cbc1968a3d060e02cc05c8f4b16360dfc20f8e01092e07bc035403d801622ec2fa92af2902378430982f9147a3f0c1dc820f03ae1c1a014c7a10b42170489b40238052520400586450a7e18d424c81f5004600f42e083db07f500f61ed83528053002c29f86450c6a12640fa9481004600a401e80cb059e244201ed481000200ae2878ca88053002ca4081f50a7e191431a8499004615942e3894d09f24d4c3c4874d0a4e1494080877f0e621e4c000863928c61edc2f98ca90dfa0ae426940238f021cec0008053129a10145a384e8802b0b3415b8216801700f400581f50f1200a40158045085e008c02f803117aa28e442980151b422f5a02fc14f0bc22cea018c011000e04fa011c03d005200ac0228023000e020c01e80290056002c0fa877f0f26017c5369481012e00c202fc02b001607d43c4874d279e08ac9af8c9a8047076c02f802301b634bc5b385e11945017e00581f50f021b840ca813b067e09940c34045818e0c32015c029007a00dc013802b008a4f04557814b1a4e17842f38a88808b009c00581f50f161bd43c4874d0efe1e4c3c087290dc2008c0ed801300d6014c6d693cd008a0e2ca40805f2a62050403085e101fe1ff419380f508fe0a3a030ca33169228c2015c03d004e00a400581f50f121d34015801300ce014c59e94d48057002c195803d004e00a40fa812110722e6c810802b00d601bc3c4874d054a014c8b48e7d00c22a02015d3d9265e12c4314836306a100a601e8029004e217a014c03d00521d1c0448d4e805300f43a880ad005200ac18685890ab6123ca6890210a7a509c019402b807a00a42598751015a002c0fa87810e76008c0ce8e1f00a622940e285ab046100a63a880ad001607d43c087290046027401480190056026c05088c91072229403c81f923d6014c18793cd020a06e4a89408991ce173a041c011027d01be037803d0022129c26084c701030ec427082eb04121844055406f807a048403782790e564f2c040904b1266173c9e5829b10420c4c0924081807a01bc3df80c680df00f40908265004605349e040618efe1e4c3c0873b00de031201ec03d0002018455580230c961e243a683491a8901be289910b0b922b52030c06f00c2008c325807d8f121d34000834919510186011864b0efe1e4c3c1800b0656018403780230c961e243a68013069200042ef8d0280df002c011864b0efe1e4c3c1803d00023ff4534832b00260186029827d1c71016e0008b6d05be2f6a01ec00b007a016c03081f5065602ec3c1800102ee3f6468184071a890186102800a80b701bc01e805b04ca018400081cf03ea1e243a687810dc22f6c19f813b26ca088c9af8ca880b7000402d806f039e07d43c586f5007a00046ed8e6b062e04ec5ed9473155e272c0ad8c9e80df00f47eb80618002016e3ec8cba807b217c0008cbb0bc22db201bc037007a016c0308099004d018601b805b007a009c029850b2412395a02fd33d0f121d343c0873b0e522e8202dc03d00be0204285805f00b600f499e90891ae61e043c4847d08b21cec3a688450202111c20280a109d213b425281cb0d4e033c4c887d480bf00dc01e806500b6282c2f38a1280b700dc02d812104ca017c037807d157e0534030407d80b64f3c030406f975a00da030cd191569017e01b8bad00a6142c3258e0f0f11016e01b81f100a2192c3c4874d01ba00f2028c017004100de0008051162200f45718a370bbe00da028d33d007a00043c087890e761d340288b190026077c02940518f121d3401e8011039e0cac000881f0026014c844850b07c611f473e8981142e056c0ba830b284e01ba01ec00115e62b34028805b00be00fc0fa87810dc20184132833f02760ce43128a0f0f121d34035803d10d22bb201ec195104a00f2030c05f00b6063202fc05100bd016e028805b00bf2b3450793cf15dd016e566805100222eb4090864b04ca) (ReplayFast.packedGroup 6 0x4537402180022c5a00fc001174d00760008b4c8037000456440198002292200bc00115ad003e0008ae8801b000454f400baa3e014a001c4a700a50006005801b00060064005800f000202fc37694590c2e0c1c38d905b0581000601180370002003400b85ad18e5003600680530c961e243a6800f0002142c0018c9307c645a44e5806b1c5a327ca5f8433211100360078001192600ac01b800f0046000465c95350f121d343bf87310f021b843c38639069600345ed916900d6007419c8625065232a43a78809123e08bc134401d801e00044608023197200dc138826719521d3c00e822f155e272c8258c9e803b128c8ad84330876120c14784a10a6a0ebc1be4019803a006400780011865007602280198006002c3ca8001003a10bc00c800f004632e44608393195207d43c480171b42097200cc00b00061e54010801700320076000800f0f89006600580030f2a057c00f8019003a008c00894db18162ffc270806b0b8a0acc0dc81668043002c0018795002e003c011802100220784014802f27962d5c121402f8002008c31c85c500d62d1c28b802e8043002c001879503ea1e243a687830042014c01a883900760f8c3d6403b8016000c0c58086806b008400580030f2a005c0078023000201ac2e281e10052145c31c8b47005f4414876915b00964bba010c00b00061e5400b84a70042545c014c0230b8a01ac13f803706c602347ff8e0900e6010a010c00b00061e540078017006e225c02d87ac801f002c007801b8f2a000a007c0210036003c0118037005209fc1ad802f2776509447283f91c8500be01080290036002c1ad827f004600dc1b386330c5a18c41d585d70c0a2392014c00b00064b8c00d8021234200a416a93032a9e37dc522803706b6184c6e74029803600848d0930300162914001803706ce0dac13f863103ba175c2ed82190a3a1824307868302260aa2010c00300160b3c010832106ce18c410c81d506d5008616793e11b82015c25c82828037000c19595250036008c0008003001e07d43c0873b26ce4eec19583690392075401e93371dde38b4058401b8002002c0118003001e07d43c0873b00364d9c16b93bb22fa0cac1b481c903aa00f40c091188037002c001917d003600bc510400f801600840e78fed0042073c19580230b8a00dc03585b704fe00a43148823001e0d640ac824f03464182014c003001600840e781f50f021cec195800100521754202952506d2014c5a38ea48053000c01081cf065600dc03585b7000217aca928b471c5100860568003804200a400181f5000201f45344003801600a47f68002805300040d680028043002c09a80038002000c0148bc9005209fc0b180030002008c60e88710042303401a83cd04b900d60008029000630340fa877f0e621e1c3aa8023183a18ec13f8021001601ac2e283ad006a14bc3188629135e15d48748289049e138201ac06b147a559c0298013114500a60058d8b0042000c005864b0f121d342e3804900d600a44148a1f0c720004434822b1cfa17a4a7081b50a5900a600580210c961dfc3c980290076004c01a403b8042192c3bf8793001641cc20d803580a638e484485eb08fa02d4907844e8053008c024806b0042000c325877f0e6200a42f38bf917e21ee44b940298006012403580210016192c3c4874d0b8e00a402983d10a1645a45f940298006002c395920d016a17acacd89728043000c0118037000216b45d68c1c8007008c01b8001000609fc010802904da00ec1628034807700040b28863067e3b34374835f0f1607d201ac18b006e00a413680210006000432587f50f021e2408c86e10e9a2ecc31280350076566c28788090f6e51e408082dc80772a640a58d20806b0004001827f147a02149af80f1168d00a60108003004600dc0008bb1145e2e5c2d68d2e8043000c000802116da09fc51e801100460a640058013147a004401d87890e9a1dfc39887810e7601ac0b185c701ed0086001827f147a004401d87810dc2008c2e282990002002c01b826d067e00840098b470a2e405a010c13b1ace004403589bd1972401c1d68ca8800700a401b826d0016000c01081f50f021b8419c8625008214e46eb88a300a5000e0208037005209b40059055004628f40d0803526ba1cac0358003241a07d405a87810bd61b8419c86230bce32546138c8e806b28f40208029007e179c01a403f801600fc2e180d0808300dc014826d008a005c0fa87870d8a013c0268a3d2316002c011803706320aec034804126ba01aa020c3cd12da136c95e82210c2a0102026c029006e09b402281f50f021b8419f813b26c2013c51e918b0016008c9ae896d00d614e40228029006e09b40fa87810dc20cfc3688381057a48342f3855b009a04241b6804106c6069c0dc84d514f2038c1b882f4809f002c01480450a72004c029803704da07d43c086e1067218946eb800a808b002c29c932f007d00a60148051085e002c29c85c7265e01ac32587810efe1e2439d87310e9a01d407b4029804600dc01480170b5a2d72014ca3d04ca192c3c087870dc21b1419c833f064e00a40228049a6ba002a022ca3d2316002c011806b12da136c022920d009a01046e890df0eb608841b88dc4808b136c0058a3d23164af4011896d00d64f5c09d8539026e099406485c7006e))) (q (q (ReplayFast.packedGroup 6 0x15a007c74b0e6a010a005c0010a16017c02d80058c820d243a587352902010c0474001800a00042f1807d002600ea002c01b001600140078056800b006c00a8005000200741a4941d0b2100762f2801e8037002c0098075004600542858005093e0066320887d069100560068015008a000c03f809b007e028c794802f0032111a00ac04f00160034002809f004601d41a486410e921d2c3708735183e1342005c0150082002c006801b009217dc072401b801a0044020800b002a16e402a80050882142c84e804703e2003425984e10316056c77b81bb034e38847a28039023a054474d868a802b01040068011000a02fc5e181d911de01240e984410a16138487340058036002c0008015000a003403a808f014e004401240158036002c01a40058036002c025803b003a006c05f800d0022002c01583a50002177401e81d9000a00540e98098803b00042f2801b001600da00dc01d0026006c00080258bc600ea00ec07d0037009400680110002006c02680ad001e014c3a4801d011a3fd2029c01f0692015a026c025001a004400085e5003e029c047807f003e25342028ee50135006e0128001001a004405485e5003500960068011002601d4053808f004a00f44a6804d00a6027c202942a80a70014024c00301360f0401fc09b007d008600d85e70041010e05390f6807f000c04a403380660184024402d800600b2017c0e722ed00a6287801e801b00bc00685e7008600a402b8097003e253c287805d047100a60148036801b0034017803f0052024201fc017001a00bc033803f00c500be00680130076178c2ef8001026a00f2006c00d00021794017804300ca00da017c00d0002177401e8013005e014c02c80bf01361132032c01f00021794014806480a7008c0098075005e08ac029400d8e8e003400b8075005e008c0a593aa80d31d241a4400d8052003401e85e10026010c00f806580ae0174029c087002d00369ae84db0f2a04d47cb805500a6011ca408017011e0224053800c80a74af404d9570808f142c22090e6801b007c006814b008d00b60168048809b08ac0114049814652ac029401381f2000400985dd007901160228013a5c603e400982cf1fda3b3c7c6932306d617dc319862d06660194034804d042a086c03880b112360bcc024404d9f1a17dc97183b70e0e013477a4069859e55b2032c1ab011e18fc99183331f1a17ac00980171d9e4b8c032840f1671019609d862d064a18cc1328c01067a01bc36f850b268d0136167836706660dac76780d5015e22040378f42807f01a40a5805a805b04a437c8c5302d500a600980650017003c00540278142028a005c0130016009c42f400b801611f4009803f1321002e0098029002600fc42f879500fa0134005850b00590136249848b018100b6009827f011a002c220900c804f004c3ca807c801f1794000400b809a4b8c009885f001e002c03d80a5014611e472d400f8e6e0daa005c01310be009c085800b0d822372005c00b24220292005c01310be3d44013810b005a044c08a800f1e8600cc55e800a801f004c42f86630d7e042c1b583690ba2174c316832b0c320d84007910f0b0e1732007d425001d00b6184943b00a5009e013806f0145004e00980f90002020c01680b30db6004c07c80848167072407c80010026020c28581ab1d9e3e3404784050bd618fca339348814b013405240138fbe004a058ca4f1c4501ae1f2806a815b0f3c03540ab87ba01aa036c06d00d501ce039806a815316d403540a7875a01aa029c4fd00a5029627f805281471404029409b8836014a03dc42100a501c60f1805280df108c029406183ca014a026c1dd00a5009e25680528033027403840178032009c00e806f045639f43a686f323fe005a013c027009a3fb40274027807a178400e8027009d006600c806100f600f2030c5df0bba01843a3800080f7006442c809b000217942f1801d00c201ec027409b8f2a006204cc4e1181501be287806e804f00f40138024810f052c930406380c2016c04c820080bb08ac02b4051890201aa024c35b013501160188041807a00962ee80008027004c28b80251e3d00c60188062807b00f40538040807b012c02e803d0026014c043805104560124022849f29d61872043c04b00ba00f402081e90091012e2f18000808302940288041009608ac043814f040204ec0ca807e810f01042f3805c8097012c02980a3010e01e2051c0a70096014c0428087802600f2025c04b014601fc042805900960144115808724c20112043c087029d028e05180a7804e00f2051c041029e028c052c85f0079028e0288087008f08ac10040018002011a031c00100c5027e00095a8813700040c8409980020e8a04bc0010855024e000811680ef000403b409180023fba047c001018502360008400811300045af4087800235d2042c001109d020e0008aca80ff0004728407d8002345a03cc0011c7501d60008cae80df0004609406980023402033c001172101860008bfc80bf0004684405d8002347202dc0011515015e0008a3480a30004559404f80022f82026c001179d012e0008d388093000463d404580023532021c001173901060008bba807f0004426403d8002330a01dc001193100de0008b72806b000461c402f80023292015c00111b500a60008b608047) (ReplayFast.packedGroup 3 0x1d2c43f85eb29021c3c39a87590baa023c0bf80a70be2168c30d806b004201b403982a2801f002c00280110006002402880668013002c0028011001a179c004806280070034001800f00024cbc9ae85890a7a14ec4128549006600b2008c005001a000c00785cf0001003e04e802680170014000800d0006131c260801101010016000800d000a3454008800b0bc200f46c594810b9e1104285808f05d6003c03b8093063208ac1b98e0f0de5003e000800d00224af404590c51c4202ac30890e280170014006801f0c82144c0008d15002252042e7808f00ae003c1a44005800201e43ca935d0a16002c2f3801f000a)) (q (ReplayFast.packedGroup 1 0xc4801948104ca023c0118003002601d400b80a700d21b8419c850f0c4a0062001c005001600440018001001e01e40048539003e015c01480530b2e) (ReplayFast.packedGroup 0 0xc009802b00060004006800526ba00c2002c0030026000400680070b9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42080 : (runProg 6 (evenMask 217) (s42080,get4 s42080 0) p42080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h54 h63 h64 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u112 := (R u48 Z2454 48)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have good : Claims4 f s42080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4107,(R Z7543 u98 98),(R u1 Z4 1)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z4881 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1868 u98 98),(R Z5374 u90 90),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2864,(R Z6841 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z180,(R (R Z4306 u90 90) u124 124),(R Z7723 u44 44),Z180⟩,⟨(R Z913 u84 84),(R Z5003 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u48 Z2041 48),(R (R Z5523 u29 29) u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3384,(R Z6978 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z343 7),Z4531,Z7846,(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),(R Z5130 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5715 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3641,(R Z7167 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z540,(R Z4762 u84 84),Z540,Z540⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6737,Z2646,Z2646⟩,⟨Z3859,(R Z7392 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u84 84),Z7585,(R u65 Z25 65)⟩,⟨(R Z754 u95 95),(R Z4922 u27 27),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1911,(R (R Z5406 u90 90) u124 124),Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4355 u27 27),(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z5030,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2097 57),(R Z5546 u29 29),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3441,(R Z7033 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z395 1),(R Z4603 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1224 120),(R (R Z5159 u84 84) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5755 u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z579,(R (R Z4785 u29 29) u90 90),Z579,Z579⟩,⟨Z1736,(R Z5279 u107 107),Z1736,Z1736⟩,⟨Z2665,Z6762,Z2665,Z2665⟩,⟨Z3899,(R Z7424 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4229,Z7616,(R u1 Z41 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4944 u90 90),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u54 Z1943 54),(R Z5446 u27 27),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6886,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z294,(R Z4397 u29 29),(R Z7798 u98 98),Z294⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z5065 u84 84),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z5579 u29 29) u124 124),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3505,Z7077,Z3505,Z3505⟩⟩,⟨⟨Z450,Z4678,Z450,Z450⟩,⟨Z1369,(R Z5198 u90 90),Z1369,Z1369⟩,⟨(R u121 Z2547 121),(R (R Z5794 u107 107) u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z7273,Z3739,Z3739⟩⟩,⟨⟨Z595,(R Z4814 u29 29),Z595,Z595⟩,⟨Z1803,(R (R Z5316 u27 27) u90 90),Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z6787,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z4003,(R (R Z7464 u44 44) u98 98),Z4003,Z4003⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4271 u90 90),(R Z7683 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z4968 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R Z5469 u27 27),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,Z6912,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z327 71),Z4473,(R Z7823 u44 44),(R u71 Z327 71)⟩,⟨Z1075,(R (R Z5094 u27 27) u84 84),Z1075,Z1075⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5676 u107 107),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3564,(R Z7134 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z487 u90 90),Z4739,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5220 u27 27) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6713,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3803,(R Z7303 u44 44),Z3803,Z3803⟩⟩,⟨⟨Z638,(R Z4850 u107 107),Z638,Z638⟩,⟨Z1837,(R (R (R Z5338 u29 29) u90 90) u124 124),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6811,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4062 u27 27),Z7496,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4131 u27 27) u84 84),(R Z7553 u44 44),(R u1 Z12 1)⟩,⟨Z689,(R Z4899 u124 124),Z689,Z689⟩,⟨Z1888,(R (R Z5380 u90 90) u124 124),Z1888,Z1888⟩,⟨(R u120 Z2911 120),(R Z6846 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z189,(R Z4322 u27 27),(R (R Z7741 u28 28) u98 98),Z189⟩,⟨Z917,Z5008,Z917,Z917⟩,⟨Z2057,(R Z5528 u29 29),Z2057,Z2057⟩,⟨Z3390,(R Z6994 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),Z4539,(R Z7851 u44 44),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5136 u84 84) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2403 48),(R (R Z5723 u107 107) u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3647,Z7181,Z3647,Z3647⟩⟩,⟨⟨(R Z545 u107 107),(R Z4768 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1706 u98 98),Z5260,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2651,Z6743,Z2651,Z2651⟩,⟨Z3863,Z7400,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4189 u90 90),(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨(R u48 Z773 48),Z4927,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1921,(R (R Z5419 u27 27) u29 29),Z1921,Z1921⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R (R Z4364 u27 27) u124 124),(R Z7757 u28 28),Z270⟩,⟨Z974,Z5042,Z974,Z974⟩,⟨(R u121 Z2117 121),(R (R Z5553 u29 29) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3447,(R Z7049 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4615 u107 107) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R Z5168 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5762,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3708,(R (R Z7249 u28 28) u98 98),Z3708,Z3708⟩⟩,⟨⟨Z583,(R Z4791 u90 90),Z583,Z583⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨Z2670,Z6772,Z2670,Z2670⟩,⟨(R Z3919 u29 29),Z7437,(R Z3919 u29 29),(R Z3919 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R Z7628 u44 44),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z4950 u90 90) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z5452 u27 27) u124 124),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6890,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R Z4402 u29 29),(R Z7802 u98 98),Z298⟩,⟨Z1053,(R (R Z5071 u84 84) u124 124),Z1053,Z1053⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5657,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3519,Z7082,Z3519,Z3519⟩⟩,⟨⟨Z457,(R Z4688 u124 124),Z457,Z457⟩,⟨Z1377,(R Z5203 u90 90),Z1377,Z1377⟩,⟨Z2556,(R Z5807 u107 107),Z2556,Z2556⟩,⟨Z3759,Z7278,Z3759,Z3759⟩⟩,⟨⟨Z599,(R Z4818 u29 29),Z599,Z599⟩,⟨(R Z1816 u107 107),(R (R Z5321 u27 27) u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u54 Z2722 54),Z6791,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4018,Z7471,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4278 u90 90) u107 107),(R Z7691 u28 28),Z141⟩,⟨Z868,(R Z4973 u29 29),Z868,Z868⟩,⟨(R u71 Z2010 71),(R (R Z5477 u27 27) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z6925,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z331 71),Z4489,(R Z7828 u44 44),(R u71 Z331 71)⟩,⟨Z1082,(R (R (R Z5100 u27 27) u84 84) u124 124),Z1082,Z1082⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5685 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R Z7146 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R Z491 u90 90),Z4745,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5226 u29 29) u107 107),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2620,(R Z6721 u28 28),Z2620,Z2620⟩,⟨Z3809,Z7329,Z3809,Z3809⟩⟩,⟨⟨Z647,Z4855,Z647,Z647⟩,⟨Z1850,(R Z5357 u90 90),Z1850,Z1850⟩,⟨(R (R u54 Z2795 54) u56 56),Z6816,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z4077,(R Z7508 u44 44),Z4077,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4147 u84 84),(R Z7561 u44 44),(R u1 Z16 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4909 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1898,(R (R Z5386 u90 90) u107 107),Z1898,Z1898⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z6858 u98 98),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨Z194,(R Z4330 u27 27),(R (R Z7745 u28 28) u98 98),Z194⟩,⟨(R (R Z942 u23 23) u27 27),Z5016,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z2069,(R Z5534 u29 29),Z2069,Z2069⟩,⟨Z3422,(R Z6998 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),Z4566,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5142 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z5730 u124 124),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3656,Z7195,Z3656,Z3656⟩⟩,⟨⟨Z551,Z4773,Z551,Z551⟩,⟨Z1723,(R Z5266 u124 124),Z1723,Z1723⟩,⟨Z2657,Z6747,Z2657,Z2657⟩,⟨Z3875,Z7409,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4199 u29 29),(R Z7595 u28 28),(R u65 Z33 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4932,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1925,(R (R Z5423 u27 27) u29 29),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R Z6878 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z286,(R Z4379 u29 29),(R Z7762 u28 28),Z286⟩,⟨Z982,(R Z5049 u124 124),Z982,Z982⟩,⟨(R Z2131 u107 107),(R Z5560 u29 29),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3455,Z7063,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z427 65),Z4631,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5181 u84 84) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2509 57),Z5775,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7255 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z587,(R (R Z4797 u90 90) u124 124),Z587,Z587⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨Z2680,Z6778,Z2680,Z2680⟩,⟨(R Z3967 u124 124),(R Z7447 u28 28),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4255 u27 27) u90 90),(R (R Z7644 u28 28) u98 98),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4956 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5458 u27 27),Z1977,Z1977⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6895,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4406 u29 29),(R Z7810 u98 98),(R u71 Z318 71)⟩,⟨Z1060,(R (R Z5080 u84 84) u90 90),Z1060,Z1060⟩,⟨(R Z2210 u44 44),Z5664,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3528,Z7096,Z3528,Z3528⟩⟩,⟨⟨Z462,(R Z4704 u124 124),Z462,Z462⟩,⟨(R Z1389 u95 95),(R Z5210 u27 27),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u54 Z2573 54),Z5824,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3764,(R Z7289 u44 44),Z3764,Z3764⟩⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z4824 u29 29) u124 124),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1821,(R (R Z5328 u29 29) u90 90),Z1821,Z1821⟩,⟨Z2761,Z6799,Z2761,Z2761⟩,⟨(R Z4042 u124 124),(R Z7483 u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨Z160,(R Z4289 u90 90),(R Z7695 u28 28),Z160⟩,⟨Z878,Z4991,Z878,Z878⟩,⟨(R u71 Z2018 71),(R (R Z5486 u27 27) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,Z6931,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z335 7),Z4495,Z7832,(R u7 Z335 7)⟩,⟨(R u54 Z1092 54),(R (R (R Z5106 u29 29) u84 84) u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2321 u61 61),Z5698,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3616,Z7152,Z3616,Z3616⟩⟩,⟨⟨(R Z515 u15 15),(R Z4751 u84 84),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5231 u29 29),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2634,(R Z6727 u44 44),Z2634,Z2634⟩,⟨Z3823,Z7352,Z3823,Z3823⟩⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨Z1854,(R Z5363 u90 90),Z1854,Z1854⟩,⟨(R u63 Z2842 63),(R Z6831 u98 98),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4086 u107 107),(R Z7518 u44 44),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4158 u84 84),(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z740 71),(R Z4916 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1903,(R Z5393 u90 90),Z1903,Z1903⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z6862 u98 98),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4345 u27 27),(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z5023 u107 107),Z961,Z961⟩,⟨Z2083,(R (R Z5540 u29 29) u124 124),Z2083,Z2083⟩,⟨Z3428,Z7017,Z3428,Z3428⟩⟩,⟨⟨Z386,Z4575,Z386,Z386⟩,⟨(R u32 Z1193 32),(R Z5151 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2449 u107 107) u112 112),Z5743,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3668,Z7200,Z3668,Z3668⟩⟩,⟨⟨Z575,Z4778,Z575,Z575⟩,⟨Z1729,Z5272,Z1729,Z1729⟩,⟨Z2661,Z6757,Z2661,Z2661⟩,⟨Z3883,Z7416,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4212,(R (R Z7608 u44 44) u98 98),(R u1 Z37 1)⟩,⟨(R Z806 u112 112),(R (R Z4938 u29 29) u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1931,(R (R (R Z5429 u27 27) u29 29) u124 124),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6882,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z290,(R (R Z4387 u29 29) u107 107),(R Z7766 u28 28),Z290⟩,⟨(R Z995 u28 28),(R (R Z5059 u29 29) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5572 u29 29),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3498,Z7071,Z3498,Z3498⟩⟩,⟨⟨Z436,(R Z4642 u124 124),Z436,Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5193 u27 27) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2538 121),(R Z5784 u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3733,(R Z7267 u98 98),Z3733,Z3733⟩⟩,⟨⟨Z591,(R Z4807 u27 27),Z591,Z591⟩,⟨Z1790,(R Z5305 u124 124),Z1790,Z1790⟩,⟨(R Z2689 u56 56),Z6782,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R Z3990 u27 27),(R Z7451 u28 28),(R Z3990 u27 27),(R Z3990 u27 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4260 u29 29) u90 90),(R Z7651 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z4961 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),(R (R Z5464 u27 27) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,Z6899,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4415 u29 29) u124 124),(R (R Z7814 u44 44) u98 98),(R u71 Z322 71)⟩,⟨Z1070,(R (R (R Z5088 u27 27) u29 29) u84 84),Z1070,Z1070⟩,⟨Z2283,(R Z5670 u124 124),Z2283,Z2283⟩,⟨Z3547,Z7121,Z3547,Z3547⟩⟩,⟨⟨Z477,Z4734,Z477,Z477⟩,⟨(R Z1393 u95 95),(R Z5214 u27 27),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2590,Z5853,Z2590,Z2590⟩,⟨Z3787,(R Z7299 u98 98),Z3787,Z3787⟩⟩,⟨⟨Z631,Z4843,Z631,Z631⟩,⟨Z1828,(R (R Z5332 u29 29) u90 90),Z1828,Z1828⟩,⟨(R (R Z2769 u118 118) u125 125),Z6804,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4054,Z7487,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z164,(R Z4295 u90 90),Z7712,Z164⟩,⟨Z897,Z4997,Z897,Z897⟩,⟨(R u71 Z2023 71),(R (R Z5501 u27 27) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),(R Z4508 u124 124),Z7841,(R u7 Z339 7)⟩,⟨Z1105,(R (R (R Z5113 u29 29) u84 84) u124 124),Z1105,Z1105⟩,⟨Z2339,Z5709,Z2339,Z2339⟩,⟨Z3627,Z7156,Z3627,Z3627⟩⟩,⟨⟨Z520,(R Z4757 u84 84),Z520,Z520⟩,⟨(R u1 Z1666 1),(R Z5249 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,Z6732,Z2642,Z2642⟩,⟨Z3835,(R Z7370 u98 98),Z3835,Z3835⟩⟩,⟨⟨Z663,(R Z4868 u107 107),Z663,Z663⟩,⟨Z1864,(R Z5368 u90 90),Z1864,Z1864⟩,⟨(R u120 Z2855 120),(R Z6835 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z4102,(R Z7526 u28 28),Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u124 124),Z7547,(R u1 Z5 1)⟩,⟨Z679,Z4889,Z679,Z679⟩,⟨(R Z1870 u98 98),(R Z5376 u90 90),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2877 u127 127),(R Z6843 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z182,(R (R Z4307 u90 90) u124 124),(R Z7727 u44 44),Z182⟩,⟨(R (R Z914 u84 84) u90 90),Z5004,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u48 Z2045 48),(R Z5524 u29 29),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3385,Z6980,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),Z4532,Z7848,(R u7 Z344 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5132 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2347 u125 125),(R Z5719 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3642,(R Z7168 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R Z541 u107 107),(R Z4763 u84 84),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1701 65),(R Z5256 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R Z6738 u28 28),Z2647,Z2647⟩,⟨Z3860,(R Z7393 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4176 u84 84),Z7586,(R u65 Z26 65)⟩,⟨Z758,(R Z4923 u29 29),Z758,Z758⟩,⟨Z1914,(R Z5408 u90 90),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z6867,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4356 u27 27),(R Z7754 u28 28),Z247⟩,⟨Z969,Z5031,Z969,Z969⟩,⟨(R u57 Z2099 57),(R Z5547 u29 29),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3443,Z7038,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4604 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5160 u84 84) u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u48 Z2463 48),(R Z5756 u107 107),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3691,Z7224,Z3691,Z3691⟩⟩,⟨⟨Z580,(R Z4787 u90 90),Z580,Z580⟩,⟨Z1738,(R Z5280 u107 107),Z1738,Z1738⟩,⟨Z2666,Z6764,Z2666,Z2666⟩,⟨(R Z3903 u84 84),(R Z7430 u44 44),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R Z7623 u44 44),(R u1 Z42 1)⟩,⟨Z811,(R Z4946 u90 90),Z811,Z811⟩,⟨(R Z1946 u46 46),(R Z5448 u27 27),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z295,(R Z4398 u29 29),(R (R Z7799 u44 44) u98 98),Z295⟩,⟨(R Z1046 u23 23),(R Z5067 u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5582 u29 29) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3506,(R Z7078 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z452,(R Z4685 u124 124),Z452,Z452⟩,⟨Z1370,(R (R Z5199 u90 90) u107 107),Z1370,Z1370⟩,⟨(R u121 Z2548 121),(R Z5802 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,(R Z7274 u44 44),Z3741,Z3741⟩⟩,⟨⟨Z596,(R Z4815 u29 29),Z596,Z596⟩,⟨(R Z1813 u107 107),(R (R Z5317 u27 27) u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2704 120),Z6788,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z4008,(R Z7466 u98 98),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4274 u90 90),(R Z7684 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z4969 u29 29),Z859,Z859⟩,⟨(R u7 Z1996 7),(R (R Z5471 u27 27) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z328 71),Z4474,Z7824,(R u71 Z328 71)⟩,⟨Z1076,(R (R Z5096 u27 27) u84 84),Z1076,Z1076⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5678 u107 107) u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3566,(R Z7135 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z488,Z4740,Z488,Z488⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5223 u29 29),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6715,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3805,(R Z7322 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z641,Z4851,Z641,Z641⟩,⟨(R Z1839 u44 44),(R Z5352 u90 90),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6813,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4066 u29 29),(R Z7497 u44 44),(R Z4066 u29 29),(R Z4066 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4135 u29 29) u84 84),(R Z7557 u44 44),(R u1 Z13 1)⟩,⟨(R Z700 u110 110),(R Z4904 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1893,(R (R Z5382 u90 90) u107 107),Z1893,Z1893⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6847 u28 28),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4325 u27 27),(R (R Z7742 u28 28) u98 98),(R Z190 u84 84)⟩,⟨Z921,(R Z5010 u124 124),Z921,Z921⟩,⟨(R u120 Z2059 120),(R (R Z5530 u29 29) u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3412,(R Z6995 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),Z4540,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5138 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z5726,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3649,Z7182,Z3649,Z3649⟩⟩,⟨⟨Z546,(R Z4769 u27 27),Z546,Z546⟩,⟨Z1714,Z5262,Z1714,Z1714⟩,⟨Z2652,(R Z6744 u44 44),Z2652,Z2652⟩,⟨Z3864,(R Z7401 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4190 u90 90),(R Z7592 u28 28),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z774 32) 48),(R Z4928 u107 107),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨Z1922,(R (R Z5420 u27 27) u29 29),Z1922,Z1922⟩,⟨(R u121 Z2956 121),(R Z6874 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z272,(R Z4374 u29 29),(R (R Z7759 u28 28) u44 44),Z272⟩,⟨Z976,Z5043,Z976,Z976⟩,⟨(R u121 Z2119 121),(R (R Z5554 u29 29) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3451,(R Z7058 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z5170 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z5764,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3710,(R Z7250 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z584,(R Z4793 u90 90),Z584,Z584⟩,⟨Z1771,Z5287,Z1771,Z1771⟩,⟨Z2674,Z6773,Z2674,Z2674⟩,⟨Z3935,(R Z7440 u44 44),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4247 u124 124),(R Z7629 u44 44),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),(R (R Z4952 u27 27) u29 29),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5454 u27 27),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4403 u29 29),(R (R Z7804 u44 44) u98 98),(R u7 Z306 7)⟩,⟨Z1054,(R (R (R Z5073 u27 27) u84 84) u90 90),Z1054,Z1054⟩,⟨Z2204,Z5659,Z2204,Z2204⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩,⟨⟨Z459,Z4695,Z459,Z459⟩,⟨Z1381,(R Z5204 u90 90),Z1381,Z1381⟩,⟨Z2560,(R (R Z5809 u107 107) u124 124),Z2560,Z2560⟩,⟨Z3760,(R Z7283 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z4820 u29 29),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R Z1817 u107 107),(R (R Z5322 u27 27) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6793,Z2735,Z2735⟩,⟨Z4030,Z7472,Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4279 u90 90) u107 107),(R Z7692 u28 28),Z155⟩,⟨Z873,(R Z4974 u29 29),Z873,Z873⟩,⟨(R u71 Z2012 71),(R (R (R Z5479 u27 27) u107 107) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z6926,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z332 71),Z4491,(R Z7829 u44 44),(R u71 Z332 71)⟩,⟨(R u54 Z1083 54),(R (R Z5103 u29 29) u84 84),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5693,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R Z7147 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R Z492 u90 90),Z4746,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5227 u29 29),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2623,(R Z6723 u98 98),Z2623,Z2623⟩,⟨Z3816,(R Z7343 u28 28),Z3816,Z3816⟩⟩,⟨⟨Z649,(R Z4857 u124 124),Z649,Z649⟩,⟨Z1851,(R Z5358 u90 90),Z1851,Z1851⟩,⟨Z2825,Z6818,Z2825,Z2825⟩,⟨Z4079,(R Z7512 u28 28),Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4148 u84 84),(R Z7562 u44 44),(R u1 Z17 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4910 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1899,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1899,Z1899⟩,⟨(R u128 (R u120 Z2922 120) 128),(R (R Z6859 u44 44) u98 98),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4334 u27 27) u107 107),(R (R Z7746 u28 28) u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z943 u23 23) u27 27),Z5017,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u120 Z2072 120),(R Z5536 u29 29),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3424,(R Z6999 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z368 71),Z4567,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5143 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2413 63),Z5738,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3661,Z7197,Z3661,Z3661⟩⟩,⟨⟨Z557,Z4774,Z557,Z557⟩,⟨Z1724,(R Z5268 u107 107),Z1724,Z1724⟩,⟨Z2658,Z6749,Z2658,Z2658⟩,⟨Z3880,Z7412,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4200 u29 29),(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨Z785,Z4933,Z785,Z785⟩,⟨(R u54 Z1927 54),(R (R Z5425 u27 27) u29 29),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2963 121),(R Z6879 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z287,(R Z4380 u29 29),(R (R Z7763 u28 28) u44 44),Z287⟩,⟨Z983,(R Z5052 u124 124),Z983,Z983⟩,⟨Z2136,(R Z5561 u29 29),Z2136,Z2136⟩,⟨Z3456,(R Z7064 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z428 65),Z4634,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5183 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),(R Z5777 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3718,(R Z7256 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z588,(R (R Z4799 u27 27) u29 29),Z588,Z588⟩,⟨Z1787,Z5299,Z1787,Z1787⟩,⟨Z2681,Z6779,Z2681,Z2681⟩,⟨Z3974,(R Z7448 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4257 u29 29) u90 90),(R (R Z7648 u28 28) u44 44),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R Z4957 u27 27) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z5459 u27 27),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4407 u29 29),(R Z7811 u98 98),(R u71 Z319 71)⟩,⟨Z1062,(R (R Z5083 u84 84) u90 90),Z1062,Z1062⟩,⟨(R Z2212 u44 44),Z5666,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z467,(R Z4714 u124 124),Z467,Z467⟩,⟨(R Z1390 u95 95),(R Z5211 u27 27),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2576,(R Z5826 u124 124),Z2576,Z2576⟩,⟨Z3776,Z7290,Z3776,Z3776⟩⟩,⟨⟨Z626,Z4838,Z626,Z626⟩,⟨Z1822,(R (R Z5329 u29 29) u90 90),Z1822,Z1822⟩,⟨Z2764,Z6801,Z2764,Z2764⟩,⟨(R Z4044 u124 124),(R Z7484 u44 44),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨Z161,(R Z4290 u90 90),(R Z7707 u98 98),Z161⟩,⟨Z879,(R Z4993 u107 107),Z879,Z879⟩,⟨(R u71 Z2019 71),(R Z5494 u27 27),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R Z6936 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),Z4497,(R Z7837 u44 44),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),(R (R Z5109 u29 29) u84 84),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2332,(R Z5700 u124 124),Z2332,Z2332⟩,⟨Z3618,Z7153,Z3618,Z3618⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4752 u84 84) u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z5233 u29 29) u124 124),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2635,Z6729,Z2635,Z2635⟩,⟨Z3824,(R (R Z7358 u28 28) u44 44),Z3824,Z3824⟩⟩,⟨⟨Z653,Z4863,Z653,Z653⟩,⟨Z1861,(R (R Z5364 u90 90) u107 107),Z1861,Z1861⟩,⟨(R (R Z2848 u23 23) u56 56),Z6832,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z4091,Z7519,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u84 84),(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R Z4917 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1905,(R (R Z5395 u90 90) u124 124),Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4347 u27 27),(R (R Z7750 u28 28) u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z5024 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5542 u29 29) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3430,Z7020,Z3430,Z3430⟩⟩,⟨⟨Z387,(R Z4582 u124 124),Z387,Z387⟩,⟨(R u32 Z1199 32),(R Z5152 u84 84),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z5745 u124 124),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3670,Z7201,Z3670,Z3670⟩⟩,⟨⟨Z576,Z4780,Z576,Z576⟩,⟨Z1732,Z5273,Z1732,Z1732⟩,⟨Z2662,Z6759,Z2662,Z2662⟩,⟨Z3884,(R Z7419 u44 44),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R Z7610 u98 98),(R u1 Z38 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4940 u90 90),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u54 Z1936 54),(R Z5443 u27 27),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3020 57),Z6883,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R Z4390 u29 29),(R Z7767 u28 28),Z291⟩,⟨(R Z996 u28 28),(R Z5061 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5573 u29 29),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3500,(R Z7072 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z440,(R Z4643 u124 124),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5194 u29 29) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R Z5790 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z7268 u44 44) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z592,(R Z4808 u27 27),Z592,Z592⟩,⟨Z1791,(R Z5308 u124 124),Z1791,Z1791⟩,⟨(R Z2692 u56 56),(R Z6783 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨(R Z3994 u29 29),(R Z7452 u28 28),(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4265 u90 90),Z7668,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z4962 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),(R Z5465 u27 27),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,Z6900,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4416 u29 29) u124 124),(R Z7816 u98 98),(R u71 Z324 71)⟩,⟨Z1072,(R (R Z5090 u27 27) u84 84),Z1072,Z1072⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z5672 u107 107),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3550,(R Z7130 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z479,(R Z4735 u90 90),Z479,Z479⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5216 u27 27),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z5855 u124 124),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3789,Z7300,Z3789,Z3789⟩⟩,⟨⟨Z632,Z4845,Z632,Z632⟩,⟨Z1830,(R (R Z5334 u29 29) u90 90),Z1830,Z1830⟩,⟨(R (R Z2770 u118 118) u125 125),Z6807,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4055,Z7490,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z165,(R Z4297 u90 90),Z7713,Z165⟩,⟨Z909,Z4998,Z909,Z909⟩,⟨Z2024,(R (R Z5504 u27 27) u124 124),Z2024,Z2024⟩,⟨Z3378,(R Z6942 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),Z4514,(R Z7843 u44 44),(R u7 Z340 7)⟩,⟨Z1108,(R Z5127 u84 84),Z1108,Z1108⟩,⟨(R (R Z2342 u110 110) u125 125),Z5711,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3632,Z7157,Z3632,Z3632⟩⟩,⟨⟨Z522,(R Z4758 u84 84),Z522,Z522⟩,⟨(R u1 Z1672 1),Z5250,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6733,Z2643,Z2643⟩,⟨Z3837,Z7380,Z3837,Z3837⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4870 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1865 u98 98),(R Z5369 u90 90),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2857 120),Z6836,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4103,(R (R Z7527 u28 28) u44 44),Z4103,Z4103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4115 u124 124),(R Z7548 u44 44),(R u1 Z6 1)⟩,⟨Z680,(R Z4892 u124 124),Z680,Z680⟩,⟨Z1871,(R Z5377 u90 90),Z1871,Z1871⟩,⟨(R u128 (R u120 Z2909 120) 128),(R (R Z6844 u28 28) u44 44),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨Z185,(R (R Z4314 u27 27) u29 29),(R Z7728 u44 44),Z185⟩,⟨(R Z915 u90 90),Z5006,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u48 Z2048 48),(R Z5526 u29 29),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3386,(R Z6988 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),Z4535,(R Z7849 u44 44),(R u71 Z361 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5133 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2401,(R Z5720 u107 107),Z2401,Z2401⟩,⟨Z3644,Z7170,Z3644,Z3644⟩⟩,⟨⟨(R Z543 u107 107),(R Z4764 u84 84),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1703 65),Z5258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6740 u98 98),Z2648,Z2648⟩,⟨Z3861,Z7396,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4182 u84 84) u124 124),(R (R Z7589 u28 28) u98 98),(R u65 Z27 65)⟩,⟨(R u32 Z770 32),Z4925,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1919,(R (R Z5410 u90 90) u124 124),Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6869,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R (R Z4362 u27 27) u124 124),(R (R Z7755 u28 28) u44 44),Z268⟩,⟨Z971,Z5032,Z971,Z971⟩,⟨(R u57 Z2102 57),(R (R Z5549 u29 29) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3445,(R Z7043 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z402 1),(R Z4606 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1235,Z1235⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z5757 u107 107),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3696,Z7235,Z3696,Z3696⟩⟩,⟨⟨Z581,(R Z4788 u90 90),Z581,Z581⟩,⟨Z1765,(R Z5281 u107 107),Z1765,Z1765⟩,⟨Z2668,Z6766,Z2668,Z2668⟩,⟨(R Z3911 u90 90),(R Z7434 u28 28),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,Z7625,(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R Z4947 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R Z5449 u27 27),Z1954,Z1954⟩,⟨(R u121 Z3059 121),Z6888,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z296,(R Z4399 u29 29),(R Z7800 u98 98),Z296⟩,⟨(R (R Z1049 u23 23) u29 29),(R Z5068 u84 84),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R (R Z2186 u98 98) u122 122),Z5653,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3512,Z7079,Z3512,Z3512⟩⟩,⟨⟨Z453,(R Z4686 u124 124),Z453,Z453⟩,⟨Z1375,(R Z5200 u90 90),Z1375,Z1375⟩,⟨(R u121 Z2550 121),(R Z5803 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3756,Z7275,Z3756,Z3756⟩⟩,⟨⟨Z597,(R Z4816 u29 29),Z597,Z597⟩,⟨Z1814,(R (R (R Z5318 u27 27) u90 90) u107 107),Z1814,Z1814⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6789 u44 44),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z4010,Z7469,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4275 u90 90),(R (R Z7689 u28 28) u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R (R Z4970 u29 29) u107 107),Z864,Z864⟩,⟨(R u7 Z1997 7),(R (R Z5475 u27 27) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3337,(R Z6922 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R Z4478 u107 107),Z7825,(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5097 u27 27) u84 84),Z1077,Z1077⟩,⟨Z2295,Z5681,Z2295,Z2295⟩,⟨Z3568,(R Z7136 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z489 u90 90),Z4741,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1490,(R Z5224 u29 29),Z1490,Z1490⟩,⟨Z2613,Z6716,Z2613,Z2613⟩,⟨Z3806,(R Z7324 u98 98),Z3806,Z3806⟩⟩,⟨⟨Z644,Z4853,Z644,Z644⟩,⟨(R Z1843 u44 44),(R (R Z5354 u90 90) u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6814 u44 44),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4067 u29 29),Z7498,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),Z7558,(R u1 Z14 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4906 u27 27) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1894,(R (R Z5384 u90 90) u107 107),Z1894,Z1894⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z6856 u98 98),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4327 u27 27),(R (R Z7743 u28 28) u98 98),(R Z191 u84 84)⟩,⟨(R (R Z938 u23 23) u27 27),Z5013,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u120 Z2062 120),(R Z5532 u29 29),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3413,(R Z6996 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),(R Z4547 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R (R Z5139 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2406 48),Z5727,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3651,Z7187,Z3651,Z3651⟩⟩,⟨⟨Z547,(R Z4770 u29 29),Z547,Z547⟩,⟨Z1715,Z5263,Z1715,Z1715⟩,⟨Z2655,Z6745,Z2655,Z2655⟩,⟨Z3866,(R Z7407 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4191 u90 90),(R (R Z7593 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R u48 Z776 48),Z4929,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1923,(R (R Z5421 u27 27) u29 29),Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z6875,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z284,(R Z4377 u29 29),(R Z7760 u28 28),Z284⟩,⟨Z977,(R Z5045 u124 124),Z977,Z977⟩,⟨(R u121 Z2126 121),(R (R Z5555 u29 29) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3452,(R Z7060 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z422 65),Z4628,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5178 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5766 u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3713,(R (R Z7253 u28 28) u44 44),Z3713,Z3713⟩⟩,⟨⟨Z585,(R Z4794 u90 90),Z585,Z585⟩,⟨Z1773,Z5288,Z1773,Z1773⟩,⟨Z2675,Z6774,Z2675,Z2675⟩,⟨(R Z3939 u107 107),(R (R Z7445 u28 28) u98 98),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4248 u124 124),Z7630,(R u65 Z64 65)⟩,⟨(R u1 Z827 1),(R Z4954 u27 27),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z5455 u27 27) u107 107),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6893 u98 98),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4404 u29 29),(R (R Z7808 u44 44) u98 98),(R u7 Z310 7)⟩,⟨Z1056,(R (R (R Z5074 u29 29) u84 84) u90 90),Z1056,Z1056⟩,⟨Z2207,(R Z5661 u124 124),Z2207,Z2207⟩,⟨Z3522,(R Z7085 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z460,(R Z4702 u124 124),Z460,Z460⟩,⟨Z1387,(R (R Z5206 u90 90) u124 124),Z1387,Z1387⟩,⟨(R u54 Z2567 54),(R (R Z5812 u107 107) u124 124),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3762,(R Z7287 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R Z4821 u29 29),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨Z1818,(R (R Z5323 u27 27) u90 90),Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6795,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4031,(R Z7479 u44 44),Z4031,Z4031⟩⟩⟩,⟨⟨⟨Z157,(R Z4282 u90 90),(R (R Z7693 u28 28) u44 44),Z157⟩,⟨Z875,(R Z4975 u29 29),Z875,Z875⟩,⟨(R u71 Z2013 71),(R Z5482 u27 27),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,Z6927,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z333 71),Z4492,Z7830,(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5104 u29 29) u84 84),Z1088,Z1088⟩,⟨(R (R Z2319 u46 46) u61 61),Z5694,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3614,(R (R Z7148 u44 44) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z493,Z4747,Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5229 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2629,Z6724,Z2629,Z2629⟩,⟨Z3818,Z7346,Z3818,Z3818⟩⟩,⟨⟨Z650,(R Z4859 u107 107),Z650,Z650⟩,⟨Z1852,(R Z5359 u90 90),Z1852,Z1852⟩,⟨(R u63 Z2836 63),Z6822,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4082,Z7515,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u84 84),(R Z7563 u44 44),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R Z4911 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1900,(R Z5391 u90 90),Z1900,Z1900⟩,⟨(R u120 Z2923 120),(R Z6860 u98 98),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4335 u27 27) u107 107),(R (R Z7747 u28 28) u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,(R Z5019 u124 124),Z954,Z954⟩,⟨(R u120 Z2075 120),(R Z5537 u29 29),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3425,(R Z7009 u98 98),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z369 71),Z4571,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1177 u95 95),(R Z5144 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u63 Z2418 63),Z5739,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3663,(R Z7198 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4775 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1726,Z5269,Z1726,Z1726⟩,⟨Z2659,(R Z6754 u28 28),Z2659,Z2659⟩,⟨Z3881,(R Z7413 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4205,(R Z7605 u98 98),Z35⟩,⟨Z795,(R Z4935 u124 124),Z795,Z795⟩,⟨Z1928,(R (R Z5426 u27 27) u29 29),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6880 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z288,(R Z4383 u29 29),(R (R Z7764 u28 28) u44 44),Z288⟩,⟨Z986,(R (R Z5057 u84 84) u90 90),Z986,Z986⟩,⟨Z2145,(R Z5562 u29 29),Z2145,Z2145⟩,⟨Z3458,Z7068,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z430 65),Z4635,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R (R Z5185 u84 84) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2521 57),Z5779,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3719,(R Z7265 u98 98),Z3719,Z3719⟩⟩,⟨⟨Z589,(R Z4801 u27 27),Z589,Z589⟩,⟨Z1788,(R Z5301 u124 124),Z1788,Z1788⟩,⟨Z2682,Z6780,Z2682,Z2682⟩,⟨(R Z3978 u84 84),(R (R Z7449 u28 28) u44 44),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4258 u29 29) u90 90),(R Z7649 u28 28),(R Z87 u98 98)⟩,⟨(R u65 Z845 65),(R Z4958 u27 27),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z5460 u27 27),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z6897 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R Z4408 u29 29),(R (R Z7812 u44 44) u98 98),(R u71 Z320 71)⟩,⟨Z1064,(R (R Z5084 u84 84) u90 90),Z1064,Z1064⟩,⟨(R Z2213 u44 44),Z5667,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3545,Z7100,Z3545,Z3545⟩⟩,⟨⟨Z470,(R Z4715 u124 124),Z470,Z470⟩,⟨Z1391,(R Z5212 u27 27),Z1391,Z1391⟩,⟨(R u54 Z2579 54),(R Z5830 u124 124),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3784,Z7294,Z3784,Z3784⟩⟩,⟨⟨Z628,Z4839,Z628,Z628⟩,⟨Z1824,(R (R Z5330 u29 29) u90 90),Z1824,Z1824⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6802 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4049 u84 84),(R Z7485 u44 44),(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩⟩,⟨⟨⟨Z162,(R Z4291 u90 90),(R (R Z7708 u44 44) u98 98),Z162⟩,⟨Z882,Z4994,Z882,Z882⟩,⟨(R u71 Z2021 71),(R Z5495 u27 27),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z6938 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),Z4498,(R Z7838 u44 44),(R u7 Z337 7)⟩,⟨(R Z1097 u30 30),(R (R Z5110 u29 29) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2334,(R Z5703 u124 124),Z2334,Z2334⟩,⟨Z3619,(R Z7154 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4754 u29 29) u84 84),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨Z2637,Z6730,Z2637,Z2637⟩,⟨Z3830,(R Z7359 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z654,Z4864,Z654,Z654⟩,⟨Z1862,(R Z5365 u90 90),Z1862,Z1862⟩,⟨(R u120 Z2852 120),Z6833,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z4098,Z7520,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u84 84),Z7581,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),(R (R Z4919 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1908,(R Z5403 u90 90),Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z6864,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4348 u27 27),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5025 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5543 u29 29),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3434,(R Z7031 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z389 1),(R Z4590 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5153 u84 84),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z5748 u124 124),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3672,(R Z7205 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z577,(R Z4782 u124 124),Z577,Z577⟩,⟨Z1734,(R Z5275 u124 124),Z1734,Z1734⟩,⟨Z2663,(R Z6760 u44 44),Z2663,Z2663⟩,⟨Z3885,Z7420,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4222,Z7613,(R u1 Z39 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4941 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1937,(R Z5444 u27 27),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z292,(R Z4391 u29 29),(R Z7768 u28 28),Z292⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5575 u29 29) u124 124),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3501,(R Z7074 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z446,(R Z4644 u124 124),Z446,Z446⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5196 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2542 121),(R Z5791 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R Z7269 u98 98),Z3737,Z3737⟩⟩,⟨⟨Z593,(R Z4809 u27 27),Z593,Z593⟩,⟨Z1794,(R (R (R Z5313 u27 27) u29 29) u90 90),Z1794,Z1794⟩,⟨(R u120 Z2693 120),(R Z6785 u98 98),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z4001,(R Z7461 u98 98),Z4001,Z4001⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u90 90),(R Z7674 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z4964 u27 27) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z5467 u27 27),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R Z6909 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),Z4470,Z7821,(R u71 Z325 71)⟩,⟨Z1073,(R (R Z5091 u27 27) u84 84),Z1073,Z1073⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z5674 u107 107),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3551,(R Z7132 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z481,(R Z4736 u27 27),Z481,Z481⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5217 u27 27),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5858 u124 124),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3799,Z7301,Z3799,Z3799⟩⟩,⟨⟨Z635,(R Z4847 u124 124),Z635,Z635⟩,⟨Z1831,(R (R Z5335 u29 29) u90 90),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6808 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4058 u90 90),(R Z7491 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z166,(R Z4298 u90 90),(R Z7714 u44 44),Z166⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5000 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,(R Z5521 u29 29),Z2030,Z2030⟩,⟨Z3380,(R Z6955 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z341 7),Z4515,(R Z7844 u44 44),(R u7 Z341 7)⟩,⟨Z1114,(R Z5128 u84 84),Z1114,Z1114⟩,⟨(R (R Z2344 u110 110) u125 125),Z5712,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3633,Z7158,Z3633,Z3633⟩⟩,⟨⟨Z525,(R (R Z4759 u84 84) u107 107),Z525,Z525⟩,⟨Z1680,Z5252,Z1680,Z1680⟩,⟨Z2644,Z6734,Z2644,Z2644⟩,⟨Z3854,Z7382,Z3854,Z3854⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4874 u107 107) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1866 u98 98),(R (R Z5371 u90 90) u124 124),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2858 120),Z6837,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4105,(R Z7528 u28 28),Z4105,Z4105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4127 u84 84) u90 90),Z7550,(R u1 Z7 1)⟩,⟨Z683,(R Z4896 u124 124),Z683,Z683⟩,⟨Z1879,(R Z5378 u90 90),Z1879,Z1879⟩,⟨(R u120 Z2910 120),(R Z6845 u28 28),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4315 u27 27) u29 29),(R Z7729 u44 44),(R Z188 u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),Z5007,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2053 u56 56),(R Z5527 u29 29),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3388,(R (R Z6993 u28 28) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z362 71),Z4537,(R Z7850 u44 44),(R u71 Z362 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5134 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2402 48),(R Z5721 u107 107),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3645,Z7175,Z3645,Z3645⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4766 u84 84) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u65 Z1704 65),(R Z5259 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6741,Z2649,Z2649⟩,⟨Z3862,Z7398,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4183 u84 84) u124 124),(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨(R u48 Z771 48),Z4926,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1920,(R (R Z5413 u90 90) u124 124),Z1920,Z1920⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6872,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4363 u27 27) u124 124),(R Z7756 u28 28),Z269⟩,⟨Z973,(R Z5034 u124 124),Z973,Z973⟩,⟨(R u121 Z2115 121),(R (R Z5551 u29 29) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3446,Z7046,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4614 u107 107) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5166 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R Z5759 u107 107) u124 124),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3707,Z7245,Z3707,Z3707⟩⟩,⟨⟨Z582,(R (R Z4790 u90 90) u107 107),Z582,Z582⟩,⟨Z1767,(R (R Z5283 u107 107) u124 124),Z1767,Z1767⟩,⟨Z2669,(R Z6769 u28 28),Z2669,Z2669⟩,⟨(R Z3915 u27 27),(R Z7436 u98 98),(R Z3915 u27 27),(R Z3915 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R Z7627 u44 44),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),(R Z4948 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5450 u27 27),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z6889,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z297,(R Z4400 u29 29),(R Z7801 u98 98),Z297⟩,⟨Z1051,(R Z5069 u84 84),Z1051,Z1051⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5654 u107 107),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3517,Z7080,Z3517,Z3517⟩⟩,⟨⟨Z456,(R Z4687 u124 124),Z456,Z456⟩,⟨Z1376,(R Z5202 u90 90),Z1376,Z1376⟩,⟨(R u121 Z2551 121),(R (R Z5805 u107 107) u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3758,Z7276,Z3758,Z3758⟩⟩,⟨⟨Z598,(R (R Z4817 u29 29) u107 107),Z598,Z598⟩,⟨(R Z1815 u107 107),(R (R Z5319 u27 27) u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z6790,Z2719,Z2719⟩,⟨(R Z4014 u107 107),(R Z7470 u44 44),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4277 u90 90) u107 107),(R Z7690 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,(R Z4971 u29 29),Z866,Z866⟩,⟨(R u71 Z2007 71),(R (R Z5476 u27 27) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,(R Z6924 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z330 71),Z4482,(R Z7827 u44 44),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5098 u27 27) u84 84),Z1079,Z1079⟩,⟨Z2310,Z5683,Z2310,Z2310⟩,⟨Z3569,(R Z7145 u98 98),Z3569,Z3569⟩⟩,⟨⟨(R Z490 u90 90),Z4743,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5225 u29 29),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2619,Z6720,Z2619,Z2619⟩,⟨Z3808,Z7327,Z3808,Z3808⟩⟩,⟨⟨Z646,Z4854,Z646,Z646⟩,⟨Z1849,(R Z5355 u90 90),Z1849,Z1849⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6815,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4074,Z7499,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4144 u84 84),Z7559,(R u1 Z15 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4907 u29 29) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1897,(R (R Z5385 u90 90) u107 107),Z1897,Z1897⟩,⟨(R u120 Z2914 120),(R Z6857 u98 98),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4328 u27 27),(R (R (R Z7744 u28 28) u44 44) u98 98),(R Z192 u84 84)⟩,⟨(R Z940 u23 23),Z5015,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u120 Z2068 120),(R (R Z5533 u29 29) u107 107),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3415,(R (R Z6997 u28 28) u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),(R Z4554 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5140 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z5728,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3654,(R Z7192 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z548,Z4772,Z548,Z548⟩,⟨Z1720,Z5264,Z1720,Z1720⟩,⟨Z2656,Z6746,Z2656,Z2656⟩,⟨Z3868,Z7408,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4195 u27 27),(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4931,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1924,(R (R (R Z5422 u27 27) u29 29) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z285,(R Z4378 u29 29),(R Z7761 u28 28),Z285⟩,⟨Z980,Z5047,Z980,Z980⟩,⟨(R u121 Z2128 121),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3454,Z7061,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z424 65),Z4630,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5179 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2507,Z5774,Z2507,Z2507⟩,⟨Z3715,(R Z7254 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z586,(R Z4795 u90 90),Z586,Z586⟩,⟨Z1779,(R Z5290 u124 124),Z1779,Z1779⟩,⟨Z2676,(R Z6775 u44 44),Z2676,Z2676⟩,⟨Z3955,(R Z7446 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4253 u27 27) u90 90),(R Z7639 u44 44),(R u65 Z66 65)⟩,⟨(R u1 Z828 1),(R Z4955 u27 27),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5456 u27 27),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6894,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z4405 u29 29),(R Z7809 u98 98),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1058,(R (R Z5077 u84 84) u90 90),Z1058,Z1058⟩,⟨Z2209,(R Z5663 u107 107),Z2209,Z2209⟩,⟨Z3524,(R Z7091 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z461,(R Z4703 u124 124),Z461,Z461⟩,⟨(R Z1388 u95 95),(R (R Z5208 u27 27) u29 29),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u54 Z2572 54),Z5823,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3763,(R Z7288 u44 44),Z3763,Z3763⟩⟩,⟨⟨(R Z624 u29 29),(R Z4822 u29 29),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1819,(R (R (R Z5325 u27 27) u90 90) u124 124),Z1819,Z1819⟩,⟨Z2757,(R Z6796 u28 28),Z2757,Z2757⟩,⟨Z4034,Z7480,Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z158,(R Z4283 u90 90),(R Z7694 u28 28),Z158⟩,⟨Z877,(R (R Z4977 u29 29) u124 124),Z877,Z877⟩,⟨(R u71 Z2016 71),(R Z5484 u27 27),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R Z6928 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z334,Z4494,Z7831,Z334⟩,⟨(R u54 Z1089 54),(R (R Z5105 u29 29) u84 84),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5696 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3615,(R Z7150 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4749 u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5230 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,⟨Z3821,Z7347,Z3821,Z3821⟩⟩,⟨⟨Z651,Z4860,Z651,Z651⟩,⟨Z1853,(R (R Z5361 u90 90) u124 124),Z1853,Z1853⟩,⟨Z2837,(R Z6829 u28 28),Z2837,Z2837⟩,⟨Z4083,Z7517,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u84 84) u107 107),Z7564,(R u65 Z19 65)⟩,⟨(R u71 Z736 71),(R Z4915 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,(R Z5392 u90 90),Z1902,Z1902⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z6861 u98 98),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4338 u27 27),(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5021 u107 107),Z958,Z958⟩,⟨(R Z2078 u112 112),(R Z5538 u29 29),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3427,(R (R Z7012 u44 44) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),Z4574,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5146 u84 84) u124 124),Z1182,Z1182⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z5741 u124 124),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3665,Z7199,Z3665,Z3665⟩⟩,⟨⟨Z574,Z4776,Z574,Z574⟩,⟨Z1728,Z5271,Z1728,Z1728⟩,⟨Z2660,(R Z6756 u98 98),Z2660,Z2660⟩,⟨Z3882,(R Z7415 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R Z7607 u98 98),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R (R Z4937 u27 27) u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u54 Z1930 54),(R (R Z5427 u27 27) u29 29),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨Z289,(R (R Z4386 u29 29) u107 107),(R (R Z7765 u28 28) u44 44),Z289⟩,⟨Z989,(R (R Z5058 u27 27) u84 84),Z989,Z989⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5564 u29 29) u124 124),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3491,Z7069,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R Z5188 u84 84) u124 124),Z1296,Z1296⟩,⟨(R u121 Z2535 121),(R Z5781 u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z7266 u98 98),Z3722,Z3722⟩⟩,⟨⟨Z590,(R Z4802 u27 27),Z590,Z590⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨Z2686,Z6781,Z2686,Z2686⟩,⟨(R Z3986 u90 90),(R Z7450 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4259 u29 29) u90 90),(R Z7650 u28 28),Z88⟩,⟨(R u65 Z847 65),(R Z4960 u27 27),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R (R Z5462 u27 27) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4414 u29 29) u124 124),(R (R Z7813 u44 44) u98 98),(R u71 Z321 71)⟩,⟨Z1067,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1067,Z1067⟩,⟨(R Z2214 u44 44),Z5668,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3546,Z7104,Z3546,Z3546⟩⟩,⟨⟨Z473,(R Z4733 u84 84),Z473,Z473⟩,⟨(R Z1392 u95 95),(R (R Z5213 u27 27) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2584 u58 58),(R Z5833 u124 124),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3786,(R Z7297 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z629,Z4841,Z629,Z629⟩,⟨Z1825,(R (R (R Z5331 u29 29) u90 90) u107 107),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z6803,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4050 u84 84),Z7486,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R Z4294 u90 90),(R Z7710 u98 98),Z163⟩,⟨Z887,Z4996,Z887,Z887⟩,⟨(R u71 Z2022 71),(R (R Z5497 u27 27) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z6939,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u124 124),(R Z7839 u44 44),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5111 u29 29) u84 84),Z1103,Z1103⟩,⟨Z2336,(R Z5708 u107 107),Z2336,Z2336⟩,⟨Z3620,Z7155,Z3620,Z3620⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4756 u84 84),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u1 Z1663 1),Z5248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2640,Z6731,Z2640,Z2640⟩,⟨Z3833,(R Z7361 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z657,(R Z4866 u124 124),Z657,Z657⟩,⟨Z1863,(R Z5367 u90 90),Z1863,Z1863⟩,⟨(R u120 Z2854 120),Z6834,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z4099,(R Z7524 u28 28),Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4168 u84 84),(R Z7584 u44 44),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z4921 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1909,(R Z5404 u90 90),Z1909,Z1909⟩,⟨(R u57 Z2941 57),(R Z6865 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4353 u27 27),(R Z7752 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5027 u107 107) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5545 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3437,(R Z7032 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z392 1),(R Z4602 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R (R Z5157 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z5753 u107 107),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3689,(R Z7211 u44 44),Z3689,Z3689⟩⟩,⟨⟨Z578,(R (R Z4784 u27 27) u90 90),Z578,Z578⟩,⟨Z1735,(R Z5277 u107 107),Z1735,Z1735⟩,⟨Z2664,Z6761,Z2664,Z2664⟩,⟨Z3895,Z7421,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4223,(R Z7614 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4943 u90 90) u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u54 Z1940 54),(R (R Z5445 u27 27) u107 107),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6885,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z293,(R Z4392 u29 29),(R Z7797 u98 98),Z293⟩,⟨Z1030,(R Z5063 u84 84),Z1030,Z1030⟩,⟨Z2166,(R Z5577 u29 29),Z2166,Z2166⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨Z447,Z4675,Z447,Z447⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5197 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2544 121),(R Z5792 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,(R Z7270 u98 98),Z3738,Z3738⟩⟩,⟨⟨Z594,(R (R Z4811 u27 27) u124 124),Z594,Z594⟩,⟨Z1797,(R (R Z5315 u27 27) u90 90),Z1797,Z1797⟩,⟨Z2695,Z6786,Z2695,Z2695⟩,⟨Z4002,(R Z7463 u98 98),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4270 u90 90),(R Z7682 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z4967 u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5468 u27 27),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z6911,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),Z4472,Z7822,(R u71 Z326 71)⟩,⟨Z1074,(R (R Z5092 u27 27) u84 84),Z1074,Z1074⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z5675 u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3563,(R (R Z7133 u28 28) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z484,(R Z4737 u29 29),Z484,Z484⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5218 u27 27),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z5864 u124 124),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3800,Z7302,Z3800,Z3800⟩⟩,⟨⟨Z637,Z4849,Z637,Z637⟩,⟨Z1834,(R (R Z5336 u29 29) u90 90),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6810 u98 98),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4059 u90 90),Z7494,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨Z178,(R Z4299 u90 90),Z7716,Z178⟩,⟨(R (R Z912 u84 84) u90 90),Z5002,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u48 Z2035 48),(R Z5522 u29 29),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),Z4523,(R Z7845 u44 44),(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5129 u84 84) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5713,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3635,(R Z7163 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z531,(R Z4760 u84 84),Z531,Z531⟩,⟨(R u65 Z1698 65),Z5253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3858,Z7391,Z3858,Z3858⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4877,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1867 u98 98),(R (R Z5373 u90 90) u107 107),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2863,(R (R Z6840 u28 28) u98 98),Z2863,Z2863⟩,⟨Z4106,(R Z7529 u28 28),Z4106,Z4106⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42080 ok42080)
