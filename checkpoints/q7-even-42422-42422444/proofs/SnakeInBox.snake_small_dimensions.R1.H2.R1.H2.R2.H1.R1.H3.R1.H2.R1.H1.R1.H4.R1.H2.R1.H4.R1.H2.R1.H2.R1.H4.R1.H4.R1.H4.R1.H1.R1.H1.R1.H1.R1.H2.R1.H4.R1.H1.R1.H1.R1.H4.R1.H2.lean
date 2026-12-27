import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s41413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 7231790286609372577804) (lf 90117)) (node (lf 4228128799) (lf 136348770959418) (lf 8781623050071129653290) (lf 4228128799)) (node (lf 106115691323553) (lf 8486403088396713525292) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853197) (lf 1103475376589717516) (lf 14832853197) (lf 14832853197))) (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 6125057704176870785044) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 1008926172627337306) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1026943867054456884) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 134702523777060) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 954846692946640920) (lf 999900282413105174) (lf 10805715081)) (node (lf 97318390292645) (lf 1008889885857628184) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 7822320312737077985344) (lf 1827023) (lf 1827023)) (node (lf 811091) (lf 1103503967650562116) (lf 811091) (lf 811091))) (node (node (lf 48930482233365) (lf 1116987274916986924) (lf 828755800930730020) (lf 48930482233365)) (node (lf 34638307581975) (lf 981890277923356712) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060287918278) (lf 1035940071595622476) (lf 122060287918278) (lf 122060287918278)) (node (lf 3195149) (lf 7453205256490795139080) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3506497) (lf 6051225687487578062860) (lf 1597573)) (node (lf 14966579351) (lf 918844284475113544) (lf 1071964475802632260) (lf 14966579351)) (node (lf 15235326147) (lf 8412697176895033917484) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 1103478675661520916) (lf 15101321435) (lf 15101321435))) (node (node (lf 1400971) (lf 3285391) (lf 7969849205141493235732) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 1117015862219309152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 8265042165009354391606) (lf 14564270277) (lf 14564270277)) (node (lf 1071983720075411622) (lf 134702523793446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161191059) (lf 94567060045864) (lf 7969714100451206758426) (lf 14161191059)) (node (lf 3288719399) (lf 8412670144302153367576) (lf 3288719399) (lf 3288719399)) (node (lf 15101141137) (lf 1008911876761583680) (lf 15101141137) (lf 15101141137)) (node (lf 2040053) (lf 6493884492663606050824) (lf 2040053) (lf 2040053))) (node (node (lf 88520954912905) (lf 119852807651339) (lf 7453376408669798318116) (lf 88520954912905)) (node (lf 855785096552530070) (lf 1008918473160097832) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12691792317210304249880) (lf 8412724223781565628506) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227927) (lf 7231871349203642138632) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 828755799320117260) (lf 4630585349)) (node (lf 10805780625) (lf 954875276826345483) (lf 7969903274725300846660) (lf 10805780625)) (node (lf 97926090784102505085681668) (lf 123151745237044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348640) (lf 1103489670912180246) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 647185) (lf 3219847) (lf 7969714098252183502870) (lf 647185)) (node (lf 3288670245) (lf 83566373699608) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 9150611981338590085174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 972870986255499306) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10268876933) (lf 116557561364520) (lf 7453376403172240179226) (lf 10268876933)) (node (lf 12819226791) (lf 900814488306286632) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8486457146985404858440) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 7453151213295266594824) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 900819990092513334) (lf 891813892429758502) (lf 1269787)) (node (lf 11585104751532957909034) (lf 123152416636968) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136903762026649) (lf 1117018059967381604) (lf 136903762026649) (lf 136903762026649)) (node (lf 3195173) (lf 7969786148149640167432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 8781541968785162420236) (lf 13221798021)) (node (lf 15235063971) (lf 981901273039798283) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 1117002666804314164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 1103489671180615706) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 83572212170776) (lf 828755799991205910) (lf 1695879)) (node (lf 783720904639398026) (lf 774702705905336344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 1008922871206674490) (lf 14832738507) (lf 14832738507)) (node (lf 1648378493358686254) (lf 134703329247300) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 100615985504407) (lf 819749699509993516) (lf 909828290536620064) (lf 100615985504407)) (node (lf 12953460881) (lf 918834384642424872) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 9150620998433449492552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 5903651732698609958920) (lf 3252619) (lf 3252619))) (node (node (lf 10805747853) (lf 112155286781963) (lf 7305703380186586021930) (lf 10805747853)) (node (lf 12953575607) (lf 9150404810258172526636) (lf 12953575607) (lf 12953575607)) (node (lf 122610245001371) (lf 1103475376321282056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 8781532959386884407304) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 8191020978444014092300) (lf 155655)) (node (lf 6375596059) (lf 954868683447631936) (lf 7305793455477668479024) (lf 6375596059)) (node (lf 106115288670369) (lf 8265060173910305767468) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843421) (lf 1103489670241091596) (lf 1843421) (lf 1843421))) (node (node (lf 684626317392527492) (lf 3457381) (lf 7453223277486374420500) (lf 684626317392527492)) (node (lf 1026915284114751620) (lf 1035947770391609434) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 126450951569460) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 1103489671851704356) (lf 7449927719) (lf 7449927719))) (node (node (lf 1319057) (lf 981868290979348504) (lf 7453367393773962166294) (lf 1319057)) (node (lf 103915460059277) (lf 9150449835259330035736) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 9150485886046581620800) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 1103503967784779846) (lf 2007267) (lf 2007267))) (node (node (lf 10330573011789929414664) (lf 105562176487476) (lf 7969759141945038684196) (lf 10330573011789929414664)) (node (lf 11437512780695877238806) (lf 105560230330408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122059885166742) (lf 8412697198885266473044) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162383) (lf 6272631650169745866760) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7231844329804901122060) (lf 1597575)) (node (lf 53330676293657) (lf 981894678989979720) (lf 1071965575314260038) (lf 53330676293657)) (node (lf 14161633475) (lf 1008900881645305900) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 1103490770289606676) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 8191246162823429537812) (lf 9887797105876965343236)) (node (lf 819750800901554310) (lf 125353654567012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 8412634131997808754742) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121016393) (lf 1103492970520854566) (lf 8121016393) (lf 8121016393))) (node (node (lf 12013756563) (lf 100064618266664) (lf 828753601236353050) (lf 12013756563)) (node (lf 4228243499) (lf 8412697165899917639704) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150620994035402981440) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 125353386082356) (lf 8781623046772594769956) (lf 119307280490633)) (node (lf 106115288719513) (lf 981901273039798312) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711885013) (lf 1026940568922259546) (lf 16711885013) (lf 16711885013)) (node (lf 3408153) (lf 8191102041038283653128) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 7305703363693911605260) (lf 2483200005)) (node (lf 15100813457) (lf 981896878281670732) (lf 8781560015069509140550) (lf 15100813457)) (node (lf 125907840311491) (lf 918839882200645684) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321433) (lf 1103503964563554326) (lf 15101321433) (lf 15101321433))) (node (node (lf 647215) (lf 3441021) (lf 7305649325995941199894) (lf 647215)) (node (lf 1400875) (lf 954846689523728408) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 105560230330426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176132714901618730) (lf 134702523875376) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 954846693886673028) (lf 123154631229480) (lf 6272631663363885400096) (lf 954846693886673028)) (node (lf 35737416622125) (lf 1026915279751708712) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 8412697192288196706376) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 5903633718300100444168) (lf 1810621) (lf 1810621))) (node (node (lf 10671579283) (lf 954863185621057590) (lf 1071957877524906022) (lf 10671579283)) (node (lf 12953559213) (lf 1117018059967332392) (lf 12953559213) (lf 12953559213)) (node (lf 9150593986187708924056) (lf 16443179131) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3260711) (lf 891813890416492552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3490139) (lf 6051207677487115059220) (lf 319495)) (node (lf 12013887651) (lf 1026937272333533268) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1026932871938015284) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1103475377931894816) (lf 15504007331) (lf 15504007331))) (node (node (lf 7600842271574581133446) (lf 83571943833624) (lf 8781415873493153955862) (lf 7600842271574581133446)) (node (lf 1417261) (lf 864774695634239512) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 1026940568519524410) (lf 13758931085) (lf 13758931085)) (node (lf 16040911023) (lf 118759604838488) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 900814492534374444) (lf 8191237162221244547104) (lf 10671546515)) (node (lf 3959857203) (lf 1035927976698888232) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 8412670172889455689804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3416479) (lf 7231817306008113594376) (lf 3416479) (lf 3416479))) (node (node (lf 14832377997) (lf 119852807700491) (lf 891813892698193962) (lf 14832377997)) (node (lf 12819292319) (lf 1008900880973905964) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253801626) (lf 1103489669972656136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244337) (lf 8781541966586139164680) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3211583) (lf 6272568601973985820684) (lf 286739)) (node (lf 10805829787) (lf 1026926277485690944) (lf 8781541988576371720240) (lf 10805829787)) (node (lf 869298094524989600) (lf 9150503889449974857772) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1826911) (lf 1103503963892465676) (lf 1826911) (lf 1826911))) (node (node (lf 900803498022609030) (lf 3342697) (lf 7969741118750436147220) (lf 900803498022609030)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 954863182198292534) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526599) (lf 972867687720615972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 1026904286984699928) (lf 7453376400973216923670) (lf 1812111379)) (node (lf 103915460010125) (lf 8265042148516679974936) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695949) (lf 8412670166292385923136) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 1103503968992739416) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 109960491499572) (lf 7453277329477995986980) (lf 101715094462613)) (node (lf 105015777091751) (lf 981894675969933352) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 8486511196778003169364) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 7305649318299359805448) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7453223273088327909388) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 1026930675263766600) (lf 7453376422963449479230) (lf 87046201075363972919787536)) (node (lf 42336097181763) (lf 9150611975841031946284) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070879) (lf 1103472078725873686) (lf 14967070879) (lf 14967070879))) (node (node (lf 11611021453) (lf 3252619) (lf 6493947550754970746902) (lf 11611021453)) (node (lf 8486322024707295297670) (lf 126452897759334) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 954863183674900534) (lf 58829979623499) (lf 58829979623499)) (node (lf 8120999977) (lf 1103478677137915946) (lf 8120999977) (lf 8120999977))) (node (node (lf 46732801122323) (lf 9328607272) (lf 7453250302382673575962) (lf 46732801122323)) (node (lf 7449600047) (lf 9150593950447406153752) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 8265060189303468556360) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 5682263782215928414216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119309428072601) (lf 126450682724363) (lf 7305676356389798494246) (lf 119309428072601)) (node (lf 105565532897432) (lf 116555346772008) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 8486529217773582450784) (lf 15101272217) (lf 15101272217)) (node (lf 3244315) (lf 7231889363602151653384) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 909828289194442764) (lf 10000343173)) (node (lf 1335331) (lf 1035940073541779532) (lf 8191327257303536304202) (lf 1335331)) (node (lf 125908377215173) (lf 1116998268757737524) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304993) (lf 738675009538785306) (lf 15101304993) (lf 15101304993))) (node (node (lf 1302673) (lf 3383707) (lf 6494001593950499291158) (lf 1302673)) (node (lf 58827831877675) (lf 1035911484024356888) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132458688525) (lf 1008916274136809530) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693645) (lf 1103489672657010736) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 126450682626059) (lf 7305658338692754096160) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 109955995041832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 8412724213885960978504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1949886) (lf 6493929528659879837704) (lf 1949886) (lf 1949886))) (node (node (lf 10805797013) (lf 1008906381418037302) (lf 7453376409769309945894) (lf 10805797013)) (node (lf 35738356244535) (lf 94561892728876) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 1103464381204840456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 1071957875511640072) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3244383) (lf 828744804740546580) (lf 1368199)) (node (lf 29139809902627) (lf 1035944469373550603) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736546106405347334) (lf 1008922871206674484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693637) (lf 1103489671583268896) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288473613) (lf 83571943882776) (lf 7453277321781414592534) (lf 3288473613)) (node (lf 24741897609229) (lf 981868287690702872) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1035951066443415610) (lf 5302214727) (lf 5302214727)) (node (lf 1949872) (lf 1103489673596534846) (lf 1949872) (lf 1949872))) (node (node (lf 1253401) (lf 1008900883591462956) (lf 7969903254934091546656) (lf 1253401)) (node (lf 12282388627) (lf 109955995090984) (lf 12282388627) (lf 12282388627)) (node (lf 14564352151) (lf 8412697194487219961932) (lf 14564352151) (lf 14564352151)) (node (lf 3383707) (lf 6051252706886319079432) (lf 3383707) (lf 3383707))) (node (node (lf 990879889287708812) (lf 125353654517818) (lf 7453340383171314171946) (lf 990879889287708812)) (node (lf 175926223028272) (lf 7822284272944942678060) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321755) (lf 1103503963624030216) (lf 6510321755) (lf 6510321755)) (node (lf 3391797) (lf 5682263784414951669772) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7453160222693544607756) (lf 1106053)) (node (lf 10671579287) (lf 1116998269764829248) (lf 909831590682116158) (lf 10671579287)) (node (lf 5033746499) (lf 8486457131592242069548) (lf 5033746499) (lf 5033746499)) (node (lf 1576312652513787934) (lf 1103469879568367636) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 352267) (lf 3506539) (lf 7969786154746709934100) (lf 352267)) (node (lf 30239724199971) (lf 1035951066443415563) (lf 30239724199971) (lf 30239724199971)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857387704518) (lf 1103475378334548006) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3422773267) (lf 83569997447179) (lf 7969903249436533407766) (lf 3422773267)) (node (lf 846771849111306380) (lf 9150485864056349065240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679561) (lf 8265123235300205346880) (lf 1679561) (lf 1679561)) (node (lf 991349) (lf 5903588682303826657288) (lf 991349) (lf 991349))) (node (node (lf 119307817394327) (lf 116557292929076) (lf 891813892295540772) (lf 119307817394327)) (node (lf 105015642841239) (lf 109958276907048) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 1026937270387376212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 6272640657369000624136) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3342663) (lf 7010510422517748121612) (lf 1089541)) (node (lf 15100813471) (lf 1035937874786959432) (lf 7453376426261984362564) (lf 15100813471)) (node (lf 55530505183301) (lf 954863182198259764) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051105) (lf 765694408279801878) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 13758734477) (lf 3449251) (lf 6493974572352735019030) (lf 13758734477)) (node (lf 26940786663433) (lf 1117019160754192486) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 1008906379203444790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361843396739112) (lf 855777395943653418) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 10182981059645284720644) (lf 109960491499560) (lf 8781442897289941483546) (lf 10182981059645284720644)) (node (lf 16040468655) (lf 9150620972045170425880) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 828743704423596040) (lf 1007723) (lf 1007723))) (node (node (lf 7969822190145161576596) (lf 136348502523956) (lf 7969786164642314584102) (lf 7969822190145161576596)) (node (lf 1116998273120780440) (lf 1035947767908483112) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136904298930389) (lf 9150621011627589025888) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7010555456314998652936) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 7305793435686459179020) (lf 11074117765)) (node (lf 2886000675) (lf 1117004866834595916) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1008916274136809524) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103478676064174106) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 116557292929035) (lf 7453232285785140805654) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 7379472332187444281368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153036) (lf 1117002666804314170) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076833871) (lf 972874284790382640) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256632915856606773254) (lf 136348502523944) (lf 7969759139746015428640) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 126450682724392) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 8486529204579442917448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 7453160220494521352200) (lf 3162371) (lf 3162371))) (node (node (lf 10403094669) (lf 1116992772475125814) (lf 8781559997477323096102) (lf 10403094669)) (node (lf 96111964126363120197550110) (lf 1116987273641361452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584816600607743361050) (lf 720650715424620552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309867) (lf 7305793433487435923464) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 828747003763834900) (lf 22541666230281)) (node (lf 55528894308389) (lf 1117009264881107028) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503794375) (lf 1008926169741606964) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370116) (lf 1103503965234642976) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 9731940489) (lf 900803497418096664) (lf 882806692101259286) (lf 9731940489)) (node (lf 59926403915789) (lf 7822239225953552613400) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 1117018059967332410) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1071961173174108222) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 1035922479140667403) (lf 828753601907441700) (lf 18143619768329)) (node (lf 11363716796102272647188) (lf 126450682773544) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967005383) (lf 9150593979034708475980) (lf 14967005383) (lf 14967005383)) (node (lf 3260681) (lf 828750301493461000) (lf 3260681) (lf 3260681))) (node (node (lf 990895282853150860) (lf 9060565050) (lf 7453376411968333201450) (lf 990895282853150860)) (node (lf 106115691421881) (lf 7822320301741961707564) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510321741) (lf 1103464381473275916) (lf 6510321741) (lf 6510321741)) (node (lf 3522869) (lf 6272559594774731063308) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 7305577262904345001996) (lf 155653)) (node (lf 6375612447) (lf 900825487650652224) (lf 891813893100847152) (lf 6375612447)) (node (lf 106115557171377) (lf 900814490588217388) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810651) (lf 1103478675124649996) (lf 1810651) (lf 1810651))) (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 6272631656766815633428) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 1026940568519524363) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 1035951066443415604) (lf 4899528773) (lf 4899528773)) (node (lf 6913024071) (lf 101166076616740) (lf 6913024071) (lf 6913024071))) (node (node (lf 11879456905) (lf 954846693215076376) (lf 7231979443291280621590) (lf 11879456905)) (node (lf 103915728511147) (lf 1035911484024504344) (lf 103915728511147) (lf 103915728511147)) (node (lf 1958095) (lf 8043681241621995257920) (lf 1958095) (lf 1958095)) (node (lf 811059) (lf 1103512763743715396) (lf 811059) (lf 811059))) (node (node (lf 48929945329673) (lf 100064618266676) (lf 7010528450110397169700) (lf 48929945329673)) (node (lf 65425170161703) (lf 1008911876090232872) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060287918230) (lf 9150621000632472748108) (lf 122060287918230) (lf 122060287918230)) (node (lf 3244301) (lf 7969714090555602108424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138823) (lf 3522881) (lf 6272586616372495335436) (lf 1138823)) (node (lf 14966841503) (lf 954873077803057159) (lf 909835988728627270) (lf 14966841503)) (node (lf 13624729795) (lf 9150566939844758159404) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 134702523645972) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1663115) (lf 3309935) (lf 7305793440084505690132) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 1035953267681312868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 8486403093894271664182) (lf 13490495625) (lf 13490495625)) (node (lf 8121016421) (lf 101166210834470) (lf 8121016421) (lf 8121016421))) (node (node (lf 10403111059) (lf 94567328481320) (lf 6272631660065350516762) (lf 10403111059)) (node (lf 4228259887) (lf 8486457120597125791768) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 9150593972437638709312) (lf 1646737) (lf 1646737)) (node (lf 2007269) (lf 828739306377019400) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349909) (lf 119856096297012) (lf 7969885242734605287460) (lf 101715631349909)) (node (lf 828762948696850582) (lf 1026932871938015272) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601361141784) (lf 1008926170412744794) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 7305676342096147333132) (lf 1409392645)) (node (lf 12953329817) (lf 954875280517398604) (lf 8781623064364780814404) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 126450682773556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315872) (lf 1103490770423824406) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 253963) (lf 3375485) (lf 6272631657866327261206) (lf 253963)) (node (lf 2751766537) (lf 83566776352792) (lf 2751766537) (lf 2751766537)) (node (lf 927853687049044106) (lf 9150620988537844842550) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1103512761998884906) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14295441557) (lf 119855827861544) (lf 7969885237237047148570) (lf 14295441557)) (node (lf 16040452263) (lf 918828887084204072) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 954873079279550536) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711434936395595868) (lf 7969660047360073564168) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10404224882845061103626) (lf 900819990360948790) (lf 909828290939273254) (lf 10404224882845061103626)) (node (lf 11585104751532957909018) (lf 1117015860944044072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930377) (lf 1117019159479009382) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162407) (lf 8191147077034557440008) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7969903243938975268876) (lf 1105927)) (node (lf 11476983971) (lf 981901276328181844) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 954875276826345524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1103500666297057306) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 774702707851493400) (lf 7305676347593705472022) (lf 1433759)) (node (lf 95669055742090) (lf 9150359763266782461976) (lf 95669055742090) (lf 95669055742090)) (node (lf 13758980237) (lf 1026937269984591930) (lf 13758980237) (lf 13758980237)) (node (lf 13503516619794991923246) (lf 134703463465030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 94567328596012) (lf 972878685319921696) (lf 10671562903)) (node (lf 864788446912544912) (lf 954863182198259752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406084) (lf 1117002666804592712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 6051225685288554807304) (lf 3260675) (lf 3260675))) (node (node (lf 12684894357) (lf 112159514787898) (lf 7453277332776530870314) (lf 12684894357)) (node (lf 12953575599) (lf 864785690750566444) (lf 12953575599) (lf 12953575599)) (node (lf 120410684874907) (lf 1103478674856214536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7453376393276635529224) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8781316788803793485836) (lf 155659)) (node (lf 4228112407) (lf 981890281211904064) (lf 7969876242132420296752) (lf 4228112407)) (node (lf 869299194305118384) (lf 8412634126500250615852) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832804045) (lf 1103490769752735756) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3506533) (lf 7969732111551181389844) (lf 7379382255801213173892)) (node (lf 125355399856260) (lf 119856096428122) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528713) (lf 1117019159478976564) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1103490771363348516) (lf 6912794663) (lf 6912794663))) (node (node (lf 1450129) (lf 1008889888475185176) (lf 7969876227838769135638) (lf 1450129)) (node (lf 103915728511141) (lf 7527172385566955733016) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 7822338327135587500096) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 1103512763877933126) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421438472) (lf 105562444922932) (lf 828759099465662500) (lf 10330573015638421438472)) (node (lf 105015777091763) (lf 1116998268757737512) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 981901274113589332) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7305631306099873546252) (lf 1204363)) (node (lf 53330676293649) (lf 981894679258415176) (lf 972888582535184458) (lf 53330676293649)) (node (lf 15235375299) (lf 9150593961442522431532) (lf 15235375299) (lf 15235375299)) (node (lf 1827035) (lf 1103500665894404116) (lf 1827035) (lf 1827035))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 8781541973183208931348) (lf 81000834017446539126980612)) (node (lf 1035923583015338118) (lf 1117018060974129252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 8121016361) (lf 1103500667102363686) (lf 8121016361) (lf 8121016361))) (node (node (lf 14161240211) (lf 100059182333963) (lf 7010510430214329516058) (lf 14161240211)) (node (lf 7449468971) (lf 9150566928849641881624) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1116998268758081600) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7969624018563054534664) (lf 7986798647) (lf 7986798647))) (node (node (lf 119309428007061) (lf 125351036878859) (lf 6494019617145101828134) (lf 119309428007061)) (node (lf 136902151184567) (lf 1008922871206674472) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368537) (lf 9150612001129799385178) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 8781397851398063046664) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 7969786150348663422988) (lf 4630683653)) (node (lf 15101075617) (lf 1008918476045942860) (lf 8191327255104513048646) (lf 15101075617)) (node (lf 125908377182403) (lf 954868679756480564) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 1103512760656707606) (lf 15101321377) (lf 15101321377))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 7453223278585886048278) (lf 81605370723245044590002182)) (node (lf 25841543503907) (lf 981868287690604568) (lf 25841543503907) (lf 25841543503907)) (node (lf 1679437) (lf 918844280247222330) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 101166881923120) (lf 7315742821) (lf 7315742821))) (node (node (lf 1237015) (lf 125353386082344) (lf 7305649331493499338784) (lf 1237015)) (node (lf 35737416605737) (lf 1035922479140667432) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 8486484168583169130568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16376365244) (lf 6051207670890045292552) (lf 16376365244) (lf 16376365244))) (node (node (lf 14698143899) (lf 954863185889493046) (lf 7305766428382346068006) (lf 14698143899)) (node (lf 1581245) (lf 126450951569448) (lf 1581245) (lf 1581245)) (node (lf 1794139) (lf 134703328747588) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 909828288926007304) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3539291) (lf 6124994653782087483412) (lf 581639)) (node (lf 15235113123) (lf 1026937269984591883) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1035940071326974004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1035953273856082082) (lf 1103478676466827296) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187857) (lf 83572212269080) (lf 828759098526138390) (lf 1187857)) (node (lf 26941055131685) (lf 900803493190074392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 119853881704506) (lf 14832738445) (lf 14832738445)) (node (lf 1958095) (lf 134705074077790) (lf 1958095) (lf 1958095))) (node (node (lf 12282159251) (lf 900814492802809900) (lf 7453376406470775062560) (lf 12282159251)) (node (lf 3557187619) (lf 100062672109608) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834291348) (lf 8486457149184428113996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 7305604282303086018568) (lf 3449251) (lf 3449251))) (node (node (lf 12684796045) (lf 119856096297018) (lf 909828291207708714) (lf 12684796045)) (node (lf 864796144030826654) (lf 94565114003500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 990912328639266970) (lf 1103490769484300296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260721) (lf 7969903241739952013320) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 6493929530858903093260) (lf 548883)) (node (lf 10805829783) (lf 1035933476472012864) (lf 7969903263730184568880) (lf 10805829783)) (node (lf 1597507) (lf 8043735273822407524396) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 1103512759985618956) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1138699) (lf 3359083) (lf 6494019607249497178132) (lf 1138699)) (node (lf 30239321546787) (lf 1026943869403299936) (lf 30239321546787) (lf 30239321546787)) (node (lf 5973286921) (lf 1008906378532044854) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526567) (lf 1103503965503078436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422724115) (lf 1026904287253135384) (lf 7969885235038023893014) (lf 3422724115)) (node (lf 846773498580123812) (lf 8412616101106624823320) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101190345) (lf 8486457142587358347328) (lf 15101190345) (lf 15101190345)) (node (lf 1728691) (lf 1103512765085892696) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507029) (lf 112159246352436) (lf 7969786163542802956324) (lf 119307280507029)) (node (lf 105015777091735) (lf 1008916274136809512) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 1008922871877861460) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7453223270889304653832) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3227975) (lf 7969732107153134878732) (lf 1597587)) (node (lf 10625756967207516176400) (lf 1026930672914726923) (lf 8781541996272953114686) (lf 10625756967207516176400)) (node (lf 46734143692867) (lf 9150620983040286703660) (lf 46734143692867) (lf 46734143692867)) (node (lf 1827023) (lf 738672810515529750) (lf 1827023) (lf 1827023))) (node (node (lf 13758505101) (lf 3375481) (lf 7305604289999667413014) (lf 13758505101)) (node (lf 26940786663461) (lf 126450951569419) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 9150539923744552026166) (lf 58829979639883) (lf 58829979639883)) (node (lf 6778593321) (lf 792727001160351786) (lf 6778593321) (lf 6778593321))) (node (node (lf 46732801155093) (lf 105562176487464) (lf 7969759136447480545306) (lf 46732801155093)) (node (lf 11879702699) (lf 1026904285038542872) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8412634141893413404744) (lf 14295916739) (lf 14295916739)) (node (lf 16712106200) (lf 5903624711100845686792) (lf 16712106200) (lf 16712106200))) (node (node (lf 119309428007049) (lf 126453166161972) (lf 7453250308979743342630) (lf 119309428007049)) (node (lf 136352328261814) (lf 1117009263874179112) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885001) (lf 1026943867457142880) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 7305676339897124077576) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 972878683977744396) (lf 11074084997)) (node (lf 2617548835) (lf 1035940071326973963) (lf 8781623067663315697738) (lf 2617548835)) (node (lf 125907571875973) (lf 918844280247222324) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101272225) (lf 1103473178505953306) (lf 15101272225) (lf 15101272225))) (node (node (lf 1433745) (lf 83571943604235) (lf 828753600967917590) (lf 1433745)) (node (lf 58827831894059) (lf 83569997578264) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 1026930672914726970) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 1103490772168654896) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256524826167014998022) (lf 126453166161960) (lf 828755800662294560) (lf 10256524826167014998022)) (node (lf 11215908654132681310224) (lf 116553870114856) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400518164) (lf 8486511190180933402696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1818814) (lf 828744803935240200) (lf 1818814) (lf 1818814))) (node (node (lf 10805797005) (lf 1035927978913873974) (lf 7969885243834116915238) (lf 10805797005)) (node (lf 35738356244527) (lf 900814488306352172) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961290) (lf 1103466580228128776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195179) (lf 7231979435594699227144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7305586274501646270484) (lf 1630343)) (node (lf 29140078338083) (lf 116557293109332) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 1026937269984591924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 1103490771094913056) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731785) (lf 83566776221707) (lf 7969786155846221561878) (lf 2214731785)) (node (lf 59926403964941) (lf 1008889885857579032) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 1117015860944044090) (lf 6375989323) (lf 6375989323)) (node (lf 1007735) (lf 1103490773108179006) (lf 1007735) (lf 1007735))) (node (node (lf 18143619768341) (lf 1008900883859898412) (lf 8781623044573571514400) (lf 18143619768341)) (node (lf 100067571941522) (lf 112155286781992) (lf 100067571941522) (lf 100067571941522)) (node (lf 14967054535) (lf 9150566957436944203852) (lf 14967054535) (lf 14967054535)) (node (lf 3178761) (lf 6125039683181291503624) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853200020) (lf 126452897726522) (lf 7969849217236121141290) (lf 990895282853200020)) (node (lf 175926223028256) (lf 8265006130714777223212) (lf 175926223028256) (lf 175926223028256)) (node (lf 6241869909) (lf 1103512759717183496) (lf 6241869909) (lf 6241869909)) (node (lf 3424565) (lf 5903624713299868942348) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7969669056758351577100) (lf 1138821)) (node (lf 12819095707) (lf 1116998268757737483) (lf 972881985465417790) (lf 12819095707)) (node (lf 13356277955) (lf 954857686116761644) (lf 13356277955) (lf 13356277955)) (node (lf 1576312102422429726) (lf 1103472078591655956) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 614411) (lf 3539307) (lf 891813891221798932) (lf 614411)) (node (lf 56628540203047) (lf 123154631311456) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 7527172402059630149686) (lf 14564270279) (lf 14564270279)) (node (lf 130857387704486) (lf 1103478676869480486) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10134659219) (lf 1116976278524854279) (lf 8191264178321450680342) (lf 10134659219)) (node (lf 846773498580074636) (lf 8043699234030272217112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1843405) (lf 8412697187890150195264) (lf 1843405) (lf 1843405)) (node (lf 958565) (lf 6051162634893771505672) (lf 958565) (lf 958565))) (node (node (lf 101715094462601) (lf 116553870114827) (lf 972878685588357156) (lf 101715094462601)) (node (lf 100617327796375) (lf 1117002666804314152) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 9150611997831264501844) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326229) (lf 6494001586253917896712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7305658327697637818380) (lf 872488965)) (node (lf 106113677910169) (lf 1117002667811340360) (lf 7969885260326791331908) (lf 106113677910169)) (node (lf 55531042054213) (lf 1008906378532012084) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 792716006044074006) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 828750302432985110) (lf 7527046280383705464964)) (node (lf 3288670247) (lf 136348502524010) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843262521384) (lf 1103489672254357546) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 10268876947) (lf 112159246352424) (lf 891813891624452122) (lf 10268876947)) (node (lf 11745452199) (lf 1116976278525526040) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 8043735289215570313288) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 7010429355525432049672) (lf 1007707) (lf 1007707))) (node (node (lf 7969822186296669536392) (lf 136347495333899) (lf 8781442903887011250214) (lf 7969822186296669536392)) (node (lf 136352328261784) (lf 1117012562409111592) (lf 136352328261784) (lf 136352328261784)) (node (lf 123709622493337) (lf 1117015860944126048) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 7231916385199915925512) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 7969876222341210996748) (lf 13221601413)) (node (lf 11208532131) (lf 1117004865827602443) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1026930672914726964) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 792718205067329562) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695883) (lf 119856096296967) (lf 7969741119849947774998) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 7822194189957278826520) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 1035940071326974010) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833839) (lf 1103503966308384816) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87421443301523) (lf 136347495235595) (lf 7305703374689027883040) (lf 87421443301523)) (node (lf 106114751766673) (lf 7113965608) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237829) (lf 1026930673317609544) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 7969669054559328321544) (lf 3187075) (lf 3187075))) (node (node (lf 12684845205) (lf 105562444922938) (lf 8781623047872106397734) (lf 12684845205)) (node (lf 11732417495893667069982) (lf 7379517379178834346028) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733373595) (lf 1103472077786349576) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375405) (lf 7453367386077380771848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 828750302298767380) (lf 40134926082057)) (node (lf 55528894341157) (lf 1117009263874179083) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843527) (lf 1026940568519524404) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370084) (lf 1103512761327796256) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10805715085) (lf 900803497686532120) (lf 891813891356016662) (lf 10805715085)) (node (lf 11068532859376786292772) (lf 8264961083723387158552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 126450951569466) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 1103490773510832196) (lf 1007715) (lf 1007715))) (node (node (lf 48930482233367) (lf 1035922481624170540) (lf 7010510435711887654948) (lf 48930482233367)) (node (lf 1387172460461588500) (lf 136347495383080) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005335) (lf 8486529206778466173004) (lf 14967005335) (lf 14967005335)) (node (lf 3293449) (lf 7010483398720960593928) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 9329000506) (lf 7969885246033140170794) (lf 1302559)) (node (lf 106115691421857) (lf 8043681230626878980140) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241820749) (lf 1103469879031496716) (lf 6241820749) (lf 6241820749)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 7453151215494289850380) (lf 286725)) (node (lf 2080595991) (lf 900825487919087680) (lf 972878686393663536) (lf 2080595991)) (node (lf 106115557171361) (lf 9150485875051465343020) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101305045) (lf 134702523580428) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209030) (lf 3375461) (lf 6493992585651732906004) (lf 79791760605869320014209030)) (node (lf 94569074278532) (lf 1026940571136852058) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1117015860944044084) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1103486373316771876) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187977) (lf 981868290710913048) (lf 7305766419586253045782) (lf 1187977)) (node (lf 97318390292621) (lf 83569997725720) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 8265042170506912530496) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 1103492972668338246) (lf 679987) (lf 679987))) (node (node (lf 48930482233353) (lf 100064886702132) (lf 7305676355290286866468) (lf 48930482233353)) (node (lf 11437512784544503578662) (lf 1026926274868150312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118761350283414) (lf 1117004865827848268) (lf 118761350283414) (lf 118761350283414)) (node (lf 3260685) (lf 8781370829800298774536) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204359) (lf 3547567) (lf 7453178237092054122508) (lf 1204359)) (node (lf 8191210140627843104918) (lf 954873081225707592) (lf 972886383511928902) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 8412724198492798189612) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 1103486372243030036) (lf 15101321423) (lf 15101321423))) (node (node (lf 1155085) (lf 3342703) (lf 7453376399873705295892) (lf 1155085)) (node (lf 127005875298467) (lf 1035953265466703883) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 900819988146356278) (lf 119310502109321) (lf 119310502109321)) (node (lf 6913040457) (lf 1103489671985922086) (lf 6913040457) (lf 6913040457))) (node (node (lf 12013723795) (lf 9060122664) (lf 6493992588950267789338) (lf 12013723795)) (node (lf 7449485359) (lf 9150539907251877609496) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 8486529200181396406336) (lf 1843345) (lf 1843345)) (node (lf 2007253) (lf 7231754255613330292744) (lf 2007253) (lf 2007253))) (node (node (lf 119307817394325) (lf 123154362794036) (lf 8781541981979301953572) (lf 119307817394325)) (node (lf 855785096552431766) (lf 1035940071326973992) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101272277) (lf 9150593986731289870426) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 7453232278088559411208) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7453250294686092181516) (lf 2483134469)) (node (lf 15100813465) (lf 981896878013235276) (lf 7969903275824812474438) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 136347495383092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098144) (lf 1103492969447112726) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 385055) (lf 3391869) (lf 6493992586751244533782) (lf 385055)) (node (lf 3288670217) (lf 900803493189976088) (lf 3288670217) (lf 3288670217)) (node (lf 981897982156300426) (lf 1116992771199942710) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288176133265261412394) (lf 1071950178057830442) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108257235077) (lf 119856096297000) (lf 7969903251635556663322) (lf 117108257235077)) (node (lf 16040583343) (lf 954857684640038952) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076869) (lf 9150539933640156676168) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007261) (lf 8191020976244990836744) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033136959498) (lf 918834388602028086) (lf 972878685722574886) (lf 10404368998033136959498)) (node (lf 11585104751532957843482) (lf 1035953265466703912) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709622395033) (lf 134700912828448) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211559) (lf 8781442887394336833544) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3440987) (lf 8781623033578455236620) (lf 73735)) (node (lf 12013854883) (lf 1008922873824018516) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 981896874993221684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 774702701744422923) (lf 7453250300183650320406) (lf 1695903)) (node (lf 94569476931722) (lf 819738698689445912) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 1117009263874179130) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 134703731900490) (lf 1958119) (lf 1958119))) (node (node (lf 12282175639) (lf 864785695515344940) (lf 999900283084193824) (lf 12282175639)) (node (lf 1466419) (lf 1008906378532012072) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8043735291414593568844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 6125012661583527231496) (lf 3318163) (lf 3318163))) (node (node (lf 14832378005) (lf 116553870163979) (lf 7969786166841337839658) (lf 14832378005)) (node (lf 12953575583) (lf 900814488306401324) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253867210) (lf 134702523547656) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178801) (lf 7969885227341442498568) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 5903633720499123699724) (lf 286731)) (node (lf 6375596055) (lf 1008911878976176192) (lf 7453376415266868084784) (lf 6375596055)) (node (lf 869299194305118368) (lf 8486421102795223040044) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1810645) (lf 1103492968776024076) (lf 1810645) (lf 1810645))) (node (node (lf 900799099506311300) (lf 3539301) (lf 828753600833699860) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 1117012563415990362) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 136347495776308) (lf 5973286981) (lf 5973286981)) (node (lf 65428391780423) (lf 1103492970386636836) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1204243) (lf 1008889885857349643) (lf 8191237156723686408214) (lf 1204243)) (node (lf 97318390243469) (lf 7822320290746845429784) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8043735284817523802176) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 1103500669518282826) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 109960223064116) (lf 7010555471708161441828) (lf 88520954929301)) (node (lf 101717107957927) (lf 918844280247222312) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 9150566961834990714964) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 828752500516749320) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3342661) (lf 6493992581253686394892) (lf 1335435)) (node (lf 10625612834976808763408) (lf 1008916276754251848) (lf 999910180299456586) (lf 10625612834976808763408)) (node (lf 8338874188302428700867) (lf 8486529189186280128556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 1103466581167652886) (lf 14967070879) (lf 14967070879))) (node (node (lf 9887797121270329483274) (lf 3424627) (lf 7969903248337021779988) (lf 9887797121270329483274)) (node (lf 1035927981061849222) (lf 1117018059967332363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 8265096208204882935862) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912811049) (lf 1103512761730449446) (lf 6912811049) (lf 6912811049))) (node (node (lf 7748434236364146507923) (lf 100064886702120) (lf 7453232287984164061210) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 8412724187497681911832) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 7822338331533634011208) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 8190984947447971807240) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 125353654517812) (lf 828755801064947750) (lf 101715631349897)) (node (lf 136901614297241) (lf 1026937269984591912) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272265) (lf 9150621008329054142554) (lf 15101272265) (lf 15101272265)) (node (lf 3162395) (lf 6494019600652427411464) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 855785093665898508) (lf 4630814725)) (node (lf 123708011454609) (lf 1026932874287022156) (lf 8781623065464292442182) (lf 123708011454609)) (node (lf 117111747322053) (lf 1008911876090232884) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305049) (lf 1103469879971020826) (lf 15101305049) (lf 15101305049))) (node (node (lf 1187979) (lf 3506557) (lf 7969732112650693017622) (lf 1187979)) (node (lf 32438747504683) (lf 1008889885857480728) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 954873077803057210) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 1103486374122078256) (lf 7315742797) (lf 7315742797))) (node (node (lf 30238247673875) (lf 125353654517800) (lf 6494001599448057430048) (lf 30238247673875)) (node (lf 35737416605713) (lf 94565113888808) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 981894677043822664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040845503) (lf 6124994647185017716744) (lf 16040845503) (lf 16040845503))) (node (node (lf 14698111123) (lf 981884783385329718) (lf 7453340380972290916390) (lf 14698111123)) (node (lf 1548461) (lf 1117019159478976552) (lf 1548461) (lf 1548461)) (node (lf 51133398212635) (lf 1103458883646619656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326247) (lf 972878683709308936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3162463) (lf 6272568606372032331796) (lf 1122439)) (node (lf 8338730055520019054755) (lf 1026937272601968724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 134702523744288) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 819738704125280280) (lf 7231916392896497319958) (lf 1140957193)) (node (lf 26941055131661) (lf 918817891967991832) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1117012562409111610) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958063) (lf 134706147819630) (lf 1958063) (lf 1958063))) (node (node (lf 12282224791) (lf 954857688331354156) (lf 7969885240535582031904) (lf 12282224791)) (node (lf 3959873587) (lf 1116992771199516712) (lf 3959873587) (lf 3959873587)) (node (lf 14967054547) (lf 9150539935839179931724) (lf 14967054547) (lf 14967054547)) (node (lf 3514795) (lf 7453178234893030866952) (lf 3514795) (lf 3514795))) (node (node (lf 14832279693) (lf 123154631229498) (lf 972878685991010346) (lf 14832279693)) (node (lf 1581121) (lf 1116987273641410604) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 1103492968507588616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309873) (lf 8781623031379431981064) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 828744804203675660) (lf 548899)) (node (lf 12819112095) (lf 1035933476740448320) (lf 8781623053369664536624) (lf 12819112095)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 1103464382010146836) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 106507) (lf 3441003) (lf 7969759133148945661972) (lf 106507)) (node (lf 30239724216359) (lf 1026943869671735392) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 1026920777309962294) (lf 13490512069) (lf 13490512069)) (node (lf 127008828350631) (lf 1103512761596231716) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570207763) (lf 1035911486239457304) (lf 8191246163922941165590) (lf 5570207763)) (node (lf 792728653582860428) (lf 8486403077401597247512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695945) (lf 954868681233039424) (lf 1695945) (lf 1695945)) (node (lf 134155586912434) (lf 5460866824533992112136) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 88520954929289) (lf 112155286732811) (lf 8781442902787499622436) (lf 88520954929289)) (node (lf 101717107859607) (lf 1026930672914726952) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 9150593983432754987092) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178773) (lf 7969732104954111623176) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3260743) (lf 6494001588452941152268) (lf 1597603)) (node (lf 10805829785) (lf 1026930675532202056) (lf 7969903271426765963326) (lf 10805829785)) (node (lf 46734412128323) (lf 1116987273641803820) (lf 46734412128323) (lf 46734412128323)) (node (lf 1826975) (lf 1103473178237517846) (lf 1826975) (lf 1826975))) (node (node (lf 11610988677) (lf 3408249) (lf 6125039690877872898070) (lf 11610988677)) (node (lf 22542605918217) (lf 126453166194790) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 8412697182392592056374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8120770601) (lf 134702523826218) (lf 8120770601) (lf 8120770601))) (node (node (lf 10182836929063844724740) (lf 105562444922920) (lf 7305703371390492999706) (lf 10182836929063844724740)) (node (lf 11879702695) (lf 9150611964845915668504) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8486421118188385828936) (lf 14295916691) (lf 14295916691)) (node (lf 16712106168) (lf 6051198663690790535176) (lf 16712106168) (lf 16712106168))) (node (node (lf 6789122479188201341064) (lf 9060565044) (lf 828759099599880230) (lf 6789122479188201341064)) (node (lf 1116998273120780440) (lf 1008926169741606952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 9150612004428334268512) (lf 14564270233) (lf 14564270233)) (node (lf 3293467) (lf 7453250292487068925960) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 999900281742016524) (lf 13221568645)) (node (lf 2885984291) (lf 1035940073810214988) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 954873077803057204) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 1103475377529241626) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695889) (lf 9060024331) (lf 7010510428015306260502) (lf 1695889)) (node (lf 58827831861283) (lf 1116976278524985368) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928551661581) (lf 1035937872303685690) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 891809491497566256) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632912558071889926) (lf 9060565032) (lf 7305676353091263610912) (lf 10256632912558071889926)) (node (lf 106114751783085) (lf 123151745187880) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 1008916274808094792) (lf 119311307530437) (lf 119311307530437)) (node (lf 15973728446) (lf 7231799291609604079624) (lf 15973728446) (lf 15973728446))) (node (node (lf 12684894363) (lf 100064887128118) (lf 8781541983078813581350) (lf 12684894363)) (node (lf 35738356244511) (lf 954857684640104492) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961242) (lf 720650715021967368) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 7305766411889671651336) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7969669061156398088212) (lf 1122313)) (node (lf 29140078370853) (lf 116555346771979) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 1035944469373550644) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076771388835266596) (lf 1103492970118201376) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473609) (lf 83572212318232) (lf 8781442895090918227990) (lf 3288473609)) (node (lf 26941055082509) (lf 1026904284635496472) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1035953265466703930) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1103500668712976446) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 1026915282369413164) (lf 6272640672762163413028) (lf 13745439023113)) (node (lf 1387172460461703204) (lf 123151745237032) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967054487) (lf 8412724216084984234060) (lf 14967054487) (lf 14967054487)) (node (lf 3211529) (lf 6272613635771236352008) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853200012) (lf 126450682773515) (lf 7305793452179133595690) (lf 990895282853200012)) (node (lf 1441187619047604256) (lf 8486367059599694495788) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6241869901) (lf 666609718516678668) (lf 6241869901) (lf 6241869901)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8781325796003048243212) (lf 1204357)) (node (lf 14966579355) (lf 1116998270033264704) (lf 891820490707484740) (lf 14966579355)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 1103473178103300116) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155211) (lf 3162479) (lf 909828289731313684) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 1117015861950873696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 7822320307239519846454) (lf 13490512009) (lf 13490512009)) (node (lf 127008761233574) (lf 792724802137096230) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 8781559988681230073878) (lf 10403094675)) (node (lf 1433647) (lf 9150503878454858579992) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 9150566950839874437184) (lf 1679505) (lf 1679505)) (node (lf 958549) (lf 6124949611188743929864) (lf 958549) (lf 958549))) (node (node (lf 119307280507017) (lf 116557561364532) (lf 7305766427282834440228) (lf 119307280507017)) (node (lf 105015642742935) (lf 954875276826345512) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 9150621005030519259220) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162391) (lf 828753600028393480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 7453232280287582666764) (lf 1409359877)) (node (lf 123705863954585) (lf 1117002668079775816) (lf 8191246189211708604484) (lf 123705863954585)) (node (lf 55531042086981) (lf 1116992771199516724) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 134702523662358) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 253969) (lf 3539321) (lf 7231844335302459260950) (lf 253969)) (node (lf 2751782921) (lf 136347495776267) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 8486529194683838267446) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084363) (lf 1103490771766001706) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 117108257235091) (lf 112159514787880) (lf 972878684917268506) (lf 117108257235091)) (node (lf 12819226795) (lf 94561892663336) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8265096218100487585864) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 7231790284410349322248) (lf 1007675) (lf 1007675))) (node (node (lf 7969822190145161576584) (lf 136348770959412) (lf 855785095410728998) (lf 7969822190145161576584)) (node (lf 34638576050203) (lf 1026943867054456872) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 1035953265735155812) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244321) (lf 7305703361494888349704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 7453376395475658784780) (lf 11074183301)) (node (lf 11476967587) (lf 1117004867103031372) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 1035937872303685684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 134702523695130) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 126452897726475) (lf 8781397859094644441110) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 8264916047727113371672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601103884) (lf 1117004865827602490) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503516619794991923246) (lf 1071953476592713776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615582834835) (lf 136348770959400) (lf 882806692772347936) (lf 100615582834835)) (node (lf 12953460909) (lf 136347495333928) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237781) (lf 9150611991234194735176) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 8191029983444245594120) (lf 3195139) (lf 3195139))) (node (node (lf 12684845197) (lf 109960223064122) (lf 828759099868315690) (lf 12684845197)) (node (lf 11732412989545260630046) (lf 7822239236948668891180) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 747672312786239496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 7969876220142187741192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 7305631310497920057364) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 1117009265149542484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1035947767908483124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099004218327990436) (lf 1103473179177041956) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456909) (lf 918817895927611416) (lf 909828289865531414) (lf 11879456909)) (node (lf 11068532857727317475340) (lf 9150404799263056248856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695947) (lf 1117019159478976570) (lf 1695947) (lf 1695947)) (node (lf 1007699) (lf 1103492972534120516) (lf 1007699) (lf 1007699))) (node (node (lf 48929945346057) (lf 94567328989228) (lf 7305658340891777351716) (lf 48929945346057)) (node (lf 1499191) (lf 900825483422728232) (lf 1499191) (lf 1499191)) (node (lf 14161600663) (lf 1026932872340865100) (lf 14161600663) (lf 14161600663)) (node (lf 3326217) (lf 7231844327605877866504) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 136348502523962) (lf 8781541985277836836906) (lf 2214846491)) (node (lf 106115691389105) (lf 8265042159511796252716) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305051) (lf 1103472078054785036) (lf 15101305051) (lf 15101305051)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7969660049559096819724) (lf 548869)) (node (lf 4228112411) (lf 918839886428602432) (lf 1071957878195994672) (lf 4228112411)) (node (lf 106115557105825) (lf 7822338316140471222316) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101305037) (lf 1103486371706159116) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3424613) (lf 7010501419716539875348) (lf 110511187435657)) (node (lf 125355869642914) (lf 1035947767908483083) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973286983) (lf 1117018059967332404) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 855774097408770084) (lf 7449927751) (lf 7449927751))) (node (node (lf 11879587985) (lf 981868287690473483) (lf 7305793441184017317910) (lf 11879587985)) (node (lf 95119232770189) (lf 1116976278525132824) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 8412616123096857378880) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 1103500669249847366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330320810210796666888) (lf 9328607284) (lf 7453250307880231714852) (lf 10330320810210796666888)) (node (lf 11437512784544503578646) (lf 1035933474257109032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060287819926) (lf 8265123246295321624660) (lf 122060287819926) (lf 122060287819926)) (node (lf 3326221) (lf 6125057697579801018376) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3178821) (lf 6272613637970259607564) (lf 1335431)) (node (lf 1318945) (lf 954873081494143048) (lf 999907981276201030) (lf 1318945)) (node (lf 15235342531) (lf 8486511174787770613804) (lf 15235342531) (lf 15235342531)) (node (lf 1843423) (lf 1103489670777962516) (lf 1843423) (lf 1843423))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 7969885233938512265236) (lf 9887652990688889487364)) (node (lf 127005875364007) (lf 1035953267949748324) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270217) (lf 9150485880549023481910) (lf 14564270217) (lf 14564270217)) (node (lf 6913040425) (lf 1103490771497566246) (lf 6913040425) (lf 6913040425))) (node (node (lf 14161207443) (lf 9328558120) (lf 7305649328194964455450) (lf 14161207443)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 9150611986836148224064) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121147495) (lf 7305541231908302716936) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 123154631229492) (lf 7969903257133114802212) (lf 101715094446217)) (node (lf 855784546461073558) (lf 1117004865827602472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 8486529214475047567450) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 7969741112153366380552) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 7969759128750899150860) (lf 4630618117)) (node (lf 12953329809) (lf 981896874993221643) (lf 8191264204709729747014) (lf 12953329809)) (node (lf 125907571876035) (lf 900825483422728244) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321437) (lf 1103500666028621846) (lf 15101321437) (lf 15101321437))) (node (node (lf 647199) (lf 3416479) (lf 828752501456273430) (lf 647199)) (node (lf 10920688686960707141640) (lf 918817891967893528) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 981896882577490058) (lf 954868679756480570) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288167125515646877738) (lf 101166881873968) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14295408773) (lf 123154362794024) (lf 6125057710773940551712) (lf 14295408773)) (node (lf 1450033) (lf 1008900880973791272) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 8265123239698251857992) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007229) (lf 5682272789415183171592) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 918834388870463542) (lf 999900283486847014) (lf 85232590957989897410068490)) (node (lf 11585104749883086422042) (lf 125351439925288) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903761928345) (lf 134701315481638) (lf 136903761928345) (lf 136903761928345)) (node (lf 3227943) (lf 882806691161735176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3473755) (lf 5903633724897170210836) (lf 188423)) (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 1008918473160097844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1103473178908606496) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695919) (lf 774702708119928856) (lf 7969759134248457289750) (lf 1695919)) (node (lf 95668988559498) (lf 83566776451096) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832738501) (lf 1008926169741606970) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 134704671424600) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985488019) (lf 864785695783780396) (lf 7305793446681575456800) (lf 100615985488019)) (node (lf 3691421747) (lf 1026920777309929512) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 8265096220299510841420) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3350935) (lf 828747002958528520) (lf 3350935) (lf 3350935))) (node (node (lf 12684894349) (lf 116557561364538) (lf 855785095679164458) (lf 12684894349)) (node (lf 12819292335) (lf 954857684640153644) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867162) (lf 1103486371437723656) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211569) (lf 8191246156226359771144) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3162431) (lf 6051207673089068548108) (lf 548875)) (node (lf 6375858207) (lf 1026926277217255488) (lf 7969885249331675054128) (lf 6375858207)) (node (lf 869299194305052832) (lf 918828889097732140) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1810637) (lf 1103500665357533196) (lf 1810637) (lf 1810637))) (node (node (lf 900803497552822404) (lf 3309929) (lf 7305658332095684329492) (lf 900803497552822404)) (node (lf 125355869642884) (lf 1117012562409111563) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 900819985864540214) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 1103500666968145956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 1008889888743620632) (lf 8781532967083465801750) (lf 1543675923)) (node (lf 103915728511117) (lf 8043681219631762702360) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 8265096213702441074752) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 1103512764146368586) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 109955995041803) (lf 7305703376888051138596) (lf 84122774184073)) (node (lf 101717107957911) (lf 954873077803057192) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 8412724220483030745172) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 7010501413119470108680) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3162439) (lf 7231862344203410636812) (lf 1597579)) (node (lf 10625756950164884619280) (lf 1008916277022687304) (lf 1071975470918910040) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1026915280154820652) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1103469879702585366) (lf 14967070927) (lf 14967070927))) (node (node (lf 9887797121270128132100) (lf 3539315) (lf 8781623037976501747732) (lf 9887797121270128132100)) (node (lf 1035927981531652230) (lf 1117018061242564708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 8486457137089800208438) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121000009) (lf 1071947979034574886) (lf 8121000009) (lf 8121000009))) (node (node (lf 1220629) (lf 9060171816) (lf 6494019610548032061466) (lf 1220629)) (node (lf 7449468967) (lf 8486511163792654336024) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 8043699260418551283784) (lf 1745107) (lf 1745107)) (node (lf 8121147481) (lf 8781280757807751200776) (lf 8121147481) (lf 8121147481))) (node (node (lf 119307817394313) (lf 126452897726516) (lf 7010528451209908797478) (lf 119307817394313)) (node (lf 136902151184537) (lf 1035944469373550632) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950553) (lf 1117012562409242714) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 828755799051681800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 891813890684928012) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1026932874555457612) (lf 8781650087062056714310) (lf 8265006124671624741008)) (node (lf 125907840344261) (lf 1026926274868150324) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961569) (lf 1103472078994309146) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1187975) (lf 3539325) (lf 8781388851895389683734) (lf 1187975)) (node (lf 58826892337187) (lf 1026904284635398168) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 981894675969933370) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 855780694478536752) (lf 7315742765) (lf 7315742765))) (node (node (lf 30238650343447) (lf 126452897726504) (lf 828753601639006240) (lf 30238650343447)) (node (lf 91880723694654925561987088) (lf 1116987273641295912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 9150566955237920948296) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1949918) (lf 6272568599774962565128) (lf 1949918) (lf 1949918))) (node (node (lf 981871590588432522) (lf 981884783653765174) (lf 7305793449980110340134) (lf 981871590588432522)) (node (lf 1564735) (lf 136347495776296) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1103463281693196296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 999900281473581064) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3211615) (lf 6493929535256949604372) (lf 1237127)) (node (lf 1351717) (lf 1035944471588290644) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 981901273039798324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930162520133) (lf 1103486373048336416) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 2214731789) (lf 819738704393715736) (lf 7305703369191469744150) (lf 2214731789)) (node (lf 59926672416811) (lf 954846689523826712) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 1026943867054456890) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 130854232744046) (lf 1958065) (lf 1958065))) (node (node (lf 6715326495144419672198) (lf 981879286095626284) (lf 8781541979780278698016) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 105557411708968) (lf 12282388643) (lf 12282388643)) (node (lf 14564352199) (lf 8265123241897275113548) (lf 14564352199) (lf 14564352199)) (node (lf 3547567) (lf 7969687068957837836296) (lf 3547567) (lf 3547567))) (node (node (lf 846764701211852940) (lf 125351036928011) (lf 7305766430581369323562) (lf 846764701211852940)) (node (lf 35738356162593) (lf 7379562415175108132908) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810525) (lf 1103500665089097736) (lf 1810525) (lf 1810525)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 7305586270103599759372) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 105562445267008) (lf 891817192172601406) (lf 14966595743)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 1576312652513886238) (lf 1103466581033435156) (lf 1576312652513886238) (lf 1576312652513886238))) (node (node (lf 221195) (lf 3457387) (lf 7305703368091958116372) (lf 221195)) (node (lf 56628540153895) (lf 1035951068658057312) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125765) (lf 7822284278442500816950) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143297191) (lf 1071946879522947108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 83571944275992) (lf 8781541974282720559126) (lf 1812127763)) (node (lf 846773498580123788) (lf 900803495471939608) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843407) (lf 9150539929242110165056) (lf 1843407) (lf 1843407)) (node (lf 2007157) (lf 5534653800828964536328) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349911) (lf 112159514787892) (lf 882806693040783396) (lf 101715631349911)) (node (lf 105015642841255) (lf 1035937872303685672) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 8486529211176512684116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 8781388844198808289288) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 828753600296828940) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 1035937874518523976) (lf 8781623061066245931070) (lf 12953329823)) (node (lf 46734412161093) (lf 900819985864507444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1103475377260806166) (lf 1843297) (lf 1843297))) (node (node (lf 13758472325) (lf 3424633) (lf 6272613643467817746454) (lf 13758472325)) (node (lf 2751782949) (lf 1117019160485757030) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 9150566945342316298294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621351947657871400) (lf 101166479269930) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 10182981044251920580612) (lf 109960223064104) (lf 7969786158045244817434) (lf 10182981044251920580612)) (node (lf 12819243183) (lf 1035911484293300248) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 918844282260521032) (lf 1794259) (lf 1794259)) (node (lf 136905573990584) (lf 6124985639985762959368) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7969714099905612644488) (lf 9329000500) (lf 7305703377987562766374) (lf 7969714099905612644488)) (node (lf 136351858475160) (lf 1026940568519524392) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711884953) (lf 1035951066711900256) (lf 16711884953) (lf 16711884953)) (node (lf 3326235) (lf 828759097586614280) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 7305766414088694906892) (lf 10000375941)) (node (lf 3422855203) (lf 112159515033676) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289221) (lf 981894675969933364) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 765696607303057434) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 112159246352395) (lf 7305658333195195957270) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 774702702281457688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285601153092) (lf 109958276907066) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 1103500667773452336) (lf 1957999) (lf 1957999))) (node (node (lf 10256632915856673923078) (lf 9329000488) (lf 7453250305681208459296) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 125351036878888) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530389) (lf 9150593976835685220424) (lf 119311307530389) (lf 119311307530389)) (node (lf 15973728446) (lf 7305586267904576503816) (lf 15973728446) (lf 15973728446))) (node (node (lf 14832378011) (lf 1116992772206690358) (lf 7969903258232626429990) (lf 14832378011)) (node (lf 35738356211759) (lf 1008900880973856812) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608357357895706) (lf 1103469878763061256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260715) (lf 7969849198544423469064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666164741) (lf 3342687) (lf 8191029990041315360788) (lf 22541666164741)) (node (lf 55528357437477) (lf 116557561544788) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 1117009263874179124) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909316706469) (lf 1103500666699710496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 864774700399067160) (lf 855785094336987158) (lf 3288604689)) (node (lf 59926672416781) (lf 1116976278525083672) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989319) (lf 125351439925306) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1103503967247908926) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 1035922481355735084) (lf 6494001601647080685604) (lf 48929945346069)) (node (lf 1387172460461703188) (lf 125351036928040) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564253847) (lf 8486511192379956658252) (lf 14564253847) (lf 14564253847)) (node (lf 3227913) (lf 6493974564656153624584) (lf 3227913) (lf 3227913))) (node (node (lf 990895282450497676) (lf 126453166161978) (lf 7969876238833885413418) (lf 990895282450497676)) (node (lf 175926222913568) (lf 7527172396562072010796) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510321749) (lf 1103463281961631756) (lf 6510321749) (lf 6510321749)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 5903651734897633214476) (lf 1335429)) (node (lf 12819095703) (lf 918844284206678088) (lf 999906881764573252) (lf 12819095703)) (node (lf 14161584323) (lf 8265123224305089069100) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1103475377126588436) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1269899) (lf 3244399) (lf 972878684514615316) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 1117015860944044043) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 8043681236124437119030) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857387475110) (lf 101166210785318) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 12013707411) (lf 1116976279800709144) (lf 8781623039076013375510) (lf 12013707411)) (node (lf 3288719403) (lf 8265096191712208519192) (lf 3288719403) (lf 3288719403)) (node (lf 1843401) (lf 8486511185782886891584) (lf 1843401) (lf 1843401)) (node (lf 958517) (lf 6272523563778688778248) (lf 958517) (lf 958517))) (node (node (lf 119309428007063) (lf 119855827861556) (lf 7969849213937586257956) (lf 119309428007063)) (node (lf 855785096552530086) (lf 981896874993221672) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426767385) (lf 1117009263874359380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 7010510420318724866056) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 6494019602851450667020) (lf 2483101701)) (node (lf 123708011454623) (lf 954875280248963148) (lf 8781541999571487998020) (lf 123708011454623)) (node (lf 46734412128261) (lf 109955995090996) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517664) (lf 1103486372377247766) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 385041) (lf 3187075) (lf 7305631311597431685142) (lf 385041)) (node (lf 26940786647049) (lf 136348770959466) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 1026920777712959542) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076604459) (lf 1103500667370799146) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408787) (lf 116557292929064) (lf 999900282681540634) (lf 14295408787)) (node (lf 16040452267) (lf 864785690750451752) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8412670170690432434248) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 7305577260705321746440) (lf 1007725) (lf 1007725))) (node (node (lf 7969822190145161560200) (lf 100064886734902) (lf 882806693175001126) (lf 7969822190145161560200)) (node (lf 32439015923739) (lf 1035951066443415592) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311307448473) (lf 9150621013826612281444) (lf 119311307448473) (lf 119311307448473)) (node (lf 3277089) (lf 7453277314084833198088) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 7969885229540465754124) (lf 13221666949)) (node (lf 12013838499) (lf 981901276059746388) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 109958276907060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 1103486372645683226) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 83571943735320) (lf 6494019608349008805910) (lf 1433735)) (node (lf 783720904639398026) (lf 8486276976612030644248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980293) (lf 981901273039798330) (lf 13758980293) (lf 13758980293)) (node (lf 1648378493627121710) (lf 134702926594110) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10268893331) (lf 94567328546860) (lf 891813892027105312) (lf 10268893331)) (node (lf 11879686289) (lf 900819985864507432) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1035937872572366920) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 8781325793804024987656) (lf 3227907) (lf 3227907))) (node (node (lf 14832328845) (lf 109960491499578) (lf 7010555475006696325162) (lf 14832328845)) (node (lf 106115691372719) (lf 8264961094718503436332) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245066907) (lf 1103473177297993736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 8191237149027105013768) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 7969714097152671875092) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 1008926169741606923) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1117012562409111604) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 1103475378200330276) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187981) (lf 918817896196046872) (lf 972878684648833046) (lf 1187981)) (node (lf 11068532859376786243596) (lf 900803493190123544) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695943) (lf 136347495776314) (lf 1695943) (lf 1695943)) (node (lf 1007667) (lf 1103500669115629636) (lf 1007667) (lf 1007667))) (node (node (lf 18143619751945) (lf 1116987273641295883) (lf 6494019616045590200356) (lf 18143619751945)) (node (lf 34638307680295) (lf 954868679756480552) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966907031) (lf 9150611993433217990732) (lf 14966907031) (lf 14966907031)) (node (lf 3178765) (lf 7305631303900850290696) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 136347495383051) (lf 7969903260431649685546) (lf 2214846487)) (node (lf 106115691389089) (lf 8412616112101741101100) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p41413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0499153cb807602aa3c8c0cb0f224f2643a88a30dc14ef607a84f127794f1e07a84f70d164ef29e1d3c301954f1607f831aa7871e349ac80808f271e4c065415380ca05e40a953c18d7e12e29dfc37d05514ef6162848b0ec301943b053bb8eca11c29dcc78901954ede1de86bf0b9e33aa147c28f053d22ae46388ab0e0d4ed612e831aa767019415a803f00f94ec69ac87e8a75f05e407982b906421f2a9d6c0650082124403f53ab87de0d4a97cc0b906311f2e032933310ea1f2c14e8011000a4be2999c0650ef61e949995327a64e0a829d4c06502f2055a40ac8a110294c1600b80cb260a1d723ecc8750fb14c2e050930aa73b09749ce482b916220aa9d3c25d062d4e9608d93649073206441c53a3874e0eda990d32101954e8602c8307273f0974142478b8f16032a983c3bd01964c1c0e1537f81424dfa9cec0a106020b929cdd35b04594e661ae8316a637096c98d538b82f24e2a9cbc06501da029c03f9395a6b21e0a9c9c11702a10b5e1de82d6a72316d40db52e780e24b9a9c7c09905ad4e361a583f6900b231c402538b80ca03cc0ff822d02a24e2699587bca70f22843eb5385831e4e0e24e8584a70303f41868362a6ff098c19d82e6a6fb0cd4154537b8e8622d446388c4a6f3090c20652e7866a4b9a9bbd32b0fa922de45c88b6a6eb1e4406553738b520eea428c8c710a14dc638f836906ed200e3518cf68ee30fc43b88802a6df0da41ba536d8f2e23043ba536b8202065404453698a0603a29b3c25b05094d4e38f9352a6cb01bc10f839302dd4d4e1b49352a6c70b643e9c0cb260a1f4a9b0c8bf0fa14d7e07c8088a6bb22c43e3535b8f7a4d664588776a69b01a415c934ca6af019c0a9535582f208b2991c06726454d4e1ba92cd07854d464688802a69f0424329824e8fcf1f4c3f38350a54b0144952534d807a01f23c0c8c10f014bb69768350a4cf1c1c3a1926711514d2e3e2934991821f4a993d3270f8d4d1e1258410a68b01a499b534383fa4d0606580a926431e2445f877e8ecf03c417a83508ecb20e406587670f251d6e3e187cb0eb61d943b9883726414cfe3c680ca8ec3032c3c4878d0eb61d843b9883326434c84040533d819611b43c6933b916220ca99cc7cb10ea20da99bc259053d4cd620c8472a66701f40018150a6631e043f3c8c10fcd4cbe051932d89fa03a2994d32901954c9699280caa65722c43d053298f424c9e458878ca64b1e3c9508150a647032c3c687610f4205623f6c7650fd94c86003846c8f3b22fc3ce52ff80ce4bfa98fc067007e03cc0bc931d80fa4bae06592eb0ee54c6e1a0931980e20e44154531791421eca98ac49508c14c4e41787b8a5eb4bd43e15311840a0542987c8bf0f854c3603680888f5f23043d7530b84ba0b9a417c8bf105d4c2606593078f5e4c16460878a90831ecc4508840a6071ee4117530181a20d8a97fc11725fb032c3c687610f42054a97dc11b02dd1e8e3d188a10f914be60a8807d25ef1e7497ac8bf0ee54bce4608796a533028c94c52f18eca1f2a147c7cb01961d943c84287850e007c14741cf813e073a977c2590539073e09181cea5db032c3f292eb917e1e22974c07106824b9e12d82a8811f01b404752e58abe0522971c02125c300d4142527d80aa49f2461c8c30e854b7e04f81cea5bb1b943a848018e4a113430585628edf1dbc40052cda59a200a39bc7250b521cda96dc26504ce1c5295dc3cb0c1e4aea96cc16507451da63a1876911894b1696288028fe3231c3f852cf8e86190496788c4a5af1c841d587368ed31da443d863ca5ab098401b47718ee2206a969c22907e54b461f9838710361fee46887faa59f231c43d47f38e4a14bc2d5860d028615923b5c7f307e61dac40f52cd91a21fba965c60d0e954b261bb929b8e864a6c3f947318e321cc2456c6010e95214e45687068f5722e4429476d8eda1eaa963c84f10c7234443152c591a222ca961c7210e654b0645c87f2a57f0d841ac80e88cd700c4019866aa57b09ac19f82e0a577091c05981f4a5730f2c3a552b786760b8295ac63d116e22e443e46798e4619e2959c01d0066117a958c33d05c14abe2bf857902594ab6036810301114a162119284a557028c282842309914aa61a887c3117e1f92407c8bf101d4a9e1e4874aa54b01b408081a101154a8e41a92a191421e8a94fc0db01c200da94ec743110e4a6e45c88c884c3097c1308714a533141c26452978362172294ac06d021206bc253808aa527143c07452918e1e160a947c10100da06b4044528d820201b40d784a501154a2e0d285c890db22fc43652898e421cda943c06d02060232942c0a30a0a1302941c6510e954a06323874aa4ef028c20e9276a4ff13fc0398495083611f293ec06d020a128c046527b80da13fc24e847ca4f301b408284a3011549de26f84fd098149d63a183f1118a231c40e52738e52167439852718c1e49be1e6874aa4db1c2c1e5926b8c1e1d2a934c5f50e7612c436685d30e86218c933c8d11185499619f82e285bf098c16f46c58e761b3425886c4a4c70bec3a187e1114e232a930c6070e95497e39d85f509621762290c69724a9144e289852101d14976387869d0d320d0c154525b8e321ca439845338a6614d401b52598e321cc437c8374a4af1cf41b683d107814956131833b0561) (ReplayFast.packedGroup 6 0x11f21dac7210769513e3b187eea89b014c986544b87d60d143a7544983ce4a0c127544787fe0ec2a22c21f2887046c0b75441840a045c9ab543f90461d0aa1ec3452877143407454398086029aa1bc49d0ba150d69509356a8674a7433a543180620a32a17d2ef0f464af2a16d32b02a550ae3ce92bca8530fb41f5476f807a4d32383c76f0e0d509e07f84e90175509620d8462a8470f3418b54218f06507e99593568fcf0c7c12a87e705b150763a1882307e5506e210841f0e29501603e92f725795006313874ea7e701f49f3c77327cb1e749ab53cf8ff61fba9e5c1e50e954f1e08081a12783014498653bd8212149a9dcc84d11914ebe3c080a6a7571f249508158a74b05e495e4811a69220429cdd32b02b14ce699c846ca72f00ec053537d822e05623c6c0710f194dbe27d86e0a6430254990428f80d20a3a993c069264d4d0e0779342a6a7026c9de533586424f1a3adc06b0eb54c7e0ff931e8f8f01a43e342d781320b5a468c3232755233e04d93c0919b026c9f348cb89f6186a463c32d279d23162799334918302549cb48bf83fe501245cc07327e5054e0ff8152916307fc9d748a7812a4f2a452c73d26a5228e02e828481030194040407d80ca01f2041c065010501fe032807e810b019404246c98e721b22363c7390d8d1b0e39c86c28d831ce436045d78e76175a2e9c73b0ba519d638d86748387025c0e1429d80d20a72055c095015502be04a80ae85b3026416c41c5812e07120e3c097038d11be035846e88db01ac23640a7812a029a25bc09b096d11ae035846a88e701ac239447180d611c2151c06905450a7e034829e854301a4150415980ce05620aac06702a9055e033815682a3019c0a844b5813612d2054c095015102b604a80ac86f31c7c1bc43778e3e0dda1bdc71f06f5153e38e854e8aa71c742a945518e3a15422a6c71d0a990dd638f837485bb026416e44b9813612e21e0c73d0781176639d85d88bab1cec2ea43c78e7a0f1a1e2c73d07890f0e39e83c28a971c742a542db81320b6a399c7210e65022603780889143065ca0048539172214a3ffc8b90ffd221e45c8886913b231c46247dd918e1f723afc8b10ebd2176458885c8f3322c43cc4881917e4ee23acc8bf0eb120ee45f889c904b22fc41d4823904a208a406c82510191fe641287f88fc720943f1487f910221fa434c88110d1215e4408856909b22044264897914e225a425c8a71095222645388888ec723443b1489391a2224a40cc8191149224640c889090ef206443b486190322182416c819105921d643a88a2911f21d44474873914221ca42fc8a110bd1efe45087be8ebb23043ae4829918220a23e0c8c10f811d0e4678742919323343a148c5918a1d0a457c8cb0e8522a646487428e0f22bc383476391521c1a00bc763002d1d7e3af80168ebb1d7400b47598eb2005a9a6c0f300ca4e6a99bc3bd040e0ca41ec5311867a0b9a977c06927c94af608b806726214ade0fe93f4a56303e4027930ca51b01c49be52878e3e4dba92ac0a125791f4605092b68f87028495844c18146130205dc09d017519ee391867a8a4301c429042a980e20aa2261c0a30985131e05184c6856301c415842ad80e20ab2155c07105550abe03882ae85cf028417342e181420b82171c0a105c50b7e05082de85cb028417245658e4a159223ec07308f905be037816e811701b4045409180da024233fc7230cfd19f6391867c8ad71c942b545678e4a159a2b1c7250ac515a63928568811b01b404647358e421cd23d6c19127491e5e02992868eef0154946465f80e24952296c34526d10bbe15c80f703fa096404b832100d204440bf803d269a1dcc3ba8777117e230445887590f5a1f0c3e887970f7a005c9fa81c5266e4bbc16c8137045e197c29683bf0e560bbc2fb9266a83301bc109819702dd4e6e9cd807ca5f7084c037818d25f54fd604b93f4a82f1ddc45887e906a550563fa87e1914e1f82a09c2b92755504607a934ca81f0f2418941f180de084c0ca816e83df07c43a481ee8e6716cc39953ef864603dc1f7834e8f4301bc10981950f414d7e027806f26bd4e4e07b93eea70f081c034838127251ece9c387b2a81b4ccc40bc875102d502e3a4840a8f8f0cb410383bd25de0f743e388b11025211640c8844a55b014c956408980a20222a04c8bf0f59501e04a80f105ea01140535405821e05cc0a85403813e08749df540180e2084c1ca816ea7ff084c07453fd806a11929fdc25b05151e3e23c85848197032c3c788a110e618523e9c7d305b949960509264a4f3015493c45d180da014c04645cd8ba2173493353f98f1e032a9afc19b26bd4fde029928ea7eb04440e153f382164fc627f80e8a77f042c9b5c50101d14c8699080aa8f4305bc00e936a8113063c044478d80ca032c032878d11621e849df8150a7df0fbc11653ed81324c8a9f5c82f0ee54fa6412882307ed4f9e20c93c0a64f4c9c06553e5864e4bba9f1c185045d4f86418883d918220f29efc0a1066603a2262c0a309894f7619993dc8f1301940658789117e1dcc0408005051d4f7605082e327b70d7c07453d981d202740fa483381961e243c688bf11621dcc419807f000e11aa9ebc10b27a9132605184c8a7ab01c419a80e8a79f081c04b93cea7a7042c07453d187021f2a9e7c117279b)) (q (ReplayFast.packedGroup 6 0x1d62ae1c10708120d8aae0c4f508321a3c23955bf8d1e11c2adec4c30992180446e55bb813613cc44055b9865a083c99f55b781e203dc78c55b584d204941cc8372ab6705f40ab55b181fa0c1405d55af820e56b610a80e8ab57041c10b80e8a89b0404a2655a980a6022aad1c06f2b45293632d8674943f56a450f843b149956a621e8437146156961dc82152b4953a6a74846aab4f401c0be8feeab4b093c2d783b12511568e0398586ab43445c34490d6a9fb53f4238559f8b9e12d2acec11102ea55faacdc05d0291566634b82b0ab2f0cdc1b155958f0202a2ac9c87f119152ae076803b0c9652ac29354638096518aac8c6bf0dbd563e050833d01d1563693b9004ab17123cac4c5490b414db6247854926da01faac3c62b25bd561608781171fe14db69b68136ab071d743ba53afa75e1dd297ec06725f956063d781c2aaff0814a0f87b1038555f60308036aaf7105c20a920caaf30c7c12a82eb05b155de27c868708d955d607380d50556007c04655598a0a556283bd07520ee15cc839532983fe4ca40ab557384360cf41f555718bee18f443d88510906154aab7c5a50b5a117aab6c0fd017555ae960881eaad30c4c18b81e928e9559e30780b903f155963048654aac718143a555618c0a158aaafc5f70aa555762988562aab71c843a55559884611f2aabc0b90635119e1bc87030ce9117622e802108cd555607f80baaaa7016c2729551883a117aaa7c3670ff20dd2aa6c8571191552e42584daaa9317fc2988564aa371b2ca8d55478a5e16942b255458a6215a2aa1c4550ad155060b28588aa7f1144a9ec52f0acd54ee45788970d8d107e387867b0cf2018420f845eaa7314bc2b2553788aa19f2a9ac80725824dc2a99d3db0a99211e4498846aa6310bc2b1552f82ca16ac2c1552b88a219e2a88c665006d4f6e42b88bb0e612ace04b809b12f214ac4328a998f561532543c8b50e6121f643d887d10a229c645b854d0dee1cc2529c1470ad127d63328663006d2546113864491bb14dc2f343c592a22a6431383c48eab0d5c9ed43c5878a27d455943c591ba21ac4068755079e0f124fac8dd10ce225c435880d012e026c04c86d72a561b2246ec9511532025c46e8529156627d4543925f0a36294a4fac53711bb025c04d89f514e225e446e8a8692f317cca8848dd92a22a64313897911ba024c2f3952d8396548e3a795158dda1baca8a4aa58dda03a24fac9511532189c3a786eb0dda25e446e8093047209262d286548473092411c80e89363225c4574979812e026c2f785fd0c0a26c24a8c97912a2183c52986cd156526c6543951114e125e64a88979154a1b2c559497992a21c8c3a583cd12f21b3c5594951812e025404c95230bde17dc53887250e960f344d8897913ea0da41e389511011548ea918ab30e72025c04d80990e86230c40688930d8e54ae38183c713e954a63a186f30e6125463f082fd04ea2542a93c8c306d24d441e355258c561d4aa91c71f13610f1604b8099078a27d2a90c369078d16f62de92c2aa3f0cfca8ec25d05c1546e04d80992a2554669bd8730aa2f1404a8ac52501d1544e32d86c6aa2314ac2ec550f80d220dc99d92f1267e003414f550d813613d444040fb813a03ec074550b803a0a129ecc60f25760f2c9ec55098c0217aaa83c3bd07b9541602e828aaa071e0441855018832122ca7fc46d29fb4fac04054fb842e04249b554f980ce23149518158a9ef010c03380ef014e22fca7ac79d0efd53ce391828aa9e3010407a82c509220202a77c0f1099e011c99054ed8c1207e2a75c041090a11b4a74d3eb00fd539e29b85e4a923029ca48822ea9cb0fbc100934ca9c7082c1c08150a9c314dc2fe861d0bc9537e0b78575037d1f9e17587e6a9bb129c04854db8d221c52a6cc2b525dd535e30780ba884b109c2128714a60f026419493068fa7026419483bd0fa54bd697a829ea70f0e049c387a305395356a0d845e880f101c3a554d383d2079c3a554d189fe11f2a67c1490c1a07d2a66c52f0ac5532e42988650ba54dde9bb82dca9931bac3a754c784a64ecc97a829ca98b01bc10f80e8a9870ff41b154c18c96093a201c4030e9552fe3138752a97b01fca5dd395015152e6110816ea96f040ca3054b587fa0faaa59c19b26ca007498654b1843e0cdc1fe839307d551860289460a95f4cac0ab54ad83364ab29ffc06f27fd52ae26580a8a9530cac99f54a786c652960738526a947041c9418526a943182c3a5549f877a0ca4a049361293a004416e549d877a081c0e1549b866e088c9df549984464a4a400c5a70a5e2002a4bc41508d552561e683188a5b087c037852ca92708bc05494918f021eeaa47c5fb0e8552361be82a0a9170e6438a548986421a2436e5293868a4a4aa43c7990f0552162bb9222a4a3494c27d9250a9070da41e05481894a023aa3fc77328fb1e74a20547b806a0a2aa3cc81d07e151de27f8526a8eb0c443a554738836117aa38c03508c151b644087930ee620e4a36546f869608b2a36c081000e11aaa35c8a5026951a631d822f27134e249ab52a986421a24954829ea8cf0a7ca32c7cd107211baa31c549026d4c0e4409302a8c3069c98653e5a7ca1e52a2fc027050951761be83eaa8b71fb41a95459877e499aa2bc261051951560409453a5ea4bbaa28c50d0836) (q (ReplayFast.packedGroup 6 0x26144e888ef21424dc452b87f913961d0c84885f1139d12be27a8790895b12b42579304933b061c4ce91f0a10f421c4a686a312a5421e35586b1154d413694d9286a04322d43f892869f1f3e3c13a827b12993e3e493827713592a66051809f0c4217a2538c609049607d252bc5f70e32163c46488a910ae29c2481c7191206272c533937b24e528163678a56933b0f2c06d80d901ae008c04e809f076e090c50281ef03ea4f6409781430bde180c47f93710fee1fe442b899d209a290caf98a48933b1cf438c908891ff1cf438c89a7132e26744d186d51531061e17980d9019a028c04e801b014200b439083af261a0aa41e594cf08120ffc1259399030e261c4938f8f050a257c47f89b705a21d2c3078603132e268c258904505ea478a47fc0a111fd3e3e20483cb014255a20c3c3af0796533c1ff824b08121c8496581869e7712c436048ffa04223fc1de917b1f1e0ae48c648ffa306430c1c09174830f533c113809d0056006c050802d013e05240fb85ef0c1e180c18b8285030e2514531890912de04cc13a906921020e04843418786ce061c47a89e713da04cc1bb95f72be9061e1b380cd00364c3479d87f711fe1db442b890f1292299c4b981330a5609d40c3854d02fa41a279dd37106ea3cec09988e104ea239a79dc94104ea25b247fc73b0e3e1fe479d88ff0266290c844896c91ff1fe439d88ff11ce422636a87429e771fdc42b80cd00364c34051809d1e76238448188ff11ce14ac13a85512112133c7fa4f3b8fee215c3b681872bea25044b6807b04ea289c83485b31e7557d62c895f38a5615329ccc09d0056006c04f89bf11de26144e8836921420ddc3fb8857273205244e581f70b2217dc30195ef8a9a14ac4e753998e424b2a850c09d013e04bc09981f70c1a272a848c0a3013e17fcafa4f3ba14205f41c09090830f061c79d83811e6d428679d817d214147c61798a0113b2036401695ef055257cc8f89399130147c63018a910c1e2974051809d014200b404f82e9114607bc1ff8abf05a212c4b0091f0abdf57bc4c0895d2be6183c3018a5d1522028c05089bd157e09d416884b1230d58068728381236557fe32d82d12bfb12c436355fb8a9a57e61bb95f78ff22162a67c09d0056006c04f94cf03dd408604e80a1013e408489182ed224957d629885eaabe70f2c04e809f03ea57c612183b6abdf0f2c04e80a1063157b613a89bcabd7006c0168284abd300ec03e55e78792027400d80a1005a4a9caeed4f30631573644b8808aa67225c361550189e25402a1fc319279f006c016828a936326c436153998e924de604e80a127314b46051809f243714dc31585eca433257c36789b6a3cf1cf4ae6513d8c4e19524eac6cf13a9414622a828c9dd30da496449e38146027c4e3c5370bd510fe01d807f272a229a179c2f30056035c0b7814b2bce3ba421f89e3087e1c6401580d702de1fcc179814b01b60364011809d013e0f3c1f583cb04864f6450281ef03ea04bc2f7860320a2272c4e889c7139e14ac2c7854d10ae44f44ea50518e3241444ce8997134e268c295858f0a9a215c4db913d8e7a1b3446450518e520db41bb93cf070d4136525858f14852826531858f1501278e4f183cb26f1278e05187190fe61cf404e80a120a2278c1e68317063228141a3826f227a282482692191dbe1d2c1f885ef0c1e207493a87f109a64a1c4cb4a0d9396163c4e84a099412163c5064a05813a027c304824503e9278e82887f32436278c504858f0b26283428f8a0493c71ca41b6809d0142027c1e889e323ce41341c382270ffa1ffc0f787f1103e04bc1f8837705da257a90dc7f31396163c2c989d10a3e270a89ed13d0b1e28241e889caa27b28341e889d0a0a3028404f913d23da0ef490d49e38e520db41e892d0887f00ac06b816f1dd2579c17980d9087e0f341e583eb13c53ba604e809f032e06440f749e381424a244ec8a1d13020f448f382d1157d10fe01580d702de579c3f982f30e7a0364051809d013e10fc113824325f650641f581f70bde183c9448a5d13b229f450e871d07a2413490c83f309a650fa21fc02b01ae05bcaf387f302e2027404f81ef03ea04bc0c8818f0bde183c301928914ba2a4453e89bd0a56028c04e80a126e21fdc42b8551086e10fc55f84b120a23f2c8f582d111810bce01580d702de579c17981912bd600ac06b816f05e64bec09787f313ce26fc04e809f0e52278c0fa85ef0c0618244f589ed0a56163ca9949e38056035c0b782f3130e26fc1b3812f0fe6279c06c83cb06ee0fac3fc88bd24b6163caee42f38056035c0b795e70fe6279c38e89bf013a028404f81ef283209144f685f713c60f344b192891402163c92d905323da3ba445a82f31139278e04e809f03ee183c30189e313d61cecaf495eba5122802af4c5f70e3a028c04e858f24b6414c91588b509a62272af3c09d013e064c0cc81eeabcb0f241ae84109533163c2958a991151578eaa6854aabc30a1433f55df8b6e4a22aeed4bf13d9576e19d82630555576624882c30ce62e52aebd3ad2bab4bdc0a855d3866a571aae8c05b0175573e5d68b9d08722e3a17cc71f0fe2227417c837aab9b1b3c16888c326a20f02ae5c26904d61c52ae4c099063e4dd2ae3c25b05554f861e69554897313c420c847327c212e2ae2c06904a6) (ReplayFast.packedGroup 6 0x1bc03682bb1f863d443a683811f7123de14b891491e323e4b2286f10dca1ab448a48e389ce1d2a1fac72101c2037c0678019004e596c1fa88f712ca149c307874b11d20f341b1828511c60b84478834b04ea45fc168891692e3183c22f4965845228b403d80e101be033c0368019004e149c307874b134a0f341b1828512e20d2c13a8f8a91ef03840678a0311ee01ec29380df019e01c40368019004e183c3a58989079a0d8c142896504ea283e7c382bb1f150fd606e80cf049e01cc038806d2cba0fd450188f700f63dfc7b9868b0d66284cb258a0eacbb597448543f58c86220c41183f4acbb01cc038806d145a01ec7bf8f730d161acc549ca972c962a4a1fac07100da59747b982bb07ea3ddab2ec2c5229a0fd61fa86ef2bd9596e46f8947126608a4321887b11061fc441189471266237c11480cf01c2037c038806f004e149c49283b107ee0fcc4978347079e4a1c1d3826f0e220b9c33d956913522482b2ccf7305763dda8a6c2bd058a4532b2bc8e9250e23c2b2ac6030e95594eafb9370aca301cc037806d21f63f240bc915eac9f0ae415a918aac9b0054239564b80e601c4b24c6610d39591e038806f07c20e92b22c6ef0ea20ff439a55dd8e8e5772b21d30d003e0aa2b20d2f702ad58fe190828e8eb71d6c14f426d8e1e1c4c136563d8c0607e2b1dc415090211aab1cc2532c6f0cbc14f5635809e03e4045548180aa5202b19d29f08f958c6286847cac5f04440e2562d864a03c499f45df8bbe4b7ab15d2db0551210e25b86dd10ea210ab14c5cf038d589e107833107b94df6102937cac4b14e42158714ac4717849425621864e0a8ab0fc20b02b1587607c808cac37047496f56198a1210ac2614a9b8c4e5004a5f85a514ae44f454d92fb073214bc39285810ac6536c93f5617915e225c3605615912e219ab09c8930fdd26a6b09894b04ea26a2b09c27b04ee2492b08c6e50e9d583e36a84d6ac1b14bc38a454f80a2023a233c43b08ce153c38087050cea4de41bb446790aa216444487f908cd57ee37b86f92bf5582e1f08752ac1314dc2f295590b1157fe10a958eabc3198433c488b909a222aaa8c67b0cf20184aa85569879a02e418b4447888e114c01b52f58da609dc1a582fea32f1c7c826517b9f3a46fc24291c0a11346b48e186bf239129c633089e788f21a724e8d1830d89272e45489bfa5820dd247fc45109511e3e97a80808d8b1b144e88a010e3226fc4b1908905e624c453889ed0f1e23fc45a889d130b1ce44fd48ff8bee17c44f3909113d51b1653888ff030e028c05089d113021b148488a91130a2974ab48abe930b182c4c247378e56197493346c591fe27443628aa10e6e061c53e89cb0bee260428c8a3d0b1a45ec55f91972bc157be1e792dcabc3006c016854b085e57828cbc2d106da2154427889726a2465c1e095ed879e1d428bdc95d147a29f44c0802f003600b45578463051210ec8bd51978dae0b4436791970d85272e051809f0a5214aca848a908d8b23fc4e889810e6e2afc1688a0514ba2a8453e85f70e3a0db439e95ed0d8a1bc41a392628d8b0b440c386d70dde0f2c20583cf0e9a0f044e588091522225c36255ed91fe2604af6895ca32f19743728ab8a2f709dc8cb49d58d9a57fa4e8c1870e69273e32c871b24cd272e051809f0c0617a24b0c419260923be01682a88e6f23fc0c389d914e21cdc96889ce8e6f1cdc4774903ab2618fa477c96113960f2c4e880db019a577c94488ef0b66240c4cec60f0a4d240e38e85f113aa1cf404e809f03ee04bcaa695f491ff061c4ce890311fd2a6e29786270b0523fe53889d1141a23fc53880a3014245ec307860314962a0454d956985a212c48f5517b879629de04e802b0036027c0a481f6920726744818a0d8c1a26161e596049207261448185ef0bee17c44f18a62920718dc47f873d141a240c2c7917a9207240c3678a76a2f7089c8bd93d990fe1912506c63711fe0f2ca6748ff86da1c6439e80db01b2035c011809d013e0f2c12181f503de4f642f78603025e23fc1bb87f90e86281636a8a04930b18dc38c873d013a027c4ea83cb130a28344e585f71192215c43f956911de090c0fa81ef0c0604bcaf755698bee027404f9609044e07d40f786032ad158262fb8644aad304bcafa89ce930b0f2c04e809f0c1a07d41218984a2f71c6439e88bb1192496c4ea499d92c226748bd51f18b6a160a8bdd17b12d92a662fe8a98a2f71ca41e58a7112e6163c2fb8731116a22ec428887f12a255a24cec961013a027c8bd860d133945ee30688e70e32027404f83cb14e207dc4b9812f24e6257c45a87f126e126761e5814303ed061e0c391f1133a460c8bd5607879e52fab02c7250e95580e1bb87f9117a1cc2b00c87d0c7d45ee4b08729079629c48bd897312da17dc2c78731116a2144af89569813a027c0fa81ef0c0604bcaf9896eaa8f1b344be53998dae1d429bdc09d01420c5a9bcc8890fe9460e1e49378a2eb0d9c1bb499d830e47c4179899d137e24c41e58a7113da1e3c8bd88b522ea279a8bdc09d013e18340fb8143076d29c61e5809d013e29c28bac8510796422438c85f70b1e227404e809f0e761bf44f5854d0c06428609781f68f1f496c35a858b0b1e277c35589e713ee14bc3c750898d9e27ea52bc6052a8d261639e871913aa)))) (q (q (ReplayFast.packedGroup 6 0x181e303845e95272a4c7a292e58c4e568a91ec019245b4f843a55227a6ba0a7a90fc3eb1fa945a6159963ea0ab14bcab04fcf80520064392872308c53d165498f4500e601b482a86491f9e3f9c0d58483243e3f7a8b2ca1f147e10e4534506b8be657ca82aca931e8a41542d2848500e619248359226a0ab2a4c7a2864920aa45a48b2921f8abe41da8b2c1ab034a45928b4c65322d144fe2af906aa0ab01cc012801920aa48f4913910d8abe44060d58148a0ab443423f864d0b4a415490f906b835641da82ac0f300e201bc03180290032118c22f87230996137c27490770e9606ac0ed913f238e44049169055022e0814835510d804a00640b892e500de1924329910d02f245a27e3c4831f8d55c62418fdc9c53182ca664a939c522a4a854c8b50fe245d27a2cf451c5201b40398f3f2152124c853864915270fd454e86a915253d162458f44a0d713c4b445051acf607ba7a2cf4507ea3e562d792c29e8b01b40388f371e8a38a47ca9051153a1a2c549c6af15254146037806d0c9616c40db4f95890e01b47a1864900da41447a14e2980da18dc71483f520d63e547a1905100da3d0c0388f3700e63cfc23f8029003216ac241868b2d5a3cf2aa1c83526764a8499f800b26ad414623f80e1019e149c2e4954300da01c479b80731e7e23c434596a7156d3e56835863707ea38a423f807300da3e546f58fc91fca06ac2e4855d20a141ae31b83f520d53e561fa8f9520d7162c8354f95ad4638a4ab88f952d5d5ac636b807300e21a1c34f8ab70d6a253a7cac47f07ea3e542e4855d07ea5ac2b59c4831fc15ac63929051ad421d2a7cac47f01c2033c03680250032009c6f78f950a4e566c241860b1fba1d2c1e69050aae35abc714847f07ea0384067807100da06ac7d3852709061a2c7ee88f1156e55c4b53845514dd5abe23f806d1c523f340388f9d00520064241868b1f8e157cb56c4632c9655c453756a991be1ad448e56a39c520fd4137847f090e120cb5482b72d462564357894b2d57198433d56a980e201b47d38f9d2d023e82b51c68b2d455a9e35486af15455a963878584ad470adc4a756a187960eeab4fd50d0ee55a6e19693d09c5323c4714506b8b321634b2e8a789c5338a4835847f01c2033c039848b09261244b4d969f1e0e48ec8b685270346238e7e188e2ad3f0fd4039968103563bec8b385c90aba5a62b4dc49108fe0fd4039806f2d3e5a040d5910702f25a6ab4fc0f30922124c23f80e1019e01cc038806f2226474c91d8179057a149c26584e920be00ecb4ed4bb00f95a6e48e86a912295a667e1874a9c53122c714498980c626240ff931c9c5311fc1fa80e1019e01cc038806f0052006484790731c52149c2498491057a429c85184e70e965a644a7964b08c616ac7e1907d02f224743578910ad331aa44ac569780e601c484786d70d121a7c4a756958c1654e2b3fc0dd019e59fab49c1b11f855a4601d931ca0d701cc835915d8916426a835d06b2d2206948ae569180e659462499692a2bb11fc1fa80732d2141ae23f83f500de41ac0b8859b2ca21214b4a85c90abe43e40bc915cad2b43fc0bc9162ad27122c91256918b92157cb47c49109164872835c47f09160384067807300de43ec8af852701e641ac89d811702a64a843bc968d00fa00ec020904f09d24872b46c07300e20af48e0506b83b659ec0398ee320d55a2e8f482ed24055a2604a803b01521e0c3bf93592656220403e829502a15a1e391874aad0b01cc03790bf02ea41f2aa1c52f0c16550ab41c30f06c55a060d5855f0b9159fe0d8824eacfb106425a52ff840a4bfab3dc0dd004a4b7a427c52b0a96213c43193510baa4adc11683d3078159e645a87f106e959de13c9286aceb0e04992567381ba033c0b8824f2abd521e0549487026d59c62fb863ea9ff005400294feacdf110c4148774aabf01bc036955eacdb1dcc417846aacd7540c054566987561cd2b33c1330aa553ae20a94eaaccb01cc038806d1f4645f415f91b6acc701cc0378584a89f513c1ba5661a6f20dd2b2fd3b106a1596eb2f965d2cb5597e48588f92cba163448043f587ea4b0ab2ec07300de14bc2c2565bacb616542c88a2cacb729942cd8a2491ef237c47b88ecac8b3f340bd8f52aabf41ecaaf8f3900de01b4ab3c1731ea5557e037907b00da3de283dd07b02f205fc838507ba0f605d485d53aba7560a8a83bc02500320522835c0e1019e22b42934fc381ba033c4e9c3cb049d26961e69566931301cc038806f02f205fc835868b20e5259651688f90452280a478c07300e2190e372869e87eb1cd42c585b70e660fd447896450de21b944a786430b52249446f807300e201b40128019127e05240998f3f0d163cda321c8f101c2033c39987350a4e162c2db83f52c8a1bc4372894f126e251c46f848b09221a944a5896502f205d432185a910f624fc428955e92cb249446f858b00e601bc0128019220e115449f8149026641da478c7350b1616dc39983f507561c8407080cf11e2149cb2286f10dca259403d89c1146e0a5c0388019004e0b1416189a522ed259607080cf0a4e591437886e50e4201c40368025003226244e0898d12ca16a4512814902663cda4d2c2850c1e4a9a4c4c07300e201b400c80270d5a274c4b28f9b1f460b042418f871f420a1427392a692cb) (q (ReplayFast.packedGroup 6 0x4da721c0a503dd248606f80dd07d50bbe06f807300e201bc01382ef03fe07f410082032166441488a89212cf61784888874d079a445c17090e30d7e23c4ad08ab092430bbc0ff806f00e6080c88a8e4314ca0a6c940806f00e601c486b817f01e600f423f80e1019e149c2658491057a441c03e84e90eea405c3c0907685df299414d847f01c2033c79b852705de24847a2d26b025e26a63a281f892430384067847f0a4e01cc27484eb0e9623562488efa85df0bbc23f80e1019e3cdc29384cb14ca0a6c01e807300e201bc46a90d72076043c83b942d0f052356177847f01c2033c79b85270996299414d82bd02fe03cc01e807300de01f43b987750f3a1e0483b9017021e054a177c0e1019e11fc79b852714ca0a6c0bf80f3007a3f243bc87bf045a0fb401e80f302fe3f243b984e909c604bc06f807300e2006401391651e8a23544d281dd12420a14170892f24460bbc8d882eb22f90bbe39e89250e3e01cc4d49127230a0b4417749a98cfe26a2911c07300e201bc8db90ef2412463c087957b2b893d163a4874715263d128b2c0df019e5a0a7a2cf4500e6599415a918e9f931d243a380df019e01f4b468a931f92100cb414fc99e8a01cc8b24f3794ca0a6c79b87bd1f924d640bf807300e201bc91190d7021e507a911c17f01e64ecc8e7851b0c1248f290ec64d0e95473e0398019004e53cc7454fc9853604bca768a65053605fc079803d0f7a4d6403e87bb0f0201cc3a387491f92029c174968d1fb2423c7a29165acca4ecc8c7508f8032517a7ecc0df019e100c1b14fc980e601c415e903a9e6f18dc532829b02fe03cc1174a6580e601b414d806f003237ac7e48f57021e29947f28f371efe05cc0ff935726561ef47ec864d22ca03bc793908f0e95459631b806d00e601bc7ab81ff02e608ba7ecc06d00e601bc7ab829b1f923cdc7bf81ff021e05cc9ab879f08fe0384067852709961e04036807300de3d5c7bf810f00e23e8c09780df00c6009c4d2913f1e4e13a42718fd91fc6012c20b915d05c23eca8aec09904b21d7289fc04320ef03bc0544f3780e601b45328fe51bd611fc07080cf03623cdc7e1cfc31fab49ac2934f3780e601b453286531fc9299623f8a650a8200a400c807300da15247ec845f099616340378f5702ee043c09780df0c1e41dc79380431e6e44fc7b581f7040a0f349ab879f0f0202a40788fd49e6f01b40398f27025e3dfc0fc80ef1e6d44fe03680731bd6426e0ea874aa0ef11fc014801909d2117a532c12f14ca01b4039806f1eae05dc83b8f270b1604bc84d81b7120244063069538a13701b40398deb29a541de036807300de3d5c087967b1ed608149f28f3e9fab570c7de4a658b1601cc03795490b0e184430e83f514ca166453c4f3f808604da79ec7990f61181e01480190c0a181a79bc06d00e601bc7ab81ff021e01c47d180df01ba018c11787bd265622fca71837d2be63f52549c019004e51d41424943899e02a22aec04301de521a2aac70f0ad10a6e039806d15265ad414d8f370aaa440484d89431e7e06ac83b855d25724dca4a1d09b00e201bc03684f709063cf47d08f550356250c1068f7d227e3eec37790772d6616a4b58513f8d160aec19080f72a1e11cc00780152c7d44ee305910d8a5e15a2880cf37053641f6039806d20f9155679b829b00e601b42aa907d9f8e3f222aacf372d6a01cc036909b0c12155483e8f3e8aab18242aa50a580e601c434e455585363cdcb5a909b0aaa1d2a851c47f22c9426e036802500321c948808dce8aab01b424185551e79425e1be8156a11f146c9f04f3789223cda83ec74b0aab06ac2aa9076928706ac4a15073870222c27a0c2f501553cde039829b09164874b5a90a3035601c48e7806f220e3bec79b82bd1e8205e44a191669e8306ac46f4f3780e60a6c245921d2d6a428c0d58071239e01bc883865322ce05e415e88de9e631aa435789152bc224424a1c1e52d310a6eb5a829b08fe00a400c80e1019e55bc293429b92865ad40128019221a0a6a462c06f00da080c1068f4885372a4c14d848b00da132c27b807100c63cdc26f8f4108321a2c4628831107a12d42e585cf2cf63cc2828c3cd2d0d2626039806f12e31c3c2c4429b92865ad423f829b0c9a3f3c3a580290032146c22f85bb0aab16e4b50429b88fe01cc4a196b51526184407080cf00de149c26f913f20e6429410684f305361554039806f0c22162214dc06d00e603840678527227e3cfc274900301da00ec04a806f09ce3f3c014801908c61d2c4b8964b05363f0cb049050853701b40398f3f00e2423c15e806f20e606c41d6907d129e24a414d898892e301b40398f3f012a01bc8398071211e018c2e481712d5a425c37790ab057a5a5a4a1c47f1f9e2a4c0398029003225c48ae845f09be5aec84d96b900da01cc7e4968d2446184489d85e90b9e250ab5dc47f22ba25c40368a9309163ce403680290032117c26f8fcb09963f3c20c806d00e23e7427b80630d162314418883d096a173c7b396b983b61d2a8aec06d2d6a01cc2af915d1e7125c623f802900325ad42ad8970ad6f1c4c2c456b595265abe30895a2ad5b03d415c83212d47220497e8773000601f291dc491092648eab44c259051d57ce1fc83eaaac31d343785345864e4d12a63c2b5298d3d161a382b92cc9) (ReplayFast.packedGroup 6 0x1c40368063060e0fe4278841911b23e847be8fbb1fa60c840ff80f72ce92366087807100da018c02588d91ee63ddc7bd83210416538c1c093250f3e56dc3ae915d04a63dd49d08f7091b3012c087807100da018c0ff88d91f723e6ca718381065a1e7c992875d22ba03bc1298fad1e424e847c548d9821e01c403688d91f3e0c8c7b748d9821e3f021fcc06d11b10c1e17788d321ae235c4ce88e3036205c414d810f01be01c40368063004e0fe47c08fa51fb63efc0ff8415009603dc7f687810eba45741298fb51f260b841748307014e3ca21fcc8e305de234c86b88d7133a06c40b8829b021e037c06e806d00c613c420c8fd50e8e1d241fc892103ba441402583eb06fa2a4c886879f117e4af47b0510d80e201b4031875d221a459412c82551f0d4596038806d1f32094c7c4510d81be009c184c30905c14416278810f00e201b48824fc183fe3f02490c74911ae06c40b8810f08fe0384067807100da13b429386490b762484882cfa11f760c847be8f6f83fe3dba490c74909da006401390a3124259ec2f2870f079a426e142867c9fab0bbc47188d321ae235c4ce81b102e20a6c23f80e1019e3f5484d852721f3183c276509b8c9a16ec3a5806d0e4637a427690a29fab13c4087807100da3f54324921d1be2375c6ef8de320fb08347e04fd588fe0384067852709d601b47ea874a91af41f404d806d11ae138c46cc4831fb5235e7b6847f01c2033c036852711ae16ec90e88d9086e37a283ec09500da120c7924f6d812a026406f806d004e3db478f83cd05c13db604b809b00da00640ee93e109c63db27f6c79f26ad3f6611781ff021e4e227ebc37d2ae5267686b88d311c60bbc23f80e1019e3f5c326899c9faf01b47ea874b00da3f541e68fd89fab120c6f44fc780da120c7be4fc381c2033c01480190a4e16ec22f4f2b9f9e4412791c4f909e24762469c2ef0916234c24382ee924304bc0f748d38536043c177812f08fe01bc0368fc71e463e0c0db81ff11a613c49ab8feb2cba1e7c8b289010f023f7421b804b11fa41dc2718f2a91a73f1c036829b025e01bc79181b71f0637bc0388fa711c60bbc23f80e1019e018c469837d07023f5c2418fdd22ca44147f58f2b08320a64265852729da0fe44904fc186423dbe07b92fc91a7234c0ff806d1bde043c23f80631ede4c940778fd51e553dbe038806d1f4e0c841978fc10dde3fb2791c06d1bde238c23f8fc31ede10147914f6f88fe0384067829b05de3f1c7e18527099601b408780df0c1e41f479580431ede1e7c3c080af01520ba407883631f813dbe0368def26ae081484d8f6e904321fc410507d80da37bc23f8fd5a20a55c27e3c06d1bde238c14d847f01ba033c0b881731f063f1c7e1824e9f8f10141258f2381c2033c7ea48e3853601b479188e31f8e05d40bb8fcc9f8f238c177806f00da3d4c24490fe91c70a6c0978f232abe05c403682ef08fe01bc7e38f531c7a121447190f89f8f0a6c791817520fa01b4791829b02ea3794097955f02e211fc4714f678496557a471c0e1019e194c47185269e470bbc0368f2321ae3f1a791c29b00da01bc86b8f53021e01c47ce8de505de11fc03191051e46010c88684cb09be139c7e584f108320a647bc917d0f3e45b4102909b1ecd45f604a807100da3e7406f8063004e1e043ae915d04a63ebc7c682e105d20c0405580f11f6d45b686b806d053601bc2198f528533010c04a810f03fe41dc07787830efe4cac3af888105320542893c1ff284241da886c29b025e11fc07080cf00520064889510581c2033c00c84e90a4e4f84303874aa1af122c1774a6583fe10ce08793568863080c117430f841a4d5a177c07314ca0c3cb47843114ca0a6c0378073061e43ec0ba807123820bbc01e847f01c2033c15e86530a4e132c274904f01da5a72218ca6500e65944187c2ef14ca0a6c039843321ae0c3c249920e861f435c23f830f1f9e0bbc14d8a65220a01cc23f80e1019e0064218852727c24a0a882d105025e11fc039912722ca124c0ba80f501c2033c039807100c6474c922832128221dcc3ba8781295644349255165805200648a8c4df24ee452eaa4845ea24f124c82f51138a4e295c22f510d841a56ea882c07300de124c88950d788fe0c3c7e7864f05dd42fe1068150861f0bbc532807308fe0c3c327923aa16718348864fc38c96568a327c0e1019e06c43298fc288670c3c039812f08fe03840678029003242cc219923b0a4e528c22f84610ca21594387867b0616423a219c4092cfe193c21950b38c1e10ca7e4c20b2d3510ce06f874b079a570a218c4e924750c3e23f80731f9e2352177ca65053601cc177843322b610c4859830f1f9201cc739847f01c2033c249916d243a149a7e4c0731f9142ce03980cf00323f2405d443180e601bc85f810f00e245440979685007a11fc0318029003240ac04a80ed21661e0c05380a905d2132c847914b2766094c3ba875d25e610c409b91670a82117a859c073205603b40389151025e5a1401e9359057a01f2219c29b05de10cc5324fc9892213a48b3443380e601bc85f810f025e5a14038915128221dcc3ba92f30f0203d401e847f00c604dc2a08fc922ce10dc21980a922ba40ac8aa93a12296571404d88d709c645aa7e4c0730052006422f84cb09d202a48154f378a82))) (q (ReplayFast.packedGroup 6 0xa6451252a98e361ce436592a8a68715343828376a60f1cf4a9352a98cb654ea949c3b31dcd49ce2c6858f18c149be2c7859115ed210e27a8842a49703bca48523d8442537a91dc20328d1488e10393068fa7081c3e951d38a1256f28c2c0952c5945f603495b8a2db03cc9f15169841a53e28b2c3292a0d45761969386a24f0aec9544f298d963ca26eec09d1bb93cfe0888f3e9e83162cb2d4045808a3d02886c3352c854416245923aa1af17ccafa50b3841258a2847c7252c1941f627c95bea0ef0cdcad74fed822e55fa16bc32905ad234607b88d09fab13d446748cd89e22332465c20f1195230601d88c0949b1b2c5264fd386865662559c5f3156522fe03388be914f03b44534fc78e3249ca2efc21d0bbd3f0e2d4965c9f831b54aa349858e7a26127dfc04f2c393eee1d795de9f731a3c3ad4fb58b4e53327c9c097013254827c2c50f067e03a27c0c71f0e7a22ba7bdc27b05f93dde12d82a88b7316e49614f7587c21d427b6c5b50b0d3d8619a82ae9ebf00c400e828a906720cc000800f29d13d7612d82ac9eb305e4b4d4f5581ea1d6a7a8c71307453d3e1ff95a49e9710244624f4782fe00f4a724f45882a11ba798c2eb27dd1d6ea7f875a9e5f0964b104f2d8a6e18ac2c04f2b8c562372794c43d14993c8e33086989e3310f421d8b8c9e2f367421e8d8291b300ec46c45df8256177a6eec06d01f24a4a6ecc7a302ad37560ce84a72c692a4e129832d0539267629885e692171c54a0d88e38cd200da3e8c2630fa1236607693af00f9178e09585e325bd235e10d88d30246067c96f85372b0e1602469c12326c92316083824f06c6193e304926e8c730cd4155430986ce499a183c90b00e601bc2c7891d0b0e18441fa42ef8d1e58da14dc0cf0032535a14cc2ef05320a6c245806f00da121c7ad429b80de01b414c88e305de11fc14d848b1ba2193c7a4429b85de122c184847f01c2033c293829b0c72089c1838f449083183c0fc463985320bbc036806f08fe3cac2418f54860f0bbc24188e306125a4c037806d05320bbc14d847f01c2037c067807100c6009c2458f4d1e920c1c7aa85271e56132c26f8f171eb2010c278841920ee1dfc41284b50b9659ec7a39343064e0b9c7a7430985de122c324865300de01b414c82ef053611fc6e88f5d118a487431c8f6d06123c5a31cc4f700de01b400c8f2b27c207747aa84cb09c63d1c20a8f590222173c25a884103890c26037806d0532374490e86530c923d744628f4901de0f34036829900de01c47a682ef0d1613dc8478f4b056e094c427828f1ea20cbc3778f5e860f037c037806d004e026404a8f4f06123c5a14cd0d7060e0a64469829b11c60bbc46b81730c72194c7e34639825e11fc31c90b30b9118e623f87210b520fd43088989214a18e246bc3070532234c14d847f11ae26742e483f511b218444c4499d825e42ca490c60d0ad1236685289150cf21a9448848d78532234c46b85af1239235e14c83071e61181e2f9852b0a950c1e23f829911a6238c177829b025e0384067807100da0c1c303817511ae16a447888d91ee61a2c55b96a708aa295c29348d98ab611fc7e78a572d31235e7e780290032118cb25863980e201b431c868b0c9e3dca31cca6f026626ba303c8d30c0e16a44698607060e10bc14c858b00e601bc48085af12160fd42fb86110b1214a42a5885110f61912303c2992d510c1e14c829b02e65aa41838637053605cc23f842f0532234c2c5807300de00a400c83f50c2218e42d489890b12118c480867b0a52152c42c87f904de595a183c29b02e60a64469890b0b5e0a6c0b98299121611fc0148019123a0c1c23186070e4e592c48a460788fe0a64469829b02e624741838901005200642318607085e162c39888b510a201cc03786272c961624b048529120a17cc2a54307860e0a6a427c25322d10c1e0978a5685330bbc14d88e311a6435c14c830708fe00a400c884f0b56118a427c8d708fe3f3c21781b102e2162c039807100da3f0c26584e708aa213c377851b0e961a7c49088d91bb237547c08f8509e21064345832f14de2a5c42185f70d7a25deac98644924301c4039869f0996010c04a810f00da018c6ee8f731f4a3c8c7d581ff01de41dc20c86872926521c3c1877f079a17dc3af8825110225dc4d789f306d612dc19891e6909f010c04a858b021e01c4036806312423dcc7cd8fa503fe03bc83b84f10832524ca4387830efe1e142fb879926561d7ca04882511021efc09a830f06d612d418f884e9243010c052806d11b23ddc7c095b709e21064aca88310d1611ca46cc043021e449a46bc1b102e2043c23f807100da3cac7948f191e3a026c27888d71f823c8246bc41909e211fc7e184cb00da01c47958f1d01be009c377868b1e5e0cbc42186bf05ce3c7a183c47f11a60a6426f8fc28533435c46988e3036205c414d810f05de11fc07080cf00da26741838fc703fe0a6429384cb09c6120c7929421227d0fe63858588853305c40d888d71f8e043c31b864911b2105402583f903fe01b426584e30532030427b94931e590a66038806d00c624847cd82991e4124860ff810f00e201b407b94931e3a41f479648d983fe01c40368fa11f763f7c19080f709ee4bf21fcc0e10052130a183c2ef11a6435c46b899d11c606c40b8829b021e) (q (ReplayFast.packedGroup 6 0x9ec4548703910e4b041bd8375025e1c0cbc28568af37169ca9c57998da61b2c61a57978b1e17dc38d86f90ce65b12bcac27b0df15e4e372961129361bc2bc8c8250efd5e3e35186b1177d2a1e3948a86af1b1bb495f970301d1513e1b3944eaf170ec439a5789838207caa18c05d28615e1e1d68734aaf7164409988a925921eacabd5785885e19d2bc1c5f718255e0632d86c2aeff0bf43f1888caefb17dc2f88d88aef717dc2f88d3a98df17dc2f88c6eaa6722bc32d9532aef34b4cab58376aeef1d442878752ac2b5854360543b80e650ea4e5c27b13955a3e13d8466981f5a3c607529d8e721c7494e8f28aa97552c433577583e607d4bb9c05702915dc60999388aedf0d0cb15576d86ce435a2a9c1330aa55dae33c976980c20a122e3c5c725855d9e2cd8d44aecb039429357638b2a3162bb0c6d70c221d3ab5ac2292d6a1d0abafc50709895d7629c8714aeb74bcc41857598e0a5c02afcc5c70761435e09995f921ad497e258925f0bae1c04ba5c6112e961b02babd2c30b6e0ec2baac6032ab55d4e21b95e2a5c30184970845e869b0d341a493f8aea3183caad4c638bf217dc631574f8a0e130aba6c6612e855d2e36b874eae9304cc86b574786860aa2ba2c36725915d0e23c8698ae8318443a94d878c223db26b7cd6f1b0d5cfe29584b12e7b163421b854b09ae21564258854ae7709bc33e53db8e524f6ab9cc6112c214f6e9ed8606a56b4ad4398573582ca0e9aa94c52b24bd546600f803508bd361e6c385f90be235926c3cd670bea361a37cd5290ff20dd437f86f92a315cc6b9a9730ae6f359c3668d92ae6b1aa43558b8eae5b5cb4b8d57338b1e164c2cb8b10ae63350435a8bae995f1ca43938caeae5f183c01080b708b25882b96c5910b2a355ab95ccbb0b1a329ab94c3670e520e12b93c5f70be63692b8fd71f1a1d5c964c4867aae470d2c1f857218d563172939d27318c232142c68c76a4e75c84939859918a95c8662c859318e15c7e2cc8d00ae3b32b42c98ca09a3317dc2f98d18ae372cc458c858d164923e614c88f8a94717dca5154ff8be653fab8cc5f11b195c5e28385090e9d5c5606680d7049e533ab89c09f013a07dab88c3ef22e14b2638f92c8ae1f0f3c3a9570d8e761ce46d75529917a54a2b10d62109d95c2e19982e0ae13230c431925eae0f10742615705ae0a1b343678c10ae0b30d436a8d84ae07091c207570184ea0dd2b74c52f2dd15bfe1a1869cadfb098414250a1814a4282b7dc2752d2d59d63949674ad8b1cecb6256f9913a5bde40e83f6adeb198433e4d8b8bee17c46c556f385ea0deab78c27b0ce9580e20e84c6a8d351a437986ff2c055bbe36888c8addb16a496156eb84f609e45a356e98b52158ab73c3350de15b9632e8dbeadc75b8c2fa85f11af15b8e6d285f91ae530be13d8c2eadc319a438a56df84f609e45a7418b80f6062aa34c71928d15b7638c9518adb34b0444383792db219d25b0c6b116c151a6b3a88a90df251a2b6bd6d70ac95b6e13a8bbcadb310bc0978568adaf16ac59a4c2f8e3e30bab6ac6cd0d9635a2b69c4fd0989304e60985f118295a6e1a3969aada321d441b56cf82661532b66cc890d562d6a6d1c5f30bee368ab65c6d1087a578ab64c06108c55b1e3939674ad8b14acaf14a8786ce22ac5434c798be617dc63c4d6f8be617ec2fb8d6ead871c4434c56c184ea2eb2886c1032219154eafc8552ad7f223c41b56bd8bf622bab5dc58b25851d8e1b3872b0ec5544633f867b08b25442b5cc22912ed5ad6411938cad67195cb58c26f0cf55aa62db92c2ad4f1c4433c55e38e3a578ab50c27b2cb7596c92d569d82ca160ab4dc22707ed585e36b96169117136c44586748b87170c961569984f65a5e1b38374ad2709bcb55568f8d965a3a84dc0350042426aaa7c3351afb042c1b14c2faa9e1d0a607cc2f0da61b446074c2f985e1b546be568f8d9e1b34605568d825e4d0a84dc42b083a426a9bcd37906f15a161a38312abf7163c9a1d5fb26855a0e36686cb1afd191643e8644acf713f426156798fee1fe442b87430dfa1542b3ac71f2a3154ee366953aaccb108c28284c2acb70d9cb3c56578e72196c3659616aca3198438a56438d6a1aa45e25637814614cc2b18565083a58b609f8036ac5316642ce8b12ac4314442644a538066132222bc60b08ae294ab0ec3c92ab554c62c59530ac1b1c6438d8c86abeb0a6451d4a038532280aaf9c7190e3e26e2af6c105011954860e09520abbf00cc0108148aa271b2ca8955c587763a02adfc23501d156e621584c8ab6f1cf4774c71f1dd15656284833f2b2956be26495a58856107433c55a184d6097433d55998dae57b2acac2e7006a1322ac9c58f0b263552ac3c70f0b0155fe22795e0a6871cc445a87f110a24d0aabdc7050a9955c628496250991553608d8588aa8f55342a8553b8cba4fbaa93c16f0b11541e29d8714a9ff14ac4bc92c70a9553e629d816b0b1153a629d812ca9bf018414554d7a2ea5336ab583f690f3218c43c54ab80420a2aa51c58f0aa5524601380df05cd521e1ad831aa8eb54849669286a15342a492d5469a5820ddaa2fc7190e3a31daa16c21101d150863548db0a653019c99453ef8e7254ea4c6c29913194f962c6858f1ab94f8e2c595a2a74310ec52653898aa64e1eafb837aa6e7) (ReplayFast.packedGroup 6 0x5fcac4ec3a92c8d6256c4a881c933b17fc4ce5741879e5d02c4dc0f50101244633e8910b1331de403f58978bee57ea9ecd3d911756256402989293f31cf439c89f8b1270da41e1589186da0e12c47c60d2571623612181b6b11301cc03785373111622e2d3965cb11318ac2c4558380e201bc38883a2953b560c0404a2d8b66568a4a3c947153a0a643998a2cb10f0db41e88384928f23c44a3588586ba1bc2c41c07300e201bc34e8711074d62062aa867cb0ff4d6403f587d88a25782c3dd5cb05cd5f2e34b97eea2cb081c8b24a6582e6299287cc0b921f15ede36597b6af031b2cbc04ddd84463772022c0f1008950e60779438aacf17f4ab356f78c065f2aaaec5ff2ab9583638f960c86131c7c18447378e721cda256c09b09595bce39d85cca83f05dca0f536f86624dba257c09b095d4c960339324aa87019caa154cd8092121c20a86730a92111299cc68f26720bba97fc7c90ef201f4002829e8e7f025c97f435b8a36130a17bc2f706b50be6a66937085ef1cfc17b82f92ded0d6e44e88a9103a4b04b7983f686ab0d6c1aa80e8b0f317d44544a9b8c0a2a6ac3bc74f068a1d4ac3ac051011561ce02f845eb0e304249b44aa58dd62a92c37c4bb0bc956ae19c95aab0db0f941f180e8b0d716d40dd5593ab26350c2cc8d92b0d3427c7e6817521fd521e0589486b0cf0154047586580b6017c0f75863813a028c2765105813e028c2f54fe5a20a3f947ee586182d61614c0e8582b0bf5fd4a83585d81f202eac2dc663089619e2c2cc5f30bf62922bf3d7e70cfd5b162f996c4921f243c2cc859d11f5243e487859f145d615e3d78774b0ab0f2c12594ecb0a714ac2a8571f89fa149ab8ed71d2e3d6146beb93bc8a6b14c429a92deb09f1834b8981432e29613633282810cf5612e04f81eeb09308540f7584786320c6c1ab82e6b08b4dcc14c858f1459610e2ce8d66b0330b4417d573d8c3a559c0ea8654aacf187446e507ba0f63de4ab38f38ac270b44c0196130d854ee62d883baa3db09d4c0c51898592520a860d0c11b2a17e46b650c18bee17ec6bc5031a062464417691868dfb17dcb9e84d70dfa4ee2829d1ed240a0bb4829504781464302819d03323ca412c1789192a06740cc17582f5208d40ce81982ed23112fce5f885f717e5610606680d906c560fe26186632aa160f620c86bf0d1e210ac1dc1cd2a115f2e0e697cab0730ccc17158378a6e1c5284dd09b098560be073982eb06b0b441e052e1abc24b84b555833ae62163c2c998319aa61aac5c9530181c64c02a53c10b294d60be06a8362b05b426c264582b84ba0b92bb5c71104be5daac14c219304f048c0b754a581a65292bb2c21b25bd542e0689764a3af00c4a854feba3ae3fac15c9212b00b018433c50c1883a00da83fd07f19a2164c670507f8b1e60127adcf5b20fe3d0c0bc90749f070d7418d4f5b9f063d6c0bf90c09f0705cc0ba8f82b04b0d741899311081d5ffebff8bd8b0471afc16c582188521302c07c0592aa95c76b8e8599301d1dae3b58374a8bf1c7ca2f581f84ea460289bc16525b20e841a082aaa24344dc1f79120b03b142c23e581b839207cc109812cb0335c8cab59286b02f0ef45614fe589063f9294fc6030a7e073494f974f0bd54a7e3018a970bce130c0e6929eb02b198c33c58138396179ac08c299056624dac07cc9d1942163c653580dae561602bfbd7f70de1602e0f681e9037d6026bfa8714ac9f1afc42142b385663e34b279178b00f0da48f358058b323332c01c275250d60061118586a33748148cd82eb23d95ffe62282d119192fe65fe858f17f15fd61b797f4a84f016ca1357fd871e1c52bfdcc051856163460e57f98ae21c527dbc537152d0ace1598fb6afef140c29357f586e200dabf9c5010a4d5fc614c8936afdf0d0c15557edafda2c342ce8d3cafdb165c2c78b10afd71c74bb3c5f7250e1b3494d56ad80d25ab2b96c6f70a955c6eb96971b2ece3652bf4c5f90c795f9e22f86630cf55cfe366973e85670afc1598f9cab43568417357e5a9f6161abf1c53b06e21c52bf0cb592fbf1aa45a857dd82c206dab95d5410b914c1e38f9306ae3f5cac6594d059a0a342468b858d1a453416b8f85930b1e3412bedd20507de458a7dbd1b52c9e3eda419c06b10655f6602f8148824305b42c4411f823e048438a55f98e6a57e496157d781aa039412755bf848256fabead7c9236a0af47db57d3a5be07ba54bc6030bc910b629c842c928f251c3558a96afa324ccbe7c6ab14255f36304874aaf9714fc2f357c985760b147ce57c781620c5abe2c3cd01620d6c18b57c3803200a4036807308ca12a2be0d7c10b26165c56c57c197f2167c56d544f8e52513abdfc58529721602bdec29912d15eee59585f516395ee6619827b19155ede32d86c0af6b5e4c96e57ab887a5eaabd9c6272c215ec62d8824522795ebe00d81492e255eb6304955aaf5710ec69c57a9887a10ec69757a78c1a1592bd2c59d16415e7e1b3979f2ce95e8e0978564a6f309ec9bc8a4caf434afc208579f8b165e7c2b249cb8e36272ab84c7390bea5c22bcfc12f2591238e38a866711c55e562cb8accaf0b1b4cbc255318e365e525d4c5f71751513e13d86d30e36513c294827b0e520d9c1ba87f50ff2222445e86752a621cc2bcec42f2cc3598452657858e36))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c3a387210e2e2d745e4813315aa18945e686a50cb22e6c28f8dc71786145434180a50a3207e45d386d11092125424e8dcb1bd222bc46c88892de1212611387170e1616142c081970c22372496746838e4225643918bc912ba2d743a399410a322e9c36884dd1092221c33a826f04f62d3c3aa86f1067e0c4a312c7210b1629a45ae813315aa25644ae812f07122e6c2c68bc3048a1c1a1c4c12f0e8a1c243a3870b08f216142c086990d3a058c34142418b1629a41c486a70d621acc120862529da365e38484790d321c2c2c0850f0b0a088437485231b2d53b63908cc1967204cc645462594d21a9c35886b3048204bc39187210e4a145429185192f86189455c8dc701d233049f4c6f1066e1d426e3c70b02c608d4b7f858499831c8455c8aa48c4b1c2438584790b0a1a6434e816502c61892120c12f0e121c8451d8c61147a35840998b190e0e08d41208cc10d321bc434d847b27a9330637498708e0f1d143a3872103f23efc0df81b702ca058c1d980ff0e0e11ec95f80e911071ba437847078e121c2c2c086990d3a1404312c6e911dd0e262c58a69025e1c8c3a387210e4a0e2423f85950b2616342498b351b6a0914a768fbf0a3611746f443898b1629a42a38543025e1d1439187090e8e1c843858625190e2aac6ae8aaf02662cd444185850b02052c110816507121a6434e86838a1e0d0c6cb80ff2b7e07e21c4c7210e46321c66083670e2e36fcc9d82970e563a9c6e383890d061c1a441c7210e46162c38584791b7e220cb4e993b19820a5c93f8ea491071c84391851f1b6a18442bf96ff044e090c693849d092a19046f48883058a4fa2b7fc49d036d18962c58a69025e1d1439187470b1e1aac2cb86252dfe15fcc9f8b131aa209140fc8fbf036d64fe355993eadff162cb7f993f88f264fab7fc7450e462c4c6a882450ca918962c5812f0e8a1c8c38487470e1616142c0806f04425bfc5898d511ab2059431286990d3a09140fc86e901fe23bab7fc70b0b1616042c282210e12148c2808d972dfe64fe39187210e4a147cc684d9780de04bc3a287472e2603a2534c7230e121c84392870b328e65145368d9b14d21aac35a8d971a7e64fcca159458e121c84392870b0d4e1ac43598d9d14f229f4ca28d44b28f1c8c38487210e4a1c2c49f8bad12822ecc35786a3171e2ebcca2c4793287161434c85810442143c37499418a4603a2c9fc7230e4a34fc23c8d96b27b16242c185a72c610f1e1b482d1078d6476c8e86f0b2774b847b086f0b2735c5cad284c2ad0b0f4492b83f105925a12c9bc73d24e94b2e39283cd259510a621485dd09915bfeb7f8698a8e3007ca3859358e6a64c6c9899338ae61a7ac98c341072258aac97c6e52e85158e30584550ac5617ec2f8036ab57143cad5592d8c6a1d4ac95c5373041624614b98909eaf0194033806b1ead64a619a9927872a15c4b15592584b654121a7d8eb057e0d3ac91c52f324305942c2591f8e4a17fc3a5591d8e9e526c3a8591b808603bc05386d5227d64663a48316b0bb013cc2e552f8a5e54ba9edc58f27b5645e38e871f15dd645627180572aa9644e050833f30e1485e90b868b2379644619682a0b21f09441704fb989f23ee2b37c041082e133cb37990d81da0202c85c33f05cd621e3958297310d1dc692b83d10ee16426c8482c1056e46d2c84d18b057645e2c83d86d0ea547660848654a3a3641c8e8868723b1641e345868924916416010808cb20740047fb900309f2094c20a8481267164065e48b5d04f62d3ac7fc27504ee321ac7ec0532df923be47780e8b1d700fcc7558fb858a0212c7cc03f00fd5916b22818502f243fac7bc2b925fd63d696d82aab1e7045c0e258f1879607d29d8d5cb05c10d3e9d8834eb1df4d6c03e58ed8702055ac75c2bf00f9639ec738778b1d30cb444058e790be1682c72c03b00fd638e27e9706b1bf0074c6f43c386da0f0ac70c061006e112c60550238132025c81158df80661182c6ec1731ff9636e18f8352a9bb0414a6e58d980a619e414557ad879a5eb2c6bc1010426093ac6ac26306760aa2c69c051029163466d88d970b1e36fac67c10b319b127404658cb8d1258e43e688910d6d6326a87846d318f003c00a828eb18b1074ba756d18d0e11ccb6886dca6cf4b7456f52e186860aba606c5ff1e552d0e07a965f01012a1e38f8a8688a7114c5a14c0b80c20a32229d2e118221aac35886b5181a302c5fb84790cc2578422996aaa5c32d0cb76873325c1114e22993670d394b865fb86ad0d6630349708c0ab1871c3c2f385eb08565d3a874c50709812b6e8748add0b1e2b6ac60cc1d1856164457150e98b3a165c60a46158c2a07143d7886ea03b43a4178901cb17f0f241ae840eb17b018482358bb8c563edac5cd2c30b162274481881d0c225c3c1f958b785920bc481855338e3654ca7aac3211ea95a0eb418dc10da23612c5ad4fb09fe1602996c211013e042499653c3882e013400b48ad80ca4f0a181d59506061c2c3a285e686070cfc284959505ce0b8c01a8303115a130ac59c03d022203cc0e2985700fd62c61068432b15f13dcb1d58ad820a01b4111936ab157028419d80e8b15313c420c846ab14f04440fe81c4a97b123c26794bcb14b18ec101916ca6db00f49b658a387f61d2ac50c20d02b1627e25381050c92) (q (ReplayFast.packedGroup 6 0x46ac8f191e1207e477c155848b09e2106407683d507a61a0499e48719402257455f82c3013a006c050802d2bba0f34be68aa10e7226f4c27871f250e29f43fc85f70e861b349388a5c8fbf0f349bd47cf92ba2afc0c382c5057a0f3c50087cf079a027400d80a1005a577450e92cb2f9a49c453e90c114ba1c7436699368f9f036406680a106c6260416891ab07224772163c9810d9e60643ef92c1250e26f2148d33b3151061e06c802d030e21c414882c705563e2c4ae8f1b0f9e642404e801b014200b4a1182849e37061c43882911f162ae44ae86ad147a280455f8985005a0364155872301423c6c28c82d114ba260436691831e993e2e06b96690e6a4b0c1d6934f11470274015801b005a027c0f78f65114605242af867e9f0f27ac1688a8a858f21c40c3872301b2035c06682c72cd21cd41b183ad118a3d961e694ce858f0b1c5004f638dde4722163c95d05220b1c0c380cd01b20d8c55c86ad147a2afc39c87230a3229743668f4d937a1c7c04e80a1079a5f34c27831921823c7e137904c8f9f033404e801b013e4a3ca3081ee858f0a4455c8abf005a03641558871019a006c0509183140226041688f1b261a0ea44c0895d003602840168285303e26f2148c187003600b4b558285030e5aac13788710cc21a7478f834705223d344ae89bd058e1f3c3f8928714013d36b55830b23061c8c06c80d71e4f1cd41d688c5299d3c7e04e80a12d56508caf54871830e21c406d80d901ae008c06688ef2c913c6e7d9868b1f3121c64e88871013a027c9618735154f0ec40d581b103dd270e93e98d890e30ecc06c80d707d600b415889d9143a280455c83d1242d21beb45904e8c87027405084b59e3e12d478d82eb1e4112d617682f11f15118698b81c4830f061c25a8461155e65b455c80db01b2035c01180cd11de190a408cff50ce6400225ac4b5030d1ede1689180896b118455784b512ba1a9c96e8ab8896b1184cb78ab9019a006c04686e50d3e1a641ce84a72d491186066801b25861cd40d9930c830f118479381870f6e65bc343868b06fa036404e801b014200b404f873505560a2c7c38f991eca3c747d5825505e212d47cf916510220b5a25ac3930e9a3d3425a8fa88f6f036400d80a1005a027c5538ab913ee59a450a82ab12a60a2c4d98279250e3d8c7c48f870fe20ef415d947888c33c9c0c380d9005a0ac405180a108c21edc7d28faf1f561a1c55a47b78d162ae4961868b014600bc00d80a10e6616a451c846309063ec47ed8fe1064e13c420c86bf2da11186230868b154e2ae4399886e88c3036401682b108c22ae43db92c290df28e435989528f6f00bc00d87330b5228e423184831f41118606c802d056211841798f4c88c3036401682b1096a3ea43a680a11f32027c7b28f9f077a081408b80a31f4a11843db847f3152560441847b7805e006c3db86a5090e120c5578fa71f4216a423147b7947a270c9618f950b6e16a451788fb13225db4513446181463e9420c84f1013e3d94017801b038e1ec43db933b108a118225ac09f1eca08140518fa5083213c4017801b0b9e186c438886f267620f4230c46b096a11fc24184cb08c23e827d7cf990d7e3eaa7d6c52f0b4a16127c8c6ef0d3d3c9e96e8f270e6a2afc05180a11f5e3f2c37286bf1fa13c9e37280d9005a4c6434f4f1f9e3e3e2417a8fac830f65a40c386e501423ecc0518fe31fd21afc55f41878e6a027400d80a1005a061cb34828b1f22525404e8f2701423ecc178984112460b047de41878d02061c06c802d05523e8c00d996701423ecc15b921f26964d1290fc0a11f66096404f8f6b013a3c9c06c80d705e20b5c90f5969b2d665bccb486a70d4a1ccc49c596981b2006c0169969129965be557996d8d4e2572cb5c95301b2006c016996985563e8c15b996785163e42cb2c03500660dcacb1c60d32c30f2cb4345558c1611542aa9536a92352449ef44bb8976187c2f258ef8c561d3a119d8ef04654e569ca88a6b2bf12acbdb595d8b06142c2c2595b8e8e028404e83170d895bae087815499032d54640827717ad51ee030947b08c55b6eb7596db184965660b281b6b2af0ce49df58e7b1ce01facaac4990b09654e39180530516097414387471f7e1e5c18b5951905e216aca7c70b0b0965369f598a8b297092c32a594984a60c8414f59478f0244faca2c77300f9650e2728464b283082c219593f8e8a08f43148654b07b2a94a0057a58c665322739ce731cf639a4733983d1ce95bfe6cb85470e1662d407456f18e421c9493987232ff609ec6cd93e51b69598e39187210e4a35449f28d3e93c71d143918725003600bc04e80cd01b6278c23196210a4d372602a94249b8f1c8c39294249b2f1c2c10b82130b052cbe3918b2f0a3e165c2c787070d462cb2597c7230e4a147c59186a32f4a363a591cd910b3a2c8a424caf704f62cd2383c58f0b2e2cba312c70b02c6160c10b81b68a8f1c2cb3143898b1609042a48a688483162c3918a690482151c2c9858f0b2e0e245628acf0d46365c5684389825e1c2c312858500de0e245c982450e0d0e2609787450e8e5c4c39183890a3e5e3c5de47078e8a1d1cb898723172a1a8c3838b968c4b1d1439187470c4a091432a81f90afe06dc341c49d1f7d18965c98bbd08f25e3a2a3c2410b1629a42a3812f0e8a) (ReplayFast.packedGroup 6 0x52439d895f0796261c4db921905a222bc44b8949135a25044cb84b1077647aa4a4c9b700461abc4ea89910a32265a489d25b258a495a477c2d127dd1d9635889268db71d944d188ef0be2146c4d342f985ee0be436d87650a32147c4fd48e78a36299a36dc2f905ee027404f88e7121e1b6c515490f8bea17c4510851b145d239e17c82f7004600ac00d86af030e052432188e7153627ea473c51b12822a542f88a8485f3252417b809d013e07bc7b2812f130a0be447388f506d24b2436982d51282244a17cc02305ee0be44c2809d013e07bc0978f650b3a167c4c5890f13da25cc28c8369140a4b224c5c9850a36147c16a8ee913bd0be617b809d013e07bc4a482f912820bdc011812f1eca262a17cc94905ee008c04e809f03de18347b298f1025e282c1a38a07122628444f882f904522a6c54a4a0b803600b4146812f004602740508a0b12ea40cca34855f30c60b52505c12f0046281e3578a070da651a2503c02312d614644c5c2d528d1252617b809d0056006c04f814903dd2506305845530c50bde968822700461c6406b80cd05ee093c8c183cb131625244fd89850d8a25044d388eb0b3a240c308960a929300ac4a4494185ee262c968894113f727ec52585f1149127ee2fa85f91501262e06b80cd05ee093c1e5918300560b544a4c60f2c0a5eba4a0c0d7019a0bdc1279183005a006c1428967130a0f2c96880230e3225047c789490d6241344f849498e3241344984941930a1c8cb55874b0c1a262c4a4894511c224c44a089db86d2435a4c5c0230e321aac13a904d13ed259e01189230d621aac4ba96ab12f5258e0118a4f0d6224f2477c9a30bea265a44cc09d0142525217bc2f70046147c43386b50d5e2532433c023146a1ac449c4453a10e008a17bc2f72306114c36246d9850a5aaa229c64b2c150bde28d86090e461d2c1e682d503c62614968822700461c64229881d05ee1b644338a0b13b6285c4b3898b09620b4482696b327dd219eb0383f28db30b540118719140e581ca0e44538a361824391874b079a0b540f1898525a2008c38c889d05ef295c16942d5940a3f0422942d3b0b2298c2fa8a42804700ac16a82d30db2008c548909105ee180c1e597ae8ecb027404f86db83de190e848802b0036052217bd09101ae0334015801b049e05240c3c09d3095008e16982d50db2280455085f10e76247c04e809f137a1c7c1b4802303de533c7b2812f0796260450e82292ef20bdc0c3402385a60b5436c8a01137a1c7c55085f10e76035c066824f0db6008c1a3918313021b3c45787e1303209d44ae402381ae033436c82d5049e460c16980d7019a1b6416a824f0796008c00d802d13021b147ba83e108164a3c4ae97cb050a0b1c32146db85a62afa36cc7f305a60b540118a7d0db21b6c011851901b600bcb08847c8db72afc55085f7005e00ac00d802d14ba1b343a786d70db658cc55c85b525a2197454884b10d82226442684d7085e10f455786790e1e4a44b4e82f28db7297455086db25a22a4236dc5f72e7e1d9236cc2d3157e0b545508a7d0bee05c4011861111de2ae4968857f0cba2a4429589fb154e297425886cd12c6174c34486d90db6219c425802f0146027c378927b24fe135c26c843d155e19fcae9912d1f4a4364076873e954f23bc011802f003600b401585192c6527ee1698023005e4b445488abf1572197400d802d005658cc30886d712c6146452e496389621b34b0a85d291df0b5401188ef0dca139e330869b0e46033496e95e12d5615cc378931b092a51dc2bf84e70f2e06f40dd896183c61d2a477c2d3157e0b5455080230dca2abc53e80a3005e006c050857308f228f4231858d0876490c8fb86bf2481228e168953285a70b54066801b01ae0b4cb54824f013a027c0f7802b258616a40a44871813a027c0d181f48f9f0bc4176908485ab5ecc16a476588f228f22dcc71b2cad0f56154869a85ab008c017801b005a00ac28f9632830f0274050809f203e0ef481340938e7a1c7c04e80a1326e41341a3826f0629008e0c380d901ae008c39082d307aa1f3c0498f2726f5024e2dc83d505a6033406c836305860b1403280a3013a024c00d80a1005a027c14282d523164644892918f205a45fc1558395072213c420c848b01da1a04862918d08da081419487648f9f16e416182c507aa0b4c06c80cd00360284016809f0e6a1f3c1e68363050a0b54892917f07220ef48c647cf879a0b0c162806501b20334051809d0126006c050802d013e0d8c14282d5224a463c816917f23220e541c884f1083203b401d90c5231a27ec102811712c60ca416793048b730b4c1ea873512621cf406b80cd0056006c1d689270e3e0da43e7812f02920ddc84885b9309e1fe44a28949049e0f342f892c312461d0c45186d312991f3e06b80cd013a027c0f78f95049d0f56961873505a6027404f8aa685ab0364066801b005a0d8c14282c685a759a44e842c7857a0b141619176804728040119183030e257455f82c3058a0b1a011c95d157e061c15e806501b6036406b8023019a028c04e80930142027c50e83d511de276450082f307d60f448d7912b2072473486a91cb05aa0b4c076803b040a045c278896087ab28744ae8abf030e0b1415e806501b20334051809d0126028401687cf140221c41b1898105a2))) (q (ReplayFast.packedGroup 6 0xecc6f24241a61a258a11ec72100fe02040b882c32b8902ae1ae80ab047a090423f87090e1a1d1c377869907aa3bec243848b1dfe37a422994dd1f7e06744a283a287ab1c2411e86ef0d320d74055824108fe1c8c3a387210e4a0d7c7e7845d24fa1444274851b07aa0eec4a2894d01424f7c0b0847f0e1a1c84392870b074e526cb95994e929b1c8c3a387250632254cb644945abb6574c18c43d59dc6122c6f242418e420ecc7718ee1091649f46f2423d815611fc384872106ae0d74377823d07663b846e3927f003e0f5211ec023048201cc0558945047a37a24a2c357004622e424981fb06fa02ac23f835d02da25244a6894502ad02ae24880aa92bf13ec98f40ab8e420d7424180ab07663b8c1208de481571234241847f0e121c343a380ab1bd63c1ca6e86ef0eca654c7df819d0d320e8caed831881570df4011835706ba090437788b912be258c0b080aa92c71c841dd8de492bf37cc3918721060a0c346f08ddb0ce6255c6f686bf178e1ad46e0495789c659924a9c035004257724a6ce470ae61bbc3a749498e4205c44a483bb1c792526390872502e205e41dd8e6d1dce194c2e44945a5421de43d288750f3e1f0423f82e9092625244a28305061a24c475d8e891dfe00fc12a82c30dde15cc03e827f1e063c0407986a526de39c410a8ef092931e7c3c080ed272d251606b80731c1208f6bda927e815705c40fd8241047a055c05584911b9908f62488dd08157011c217824108fe1c8c390872506be0ba43cf8781127a02ac21b84391b361ad4ae740ab8156229c0778dd7047a51da49ec79f0f02039406b80730e8a0d5c17484cb09da02ac453842301de375ca7d82112b79090623f87090e8e0d7c1ab82e932a63efc046809100a20c6400d802100aa24f47048e270dde22e4a6881630d36090472098d51dfe0df40d794f71ce124f6174835708fe0d7c3a38fbf32a60c64246808d0042006c02880911f7e1c2437788b929a2058c34d98d506fa24d47078e2b1b2e391ca7b8e76926b023404880511f7e1d143a381af03f124c602d8dc6925b0cacac84927924e0af415b8f8c924f45e41618f9c9247248c79082bb1e39248e15e82c5206923be8a6965891cf5dac14344eb81fe13acbf948db91b6451c15e8f7091b70b0c15b8f7290cf04cc369968e8ecb06cca6e42c78eca0b1c50747e38a92120458647b78ce634fa3b2c2c105860adc7cd46d98d4e2d42273cc5926e23342229c1030366024217bc10305ab0154046428daaa21172049c463006a302a011c453004627dc049828d05d20b4e00d802d0db1008e273809305d20a34229801b005a008c36c8a148047033406c84e701260ba41b1802305ee0a3422982d50e32219c35a834b05a61d9439d80a301421b3c168874323c61f8c25898192d261eda049c2f7051a114c049886785fa254a049c2f7051a114c04982fd13ed024e01186b508a60a3417b80930eca1b3417e87b79472146452a476585fa2ad2049c28d05ee0b5401186b505a6114c39d871901262ad4b558f1f136d024e2738453051a0bdc17e809314290bf6bd982fc8127008c17b82d50d6a0b4c229873b0e32036405180a1005a027c155897b147214644d98a55209a024c25882b723660ef489646438d9a5c22273c2f723060a3436283a908a6006c050802d050a5aac4b38953156a26cc4fb82750f6d114e17b80230d56114c8c1892312ae0b5435489390a3224f425886cd0cba0b4c38c88ef1261114e01186ab12ae0b5435489390a3224f425886cd0cba0bdc169802d01b21a04155873b02e21c6406680a3013a230c44986c10dae1a248e8903d0de212741b18fa505d2236217ec6610dca5844273869885f3125433c428d80460bf4358845312461d9417b82d500460bf435782d308a6190c358873b0036028401682f904f60a3449a895710ce1edc4984867875230bc496476580460bf4358892700460bf435880a112ae033406c845307da0d8c016801b0512248c357886705aa028c04e827b206212c428c896285a7172c04e809f0be617c448782d30a32050c4fd824503dd0b4e47382d28c871b2c369897c88a7006c016828b11310bf617b801b014200b41458aa905fa460c4ba8f8f13e21b1416883a923010bf650889f1135a253400d802d05160bf48f6889912e90bf6af7845285ab028c04f921b05aa2524097802313460bf4137837b0fee215c32193cf2bc22a2435589448c87298c097802f085e528c540851b0a3e61ca17ec9a305aa04bc4af837b0046190c3f793510fea225c3f0895f1346027c3b2889912de236c01180a301425aac33d8a8b1f0e2a2432b86cf13d6448c8a482fd05f6461c35586c32906081c46880ef066254343f2495f93460b544a4889912de298c097802304f6257c54287f72d5619fc42b8a89085e528c3548a810a3e28aa4afc9a305aa04bc9b889ea92930b540a182f68ecb0b5417b812f0046028c04f824503ca050c4e389a31502282453186db8bee4d0a16ad2d100460b5428c8a2b0d6a251216ac2f70fe60b4c524818713460bdc0118719048a282416a889904de1be43668a8a85ab008c50482d30e3225bc16a95310df22a1413796ab130a5b1c5444643950a1ac44a242f980461d944d642f785ee027404f81ef0c860be436d80230e5a1c64051802b003602844d18f65299e) (q (ReplayFast.packedGroup 6 0x1d14385835f06ae10fc37786711c1a13f4b3d84c90a32252410882170bcd252638488b927aa1a6413846718dde384c18087091c021c8c9e783570d7e19c445c8e0b0d321a1cae98ab104e214543124671842a1d4221fc35d009a11d42a288a705d203b4338843e914f1c8439281710776566c4c2818302ea3b9c4d98e3c8ce308f42a2830112a61c8c9e7806506ae0d7426586711c02382437780990082384cb3d832b1c1a105c421817100fe1dcc41788812aee07ec45c8e0a90871c841dd8e048ce3132c11e85450602254c390835d05d259ec33884cf118205c41dd8ee08ce319c439083bb1dc9151611e835d05d237f405585448ce305c4460446180b61c8c3928670847b118418683051cfe11d41ab86ef047a02ac74a832b114e3a2c27c8842914f0c341828e7f013a1d1438588a688c30c341828e7f013a11d43a2870b06ae0d7405f80c10dde02ac74a84611086229e03984ff1172255ca7d907704223a342f28e931d0a4edc72748439d121bbc74a8e8b082a55dc34393c9106d118604e87230e4a016c274845d08ca078425084950a2a00a470d8e8f2b7e060c230447586ae0d7423a80f301da39949c08dfa8a8b15144604671883a650a2a2c72102e2571223ac0650e120d5c1ae82e90dde02ac11e84751cca39c473d9381060201046fd89531cd20cac2a28e770ce2146424d967b0d3239d4ae984cf1ce519c602087210e4a2524265851b114e17243c1817130fd15163778e7b065637ec7388dc501561c84392871706ba0d1c2c588431292146c682966314d219c42a296f8929359ec73a84cf0d7e34da421c6ef1cf61c8c39282e90a321454b3d97c30c4a39d40fd84f5099e4c8223ac23d01561bbc384835706ba0ba44cb86810d361a6403884ff0c4a210c28c8475093625247448eff270206144608e08929307ec032804112920c141868e7f1d2a3a3c1958957030a3a34b4f807e929301d4390894904b64b9ca79805d2cf65f741dd89851dce3b94702817f13ab0104a5e494985d23a3c6fe81851181210e0fd82e910864e0412d92e729e60df40b6803900ba252403f87730f3a055c4ea8e40929306144a449d5a75a1dcc3ba879d0f02055c70a94391bf1210e0fd8e89108663541be816d1c6205e40ab92f72759210e74a87230e8e1c9418c8e7f0656255c74684170d7e356c6a1843d1085265e05586ef00ca1c8c3908357132e01c4ae982ab2bb63a5401a82511cfe2754a688e8b0d0e27aa4eac6ef1d2a0cac04c82e90a321454b3d86251d1a07ec35f84f526c5265e11e80ab0dde0d5c1ae899727020c044a989ed13aa009c00c94f293db5344138c7230e4209c44f5cd61172e1ac46ac49d58dde02ac11e899706020d741ab938112a6147c28c8515098618940fd872113d63c0c7568e131e1e0af4b3784cf13aa1a8c5d349eb93d6275415e8ea51bfe3a64754832b082e133cb2749eb80ca09c4344849b1d5637fc74c8ea9030a6394195969e93ab1c9438b8baf16b22f2c5df8ba516f21ce4bb349978e461c9474a8e7d1d121a2415e8bc5172e2ebc28c843d174908f605586ef0e461c243928357047a117424a8699132e0aaca6f8e951d1639f419782bd1f71265e3918725003e4ff23c4c32f057a1e22312c7230e8e0d7c3aa93df013a50fa230c7090d321c841dd8eed1dce3b8c5978687167108f6055835d05d2132c28c84e9129a0c046fe803b114e1e0c9ac823c809b1c841ae8625009a04ec1dd404d8c4a013423080f301da39b40f08e0488c3009401584610eaa13bc312811b1c7a047472e8205012e01343918f5f1d02043401887450e8e0d7c1ab835d13aa39b40bc899703ea0c1475a83eb0dd60df4776832b2649275609d8517049d118602687231ebe3a0401f8625023638f4012802b00621c341ab82e901ca11840bc8e6d20ee07841d08edf1c0a0aa407680a71d421e0c15a838126ba2a4a230c0e50c4a046c71e811d1cba08143918f5f1d020134032810d00660074012802b00621d143858357132e088c83b8eeb0bce397404b87450e461d1c39281f5060a02e475a8465098209547708ee52786173c23049979c7a1c341d08edf05523a8415a825322b91896026835d0e42265c1dd89850e463d7c7408625135b3b9c1ae8721077602ac16189ad02ea05fc71e8e6d1367084c9a749ad8e462b3c562867309423b824cbc9970e1a1c2c3a387453035265e1ab802500561c2c45c93bf02be16224c5c37d018a02f410594c71dea0e4475549878e424a4a312c04d00ea0094015870b06ba162c1c489850c4a057ccae8754930b1c841dd8e2282b70e24711404d86be0074026835d04820d5c0ad497d843604b24bdc3891c3925d62da808c82b70074046802500561c2c24e8515094e03a40ad858484e309c4344868b1e1509c675686871d4d01361ae835f003a09040b887231ebe043401883571bb60f541be815d1ba21bbc6f989751bae07fc0a887a525e2013413882ab1bbe1a2415b963884e31c24ba1404d821a0d741af801d04820f540ae8dd102e20df41ab80ab12ea375c0ff815125421bbc03387231ebe376c019802b0e121c8439284631bd201343398c5b1aba34fc5ca8a3304e21aac00b93c31ab210d46f686991a6622e4271893d927a37324bac6ef004a00aca7d874e92df06c40d189679bde0e246e743d58e42) (ReplayFast.packedGroup 6 0x1c8c3a3872106ba0eec1d98395072205c40558dd1036e379cc928ddb034a4b744a241a585d20c146f081d904aa06c46e940ab86ba1c841d983bb018a1c243a38357296e069471586ef24fa02ac713802305b2251434c82a5093a22e4c6c993f1c3619ccb3142d986ba1c841d983950e16013cc678584834b52dc390835d018a0ecc1c8839505d20e2472381a51dea019c08788bf060a0c347df879f1d7e3a3c9a4809904aa0ca416c80490eba104c37785192cf63c4c35f8f0c84ff1c8c9fd40c5816a0d740628ddf04fe3aac75094b712f509fe1388ea0818b031413f82b586ba02d44b1816507a909fe062835f06ba02240d182350336388c062835d06be02240d182350336070a11ec06f0e8a195428b82210c4908d639083bb130a070e1c48ee68347089c3a28747033a4ac40fc40c5809a1c941ae82e9018a070c0d1823504e238f4a7b823d0352634a138c72103660eea11ec9850366388a11ac843036638120d1c1a3329d070e0d180b506ba258c6e88deb02e207fc0ab87a710721bbc055907d1be5068e06280b50e8a1c343a3872106ba0ba40d183bb07660e9c0e18dd11b9a53dc6e78871035601cc385949b2d39070e384835f0dde13fc24e869b011a008423e41a59c1e391ca7b8e2a834702d4386835f06ba0ba41d183d51c0a38f4a7b8e2300a26332062c0b50e1a0d7406281a307461a0c1ea41a38e1a0c34182809d016a1c841ab835d07760ecc0b883a7034622e410d86831ba237846e982b7285d068e6ed8fbf093e52dc08cce8f0712386a062c6ef01560c3418280b506ba03147df84a7329d031606287090d3a1c846ed8dd11bc237cc6f58253056e07fc04c84f90d1e09c4c658b87179a0a3c28f822b2f1d0316193832f1d8502d605a80f302320d7439083b303460e4c1c8837d077605c40d28305047a02acc7c87730f3a4c3c0e194c7018a0ad497781571c6d070e71a88bf274a38740ec8e52816b04641ae87210766068c1c880b506fa0eec0b881a5060a08f401f8e691cce0ad4977930f0ee619c20d1c0b506ba1c8408c83b306fa0eec0b8823d007e068c0cf81ab038639bc70c8e2f0416043c0a892a10ef202ac16180828387070c08c872106ba0eec0d1819f046a38fc194820101e608f412a80990e1a0ecc1d3807102e2069401f82e9015663e416187730eea22b49b087c109de0b5c13f86251c5a19cc10e8e411c9211842798e44846b03cc11e835d0e4204641d983bb06fa05c40ff80ab2c8263e20e1c35d0e4204641d983bb0346067c0d580b506fa05c40d28305047a00fc71b8e1f1cd222fc07987b2834702d41ae872102320ecc1be83bb02e20694182823d007e01d40d181c3036e076411a82c30a8908d60d280750e420d7408c83bb016a08f418283b30346070c0db81d906fa05c41748255114e03cc11a48a79cde38bc0d88e4c846b069403a872106ba04641dd80b5047a0c141d981a3038606dc0ec837d02e200fc11a8e3f1cbe0b0ca024235847a09540d280750e420d7408c83bb016a06dc0ec83b306fa05c417482351c8e398c0d8c1b1257908d611e8255034a01d4390835d02320eec05a81b703b205c401f82e9114e38b416b87d526b208d2453c201047a0d74390811907660df41dd8171007e56cc3d9d2a10ef208d6055807e83870df40b88191072a386470f8e251c3a03cc19494c6834702d41ae872102320ecc1dd8075025e656205ac1190e420d741dd819703460ecc1be8171034a0c1411e80b51c3e38540e98e17257a3fb43d283bd25e238941c894d91c3906c63cf934905ad02d608c872106ba0eec0cb81b107660df40b881a5060a08f401f806507123afc723809904aa043c4c581510f3e1d7420987230e4a02d405c84651dfe105420b8f072cca3c3208cc1a5060a08f41af835706ba04640f08235130a3ad43d98e3d0386093c0e982151cba3b7c1de959c8f6702749ff85172fad08d60b881a502320784182809d047a0d7c1ab835d05d23ad412a8e2303a608d472e838902223b9c0cc88a71dbe0b5c3d9949c914f38f472e8eb50e1a0fac1be83a3257a01c49ea87a5154a13bca6488751dda141c4968ee48387147c39187250a361174aec8ee08233069411e804d0e4a0d7408c9773130a0e244d64119847a0b0c0b88e6d01e608f40d283051d6a095401f834705d201f43b9877526c250243e0827f04fa229c4a4812f03b2397416b81fd269a0fc440e87f126e20ddc08c81c2929301d40df89490ce63b824a4c7230e4a128422e48a78ce613a477046718156020a2a2ce551c6e39a40799404863307fc0ab41a5815608f401f835d05d206940b8884301da0b0c9d7990c834b02ac1ae82e9034a230442141a581561d1c11e826f06320d7c1ab835d05d215140d2803f0e8a1d1c39081f5118237ec37780f300fe0b0c3b9879d0ce2381c1008e05076606ac0c8837d1c1e56cc6fc46719c260284384821b11721d3c34c8e0b28061a1c4a741a581420694b7f454581561d1c11e826f06321d14174854503f202841af835703625bfa2a2c8c11c0911d60308464887f1424261423d847a151418089530e461c9421f894d00c21464232443f8e4615149e7823d08ea0d5c055843f0ce21bbc70984fb09f238448e794fa8ce302ac1ae804d08ea151445382e9118110fe11e85450602254c39193cf08ea)))) (q (q (ReplayFast.packedGroup 6 0x38567fe8101035a12740484a2f893a641493d49ed9fee04044f6900b1c2a3fec51792ad01224c347fa847f00aa0adc70b4e15945e385480182bb02020244a26847f09323fd470bc811319527b67fb81010dde3fec70a900313da28bc048944d0932204433f8a4a9c2b28bc15d815b200e49f48008415090e1a2c190944d1fea094ca334e1388fe124423e841b200127b6286810100da0284aff833f1ffe03a49ff832d04223fbc7f8838126fa1e9497889ed04a60adc14e4e0d80461a2c3449003287a402a4f6c9ed1fe9381e1de81c68547082c03383811c0e4cfc991935d00220a8a703c00b001a4eaa700c68108fe11e4801806b277537fe18e8335066e3fdc7ff825907020a8c3d1937c9bfb402c27c84fb09ea400c80490050c564aaa6fdc1ff040237e67f7839d1ffd37ce6f981051e2937ce34b900301d600fc24582c301021dec08587ed1ff637b618f82eb06a1374e97b93a89b8f05c40bc816f1fdd371618f82eb28520d3a6cbc48b08e1341624980f50ee663ec0c28ceb82123fca617c47f01d60424082849b1fe63c54803818531f52f1ea5a8ffc95b73ff498d8ff48f830cbc0828adb178e400c27f827d0d1230ba13ec06d0f8a1f249a487c12542055c9ab83810006045cac28fff013e174410d958f1fea03a47fc833704fa3fea617d6390ba23fd2605c013002a4d5c3d1829e978f2b6c082832f0d1e13e459795c1114e11cc8029001082613f426f805522252cbe41a883725424bc49ab8b1f80220a7a56dc47f093a128c8019001082a13e44539339106a0044a1a4aa980da3fbc0ff802324fa400455a849d094e400c2c382bb114e3fec41a949b15512ad608285d1056e3fd2554d2a131da3ffa553c06d020603a2550c4890c92401a54ac20106462202549c09906524cfa544c1971ff929f619083271ff64f747fc4a69a83655f252ecffd072a3fba52bc575200d114e2298ffc94ab098c12d8315003e633a527c105003e6332525cff91fea3fec18a82eb05822d224bdc4f712f64022521d63b24fa400251cc215118928ce2048ffc945f06b47fe4a1d867e1424261803505cd285e1ca8ffc942b1a1c8008811090655dcb5f86b69423020c15e82c31fee283e7bb8ff49417067493c4a09b1aa281e1c88ffc940b106420b90032002126416a49fb81325a224fbcff913e355cc7f8489f820a227c23f85d093db4fdc7fe489f865e13e434782bb13d6227c37049eb8d1e13e499d935d08da005417749b383663ff24d6d001132f137cc71498b81ee080c171498780da04144c2c023293125ee2789005014662b24bac4df200125364a68ff9268a1f3440c86dd0d7e40144b7c5e125552536285822300da563c0808ff303fe2532171c6890576258c04c800d1ff2449c19e82e905c5258e1908069051e4bb4128825905d21f0c7fc47898d121e3c3c449578a0a01cc34482bb2b1e3fe412c9345224e4c3c17587731fea599426f900129e250dc78a49539fde15fc804478f800200343c7494d8afe3fba4a4cfef2b4e4f424a2c8d71ff924f60cd819f1e2a122480348d783f6235c7f99419032e048c7f882071ffe0ffc7a780d307d5235e0fe820304023fc48048fff0afe235a49ac2b71fea52b47fe48ad83363ff2453c68f082a13e4239427d84aa0bac13e938f10e354d4c494843879a02c40fc47b3ae4655acb804683af4a03a2062c739018919c6b8d97ed2e66167c2cc8b1e8c5b64b41f482d88c4b14bcc9e45458c7649a2230c3ef22b10f562b78714860b15e496d42d98d2e4b8213fd1631ef205f485d427182fa060c0c29066848318b40d0423d81e64d5211ac5b5077506c60d882f105d6404a0d8d00f05da43120d2cadb318106863019812818b1cec39e8cea816b03dc3f340ab806a099c33d8464809b0d7405a80ab009a258c6eb896f016a3794026c04d01561c841ae80c5077606b41388e19071239da062c0ab1cda0314773815b835e5372062c15b009b02ac026872506be5184c6981a11cd902ae05a804d0e4a0d7c1ae80ab06fa0f54062805131a6063c04681a90e164e0a0d1c4152aed03161ae872101560df41d98e2305d2031470280b507aa069471e81a30712261a0d2d4390f064cac53240c586ba1c84055837d0766388c05a83d506be013c1c4898712ea0902055c0ab018a02d4384874706ae1bbc0d285770d3225141578dd5072a37920d2c6ef0156031411381a50ea201c427f8625093602d41af835706ba06c400f82a9072224d424d803903f602d41af835d12c637440da81710b62055c02b805f127a51da0d8d8cf07aa0e446f241a58dde02ac0628071016a1c2438687470e160d7c1ab835d0d32574c4a295db05560abc04e801f04a209040d283a1293616220d2c1b3035637446f58f571bb637846e780490132043c45f879f0eba105420c8de908c237b2055c0c500e2089c02687090e1a1d1c1af835706ba02ac0d282350dde06c40dc8051011a09fcc67851911321a644a282ab055e076401a83a12cf6526c71e8e5d1dda3b8c7728eeb022e1a1c8b441b18dde0d74026823500e21c241ab823d05b206c428a849d0c4a1a640b082ae85b31bbc038870906ae0d744c381610046189445c85150d3255d211ac72531a608d215ac15b1dcd06c6390872502ca5c720d2c227016a0d744b182b5037902ae0628227016a) (q (ReplayFast.packedGroup 6 0x96c7fa803f00fa1dcc3ce822503f60aba70ad58526ad290e78a817901e605b40fd878d04ca290c0008003007e4c947fa8325065629567fd939d1ff1290e0bc816d04ca03cc0fd8a4300fa002caea4a43885201940b681fb01e60994a02931d1fe20cc410d8ffe938705c47f7826706fa0a9c7f9816d03f606e41c88fff1386293c0b0900b142a0cc47fd80f707de0d4ca5787e893870a9c0dc81711fde099c1be8ff306321e7c3d7858704ce0e44071821d2b0a270c13182e6938708747f88fff293a3fe2133c2a704ce08740f7426781c60aa4068801f261a293c0b18f6d011905b606880e304ce3fbc4e1816d14860aa400f88ad915a4c32521c26714b9270e1338fef01a2038c0b889c31e2a4c3400f8a170551270e1338fef01c63ff471f82a5872a3dda133c0e304ce0df41528f1502da10a40bc807b20163fcc71f8211042e096cae3958520125f2c3409003314213dc718426781a2038c154801f04b6099c0b8930d1c7e3c52133c0e30552007c068816d011a127407182a904b63fd413382c106090abe9ab821b2b09099e07182a904ce1a6415742a594860a9450a8ffb05823fd4029828b0cc2270a521c2a71fe6034407195c705560abc7fa801f06fa4c340b882c11ffa3fec0d983a906c6401c52a900306321e9c41c8a430dde13e4805416d9e2a07ec0718df71c8a0b0c16290091fea3ff47fd8f77072a0e441c6837d1fde3ffc1128ff30422570c7f8958506024af47fc879f0f4a0ef43d788172166071cb1390050b9655c4805416181c60aacbe5900305520df434081fb01a205b40b08e371e2a122c722900909ee285c7f78e1508e139161108223042e3fbc1128ff29c6f4c34a4080532dea2044567416181c60aa40b08fef06fa0aac34081fb02ae1e9c95088390ef226cc78a848b0106001c237416d81c60aacbe5900305520df434081fb200e121c0b681611fde055c3d392a110721de42378f45000e4004041927d1e2905b6be5900301c60aac803848705520df434080d11c8a05b48048221042e3fbc7f9822506324c343d3805510723d14800416daf96400c07182a909ee38dc0b68fee9c8b087cc00462d9e2a07ec12d8ff5007e38fc3168fff042a087c10d8ff31fde561407993f28c5b3c5412d8e3f04c63fe43168ff30422605c7f8462d84c63fe419483cf1e2a096c71f80991fea00fc03281fb01e64c743169009044208947f7462d89ee18b48014e3f85863fd271bc1fb01c60aac15497cb0d020df48018157090e38c63d3883908e13836c5786191ba721cc41a4477a00e569c0c282131fe510a623b8ff30426569c2148ffc88ef06147fe900708531e3436b80e308ee3fdc2148fef072a0aa415782670aee1a623c6c4f909f6400c2b9900888ef1a2415e832f03f611dc7f782131fe603cc3c4848b0aee400a23bc32f02f23fcc10b821520123ffc1c082a10f9a20649b7442982f23fcc10a82171c61099636b837d01a2038c15498d5055e096c7fc8ff501320cac214847704ca3c52214c37d01c60aa413382af0dae08945278698869f07ec19884f92a864ca404c800f1ff211cc34095da844b3c540798fff03f6038c06e80d71bee0894805834f08520b0c7fa8ffd04b63ddcae98e0d071a0df4340869320061c54245878d201208747f89585274a575c3d392a1200220e43bc8a6900fe14fc003846d09e25632214c34f044a402c78a80f31ffe07ec07280e300ca37dc6e9837d25ce3fd401f92e10552635403e86810d2e3fe49ac92db20062a4ca8084f7200a10a48044dd39e2a03cc0fd8e371fea00fc6e9807c9c6f08948058f1501e63ffc706900309161e3404290090ee608743ce93a51fe10d3e78a80f31ffe07ec0718ffb06460fbc16282df06fa516c99942df9e2a3ffc1f7832301e63ddc7fa834f05d20bac16f8ff8844b3c5407982251fe208747184e35b1aa02647fc4e318dae1d5a716c0f307de0b14a0683da9c1b038c34b95c68f1b03cc0fd848b09ee20cc198832320160c163778ffa844b38b40fd8f15012e0894801868709f2122c3b0878d0586096c7fa4225844e052c0e082251bee0c1408b8e2d01c63c543c684f5200a383421181fb01c603740118f151bee3ddc1be95d72002018493f90472fea1a54a83478d822e025c0fd80e30f1938b607280d101c6037478a80bf06560cc41928ff91ffe3fec13195ff043e086c7f98fef1fe205e49ce8e0d9fea00fc161940512bf0df4154495780ca0cbc344828f11020014ca2466980e6008c074958f063a0d0419b8ff91fee3fec12c8e0d053e03d43e6881929121afc4ab900488ef08541118ff312be4022132c26304b609941a08669005a007c6fb82a7261a0234716900307aa11dc24c94c50cfa20440dc8a552986292a716c66908d21a62712c51527a9387e18f8e1d82163fea504c0231c323ffc70e8a091ff1386619183311c31387618f832b1c333fec805810b0a064f5270bd8d51ff1285619a8a150555385641a92a102ad285603880232f6927b608393fe8f43400420a8a14854f1e8470a900313da008c036815b24fa400420a8ffd27ee4a3c00f801d1142385c15397ef142a402a153c2a72fc9385e7fe928f003e49f49fb8811035a27b4c6a910d055a5bd452547a19ffa1e8470a89ed004601b49fb8ff505823fec19a87652fc91e864f68a170f41) (ReplayFast.packedGroup 6 0x25143b04aa98212042c0828ff31ff63c540bc848b31f52956012802b020a4fc24e1c03105510c9e193831d00620aa41938a5520160cc44e14a558a06295253ed1691fdd2956193831d004a00ac01880d701d20b9c7fc83291ffe0aac6f98ada94871a4c38a43279fee0c9c7fc831d142b00c41734987865e402c06b850314f9235e10788d707263ffa4abc4f909ea400c80280a3117122467f981ff06fa03347fd80d702f23ff41c88fff1c3238b23e0c2b931351e8628680d70672008c553462d86724da223bc0f3030a01fa229c199269d10a64508ffc86330cacc114265863209921a7c7651ff90c66082850103f6400c1538ff300da035c011848701d20c647fd80f7069e261c1a1833f1ffe3fdc7fc83ef156a1a2c9a2935d0fd2636a1a7cffb020a400c805927d0ba23fd416087a0863301b4280810501ae008c074900327aa0ce47fb868b0d3e2ad45cb41fb83f60414c8241fb8a1660740fd83191fed0a3e06b831d064a0a3a18cc02300da035c082927d0ba262ac9ea96f51022292a147caa71ff509f61c08dd9322107ee1538ff30a1615fc7f781ff303a1a0403680d7020a07ec80589871ffe008c1c080e902ae0cfc3d28ff904cf4bc479741fb854e3fcc7f781ff15521f020b0c17b200d035e06b8ff701a2058478a82a71fe607ec7fd828f056e3ff47fa87650ba252b4803827d1fde20d49508266851f058478a82a71fe6114c803834f0f4e0a3c7f7826782f6035c7fb831904ce18b2147c1fb1ff6058478a8ffd0852035c7fb80d1043e52b40cd8fff1fea4c34196825300420a3c14f445383f63fec0b08f15094e114a214c1fb1ff6058478a87cd107209f42148453200d10a63e6834f907209f40b08f1501ae3fdc068927d011a0d3c010828e869f058478a81fb1ff620e413e879711224004408848d0d6d09f60b08f1501ae3fdc23f849d0946400c800868b1e8907ee0b08f15054e3fcc06b8ff703f60aec19080f704fa11fc24e84a320064004345841531925194521428f8d021a2c93d900284fb035c7fb83210576058478a81fb01ca034493e8091011a1744800881102e200847fa82530cfe2e54241848d2006401c0ce927b1fde1a0413e829e84cb2b0c7fe416da542054a0b0c0d71fee0af414780f31fe6084c10882151fde3fc47ff838104ca05848ae87a525420014978877902da1a04c884265851e03d47fd842904c90a3e1a780d71fee0af40fd828f20061a2c24598c9065a3ffc4ab826725ee0212147c0d71fee0af450a9009069e07ec59e900501360a3c23b89571ffe45f49ae8a550aee3fba52ac32d07020a74008932292af085410f8ff302f23fba147cb3d200a026c06b8ff7057a2854804834f03f6255c8058e31275a4ecc03e90011fea001493f8681051e58fc1938a549c63035c7fb806903f61dcc72295ba967b035c7fb82bd069e07ec718847f0936125480080411c6e402c59e8e4586420c1259ec47701ae3fdc03481fb263a025c7f8821904362cf271bc2bd065e1e22718c0d71fee0af40718df72ab21a0470a9001008212440408773261e4d147fc92ab0a6e61ea70ac4df2cc90d3e06b8ff7057a03940608a15201213dc2799003200a108c1a7847f0922400426f835b2a150d3e0608a15201213dc801834f0ee613cc8028423010a020423b80390082126c80084df2ade542a50ac0d71fee07ec1108223042e3fbc50a8ffe967b25247ff4a438192035c7fb868b09ee0a84804822104463fbc316c3811ffd0d3e98780c901ae3fdc1a78681268a0a7c7fc825101c60b9a1a7c79d0182035c7fb81fb0c5a3ffc1a790090442085c7f78a159eb23fca316c215043e086c7f98fef2b0a054a1a7c0c10192035c7fb81fb01ca184427990052ab2108c24d8949043256f2157c0f701ea3fcc1538f1484cf07ec10f821b1c2a3fba112c0f531d505b604184910916400493f900282c3084c1088fef257a3fc206bc16101ae3c5450b826681af05840718df701ae11dcc938ffc81af035c0b082131fe603cc03282212012087c7ff816d03f6038c03e877b26b21fb411282a931aa096c7fc8ff51e622a4c7fd84fb04cb1bbc8054225942e058206bc16101c6037406b8df7007e01047fa900104b60aa41cd816714d105860b68fef02c2402c1a78f15044a10a413282ae869f18b48018b3d069d18b61338161149e28547fd8ffd20160c941538ff306fa05b40fd83911ffe0fbc46887e5101e0f6a1a7c26706fa0a9c7f9816120163fbc3168a151ff603dc1a789c3940e3ffa316c0d1003e270a112c16120163fbc0b681fb1e2a10a415780f3044a401cad992a10ef2124c04241619fde05b4071862d055205841be8b3d1e2a05e47f98ffd0422085c10a8ff12b0a40247ff8a4331412cf67f782a71fe605ecc6e8ac38eca401a316c0d1003e18b44e1d30d1366270a316cac31e2a3fbc1138179044a06dc3164ac384b6098c7fc816d1fe6084410a8ff11ffe0ef43778ff91fea3fec18a82eb1679290e3cf87a7269220e4521825104b6098c7fa8ff905ae0ba417595c31ff5290e15597cb0d02400c27b8d96855f3fcc10a8fff042e40241088ff102da038c15782ab05520584340837d20164af43d2887526dd0abe7f982151ffe08447f8816d01ca038c06e80d704c63fe41de95bf1585089678a816d01e605e4521900b02c2))) (q (ReplayFast.packedGroup 6 0xae43e08005053912ce1778fef096608340ff90091fe60a9c78a815585de3fbc08685732b4e0552259c2ef1fde04340ac449f857a1e3c9934161854e127c0b08ff287b30bbc7f7810d00660f6419c8335066e0ccc8058ff71ffe3fe4259849b0d123cbc978849d0f4a3c54ad394e2896711f4340961f0f463cba1ecc02b01ae22e20e3c09905de3fbc193810d005600c406b820b038e3fec1ec8ff7066a12cc9ea8aa7020e3c547f981790dba4c944ab900b0d2e0aaa36ec3350bdb00c44af44b3838e3fec1ec8ff7066a0bbc7f7820b0132019c193803109de142c282850d27f24dd480490052016205443a86bf2c4e0df4371868105610f661778fef070212ca0e3c1c71fe204ac09480311bee0f647fb8ac3128a0bbc7f784b384160c9c086961f0f4a205c1ee43d985de3fbc1058327021a09641c0939b0faa204c9c783d906964bbc3e492a12c3d071e1778fef041604343da81c70b962b6c08682ef1fde082c3da81c7064e02642e585ed1fee0e0412c932326fa12cc9bb45ed81320c9c1778fef0416019c0e087d727f24a84ae48875006217b480589eb0d024aac80286bf0db927ae1778fef0416270e193810d00624c8c4a2c37d055917b61a186970bd91f5e17780310fae3f4c456c37129d11f5e80584f515b51ed61778fef0416026403383270f624c5c99593f906fe3fdc3da83431bf91ed627782ef1fde0434012802b01ae03a40848a551fe6054c78a45ed85620df49be437f8f6a205c3ec87b126ba09641c082d7053a0d2c99b42ef864e043401981231fe2025c1bf87d705de402c19c8345067e0d0c7fd8fff1ff23fdc15783bd00d217b4801857f2012474c80290b309e64c222f6c37f05de402c1a18ff70bda0cfc7fc8259064e007406983391ff622b4345829e915b0ae44568f148bdb0dfc177900b06863fdc03481231fe20d147ff833f1ff20ef419c8ffb055e1f5c0738097064e043401987c526ba1ebc6fa933e85df0dfc2f68ffb06660cd47fc8ff7128a1f141778681268a24d415e8f1485df25143e2837f0bda3fec19a8ff700d2048c7f883371ffe0ccc7fc83bd04b21f5c04b8327167a1e2c4e190030d1e0bbc49a8ffd1e2a03cc03c8ff3032e2c0a4e1c37f0bda3fec0918337024a1b5c9578756928b048c7f8837f0bda3fec19b8fff06663fe41de83351fee09643eb80e7064e043401993490f5e0b740e386bf1be517b60938125006237dc2f68ff7128a400c561816b055925162f68ff7055e270c78a82c51ffa048c7f88125024e0c9c0188395128a0ab24e1c37f01a6007445645ed85760abc3eb837f02463fc404b83270bda402427d89c31e2a1a241538ff300d20abc9ba87ed13f63fe419e88d11ffd213e157868f109e227c7fa49c38fae01a40918ff1012e0c9c99f933b26ea4bc44e190030d1e593417749c38fae38dc2bb87eb8926401a2f6cb3d00d20abc3eb837f02463fc404b832726ea1fb497887eb1ffe17b478a82a711a23fca2f6c7d700d2048c7f88097064e4cfc2bf90030bda27aa3f5c33d1ff209641778c2e8faf0dfc07380d302463fc41938025005602f410481fd040e40247f98fff29320a9c83b834120163c547fd8ff7057215fc8018fb90bdb122452b437f8056009406b85ed01d233ac1bf900b167a048c7f881fd1c0e1f5c015802501ae17b407480eb13863fdc19380310fd5381e1bf900b13861a247fb47eb93f637621bfc02b004a035c2f680e901d60dfc7ff89c31fee01a40918ff1012e049c19380330e9a40241048e19200a13cc2e793f910e6186a3ebc02b0bda270c1c18ff68bdb0dfc7ff89c31fee17b415d8ffb29623ff22f6c5ed142a3fe427780d506fe3ffc4e18ff702463fc4193802b09fe14b4280900320164024347820913f517b606a837f1ffe270c7fb8123024e374c28084fd0bda1f5c7f884fd200a140480485cf09fe402c34f8ff709fe400c3478bb88faf0af478a94b31ff90dfe0918ff1021a00c43eb87eb262e0dfc28785091c5a40226fac1c709e237ce2e587d3899240121c1c0d705760af47fd8aa71e290dfe3f5931702463fc4103810d006600c4718837f200a0b9c94c8ff90b96381a1bfc0330fae374c0918ff1012e0c9c10389c31fee01a409281270056009406b80e91be64dd43ec87eb102a4c5c08680311bea37dc1738ff904b20ef48b282d70e2a1f4c0e3838306fe195c36796f29c63048c7f88033024e1fac98b810d0062402470c8e2da00a42cc1de8dd89c33132426186010bcd37ce6f9900909e6474c8024df39bee15fc8018df309e240126f9c51d2c321c52617c57f20051fae0198125024e1f5c3bc81231fe2081c04b832713863fdc0348dd327f200ac01280d709de03a461790090fd604249df81051fe63feca098f14985f37dc27b90030216536cb188c2f1ff5374e012802b01ae03ac9b447d782463fc44e18ff7004a00ac06b900b0fae03ac07484ff0a0213f48019009200a173c6e94dd985ce3fe26e9d5c11ba6232a3ebd00b02463fc410383cf13863fdc0348097064e0434019803105ce3fe412c83bd0fae0b7435f9005167a4fe498b81c70b964a643ab4b3d824a048c27d84f920124abc80147d7812e0c9c08687d726924c5c3c581c709f213d42e5900315b74aac80249c3942e270a561c6950e2925166fb8a43201613e434080970916) (q (ReplayFast.packedGroup 6 0x4024094900305de3fbc08680bd055e3fec2598339066605648058ff90f4a1a3c13345ed8a163fdc1778fef064e04341a2833f1ffe3fe4105838127d912e62858ff7025640240aa8ff105de3fbc193810d0bc2401404d85ed0972402c1a28fff04164f3225cc5ed02aa3fc409590090bc240142e5850b1fee04a480182ef1fde0c9c34782a309723ffc35f833d1ff117b6073812b20120bbc7f7810d017a0abc7fd84b306720ccc0ac900b1ff21e7c41e86388a171b747f982a71e2a17b434082ef1fde019c28583351ff60abc193833b1ff202641a08fff04164cfc99d81291b2e400a36ec50b0bda0cec7fc8099064e0cd47fd82af05de3fbc03383411ffe082c99f932b021a007497e815302e23c54700808e8c7305547f881292006172c2f088cd200917b628583351ff60abc1778fef06823ffc105833b1ff202644e1450b8256402420282ef1fde009401580d729f614047f980e903fe041478a8179025640240aa8ff10252400c1778fef064e043497e88330136121480290010bc249da202c0250056035c075936a82570bbc094861102aa3fc4095858886ff00c404c8dd885631a3c15d816083f71a2c0b0d50f318e11ca0aac16102a9071e3a68ffe82c3071c80580250056035c19c93d3038e140c8054155838e402c28182ef1fde071c8058ffb02c205547fb83811ffe1d3480482af040a0c9c04b806703f61e4c43b80330c36172c2e787d283f70bbc7f781551fee05841c08fff038e402c094900309ee1d3480441619ff607ec0aa8ff70252400c1778fef004a00ac06b82b11ffe0584277897b01d2042478a88b11fe505867fd82af02c10ac60fd82af02aa3fdc1778fef118e0bbc7f780250056035c27780e9020a042478a90731fe507ee15781c7201605547fb82ef1fde08140949003064e043401980e7068a0cfc7ff8ff907020ef41bf8df502c1071e0aa8ff705de3fbc10280970252400c193868f09f20ac42028ffb055e213c0e38f15070207ec7ff4405856204a480181551fee1a3c1778fef066637fc7fc42b18252400c0aa8ff70d1e0bbc7f780d7080a142c15782b11ff60e045e38ffe8a170bbc7f781551fee04a480184f9040a0c9c04b806726ea21d434786e0838f04a40e39002880b04a480184f902aa3fdc34782ef1fde081404b8327021a0df499182b18252400c1778fef021a009401580d701d603a428084fd201245a480241558062055415882af0c723fea158c1c102aa0ac4018894502c10ac6094900305de00c427c900b068622b41584155806205541ecc341140e0aa20e3c4f902c30bbc7f78097040a0434193932282ab0704094900305de3fbc012802b01ae05541a18dd302c213bc07481091552042c0828ff30ee63fec78a879d274a05e41be82de82c30bbc09481c102aa0d0c6e98fef040a025c033832727f24a842f6937c82ab5b0c34c870f025904a60b08f1502aa1a04094837d05de3fbc19380250056071c7fb83811ffe3ff41ec80bd041a07fc102814f20123fcc7f8850b07fe55cc83b8ff91ff6096415c829f261e1dcc04285730fd50f660e38ff705de3fbc09483811ffe0c9c0aa868107b2058478a81fb06fa035c7fe8405296a3fea202c327055e0f640aa868102c23c5415c89fb1ff20bbc7f7812907023ffc1be8963080a025c1f689f0880b0abc4b18353001a489c3f441fb866e0cf47fd8ff9055e0ae44fd41c782c23c541ec812906fa0bbc7f7806700624a34c6a82a91ff63fe41a082af058a3ffc10581c72b920f443f698da82c3055423c816105de00740fd808f0a7626cc2c143d9880a0f647ff440582aa04a41778fef07023fdc34b8dfc87b30f6478a84ef004a00ac06b810501d20d146fe416185de3fbc00e817102c2023a1ecc12906fa0bbc7f7803101ae0f6436e95a702f21e347fe8ff320163f4c7fb8381080a3ffa1ecc4ef02520df4015803101ae0f6406982c5057a3fec9ea8ff687b30aa41ec46dd8dba030406381550d020bbc7f78327021a02149ab92a125fe3fdc34b900b0f1a1faa36ec0c705de3fbc08693e689670bbc7f780250056035c39f415585de3fbc086803309fe11f424d849d1e2a569c0aa80c701824d5c97b86dc82ab00cc27f847d093a3c5424a90010082126c17795a708fe3fbc08680250056035c2599009041a4d5c0aa92a101d603d43bc80e91ff6020c19a83d8896713fc09482ef1fde009401580d709663fec39fd49b02163ffc9ea83811fed12ce01984ff08fa127478a82ef1fde009401580d7055e0b140aa81ff04163fcc7ff8109293219a480543d9857a3fda0aac03309fe11f423f82ef1fde0c9c086815526ae4bf495080013131055601984ff08fa04a41be82ef1fde035c0bc8ffd1fe60f647fb838102aa3ffc805840587fe0d141f543d980620ab20aacfef08fe058471b8f14825313fc00e84b3025257b478a412987b23fec01984b30a7611f41778fef021a035c6fb81550ae640241068159254204a40b881791ffa3fcc0848653269e149c202926a82530abc34082ef1fde0c9c6fb98f71fee2b0c34b812920163fc427d873e82ab0f647fd82af0a760bbc80385832b4e05549508779092663ea371c2a703f605ec7f944b385de11fc25992a10ef2127478a83d91ff61b8cad384970f1f53c480046e3855e63ea36ec49b092a569c9d69000800b) (ReplayFast.packedGroup 6 0x55c0b88ff3073a0dfc46243278046035c1938ff70a160cd4ae98ff507360d3c45c90028737099478a812901e6055c2148ff2869f099478a848b007e13bca7e4327854e402c01182651e2a035c197830527be03a47fc827d066e4d147ff87c9261e21cc3b98327200613e418a432784ca3c5470982651e2a0214040817100820b7c80095a70836125c23e4305865e099478a80e709de0c1418a84ff20050c56245875a860b099478a812901ae055c1828327106e05c4978948d02dd0a9e01180d702a90a861328f15057a0b0c7fb95d31fe90a3e1328f15025237dc0018041007e40047fa92e704b629a41be839b14f90996082831504ca402c011806d01ae0a3c0aa8ffa851f3fdc132900b004601b406b936905760a3c801868b04ca402c1538ff3067e0d147fc8fff05424d1218ac2652016008c03680d7068604149b4428f820a0a3a171c053273d0a3e132900b0f423fec2868023054e3fcc03680d701d20c741a1833f068a3fdc7fc8fff057609641478681053e0a869ae87e911a1099613286810d0e400c147c105145d0996147927d069e401c1718ff704ca3fd415b990284cb0a3c80184f924fa4004241841508da20dc978826505c63fdc19782a1020a008c03680d7113e3fec18a8ff9268a24d47f783811ffe0cdc28a80e88543041403680d705423cbc15d8ff91ff60c5628a93de85c70b8c1e28265051e400c27c927d2002120c20a846d107204140358023054e3fcc06b95db1ff20cac18a8dfb0f260abc7128ffa862b576c7fc8f611eba3fec18a8ff505820bac5a542e3851e1b5c011806d02521a7c171805304b600dc333869885c71b5c147869f04ca49f4082806d01ae5bd4171851531550f66192933e85c749f44088265020a008c06b8e2514950996147900324fa4004241834f200e13e420a846d106a21cc08282a71fe602440b882652012080c31d8618851f13fc011806d02520a3c1718ffb05760b047fb8ff500a6096c01b841b084e6362171c28f0046035c08193d51fee127455a428f8046035c1718ff7051e3fec08193d4851f0b8c7fb8a4f051e4024082849d012205c4132428f80460a3c1538ff30c720f647ff463989f62344370883b0fc90b8e011828f054e3fcc1719009040618e47ff865f1ff60abc36e88d08cbf0b8c80484fb00460a3c03680d702064f7c7fc93450f9a2064370463989f6008c1538ff301ae262c7fd8337154d0b8e011828f054e3fcc17180c7040207f47ff894d1fe10b8e011828f054e3fcc32f8ffb055e1b7446886391ffe3fbc171878d200e127437146dd80d2008c03681290fd21f949ae950d053e58e480282511fea108c02980368cbf008c03680d702064f7c5538ff9066e4d147ff87c910e6197c1c08ffd1fde066c16f465fa68a1f1441e81030252035c3e38ff125be172c2f0900509ea28144674639854e3fcc09488d11ffe3ff40cd93648c5b080c7f945ed841a083c6fc450b81ae4f5a264c17914b912e606995c71fea1dec3f684b91ffe142c7f783950991142e3b984b91ffe034cae38ff50ef61fb43ce820b212e132632f8ff902123cc47f944b981a6571c7fa80eb01ae0e4432f8dc51ff112ce01f80eb08ee02047f982bf020e3fea002c2b906420abc09480d726b24d74042800502e2569c1be816e880b3fbc105894887b7067c0b785712ff90dfe7ff83ed07b50c9e0798ff315120c9c01182af1ff6035c03a827d1172400c24580eb00de18b48058687277e03cc7f989ed06fe5f5c2c085130e1e1a6458a432781e63fcc06b837f08a5055e1938fef00460abc7fd80d700ea09f445c90030916030405e80bf02ae40249df850100e23fdc1c1868b18162cbc2364157864e3fbc01182af1ff6035c03a827d1172400c24580c1017a055c182847100e21a2c7fb4157891620d441c92a10efa055c187837d000628421bfc2af1ff603cc5198ff2864f03cc7f982af1ff6035c0b895a714664d3a13ecf15055e3fec19c83350666402c7fb8ff90d120af49a287cd107209f4801848b20f909f678a82af1ff60cd47fb82bd0672402c34483331ff24d143e48873066e3ffc0798ff304fa2a2416fc12901ae05bc2bf837d2012232c3e385cb05bd09f60798ff3055e3fec06b8fef1ffa102413e8171269e569a13ec2af1ff60cd47fb83371ffe0af419c900b0d1202f413e430581ae03ac01182af1ff618b480588b901d2400c27e826708324012177c82f31510b7e96f8ff084cf122cabb41c781ae01c4c558ff90ee620ec01180e90686402c27a892c82c3080cadd41598c760fbc1184155821618b2095cff31e2a04ac0aa83048257008c06b99570255055603881551fed04ae7f98f151ff604ac27780d701d205547fb874d11223c54095817905bd055683981c682570d0c1a28ff720e63ffa094c0330252400c0aa8ff1025613bc27b84f1201240142f084c8825705547f882ef1fde0c9c08680250056035c095900902b20584805837f0a1e03a40849403020a3fcc7fd8f1502f23dba0b0c12b201205640aa8ff1004a0584a018ffa82c304a4801850b1fee1a3c095900902b210141778fef064e009401582bb02c207fca7d8ff282b3142c7fb812920060bbc7f78327097205642f6900b0d1e0a8c7ff8337067a3fec7fc82bb268a1f3441c95c1114e401493b900082b3039c2858ff70256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22043dc80071fde082c00282651e2a04240858ff31ff60fbc11e400f82120012003c005021600141328f151ff6001c8018577200e34144368007200615fc8048577200e3fec0078ff70642099478a800501d601940848ff3040618ec0b090050c2e172c95540079ff6003c7fb832104ca3c5415c80830ee620bc98780070d160a7c00a846e800f020c3b98ffb001e3fdc19082651e2a1224803868b0aea001c804408384ca3c547fd800f1fee0ae400280eb019e03340948df7010640242bd8575200e12242598081010a3fd402082a704c229a480040838642099478a82b9000a13dc041820319d5020e00280eb03f5003e09480d7001e285c0b7400f800a034c6fb8165001e400c2be962a801f05940b88ffb000a03ac06982651e2a003c3b998eb141d003e0b281711ff6001407580d304ca3c544178ffd127a3ddcc548ff5200a0afcc7584b90d023d144d6400789ee20bc00280eb04ca3c540328473001e04243168880800b0014003900300e6020c0e38ff70642099478a82b9055e019406b84ff02b2008c074833f1ff20264151933f13f64d6434094f124fe4002151c159000e400c03984ff01ae008c0748345054505660ac90052016001c80184ff000a020c0e38ff70642099478a82b9055e019406b86890cd212bc151cfff0416083c4a94159a016001400390030106071c7fb832104ca3c5415c82af02b23ffc151955908fe126c20287890afe083c80442a38d02071c00390030106402c0ac8fff000a3fdc19082651e2a0ae415782a31fde15dc2bf90072012083c2498788854f04a406b817102de0e3c7fe4159800e400c27f800504ca3c5404181c71fee0ae406b8668800b37f415390090106071c7fb8321055e099478a82b9000a05642028fff000e400c0398984854f020c0e38ff706420abc1328f15057200140ac84051ffe001c801807301ae13ec279900b200a0d149974159800e400c03980d70f1a402c0ac900909e6401424d932f0dd255620acc0070ae6400a002c007200601cc1328f150106071c7fb82b90252035c6fb800502de0df42be85770afe401c80484fb09e6402c802802308464cbc249833f1ff24bbc98787730f8253c401c90012fea242c93f4005818e001c80182651e2a020c0e38ff7055e05c42bb857f200e402427d900b0046124c29680051ffe1ef47fe819702b23fca003c2a7018e001a153c2651e2a020c15781c71fee0c8415c868b0629001e153806f056213c427b9005000e4022158c083038e3fdc19082651e2a0ae415781fa800f14041328f1501ae4cbc003847f090a2a844ba8526800f020c0e38ff70642099478a82b9055e3ee4805833f0d163fe49a287cd261e20e43b9846f000e1f02153c4690106071c7fb832104ca3c5415c82af1fde3ff415386810562402c011848b062a13dc804812b0c960b7c7ff949907fe59fcb5290a485bf0ae41c099110f924c3c95087732c3e000c3e042b18106071c7fb8321055e0ac2153c083038e3fdc19082af054e402c158c4f905610a9e7f78083038e3fdc19082651e2a0ae415780d70a061a2c24583c51eaa4d4c99a9005201204ac32582a71ff24d149878773010a53c4ad390010942137c29342a7b22600a451b85192e9d0a3e032946c838f0a3c04182651e2a071c162831d0686402c19d8ff906823ffc153847f055e099478a812901ae0b7c17787730fca0214468835302e23ff47f983ed269e2284ad342ef90761b7a16fc31d0686402c19d8ff906823ffc15382651e2a13e427a84fb200640148048495200253c43b9949f1fe21464b1142a784ca3c54157847f0132019409486bf200a265c800804101021dcc3bd87ed11a23ff47f988a11fde082c44084f920061464b3241c7851e0cec7fc83432016020c15782651e2a0b140e38ff50fce37b435f87e9200a4d644cb878e838f020c14782651e2a0b1419d8ff9063a01c4157812904b6071cc5e9001092253c43bd82a70fda0d441688b70854f099478a82c5132e40042488b98838f096c04182651e2a0b14147833b1ff20d0c80580e701b201c409490050d7e071ca78900100c200dc20d900309162e62147c07101ae4cbc80282a7051e400a153c07101ae13fc153428f80e2035c14790090a020a9e01180e8851f01c404182651e2a035c01180e90a06402c343832526a60a3c7fe42a185d21f42041c0831ff50a3e46b820d1fdd09f66e38ff282af6534040408384ca3c5401180830d020a840ab8ff70a16574c1cd8ff5007e13fc80186870916402c04085090ee60bbc80241578106008c06b86890d16402c80183392875020e1328f15010601c47fb82bd129e020c03980711f21020e01182651e2a04a406b8df701060af41618ff71fea3ff49ea833525ce096c1ca84ef071a055c534900109fe400ca75817109923d2c7f94083854e402c01182651e2a035c19380831fee1a7c197830527be03a47fc827d066e02649a28fff0f924d7498788730ee60a3c042817105be3fbcad3820b07021e3424f428f84ca3c5424990070ae61e348be900881070c9c153900b0046099478a812901ae4f54277847b2006122c27e850114124014804841904ce20e43be828f25ce3fd401f834f0106055c0b8816e851f099478a841904ce20e43be8835102a026c24583350046035c6fb837d0bda0a3c3b0808301e6) (ReplayFast.packedGroup 6 0x497a3f3c10f283d1be638f86f88faf1b4494e47d58e3a59e2373c6d111150d6e373835a8fa7007494f47cd8da63dea3e5c8f12f251f263069636860f162c18347c787923e0a3e2c6372f051f062f9973e8f6b0dbcb7047a38d5e590a3d0c4ff06fd1e4638c871f18fd1e3e24a94768f1b58bc79e8f3e8f13017496a476181de08ba3adc2ed272d1cfe34d847c8e0f086cac7417b82f648ea371c49b250a559ca3b41a38906068a370c20f0f211b7e20d9314860b1c642c783048dbb1a8c6af43058a562324b628869060a174a333c667191a26d44db97b52d991afe3158f2b0ea6234cb04445788aa616c33c870f0cca248422b962c8cd31cacc48466796b61ccc62f89b5136e5ed43568c888cbf18bca6446399e465924b5583431eed0a961a182a485ff1f8417f462d8796647a311c3cd2ab518661e695568c2f04bcbc445ed8bf65d4a2edc6093295158e28180848a9f476432a94bf042a60f2285d52d2acd1426392956289931154af0415187920542049c061012512e604a806501da5a42259c1ad012112be38d871d1a7d0dfe32993bc83630dfc0d89010893f6594212447b8b0a046cbdf43a380be157c959814887430da41bc434187420e8c1a098f488df453c86981791f3911b68d683bd237911a62d492d686770cec3a94429a5b65fba213d6a90e662bfa202c5f70e3e55ea1ecd75707650f16252845c873f07fc117439d8302518a1cdc17f31650e0ec36992d15490e06227867e8677103420595ab0ea10cd619a833b17450dfe05281b121860bd486f434f806200d4a8c951108c50ceeae78335086e2e5219acf192b9d0c06b96873085c70c04171432f8b42216c42e882f0f7a11ac06380c1045d0c9e27b863b08d665442d04315a8961d4a182c4cd0ed10bbe24798a526b611da16fc11126d90ae6279959e856307d402b81f2855f1b0cae683c0854f19e43319620854735cc36a8c22853b18fc43c85d284ff188c0d0427d8352153a047c053011d099611192dc847b1b2ca99420b8e3e49d20fdc6350241071e27e84e3098905b63838b2282b361a40ac907103063d4a0acc17d02ee3ce20a8c35d081504aeb22827e825314bc2b14107a5365bea06bc42f04de293206ad7272e323652061c711073d02161a295ac81074ae41b1403f89ca580a00ac0f707b1003e1e5840e8017086cc24400789c65554010967a800b096cae982872ed25782001c05b208d0006001837d00163fdc00080051c3e385a001c00b1fee001c7f782651e2a003c7f9817900020014075812901ae00547fd831f0646000c7fc8fff2006098c24598fb001a1dcca158ff0801b1f0c96f86031085002e0028001019e261a001c00106463ffc18f8ff9064a402c1908ff7140e1482000c005001604240008265000a00348028ff3007e400c0038fef1e2a030c7fb80030ee61e7498785232ab21a0458f8152801b001c7f7826509ea13cc00640039fe6030c7fb80071fde099478a8179002a00147fd8085000200fc80180eb00fa020c001900124fe1a040b698f68187021400280d3141e001c7f782651e2a05e400a8ffb010a001407580d301ae63ac3bd87ed01863fe47988dc51ffd030e3bd87ed002a3fec00280eb05420d42042c00106fa02147fb80071fde00141328f150212042c7f988b11ff502161be80c7000e3fbc00280eb04ca3c540428ff50212042c7f98ffb02f25904c754085800a034c01f90030016096c00382651e2a0aac34b900b0f1a042480395a7036e124c2918ac4807f001c7f7800504ca13e427b8109001b402c09590088017099478a8015058a3fea000c00d010a3fdc0008a0704ca3c549748e3e800302147fb800d000e3fbc1328f15000205c40bc8ffd1fe60e44a234001841600340428ff70002001c7f7800501d6099478a8065263a000c01f93251fea0df40ac4001800e3fbc00280eb01a6099478a812901ae37dc04c809b012e030c000800b1ff240147f8807d04c61dcc3e192df0f3a176c0a8884331465172042c0071fde00141328f15010a05e46754085810a001407580d51ff6041c1f69417010a001407582651e2a01f41058001038d041e042800d000e3fbc002810703f6071a105c005000e3fbc0fdc1ff19d5071e06a8ffb000e3fbc13296ad1e29041e0038fef000a03ac1328f150132025c0618ff91fe23f5c3e540d5810a00340038fef000a03ac1328f15020e3fcc0ff87cb1ffa0df41fe80d50132025c4fb40d5800e3fbc00281071fe607fc07582651e2a0194b514085800a035406980cd070500360068ffb002b042c002400d802a099478a800d057e0ae40e38ff504b63fda006c00501d6099478a8065000e3fbc7ff820b001a4cfc9ae932b010a3fdc1c081fb0022587a042c01504ca3c54042803f1fea056612d800501a60aa2042c015000e3fbc7ff820b04ca3c54032800501d6003409480d7010a4c72041c2651e2a01040ac400d802a3ffc0038fef000a034c04c8001001a3fe40418ff504ba071c0ac8773261e07ec7bb8ff683f70e0414e41c7800a034c1328f1505720aa47fb4159800a03ac1328f150252035c03e8085821209f2041c015000e3fbc7ff82651e2a0afc0418ff7070224aa041ce35002b3ffc0028e1d002a002c1be80071fde00141328f1502123fcc1f7938a802b001c7f7820b000a03ac1328f1500ca)) (q (ReplayFast.packedGroup 6 0x5fac55842b7846a23c4467807100da0fc440e881f0fe222dc3558a6f167a496415b82c30b6a3e9a47fc7130b89233e1838641075a19beafa8299126e19bc3558a3691574a1c4ee466f8532592c3588a308c830a6433786412d5228ea410c73b30f116fe039806d0b7e23fa37dc7430df619d239bc6cf0e6d1b6e4a881b68d4302f403f466f860e171c1d94641919e0c1a2e2c07300de16d42c2430796b60c1c2e28965120117162e2866f128e0c1c410807300e201bc2da8f6d074a2c7c3088227025e26642c298891ea2297c4e485f122ea1fdc43f86408cdf20842df8143163d0c1e39a830713720c1c5ad88e90cde251c2e2c8210b8a302a337c30716b62084337830716b623a4410858f0bee01cc03785b51eda2c7c308812f2c0119be11388e9074b01bc03685b503790c1e5ad88210e6a01bc03686db025e30bcc35894700e601c4037891d060e19bc30888ab0e521c9c4768915074a560c3a686a0915717dc95a466f8bee1c74039806f126616244c488ed0a5214dc39483672cb6496c482826f116a1cec9ed889d115610bc3378910985f16b49724c0b80de01b460546db8e6a20845ad86db00de01b42a38c2f123a06f40dd81e583ca2582617d5a3312e189c4a34c0b848a06f236dc58b0b6a16b448e86db128d2d6e0b8882100de01b4012801912ca05240ac85ad2ce52596c458820926701cc038806f1ea21622410c821143e04bc39a95f500de01b40128019131a24cc9b98149037a162c6054933846a263441087352bea0a640958b5b12ca3d044998c2f13812d6e037806d0b5606f2095c06f00da04ac47c85bb037904ae037806d0b4a04aa410c7352bea08d406e80cf104223e41278c55044e0a649b985971266317c4e0493380e201bc1d29583079e0a64039807107e6207c45b869d0e621c9c51b4821846a1cd4afa807100de01b45ad937319020e947a883cf1266251cc2285f710422634b4681ba926724cc640c2270e6a57d414c82351382320462f858b25c9320639a95f516b6089c11a984518bf2634617d25b117a208cb2d83f704de0d1c50c4b5b844e0a6461789c116b616ac58f4c5580de01cc7d648218b164dcc1138073048a251cb95861107e62084b384c2f80e6205a605d3430bee16c44a34bc78abe5f625adc12f046a01c4036898d29ae5f24bf84b59b11228a250fc06f00da06d483d88f8943301c403698109427287c8518a24926701bc0388f5100e6189caa042359432284c11a8019004e592c1454235846a01c403689271265286634097d114312cf62c7851f128d286650c8735046b24cc11a92c3143223c4be74a038c2228b211aca030b6608d2597cb2f167a36fc3598d60967b1ab43538d5c965f2e6c5e486a517992c8e38887130d3a5dbcb614b1f80da01bc0dd4adb867a0e5a3eac7d506ee1bfc3829546956b1d049c44aa9a94e1bc2553c5bf2a7d2a86332825b0cf52a261f4992c87070e0cc36875080a301440464a7dadb6320252ec3cd0625295e04f942c94ab1d1c2084a4f93e25fea525c505325526a63a389a8945f0f3418d40d980a60364af64695812a026c81245dd8bba141cc1046938c0a15aa0aed75d30bd036693e825b0d2628bc34a825b00a601b47ae82ab02ba0a2c06c89f531b1222e44590bc946728cc88884f3222928ce27b84f1223528be253927d04b61274b5298d8942f15240258444942343dc1f790ea8a7f14fc29e80368d2b014c145866131b11a4e029930d01a6571c93e825b0d2a1a4cc6c46958d2a014c98680d31422571a34ac053261a034cae3927d04b61a54c6c4a1184b63c8c1454a0f80b20a2a504c6d1260d281ec539857136528160508f8493f703d4162965f29e127de39294a09217242c94849f18b26163c5fe49ed84f6465a4f5c5370b05270e000909505da42623e7c7cf000126de81d91b705da46c24dac7512b561d4a4d6c9ad03dd26ce01e80f302fe01f24d6d63d039d262e04c831f267d235e3ea8376888f235cc268446930f261c6bf86d51861261e36986d118212616bcc8c310d9e37024bdc61124d125d60e0894c8b3725d42cd976318e125d65758af30b1a2bba2cdc59b0b2231524b1c5a90251062e2cd818a92bf04cc458476788365342022c04526621d9a4abc58f20d524d649a8c5d0d6a2d624a9c7512fde5cd243dc87b103a08a496997410c7d2536c4a83f292931f2c6a04945876606e249ec79d14c924d635597de925b49fcac3492b8b0e4a4417c48d791ae19e2485d81d2d49235e4fa82830cfd233e39683b2919b4a14c1085848197025c2e784f30195232e07695e8918f1d4c2b1913c9163594c83548ad879e21c21e1c3d10785229e5bf82791a21227eb54978a9123165cc21488b87de440a43cc62b181a1d4c10d831490ef0cb419491ac86830eec1a04379abee0de21cbc70d0e2661ea0a2c7110d360e5c3a8413d827a051401b476183fa1d822b1c1090ac50e6e0fe839a85df0104177442b8856474a43ac3cb2e0521ce367981890bb085ca6047d380621f4a42dc3cb290d213e304973c8f971f2c96e47a189e259f2323c49b0f4113ae32384ea88a7084c22944bb8bfa12ea421c0ed31c920ee1ae940e906f00ecc864819832a635a40bc5ab324520560bb98b09027169ca9f4811894e09f23f5c0952045073e10c81ce8dfb1c7437e47e98bea) (q (ReplayFast.packedGroup 6 0x33c38693a280f300a403989592fe2237c03189470b3a01e42d3893f128e17dc014807311be256449281332bf501e606f806f00da05642048f5a80e700a403940638052018c039c95900e616d4bf8407380e6147cbf8407381be251cc4e80dd125224fc394858f0bee5abc95a4063805201bc0368025003219bc039807911be018c0ac965d0291018e49288df01be009400c858b0b4e052449f955f00c604cc11389470bee1912039c66f0052256449288df076e01cc2d3893f026616b4c4b894680e7237c28f89470b3a5974039407980522562031c3cb268d00a603195f50256251c014806301c201e40b880df004a00641db81490496287a095c02900c6038403c817100de01b401280190c6e17241db814902b10386014829900c601e44e080e1128e3f1c45a87f125965ef4b7d898c81c3181406f872500f200a40b88063076e0c1c50c8407025501e6014806300f21c94c4780de80f305c407094bf07c2037a039c0df00e601c403780790b0a1c4c2df8f5081c3037c039807100de17242c2871304e101e60b8806f00da009400c81491eb500a603188f901be00a42d8854707965f32014c07901c2018c06f8299005262744e04029928e4dcc2fb98450532037c039806f0052006492d88b50fe221440a6898d2df625a4121814f2b4626242c481ab0a5226942a5845f142619f413788aa829f251c2fb8729029d053692d88b510a24dcc14c814d12ae2d620a7c6112569053606f812f0486287a070c06311f203762d5965c80f3018c47c40778d9a3cea031d8890a3e01dc03180df07520adc2f78947311601e44dc89991306267c2c7925b116a22ec428887f12ae04bc2da806f00da1b6a03cc0772be60adc06f806f00da01e454680dd0fde1fdc960886310ae038439d8a790a5617bc2a6855127c618442e9860f1152133452c40dd80f203749b889fc81bb037c03b824300de01b4097939080f3018c06f807707520adc28f894701ba01e40db814f029a183c52241b78c1e27120a7d25b0b1e146451f414d8a3e0adc03b80dd00f222d4428894701be01bc03685b50c1e090c51f81b7025e255a070c12f0b6a623206ec07300de361a03cc07701be0adc28f8063075217bc4a38079139a297c394858f256901e603b80df056e147c12195f3128e17bc039806f00da16d40db8585025e14a4afd926914e501de03c80632be60adc1db988b00ee2404482860f11fa14ac06f960b0c2249a448b407980c6147c15b85ef128e037c06e8025003205c41db988b029201dc96f8079137226644cf859d0a56183c4c983e12c1618440708227053a12c433340e18e92037c0f7840f06ba0a6a03cc51f02e2018c1db807731160adc2f7894700f229e406f83e131061aac53740798b2204ccafd89fd11622a3203bc603056d018e28f82b70bde251c070807100de01b40318029004a00641d2817131160524aaf81d70c1e180c26088cf06c6275c4dc8a7914b22a340998f39211a41c484e807900ee0a54149814d029e12b21b1c17100320094c4581492abe089c1b189990b8a260a1b1c17101c200a4260806f00da0064012988b029205642c5955f044e0d8c037806d02b2162caaf822713922734099887d213a41e42e7863e874b147c15b85ef0e92251c06f988b074a23a4480891d0b1e180c482873b0a56231420683cf119e23b492d8a871166195c3fd9729214a23da467d64701bd23164a380df044e1714b2388ec8b8b163c1b143a581be090c1d242b7b1160ada2dfc3ff074d0d8e9ec925a856f037c1b185bf0812037c1e5807100da006401382b7058d16fe038806d060e249a1b1c0df0796037401283632eea622496f436381be0f2c2da8362860f0064013830705090d8e2a3874a860f037c1e48019004e0adea79874a819f037c067801907966154327926101750a2e06f83af07560a64039806f128e0fd43088a2d0b124dcc4e0898d11f214dcbb68a2884e30f841d342358bfe551206fc027003208d42df807100da033c06f8363050a0b1a11ac8f10b7e037c15b88ef01ba0134462823511b60c1c46783f50c224b2c4d2806f0b8a01b41388f5b00e60064013828b0b66107c2c44307856e0c1c012959b1f860eea46dc07100da236a478c3cd11e108d61e682350b8a08a44a388f191de0134be648ef8b7e01c40368019004e0b1c47794f30c9d23be2e285bf056e08d406e80cf00e201b44a3824f045223ba2e2c8f1060e0adc47c85c5077523c67ca88ce8c83172c0e245bf853224dc2df86410b662562467c2b707760c1a320d2c30b7e2562138c06f00da09c47a481771e65171650183f48b7f0c1c39682b70775113e0f993e103dd0ade15b88f1060e19041d6844f12b2252c351894e889f0adc1838641075a113c15b88f1060e19041d68aa30d622ada227c6ab0d4e2aaa15bc8f1119e0c1c32083ad0b7e0adc4ac894f127e1c9c227826f070224ec4aa85fb0e721b3459e96dc889f0c1c32083ad12b223c44a78727119e16fc49f851f124a251c2c78731204224ba15bc8cf056e1c3c2e242b780de190415b88ff060e0eb446787232be601cc38a86790a52113c52c8f6d0a6e18445469269157523fe47f88ce856f233c320807100de0adc1e788ff074d0ade15b88f10d5626ba15bc8cf0b7e23c415b82c10b7e146428f89470d5627e45378a5113e6) (ReplayFast.packedGroup 6 0x22ee01496b917f922de0148d072d723542459c3a906751a0e341874e91573574b148d509147642c18b46338c6603a243ed015218e0bc48704853aeca64b496f481b83820f3c4a647e9934a5a6c30c47c998b217c462b478998b217e462947559aa617c46a5472f8fe601b236cc6d918c11c1e1e692f88dbb087c2c446db953601b236cc27b18090d861b08383af4a0e0a00cc01914091a1600c8a568a7f006429f46838032231a0aec01902b919be00c87888cbf00644da413d803204f2223c019088d158e00c85628cb30064383433b80320cea22bc01908ad0d3e00c834e8c8b0064471438380320e0a321c019265d000e00c80028c7f0064534415580320552042c019010918f600c86828c430064c0445d3803227d22e2c019320d16fe00c991c8b730064c7045af8032644a2a7c01930790d5600c83548a9b0064c364547803261c229ec019265914ce00c98b48a270064552450b803256aa266c0192b7d12be00c97f4895b0064bc6440d80325442204c0190f91101e00c95fe87fb0064ac743f5803241da1f9c0190ea903ee00c80fa8473006411c43bf803254521d5c01929f50e9600c949886f30064a4d436380324afa074c01901d10c1e00c8512806f006401b4305803214ca173c01924b901c600c86270b5e153a036c2e700e20a6417380710c0614dc31587532c2201b4b0483930e690c062f4853d2cf50b9e00c830105ce01c4300926d220a197c28e8382860301c415785370c5662ec0d096112ab20c02173c01905ce01c430183cb0a6e18ac96897a531765844b0596f70342641cb329609048e3cb40b7819f2f410b9e03882e70a6e18acc5d81a12cca0c06c068314852b0a541e342e7855e01c215bc0190ea60fa4a9142af80322a64310850a853b0b44157429987965d5214ac1c11e5505661f882c9068e55a206fc6d72f6d02d6315960a80f3335437298ee80e301e403880b5019f0f2cba840b5816a34fc00c8a272f6a35043538b8e816b01c43908079095e00a4938851b02b20a5405a8bfb1a8e315c36980de816b0a64067801906d217cc295802917de25ac5fe97b521ae300456c80b52f0e2f6a05ac65906d20f443958763139e214c3f7881b0d96201cb3b969707e20fcc05a83c0853300644c897b50db2317214ac0291a922ffc62d85f3172a09d414d919682b300644ef8cd32f6a33543538b70829f17cc295813306f25b3a067c27b0da617cc067407180e2053c69f414d805258443a78c011abe1b5c4514071852a05640388d491a9e315c5fd8d470da609ecbbd858f0df101c60a6829502b212bc01485f300e249cc52782990da627b214cd3e51aa101c614c81b70be600a40388c6113da3012038c5f30052232443f86a3053a5e5c038429d98b23174b9c863c853317cc6ae8bff18b60a6414dc6cf1ab50a6651a80292d8e1f2c6ac429580f20a4e938804d05171864ab4825d03af0b9cc85833d0ea106de36986cb1805053603c8cd3029a33620acc51b00f10536667851b19a230fcbcb86cb19ad037e13d977b232d033e014919680f30064067872101be01e46978a211a5a34cc0a68c9b07560f8419d87492571053600c8a21029a34d4b0892dd0e6a0f941f19517075e34c4585976d18a505363538b8c80f3033c06f84af00f234ec6668d3f1a8659a400c8b8f144e1c8464e814d0a525e941c180d32c561a9c6a092c30dca64ccb08414d803212c436885f5144e00a40eb865d02b1037e257814d1a5e332c6968d331a6e2e3436585f3005222a496080de829b033c39084af00f234ec69f8d43036e14a40a68d4125861b94b08993525b905366668d0109621b442fa802905165e1c586814d0c4e34f411488af118654eca0e889710c60ef43f4428b999a34040148c9d11521ffcc438b8e83af5ed46a041b792f612c42fa814d829a1d3a0acc36d0e56214ca6588952e9501e600c80cf095e056403c8a2b036e5ed46a541b780f21a9c5c84079887a1b4403c41599a9214ac0ac96110c2249a46ad41599a9214ac2fd8d591ab619740ac897b0e9d056625886cd0052585a067c0cf1a6634e43588b8c82574c2c18b40e18d621a8c5cb40cf895e00a40678d491a76353cbd486d10bf622a445b87ab0d46352cbd98d470b1e0c02067c0cf01c204ac0a7ca271a8a1a8c4a4412b895e04ac3688029029e037451e87ca829f584430885f50052358c18297b31aa904ae257852b005204ac6b18d610cb612c436885f527de16e432183bf0d0a499a0a6c6d70b7104ae368802901ba1b72070c5f5019e12bc0148d3f1aba14ac6ad86cd0962190c93486112c223564393865d28b254ea067ccd319b2333c666843d0bf61b4466b84b12d8a033c2dc40dfacee314a06ec65b096214ac21e85fb2bc6190c954872f28b1033e36b940120fd01e6b5d96c480e73514bd58d5c80e354c45fe406f8c421952036c1a1062900a639e873919ad009e1c898d4804b100451c401980323e54014401980520fd43088a2d0052009c06f807100da009400c806f0e6a0ebc14c898d2fe223e47e18a31144a052413c81331e6a0af4840406f80520fd43089725004f00a403780271f860a2a037c7350051009e0148019004e5eb41424063882a1102014c02900e65fc403180250032622c0a44063805201cc46f80df00f23d9c03c807300c6037c038806f07fa)))) (q (q (ReplayFast.packedGroup 6 0xf9c01187030e5e19e438887230e5a030c182985b0a5e09840ab8023120a09c40b588f8860b055c29787230cfe19ec47f84510e2219940b5890504e1055e297872300461ed418240c392761cbc391802315120f9c061815706820e641b78061072d0dbe1a0816b02ae008c39780c30c3e5e9454483e70e5a19e438786630ba611f44948283077e0f84c06874d15510d060ab861f1512008c1f3872f0e461cb41a0876700c20dbc1cbc8ed29a90dbe39786770e465f8c389836f072e16221a0c3e72f4a2a2433c870f0e22198c33288ef08fa24a42c486270681055e061861f0e5e055c396867f0cf61994487844902ca0e4cc3389272fc1112633d86650e221c3c33f87672d4a16243138937068324bc2e440c38c3e1cbc39194bf0ea660cc06183410cee5f8c1cb836f04b609842bd83a686831d4cbd2872f02ae19e438886630cca11244a9847d011e15d47f2972116a1030e30f83e72f4a2a24397872d0cf61c4433280c312a60eec1f38023115603a2138c34104e25fbc7ba415782ae24ee0118a8907ce1c0a257c62b0bfe58220abc61f0e5e1c8c396802302ae14bc482985b1276116c257908f0cca174c487816b04e124ee397861f02ae241429787230e5a19fc33c82610e22243c138816b127509c6138834092771cbc39181570a5e19fcc2d802311f319bc49041579512008c1df861f11f21d9cb9897a51512008c1f380e901d61cbc3969833126e546420f983f256660341cb867b2fce1c4401c805f00aa24bc2e488f7026642b47a190a721160b0c2458156872f0f9cbd28a890e5e1c8c0118061050a18fc1e6968707e60e5c2759918926f008c499c3e7151223b247cca89004623e41dfc3bf280123e6397861f2f4a1c8c54483e70cfe19e43318929307e11f433287110e1e5cc4396802330666034315892f11f2172447b98611fca04cc3378911312e42b46a384b11aa924be48797a51512008c89b973507521d3455483f30de124a601188ec87cf0f9c492c6ed0ea10c16af0844b0609247631594e6920b16acc2d8904922f2e444af8b70922b2efc2fb8bae860b198422d830492232e343558d349217357c3678c00919f174c33c47558eaa233c2fb85f90d562e723aac90b0eaa17ec3558d76921f0aacbf796e682db05b4355890f12161674564490f8b1e5e52061c6650556030a485cd910d562eaa482c52f2d3a6074c9049038b3223a2480c4af211d1126388844891ff008c33f867b08b6174a478c71111e123f67e6909f02fe458a47cc08f30ce19fa47bc8f70d561ad458a48f7958a1aa456844498cca0e9cbf795d30de1103633f8449081923c6bb5867a82a362142b18150827b199409e48ef8cc6242a476c51d0a2203a2474c6b50d522efa335c66b023d238e69286a91a0d237e39387192d8e499c964858b0a525e8a46dc6af2841233e2fb85f91ad5231e36886cb1b0122de2fe874a818b031438c86a30d6222dc5e58baf16f22e9406e8bb88e5f1cbc30f80e100461bb454487028e5f187c07080230e5e1d42459c58f11666342462c6a30d625e3c2c78bae917734943558b84851300d40108288916f1a8c35886d1174922ce3558bac8f471e8c5de48ab86c621d2441c0230a460e0a43cc61f01c1206e2fd8d8e8f9335ec3558ba28f471aac6d841bd8a6e09020a6c03505c103863d180e10f4605345ca4141837206f40a0808c8f13008c1b1888301d11dae11b98be8eab17dc2fd8ba08c4314bc310472f87d20f9c38146218b4e159a182c725060a1882381c5150a4603a237ac70f0af21a62341c5f30bee339a30fc0230f95179611180e88a1f582c2878f74897f189c34144bb8c3e179425d84bf2cf51b6e1f088b28db317e42fb8d6882bb12bc0ae4645868e0f3c25e4625885e16962d2905489cf0f3405c860f03e912f6125800e80f3572c172406d80f25bb4036429d8da65ad214dc3d10539037e06f9884836f196c36988071012221c3f088970cea1f3426786c680f301e4506806c80f306dc6ae8079163201b436d84bd0da61b44602829b1a7112f66ab92cb0db231840a18cd906d200a48cb85f11a9e14c4490979d1ac506de3978079036d0a6e1e689f6836f23ec58986a30f962c520a6c6ab1ab101e636d814d00da139c96580791a12301436c8c611aae3364943836904521fd43b58897079e1d446b186d7028b0b44bc04079a59617bc014829b00f20df443c87c92d42513c2ce865b1aa901e6965829b00f214bc2f78741097a09ec94386a30e061fd43fc8895111222f40a295390ad2162c21787310dea19d20a2c52f036e1c9409f81470c4a21e4c5d98ef028a12ac36b97b71abd18963128755028b1b940a286448c4b32842f88c9e897b4b2c14d8c4718b21f2461b8789045262ecc77862b181a27dc33384bd24ca1b943a981d505a218941c9915280f333442f886a300f2333a14dcbef17a62ff45f282290be20a6c5fd44e780da1b6c0a68d071aa2316c11485f11a92334c14dc62b181a206c3a941b7a122243c515414d8db601b4965814d036e0a6c5ff414d80da4b2c30681712c1a00a40a6858b115654e4297812f0e861fe445b859d09cd22de0148c052f0a31820a6c06d2c1a22dc965860d005214bc46288bb2f0a3184351814c918b00a45f79785188d0536965860d005222ecbc28c59187e08a448186110299) (q (ReplayFast.packedGroup 6 0x5b2a25ac1b102ea12d2494d8390de1244e29295a8922360a42ba899c921733e41688c30920b24146cd8437087635fa482c439087635b2481d7b72dca1b02480c6b315a923fe378851d0a220d14296897d01d123f6be08c1d0b2a2b8a47cc60d0c1e1172344c4110ac6102a332c6650cf905460a895e48c17182c276417da38a05f486946878d0e1a2434592288d0f470434391c891ef017c231424d849a144a0a8d18302a123be270971e91d345e481b82f12359238e1f1863c91bf1384b3d48db807a00ec000423181e608c2463c1050121231631382b6917f174c48048bd87de22fc86848bb8e7a22a225fc5b1097d22ce5ee85f717bd01be2fe806e91333efc7ce485d879a1e8a401c89907e64f14074476b879a1daa138c2712efa17cc6d047d7b2162b6c3a847d38bf630223e4cbd50bee2f5a3e2c51f00d91ed613c96968f47183cb43476b8c065a1a0a3c147027e174a2aac5552a6e051c09f89410ba51d8e30696868c6718d4319475b8cba1aa206dc0e701b51d5607689d48e63198447740e181c22cba016c0ed0eb5007e016801e8157096c05542fd85fa1f2a397c10910b900ce01987d28d2b025c34a47298e7226c238cc065263914ce0328a9c895b0f2c256400d84360032119c0f30465036e06d85328c2b082430a46fd886e1bf21a7c3c93049007e00f834e85bf060c16f46f981ee2a52055c01f01551bde27b8e0c8d531c7c3b1459d82125bfa2cbc0a5316d14260c1936c899b1cf48cb43bf877e5fea230c5fb0fad115e4a08456877f2fe44f8859918290c3602f846485f330942fb8c16847b368c11e42e799be17c46704271aefa363a11ecd8b1b25072653897472e99062664185f718e905b6186956c82bf165c2c7859d15f104b60a58188818b133406240dd88a219fa062c6a9100609c429185150dee09c428f880300460314223851501ba05b409686ed02bd04b613880c30e5a0ecc40183cd2d0e1bbcc2682ad0046111c39185150a4622cc0e4990b062e534c0f6812d0cf20be493e84a1244a5f54c0591c511fa1a2c568412d8e1e1c4409682210343087c3a9416d900609c401185150de20fcc31a874e82bf030c396802302be05b206ed84d0e46030c33082f916460b9c38a40c584e2145429188030dee09c428f8803079a030c30f87a30e5e1d540d0804d0e961ed41df8603018a037428487c50f9209bc39886cd116a22f4230880510465a120d0c2710a3e187c39787a30e5a030c1d985150a46200c01186f1047a09bc45986ed01ba180c31881a0847b030c97086d704e2147c3aa872f10060f34189990905921ed44898b67077e08f423046f7804622cc2a6876a81bb0efc06187191ade1be433386f70d46231c6358c7518fa037462146f798d21b3437b46f981861ca435188c70df11ca645d87f9117a1cc43948727197922ee9439697192922ce01183f30a261bc243cc70d1645206e07494c50c6a160a401c803099b187c13880c30c1a1fcc2d3852f1f6a5e6c93f847a82bf04ec26685b502be2512401c2710a4609c4401881b10f1125e2c184970b1121e6011885510f2565c378852d0942126c455c74d12e219e243cc02310aa565c378852d0e9a24aa42ad92d0a261d4240dc88304e1200e138851f0c3e1cbc40141bd837a18ac18a480384e2187c1df8519181e1d543e243bf8e7a1ce440183be8f8b030c37bd6dd0a131bdc3948727195e1424b658cbc8b2f2bec2cb8cac8f6b1ed45bb86a316f11ed635886ab19e91b6636c881b1ae91e8e45d86a30d622e1a397c8c50e5a22ccbc787a28603318c63885fb18cd072e65c85f71961068638181cb06020682370c1bd0a6e5bdca9346a98a3209c22cfc4fb0dc114260618b611951136e378940b0ac61042230c0c3197e1ac45b543bf8e7a1ce467d436f90aa136a138c61f126a118430f860d06de1184011887908ae0efc54d82710c3e24442fc9830877f09c4061846110f218340118457077e00a430f8509005232946518c8f0cba0da446f45098e3222a4bcf92c10e1e5ac4b4b42718c3e24d4230861f0c1a09c41b7c3cd0f8909c62308a9b08c2187c1b7996312061aa435a80c317962da45a58b7904e22e1a1b7c6a90d5e187c0618c2d06de32f46de88db0b3e1b3c39c96750be218b46d344618e5e118430f87b5126a1424b9847c5ad0e0382284c3cd0c3e030c43c96870bde183c30187c530661aac014861f0a122e645c8865d0a562a1a3e2c0291946357c6a98d350b1e1b34b3a472f88c21cbc3dac3cd0c125a1c43c472f88c2187cb9883cd0c3e21e4391968724e2180c35486b511d22f2c5d287c11771167e35486af0c3e30b46de8cf504e2238a230c61f126a5cc4230859f0b2e23dc30497b08b3f187c2cf8509126a1184b988609215204ccbd888f68b3f187c49a84612e62038406186b50d52164c5a58bcb16f22da41388b870c126582230c61f2e6260cc23080290a1260c42fb967512161aac5cc86cf168114260618b5f0d56328a230c0c30d6a1aa44748b6916962f2c2fb87390d9e59d2224d7c72fed0efe1df8bf70d9a300a1dfc6cf0daa34da1cbc3cd0a110dbe2cc859f0d5e1fcc5964341868e0c1636b86f084e30b44489415d8f8a304c2f98c1e82af47cc23091e481871cbc061852f0e461cb4011985b060a09840ab872308b619dc0ae41579512) (ReplayFast.packedGroup 6 0x2f345288dc2825b36e4026d6070099037e38e87d4809b0e5c6ce871d19fa1cf41e686090c9e41446458dbf009a091428d8d830bf61b44461874326a21fe430b404d809a3674a7693710fde4d44a4182c914ba55a41378d831e2e1b440fd406f99fa322c09680df141a36740378cc307921c8cbe68db90ed636b4bb68b3904861e8c6c18ab9317e0f8c1f287031ac21f046e140df991636fc6e18a0d01be12ac4ef812d00de330c1b69661085e43e478b40df9b7e370c09682b1112a037a158d2c1191601bc66187b5179904b60968c8a83f717ec3fa87f71112215c33a87010aa20e242a5412d825a119c619412d9866322c38f812d1b061b540378cc303f636fc39182b12582208445f8dac83f707ec6198c8b0e3e04b46c186d5137201bc66197b91e2e5a643fa87f911121bea158d6fb179907ee6198c8b0e3e04b46c186d513720f2c0378cc31b861ce445492c12d321d8c6df412d825a30cc6e18c8b0e3e01bc66186cf0e7222a496087a32d3236fa096cdb90be217dc1b88dac80df33f40378c8b04860ea41e58411068e0d746198bcd149e370a037cc8b03f633f49b887f710ae0da41588d9d16720f2c39e806f1b7217dcba48dad2592595439184d080df07ec67e93710fee1db417f8dad049618240fd8b390c3a01bc5e6858b0b5a3584b04807b02590bfe0fd8cfd26e21fbc43182b11b3a2ce455c85f3116214ac2c585950bb618a46b08611060e17541ef81c105fd0ac60fd84d3056236e467e8c8b06d21cf496485f10c5a36b2158c1fb191618343928dc305624a9c61942b199fa4dc496682b089a7370c36686cf0d96360c619885d1b7d07ee0978cc11b3a183455c852f2f3615a41f08f750ece07ec25644d19b7e1b2c6e144b38d9a370a1b8c62d1b3903ee9bf83e706e2143cb0581d712520e9c110825d317e03ec3e344679b8633f41b482b1100e4b04b808bcc85630da416883c7078207041e782b085ff322c158c4bd049618241e581f3025e07d407e80a505620d1c1ae8bcd186602ec13a8a3106f636fc3fa86d305fd0d360998ab508cd040608084b285971784874422d8f0a134426984f3013603bca1c93f9045a09cc165834d24c524d620b84cf05725e4405445e58a0217923e7c71b13e112d625a87cf12691a3e04c94a888e3525c23892210d1e46fa52bd90114ae63fcb6f8bd894af2f24c7f8c308f470f2c3d1487ba9c2213c27048518bee04cc2c8887b06ef1fc4428837680e318240384a538d9e584a1bbc3770e0a5b3a528c34b149d0a6e367829a949f09d4439941530050a0e1418281006d28a608790be82bf28a40af8cb30b2232ea521ca43058a0aec7d14a439f7a0af48db48798cf2198cb3d438d868663d4521838d10f12916035809b09e24cfa51fc765258528ee0fc81f5023a634a51cc229317128de60b96c118e5287e030805b308d211e50f848309223dfa26ec6d1087a3ca4137988510761f1c36b82c9014a5e0442384dc946b1c74b5e44bf8c1212fa518c72324c114d613d83690cb6070429a83c72db2201a516cae305a22c1a514c15f15f9289e2bd8260944b15e41304a2181a603441f5498b81e2262a270c4e10e95085610a82170ea5287e8b3848b1ef92866b12967a942758942604103a562040c048484990922b8a502d1c109ee471a3a4c71f300d003600681ee828f11440a3867886231d2418884ec94070b2439449fd8e4249c209ed52b154e616c09e49f980c200da4facc4f04522bd24f9c71f16ad27c638e871f18e527b60468926925f24bc57149df84f22f324eecd9f0bee36ea4ebcbc30bee2eca497c92f160d27564ea8bab0be62ed24eac5f11751273e1e69754939b344c2fb8d1e93932dfc2fb8b82938b199c13c89c484ef19b453e85f7139a09dc4e449cd92e209e43e449c984f62d4a4e2c66704f62d323e7c0010f9e0bd484949c18ae2522a4dccdb90bf2360a4dacc850bee31da4d8cd170bee348a4abc0fb062d1f4e4ab87d31829267e68c899e87d334542fb8d20836f0b440db83c6805f0fa4476401b803600bc2319862935f098401b499f9a1a17c4687499998f231bc638462f8c5e61ba4c9ca5325bd2646337898d806a52aa30bd3710c2e624a001d47131be000a3ebc71b0da609ec9314551887a15421b8c2690fad059e1b8816681970824065459f8662167a256c6eb095906de13d81b6804b0cdc012423fa3066214375823f317e14942a6440b8796003caf8840a93136594b1248bf879659520b2c5ab02c9205e1e583a9048610420a3c70f028e248209fd539027e116a398c52f0896618422dc45b089622fa0b2d52f102e0594c0e8731089619f24c1d5190cc90cee1f0833a849b183433e81473101040e081831a847f08fc126497da72a232a4bdc2f5209d18cebd2863307e65f1a4b8cb470bee2d124b5c6e50f966104378416787d2059c1d34969a5624ab418b4965965612c458e495f833e16224accd7f1b5612c46e049578bf217dc60346e1b17618ac370495585a2479cacc872882db01640b647fd913a1ff4c434953ab96075a4a8d3b503ad253e6bc8d6d0b222c724a5c65b0cba2f124a4c10b0a4d01ce4828072928f1c6ca19490b92163702370d6650dc1250639e873919fd24fea5c893e92534994494493fa6ca1d4a005c00b325924d63e79082925f0b4459d492b8bf6))) (q (ReplayFast.packedGroup 6 0x46fc20989c104d6017c01b41cd820a3e74084914f030a4714237817102fe42342bb811b03132f1c8bd40d581d60b1404040b7820a3e7407f90370076042407580b701aa47140e691c704da45ec0c4807f04e315d4237418984da470427c81cd238e042c8da8325020a3e7403280ff206e0254084914f01d61dcc0c4888103fa44a2136c0d5238a073411ec573238d073606a91c5016e042c8da83250dae04147ce806501fe40dc01d80950212453c07584fb040646143c5888126764d643c087b9047a45ec1368719039a4234a379438839b04248a7820301fe40dc04a81051f3a13ec075810b236a0c9406a91c5016e46fc032918526b21b5c99d823d22f609b40e680cd1d4201742bb90d30ade3dbc130810d006e108c8e194ef05d24b8a136c105021215dc237423d9f3a210c237857708e2470206ac0eb0216041407f90370212453c05b91bf1f3a00ec247847701aa1dd43c091b501a600b405391ad04570ba4a8e41898eea1e043b980b7237e042c8da8325020a3e7403280ff206e00ec04a8109229e03ac0c4888103fe434c05484cf2386072e2f081ce831313e427a91c112de470a06ac1cb0ee902de08591b5064a04147ce806501fe40dc01d80950212453c0758ea1016e470427c80d5238a122423b87730eea20bc37c88810f0246f410181fd03fe471c89490d30312048c0828109019a08ac91e8399144e18fa115c123019a15ec23584130cdd073604a8f9d00ca1e2c0e5c781236a0626a03917881ab04248a780d502bb080c0ff91c70aea434a06ac0b7238213e408591b5064a04147ce806501fe40dc01d80950212453c07580d1230a4d6406a8719136605c423780ad211a05ac5e340d5820a3e7408582c5236902de08591b5064a04147ce80ff206e00ec04a8109229e03ac0668ea1083602dc2b985770ade471c869846f09f6080c38c8f6f0566043413089f8816f042c8da8325020a3e7407f903700760254084914f1d4247140c280b70afe434c06a84f5132e470a06ac1ff083603ac06687191ede0acc0868a2513f102de0828f9d0212453c8e28185021646d4192806501fe40dc04a80eb238e18ec27d8203260502b68a78f9d08de05fca21908c80df02dc0ae81cb00de035405682d10ee20d1c1b686f10dae0a6c32e86e50311072e056827081ab199c056c15d015a01bc17480d5051627244b58a4f05ce0d1c32e86f10dae294a06ac15d00de02dc1e891ed016e05741b680ad00de0ba406a896b122a0b4432e877106820a6a0aec0b706fa02b40de815c816f08ac11e806f016e072c1368a51039908ae11e80ad04550b9e05689cc851702b41f4423d815a01bc145899f133208f4173815c8517030c18080ad00de26c414589b486031cd41d6806f05d202b44b585ef0e661afa173ca5113a90a2e17389dd14a2275a142c3cf2a4909c618380ad818a02b44da80ad019e0c02136cc3b0bee30e2056c5ef32c202b41c080cf0db102b6037827b0bde0f2c056955b2caa01bc17482e713ba0b4413886f1307209b2138c06f05d20b9c4ee82d124ca09b61438e7e81ab2f042fb8bb0816f32442fb8c92815b0f2c2f780ad2ab60352056cd6f072e1e8c138406f816e0a2c06a80ad050a09b4037839704e10a2e142826d015a17bc95395e70e1618bc1208355051509b613680b786e202b439083cb016d0dc605685ef2c390a163e985ef0c46031486040ad815a0dc414243c383ee0b24a9043978d6227521c0cd9b0bee36d21b8c0c50526430217cc3d102b10b9e67285f719e50a16056826d818a09b213bc3e701d109b660e85f7185508ae64b85f7193107365b185f716c902b639085ef015a188c05b415d8d060b9a05bd65502b902b61e680ad05f20e5c36b83710f9205744b896770fea225c0e681c10a6e02da0e6c3cd0f922fcc05682f906e225c4b3b87ef26a21a9c13b83c3114a22cc1e7978712d64d9c6138851183102de0ae85ef0bd6657c1ef40ad872e0f343e9815d17e617bc93280ad04de19fcb5583810cf6116400f97ef0e1e441420681cd09be09b2056c3cd02ba1f4c1ef86d706e21f242f78741250e1fd444b80ad0cf61c3c32b91050d821034255983a815b0dc41e688e723ae1f2494387f1103a1fd444b815d0fa60f7c4b886d70996172c2f787410a32147437785d1045625cc25986c1095602dc14288cf0ba6096ca1384671246290c3d088450f0e02b407880ef07ed12ce4b9865d0f96309a115c7d30a3a14642e886ef0f924a1c3f8881d0fea225c0ae83df12e21b5c2e585ef0e8217dc4b6822b0d8219743e58c188457239c8eb84cb095602dc14288cf0ba6096ca13892308ce290c3d088450f0e02b4078822b07ed119e39083d5258502de05b845909d90f7e61485f718350e5e1e686f1308216fa1b8c3cd17ce17dc5f44307989617dc626426daa1209b429f42ff82ea25f20fdc0c51a5633141e88cfe825b02e43e3406f80de0d74ab4406fab420cfcc42404d99fa07ec096863700de34a464581fb009a330c1e881591372360c25982b0809b07ec1498dc31b061b340fd83cd191601bc694804d07ce26e4266826f05620f3c3a886eb1512200a158c71f0e7a1d0c40684cd04de082ca418347059229720acc2b1025e4dc43f787f126a220740ac94828563183c05c83cd134a07dc113897483f730cc645806f1a52) (q (ReplayFast.packedGroup 6 0x110c26594772fe64704502949680a3471400f91bf00a23e74247806d00c64a248e29273025e018c00f928900a246fc8e28f9d091e3a8c0738141077e1b3cac98d628283007c8df91c500a23e742478063251219c417483cd1f3a0094b4388c1301640da073c67100de4b24ba2836525b25c7200fc0ad01ce09f40f1801f23823e7401284e9206e137c8e1813b8916038a073c01f238247140738f9d0276009427484df206e03ac8e1413b803e47042448063004a02b4c39841d238603acc549037106a07843df914f314a5fcc8e340e780be02b40464083a62662a200fc02300c6017ca12841b08be217400f91d7015a04ecc3a803100c6017ca12841b08be217401280830cc2249c172955928a2422456940839d42047a00fc06300be509420d845f006e174c00f860f10ba471420d80ad1d420b547ce849301065f545c78b930b1e4a245cd40838106039c19c873e803f018c750801f04be0f5208ec05f023a05040a44051815a0142031c0ad00c6060c0f1d7a50a4d063ec5491c08307060c0c791c308fe46fc20b8541004a3ed40f69037008e133c2208827105a20bc3be98a91086470424e8f9c831f018c05684fd0a4e063c2d391c4831f018c27e81830b1655742608035004210220c1c9970306128c7ce8063015a1e3c8e0855f238a158402f91c3004a3a84075922d206d060e03180ad0f1e157c293850325121a7c34380db818a0132031c0ad1d42018c8e28e29089a017c2ac845513ee4b0c1e69457011a036a0bec2f512f9036e7ce892701b505de0c7927882eb51048944063899615042af806303c627da031d1bf10223e74031914e81d71224071c41909e259b442140db892602de0628b9a80c712440798041004a01fc3b987750f3a20a403184412382004c2bb815321a50096056817101c6453c0758f9d004a47140be81830426423497d80b702ea093c4e992d70ce214bc06d89f7277905d6071914f004a03ac7ce91c5030642340f18ea1250502de75080ad02e2038c8a780eb1f3a00940be8213238a060c846851f13a64f2a042c6ef2369009604280e3229e194c0758f9d02e20094248848b237e470432385770c1e434c0ba908d03c6157caad85c8804b0214071914f0ca603ac7ce8ea1016e0094323860f0aee434c0ba8961211900968e4802303ce40dc0758f9d01da019404a80e3229e05c4750869f0d0e2e5cbea8025237a167c8e3872f06b20eaa05bc1e7206e03ac7ce803b01da038c8a786ef0a0646d49de80b7099652ea042c1e7206e03ac7ce803b01c6453c056847f09361284011851502ee1bbc04291b52faa46f41918b4305d209c617682f5235a60ac8bc41778a3246fc8e0847f03ce40dc0758f9d007603b48e481a3106220e43c0877d0152029c41b84cf05d2249c8e18879051259ea075c17129ba038c8a781770c96471c8e2817124f246fc075849d238262bc4188829278e513484694cd22f107de9e3914e82ef038c8a78177278e42320bbd1c502e249e48df80e3229e02b4097817721a6084c40c89d32a7a07dc30782712386028c27e836309b509c68e281e7206e05c426788912512253a0fbc171025e038c8a791c502ee434c056821313a620640f3971303ee0cecc1441e781c606268a781e703d23a843a54185867e0b820c0c577238103ae0b8809081c705c405680e31f3a03ac869817327824232075c17101c63e74a6e80e31f3a02b48e2818101124232048c0ad0121038e1138075030a11bc8e2857700ea089c0c291c504e205fc846846f02e20b9c075821f01c6471c101811b01e62f1c03a917b237e46f48948a05238201947508571060240dcc3d82b281d70b9c03a8227030a47141388a05238203ac0bf908d08de046c0798171015a3a842b897f9031240dc04e80570ba65dcc5e385a7237e45ec020949710721df4040899113d906268948a052382471c10180f30076046c04b8065015a2f1c18191bf292e24d499d818923850b9e03a8227030a47141388a05238e080c0bf908d08de03cc0b881d9206e470408d803b05ce470c5e38303237e62a4267966a85cf025410c811b00ca02b45e38303237e525c99d8189a67e0c7432140eb80ea089c0c291c504e2471c101817f211a11bc08d80f300ca05c405682e7206e02540c48399178e46fc18185772382281418380eb2252073c10c86431f6d03ae8e3820301e603aa183c31d267e4ceca4b40eb838203aa181c11b178e01d42bb917a83130b9c81b8075044e06148e28271238e080c0bf908d08de046c0798171288a60a42bb91c1140a0624075c0eb060344a48de803b012a471c0328935292e470c99d8a93267e46b41918331236a0c0c8e442e782fe423416bcea103da07ac3a542b3a382025c8d6887724462a4c9ba801300224cec3ec82d708d60ba4a13917a84fb129413e429b83a2453a145c4770ef21efc8b6426d8afe434a0e6d665238503ae5e391be816f0b1441b40ad821603fc08291b5206e3e7405680b7058a232a06ac491237d03367ce848b238102de3ba8781016e47240828f9d01fe40dc01d810b236a03ac0539407005a45e4174951f235902b60828f9d00ca03fc81b803b012a04248a7810b236a03440668ea102e20614237817f015a4714846811b0aee15d48e08a05238e080c0e680d50ee64d6441786f91316525c23591bd235a) (ReplayFast.packedGroup 6 0x3e74253989f0a4e471c0759037009e020a023c0e7238203cc0e687730ef220bc3df8025015a07448df81a323921bbc0ae8175236a190c9c9804683a313f401280ad083a12841658527238e18dc21841cd81e6007c846803d23820094245807e81cf4704113801f211a0094894811103fa039c7ce803d01e607343de87bb26b21ebc03f81c5023a45ea0e6c2272382039c7ce80f3003e423401e912903fa13f401280ad045e18dc293847f094201fc8df877326b220bc3ce81772882525c86982211409039e89484fd003e02b4253989f0a4e471c32680e7206e013c2274143803e42340888025238a050ca318f9d035305348df4183803e423426584e3227e40da0bbc0ad0c8613f400f908d0f624adc0bb91b529220cdc2364177803e423408881fd0f6207142e580ad0c8605d48e48177255647020bbc1fd012e01ac27c801482eb009419c8345236a4e4c8de414d883a015425191508287007c846811701e6629416f91c7237e15fc93b91c10b9612241cd411783fa007c846811121a6045c7ce80f30fce0b7c3d891bf038a04762e59276822f089c00f858b0372434c8468111004a49e48df946328fa1e52075c4fd0c6e028c00f908d015a010c075914f0ca61a1408e80bd041e46f419e83f5235a46d417680a7238a1e0c99d98af022d04768e286f7022f265c8df40eb812a13dc035801f211a0094056820301de4c0c117831d0f7a190c99582190866434a073c01f211a010c04a84f700d618dc01281110412039c8e28653229e03bc3b0924b26061eec174831d0f5e071495b85cb059a131c0a691ac81cf007c846811109ee009430a85cb24ee46fc06ad8af2eb6518a065d8b121a502ee2e7962e8113010423b4047843646f200fcea1003e011c81b80ad00ae020c0239037003e07ac75092608107193c05d4063a4fa3e72023c0892252076c041914f00c63e7402391bf00be007c75080cb243a4712065c09f01da18dc01280ad019603548e0848910861dd43bc87810f7e08bcc528201238e46f4280865906f200b68d6802d2369035630496870dbd032e01d80ed1d42132c05492810f0a471c3df98a48113020c8a780631f3a00ec0768047237e007c31b80250ec21ef43dd935926561e0442180a908fe132c04484932389022600f80250c920e8c8e3819321a6045c187408380c63e7402391bf003e07448949567048a03b40328637004a192c3299277238e47148e180eb0196173c8e0831d121213fc11c4063803e011c8df8063015a09f431b8025094605dc93c92a521a6050c8a7839f0f7a4cac08e817480c703bc8a7824524f1011e02380ed01de07dc7ce4047803e011c8e2806321a6204431b80251f3a194c8a7839f01aa1ef2031c047238a007c31b8025015a064c2ba91c701123e74329914f040608bc3de93590606210a023c0ad00c6434c07380832252162c023801f0c6e009424781530eaa210c26591c30ef213f43df8761229e192cc959567250a1602073c06321a6007c0568ea103a2076c8a780891f3a0bbc94091c6810702247ce4063803e011c04188350f0a018c05491c10996133c0e64083803e18dc01292a10f7e51041cf829b2251018e20a8481008e18dc01298af08d662a48e380c709f2470c32591c9229e0e7c92587bb0f021bbc05491b509960bb450e91ac803f00940568ea1003e11fc03191bf0106039c26584e3206e011c0a98f9d0112434c0c180a90f064caca20912903b613820c1c01f004a11fc07384cb0106138c81b8063237e011c0a98f9d093a470440891c5015a022486980c101de58ec8a7883503a24a840ba4153908603b4a5d40e79d42039c0f2914e81cf020c16b903700c646fc00f847f004a039c8e0841502a647144088f9d108623043b982e9105e55dc8e486ef04e246d20a9c063237e007c04184fd015a0b5c073858b09520224c95858481cf40dc23f80250936127494291c51f3a172c42182ef0ee6471ca049623225207f4c79826c8107018c8df80ad010602247ce80412386007c23f802501ce40dc42180ed099e52ea073c08301ce47140c98575238e470c00f849b238213c405680891f3a018c8df802503da07840ec914f225217a407985cf29d62b2c34386ef2fa9039e05680830112018c2c5801f0952039c81b8f9d237e07848a782ef0afe471a073c0ad010602240318f9d237e470c01287548107434c8e1808301ce4712041c01f08fe0094408849b1f3a020c8e040e7a1a6470c03191bf003e11fc01280e7093a4704c548831106a1e049509441225207440ec914f206e011c077894281cf434c8e18f9d00c646fc020801f08fe00943aa903703c207648a7912928fe11da031c01f08fe009425184951f3a470403190d3132e470c041c0e3315240dc41a92a103b205d2031c997003e12548e084a31f3a11fc01291c300c60764071903680c702b4031801f0046039c8a7912903fa12548e091c309e2128c7ce80f30942471423f80250106471c280822101d20c74419408381066292073c05f0236039a0a0c82f0f3a11ac009935681cf06340a4401f8e6a007a06ad3592759014605684cb099e542ca5286432385007e073806d00a2018c2e481a91f3a007c06a40e780a2018c2e4819321a606a47ce928b229e007c8df866d092201040798025015a01fc3b98775105e1e7441481530026))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc2e59129039e434a065c01f211a00b48e28083237e15248e380032386009405680cb239237741d29037013e133c2ae8117822244a2065c01f238e089c182818706f1020e031802d238a124c079801f211a00f48e38223015a14041fe802d238a11dc3ba8781010640dc05381e711d1020e3ba92f30ee64d849ac80f3003e423401e8065044602b428083fd235a0f3c00191c3004a0274a1383a50bca0de417491c921120c748da83190d1e0b6cabc801103fa51aa023c8d10df21f92016c02d238e15cc8e08047090646fa023d1c70a02011c32480ad0a4e00b400191c30ae647042749037010652040ce80ea8107122c7ce402d805a471a028c0ef01e6226481b402d8ae6470400191c3003e00b484640478ae6470400191c3003e423423f802d8aea62a408b90d28007000c016811d047900b6065903700a2453c00f908d005a46fc0258003004a011c26580831f3a45ec0a9411d80a2453c10180cb206e007c84684fd01de000c01280ad093615dc01f90d30f3e3f643c086370306149a065c4e30195045e9518a64819701448a78003015a3a84023849b0dc64a14a3b81dd116d01467508051017b534c81b40518006056c7ce80ed003e423401691bf0096000c05180251d4213f432980bd22f6054c26580510b6a0574108934f117e131205ec01f211a00b48df804b0006191c2b984cb238e032c054407d861e1e9c41c9496805b0744001c01f005a40dc03e804f000602f48df84e50932079205ec003084614140a19129017a471c104801f211a04440169037238a0094a318795281207142e584e30981000e05e91c7238a470400f908d028644a4088802d206e009406a8003237d01f605e91c7005a40dc2558ea11f3a01f407994d3229d02f6016903709c605348df85dd0a0e007c8468143225204440169037238a009475094630f2a502408b914f03d2131401998c30b96071405e8205040e142486991bd1f3a522c0f84117803e42348e281432252044401294630f3204741108116829b00b40019036828700b481b8143238e138c27e91c503a6453c261863b003e42340128413083a108c8df91c10a92120419741438bc2071a016d1c5003e4234012802d229e07dc8e384fd028644a42f09277237e15240e590d3021e157426588cc828700b48a781f7238e007c84691c5022207f408b8221023a1e641ce8143237e1eec93b87af0c8104763de8176805b4714051801f211a00940a68f9d01da06a48e08489108608b489482df005a04748df422d829a3e7401291c50352470424488430ef2217c3ba88290ee620bc255825f238e007c84685e124ee46fc2a4841504e23d120d4c4ab029a097c8e38f9d238a06a44b79128835303b400f908d05be38548df414d829a127411692aa829b007c0d491c1238a053413390d3090208e2133d1c5003e423401280ad032a022c02a91bf2a7a1f8a0a6d1c5003e4234012847f029a46fc2a4823921a60654944953d018a2c9211cd1c1082a007c8468549044e009474f8ea30472099cb1d8f45018e10cc3cf87a710522184138ca170d46168a133c549008620c441a882910be11042d085f909aa4b3a11cc815254662ba0fbc4ab04be007c8468043238a00940568ea101de080c31d9493045e132c0a687bd237e4cecc5791c1093a07da116c01f211a471475080ad03ee137c8df8549045a08e44f5425f9f3a03b403e4239a38e007c84691c5237e1524b4a851b258619c40628d451b2a123c31d8f9d032a453a116c5cb003e4234012857f0bc2434c89482050f1907de28292850a4e213c45b407da386471400f908d1f3a00f401280ad09fa01f40fb852708fe01fc3b9882f132e47148df98af2cca47020fbc01f211a00f401284cb09c6137c81b91bf091e054a03ec51b0c6e471400f908d1f3a00f401281f700fa1de442f89972b1646fa0fbcf9d003e08b493b954903ed08b631b91c5003e423401e8025237e123c2a498e683ef147c146845d0cee249a0f6d94d00fd079e031801f211a010c01281531086230426587730eea20bc97981e7236a018400f908d004a1bbc8e481ed0dbe4704133841300263cdc23a41eda39219dc4cb91c303da470434d927e83db106413341e785d20184176939f2359079620e914b2509078e2bf81b881971e0c995803f803e423401285770195000e001801f220202b402d84e5083a119405195d103c600fcb7b82830ba619ea0f1c4e53189000e05684e52ba20f3425095530006156cb4341d18942385427e84df008e0dfc8a741cd83a640da0bac095003e423401280ad021e083497e8433063a1e7c3428781227e453a016c01f211a04443b9877528121e0401681c482bb007c84691291f3a03b40888025015a46fc16f91c50dc645ec42187730eea50243c0802d038a172cb69402d815a082410391c7237a141c20383f5005903ae869801783fe007c846810f00ce03bc021809b004a02b474f8ea314ca3f643cf932b254218dc3c092f30f7a44fc09b81350996133c2a091bf00aa128c22f97f30826471c11680168107007c84684e3030640dc3c18781012a03bc99580eb2252020c2bb80e681d70094a2090d3033a5372041c01f211a020c2ba80e794ca434a041d1c100d6007c8468025015a471c50282030f1610cc18e90d30432190a023d1c109fa02b475080e7008e) (q (ReplayFast.packedGroup 6 0x13c25b883f0ebe094412a91ad2ae61f0c20083fb29a60c6a027c0ad013e0e940018ea1009d019e00f908d021e000c8e1841909e200940568ea1106220d441e92a1096e0c3ca209941238e44a48de809f074a013e84485df12a500b686991c10006470c00f908d004a3e7401e80cd009e62a200bc01f211a434c00191c3238213c40128017237e133c81b802d1f3a45ec0259497009f20d441c92a10efa1a84219402d803e42340878003238613c4004914f004a013c0e9929522524714102848128c605043ca401789964704004914f015a005c81b802d1f3a1ddc251858700a3192cbf9402d8006470c012813a802f0624004c0090406000c8e1801f211a009401691bf0096005c03e805108fe129c24d8f9d238203cc03f93591489014603e802d237e002400191c3003e42340289037099e44fc3c18781265602fc01f91c080a301f400b802d0012080c00191c3003e423403391c100a2291406a932b011645ea033c07d002e000c8e1800909e6080c04d8577007e434c950806701064fe206ac0170012080c00191c300a20a4452240cba8ee4f84be640bf802e000c8e1800909e6080c04d806b00a21e2a045cdd501cd020e079889880fb00b48df801f211a47142a4807d2a7a123400491c50c76184411395651a7901f600191c3013600b48df800909e6080c00b80cb1f3a007c8468549082e009423f849d064e470200bc0bf003e423401691bf0096000c8e18025002e434c03e8f9d0106022c2bb91c122f607b2045cf9d237e0024113801f211a00948e281bf0c7615242478b110d262c32041c01f211a00b48df804b0006470c00484f3004a11fc03f87730ef220bc42f94972382126c8e2863b2b1101f600b90d300121844001801f211a01f408891291f6e073a03ec01721a601f48da8083235a0cac7b14083802e434c03e91b5063a00b48df80090006470c00f908d004a028437791c9066246f410f88b9238203548e28dd5206e133c89f9503034501f60568323063e0c948de91ad2392028429640178006470c01691bf003e42340048a6501063e7400b90371f7e007c846810f0006470c279802508fe127403e91c081074a843bc80bf005a46fc01293ac805b0024113801f211a0094016847f0106434c0878a650f3e4cac97987bd011602fc0bd839f238a18dc93e8f9d036a00f409b85410e6a1722045c0090106434c00f908d021e00b423f8003238613cc101809b004a4bf47b780f3236a0bdc7ce4083805a49f47ce80638926122c0c091c4805b00b48e280632252027c04182190116282c7ce408b8006470c004801f211a00940568065007a03cc03f8773105e058418e80e909fe063a041c01f211a009486980831f3a00f4079807f010b24f43b9408380c644a401691c50006470c93c80eb206e13a40ef81dd0b565a1c1e24063805a471400480032386007c84685cf0736629c7ce87b124f24cac0ce80e6805b0024101801f211a18ec031803d0515002611380032386007c84691c7005a471400484f1238202140418f9d007a11dc3b9879d0afe039a041c227238e00b400191c3001213c48e0801f093a020c8df857f003e42348e28549044e000c8e1802521a606e40879635029a40da042d1c5003e124c7ce8083091a46fa041c1e324f1002601691c50012124c7ce808324fa46fa041c02d238a00242498f9d238e000c8e184812382050c81b857f01d5002600491c9010646f401691c5003e42340428f9d007a11dc3bc87bf0239021600491c9010646f401691c5238e089c00191c3003e4234056808502a6022c1918877236a0064171821d044245e489481b9022249e48df8673082e0e7450b882d0f35054e8e3806b2382019c136408581ee0212045c0092392020c8de82010006470c04d88810f72022a08ec201011700949c980848013020c8de8201005a471400191c30136007c8468331001246fc08e9037008603bc045806300ca0572045c01f211a047481b80ef010646f41988201005a47148e380032386026c0458f9d00ca122499f91c10fce09b2045c47f003e00248df802d238a471c11380ad00aa022c0dc857f090e470208ec009237e471c0568ea102a611fc280942709d204720a9c083237a0cc4100802d238a000c8e1809b003e42340a98f9d00ca00f4079815da5d611da0a9c009237e471c0568ea10a02509c27484a3023b0f3494085268013020c8de8331040200b48e280032386026c00f908d004a10bc2a480cb1f3a0474004806b2382053481b81432a7a1274511414d899e157208ec0032386026c01691c5010646f4100833101963e7400f908d023a050c81b80ef099e651c3c5414388fe3efa08ec0032386026c01691c5010646f4100833101963e7400f908d0a9210bc8e3811d01de03dc81b91b50286209c41781a3238212743cb84eb22f219fc2b587b68287000c8e18417003e42342a4804b142e110433984cb02da45e208ec0032386026c100833101963e7420b801f211a15240258025267e1e2ca86879910564d243dc84410996133c81b804f30ba0ba49c99463236a0044ad883192359032e032848f01e64bac0444083805a47148e380032386007c84680ad044614041fe91ad010646fc0258549082e032c7ce8065091e03cc04487730eea4d6441288290882133c81b809d074a47243478fd503fa) (ReplayFast.packedGroup 6 0x1122081cf6909063daa054c27b0999027e13c8ad4811f1c7c03ec07d15ea041c0478af680fb02a402a96ed15de199c579809f15da1b3403e8af10f82040a03ec72100f9043e37585130c62171203ec8bf00f9041e39680a8811f023c081c73315d5015628d872300aa22dca7083cd0a2e426a05ec0bd09e613ec92440bda48e13d4927408d961e2c5c2588b0a80ab3e54062808d00aa147c313851b017a64e401186092d0e0f2c1e682b70caa5ecc49483bb020e47ac4978fcb22c2040c0bc83a321fa19fc33c811b00ba174a083d687079a03ac08183a30cfe19e402e870f0cc6174ca68954c820741ecc14844f03de6194c07867e81f705e488340eb92ca2cea073c6050491038e5958d8d0b2a353a046c5b101190356c02867a811b189c05e956480ab147c313851b017a1c8c06a808d0cf619fc388805529aa18142dd8654811b147c02985250119035628f891324f219fa066d16f07de48ca065c65d14a502f6a5f80bd0046158a05ec6510e46032ca5f98a3017a1494378830b2b2d032e3919282817f198c33e40bdad56194c325867b125a19fa05dc6d5115102be3919650815b58d451d409f813e23ac499409f813e02a60628af6813f1cd428e88eb07060ec2048c7510a3a14442a6408b852e000a041d93b2fa901f65748ae700de2bbc579873d322e227445a80830e66166cc8b8af300de1cf44bb806f15de2bcc39e9917113a22d4041807d2585020e937808280fb08a4c8b858b00de1cf444e88b500fa16cc041caf724b6030c572407d8e7a01bc1149917119221fc577858b15d601f4576876901062bc4b62843b01162bd2041c73d0452232443f807d15da1da430883ed010627d4047c6b31581022e307873d1192215c47583ed0c22020c57896c520d610bc097867f0cf20a9c3a998772e5e1c3c388938111fe174a041c85d15ae23ac39e96f70cce10341688ac104de0d2c931407d886e5d4c37e97e92d8a14a42558611152e2bc2033c215269d018ec1793012921013e30783cd01720f0c383403f98e2013c67080491a1e00fc60a806f02b25cdc158404f809e364401f8c1500c60f3cbbb807d0e3e299c39983cd325a0fcc0334049809201f65d5807d1b22018c39986ad1a7901fe047810280fb018c399803f182a34f403e8d8f2bc25aac31c80610836217422f407d8d662eaa033c03f182a299c03786f12f4a24cc36b85271b26359c07f865d0d9a280c18b4063818a3652017c3e7005e1d42027ca670f95012601f8c1506ba0f241f0850f2c160f9cc5f821701f6255a01fcd9314ce2eac638827519c20da494387ef26a21f2cc1a8d91079e00b632e939914a5009638f8106803f2e4c2c88b8e8033514c41b4017858e10a400b82c505823e5a00bcfc505864652004c1912b35000e0168017000612548df4003805a11fc00c8f9d0012453c0128ea100061dd40314003803e423401f91c50a92009400c8f9d0006470c20b802d007a11fc004914f10524bcc22084cf206e074c08b9462807f00b424d8016805b00647ce802d237e124402491c700323e7400b8009229e0094750804f007e4a843bc8063908602f2027c02d237e005c004914f003e423401280ad238a54f42a48b0d009e132c1229476809f009400f802d211a46fc8e285490032000c8e18049238e105c7ce803d0012453c2208827105a20943be82b9108607348944049805a46fc00c8f9d002e007c84680250afe15cc2bc81bb238a159c2a4848f161900b600c8f9d002e00248a780032386007c84680ad1d4213fc02490d300c640dc076802d092647142b98647238e132c279820d007e05d43cf91290f5e02ea016c01f211a043c01180191f3a009442187730f3a4d5ca209941041a44a48de91c706f2013c016406389d2016c0654049802e13fc011801f211a00647ce803d0012453c00191c30136009405682130afe018c9ff91c7063a13cc02491bd041e1d5c0aa91b52faa03d438c4049802e13fc01180190012453c00180ad0a5a101c1fa9089005b5f545cc40198012453c0ad927d003e42348e291bf0a92000c8e184170096005c24e8009229e00940568019032a09148699477021e132c09b879b105a12342204019802e127404840178012453c00191c3003e423401291c109e2005c00c819524f246fc01691c52a7a1524b1d883125124bcc5929463018604340f8402d832a537200cd1c11f3a122c00191c3238200248a780251d42038c05e4017802e007c84690d3021e000c8e191c1083213c40358009229e026c03e879f107a1e043d084b70032471c2e7912903a640dc02180a901e202bc3ae91b505d20944167970b23590066869801700fa1e7c3c087af005a012400c9128809300248a7801f211a027c0e9850b206e46d402180f101510066004914f042e02b400c91ad003e4234087949d0e9a46f2016d1c10006470c20c84f121a6005c033847300fa1e7c41e84b70cba1e84c54847f005a007c846810f00d6026c0568e9f1d46472434686bd0ba245e4024875d04ae01fc2e6912880ff01ac00191c30136007c846810f083201243ae801f211a012497987810012453c01281d3026a40dc13980ae80fb000c8e191c121a6005c03398a908fe1064278802d003e4234087806b0012453c04d8025015a3a84b75830f288265041be91c7225246f42e891790092))) (q (ReplayFast.packedGroup 6 0x3943f589cf079a5d440e741d781ca273caca874e81cb273c0f683cd03ae0344072821d042e088434a84e703ea23342d988ee83af273c0f689fd2ebe026c04a8099208a1a5496f803103ad07de04a8099075a41020f6c9cf017207b4965806f012e02640ff81f7148e27a450489a083ef025c04d873b03ee25e20ffc097013229044f28a09133507de38d886903ee5bbc4ca41f790d62034434871b1f265bbc4f041ed812e026c0f689ef150626ac7c9880b259621a44bc8a6a83db07b405c984d012e026c04c96d303ae44c20e7c1cf250a1c84b5b8589142603942f141ed83be188a024c0491f2a2af44dd81ed155a546c0fb889a83db015402441e780aa2ab2024c1e7009207b44ff809b012e079c02481ed151e283453d897910d620340fecf93137507de4068f9313fd07b67dd81f703fa07b42f8809b012e07fc2eb85d90e021844961809b013216a43a789e50dae3e4c40488970d9229d20ffd2c310d620347c985a913c907f60fe83cb03fe5d444ca41ffa586162c04d809729fe10dc2d9898e83fb026c04b897910d6203443287ab2e923e4c47941f79f764b0c4d089070b52298409989e903e354d47c9404983ce2a7c53f92c30b1616a47dd80f1009224340998ab283cf0a640f341eda58616a44cd41e78c0626ec55e89ff1f26202444b951b32c22ab20f2c6cd1579078e556951b157907461bd84cd160e04cc67241cd8e4a17243388ee6839701f49b88166838f16ac48884ae838b0f341ae91832f8e0e0a09fc3cd2f4a04fa0b5d3a7063505964ae808b13b104fe1f9831a802f24dcbd281c52e0e62ec49b893b004607140ae810b01fe072c0e680c5021204143e58a890e461bc436b867b0e1e108492a8017038e5bb422d8165027e2d3c0b581550abe12d20e6c06125c6475c22d845e83970f3451796870502075cc8c41c7a56661ccbe941c580460f9c3e581c703890726331842c838f0aacae38664838b008c0ae810901fe1c8cb5381c50ea654941d3857b02d6073c33c81c70cfd07160118937038a1c8cb538a1902ba042c0e481cb02d622ac37841cbb1765d920e4c02302ba042407f8723039205ac33c867f0e1e071e33181c683930714455802302ba042c37841c78cde07ba0e2c0230f965e9449d8767302a11f20ddc661325d06e611b800e8353388c3a541a384b6283a0cad2b1278e28ea02dc46300b60c6a034c06931d1063e099938683130fd432f41878e3627ca0c1c3a5081d0606763927482f706f4429417786ae1bb4378417588760d320b6d2870155005610184fb0029059e0ad88f5084e055435687cb16050576bd28a8904ed056e0628b0682b35d642f6408d811a2c5a047c71f041613343a1834704de20348c48312811b023436b88fb0b7d0236036815911f61f2c0ad8ad90286023c58a865d0e6a05741d8893300522c2c36688c311261b043b5808c8287613402a814282b70564047815b02bb0154588806f0bf2258c585415b8d9e23ec3e58b150cba1ca41688afe82b3031458c415582aa05645678733003e1a9430f8ad082b301540aa815d11c216fc37697a50e6a0ec454480e90a3a2b340aa8ad30e66007c0ac815b159105760aa8ad302b22b34399801f159223841c1851d02b72b1cc9c87c131762b2a0acd6ed02ab031456a41538bfa12ea044c48f01110146084805082a317ccc29414d879a18ca0a2c95f0b9104fe2288730822f0f3440140b788fe23f200fc0b7003e2b1205bc1172f0e02da00fc0b7127201c45c9801f16fa045c05b8b51127201b44288b8f0c1a5ba42d4813e822f045c5be801f803e0f3c49c8751325a12b208bcb5f003e0f445b8401f816e007cb548ac4803f05345c980b716a2007c08b8b8f0c1a16a4297856508d204bc5be977906d22dc208bc01f16a205345c98133028a2e44301862b022d05165a880b72e922164b34882325a62df208bc11716a1007e00f81450ea5045e46e811716e1051600f8171016e05145c7860d0b5214bc2b294450b0505165a88b5f06ce05340a88b92803f2d440a68145171e007c3158916828b05c405b860d2dd216a4297856508f6106cc0e814500d90546099977916fa02dc1e587212eda59545c8414d9f2a02da0a2d6ab04de3e54af092c32dda5aa4217858b00de2e3c562977116a1037e38f88a901be4b04217973b06f5050644f984d028a05040a1c85d028505060a883af06ba148c0a04145b09a21740a18523310a140cc26815123060edcb0e854d06ba0f24c5f81e91145050ec428503277a041c98898be8283102cc4285032306153203bc65d00ed04ee1f3844702ce1c0a08ec6cd2bf903c608e80f1190504760628c8516aa1ccc3568c5881e3269c3e5404b84f6196c367836905a24a1ca3a96610fea1fbc02587e1112e4d443e688730d861b1ca4180f1099e0cc427a82072681045e0e0887082230514acc9834815704445ba8117027633cc3588cef015661f401f40ab822e2dd409d8cf30d6233bcaf08661022255fc08e8541039202ac4f3413b8e66044208bcb75022233c43998116823b0444061873319e5044609d8141023a050c67881112d55050e66886ad16e90506b76813b99e6334435a8b74823b334467786b316e9045e3558cf2822301bc01f826f0e664b0cb548cd10b162c046208133271210bcaf08b750d5a33c2083c3c906ba) (q (ReplayFast.packedGroup 6 0x3ae174954e81733a743778eae802b012410180ef13661de43df822f0eea1e0489f85f932364bcc3b9886d00864d349ac806509f6005425c833101ce1cec30d409f840603bc4d987790f7e08bc46c8043269a02e404f40e787e2208c105809b0271035e765818081730ba44d987750f02646c89f85f9069202e47658ec724ea0cb419480030fa2477205cc31d07da0ba46be409f8092080c07789b30ef21efc3ba8781227e132cc5287730f3a010c46c8065044e04bc38c816109f613dc532809f244a48ac91780a7884610fa04fc075013e06d487d849b0119027e17480a50aee15c477192290dde21bc04cc33f2761025e3bf8795014e44fcc8d87430ff2025c08a81130bda5c0409c4097826e056409a409584d609a4bfc404b89e613dc88e9559222d00e61578db4806700c40278a0d161100c60188b251676013c584807d079600e4571816706d200cc58e80eb0c06658459a8849087a06dc04c937903824282019c60f00fa00cc01c8b3b15c61b3c0278b0900de1ce438f87430ff2658442481d0807300c401c885d0ed603aa01ccb35009e2c2403e835d007222343fc804b05922974137809680972cd401c888526a2013c5848031095601f402580eb0c06271ca90816680970d741e5860f01721864276816b29bd00e60278b0906ba00c4255803300de2c9459d84dd163a183c05c861901ae13b2018c04b059200e45928b3b00fa05540188b352a2609e444a8887149a4e8404a8b188063013c584835d00662cc459d891f0ed621745958b1d0f822c64223803132161bc2025c04f161200e4025826f1075012e01c803300de027c59d885d163a1b34025409f96762cd4365803300de012e03e84cd02b500e6571807d013e01f40b38b3b15c61b3c019806f099900ce02a80330c4a00cc096812f166a013c584804b163a2cec03e891f007214c40a9827f01ce07040b381b715c60d5445684bc81cf559c01cc03316762cd432d804f1612092c30483cb00962c74bdd80eb007207d405286e72596212201cc033025a2cd40278b090496072c59d81c103b200e44328887149a1f1c4244039809603acbdd8b2b0bae18440734033825a04bc59a804f1612092c304804b163a2cec592843d00660294c7881c100722cac0a892c72a5100e6025812d2bbe59eca704033825a012caef830d166a2c74592843d025e013c584824b039618dc03e81cf00665dccc69814920523c94817803904f208ca0e7cb1d0bf62cec3668b2b01d60dbc0a8412d96762cd40278b09049618241e5804b163a61540f980a5038204b49658b250bf6075459580eb039d07560278b090496012c0e594e12cf600d41a741cf8d9a10f4aa59528825b013c58483cb0c12092c0f981c116762cd40258b1d00fa2b8c0db815a809701240e5804f16122cec03e891b025a2b8c0ea8b350096073a0eac04f0f462c220e7c07d009e2c240e5812d15c62cec424837b02ce28b43fa87ef06d21f849a888730c8a0f020e5c04f1612072c0ea812f039e02e4c2a41cf84de01f40e7888d0ff2025a0eac15b04de01f41d087f51112146c0e7c055166a2cec1378a4d085e2c7479485a51649072e02a82868097012c0b34097a50e059a027c07d039e2cd402780970a322404046404f809e146c58e404f9676073c59a86cb0396013c595873b00fa1c7c2fa84b1115e212c9658b25087a135a0e7c1cb039e217458e41cf809e2cac02a8b310be2072c59d873b00fa1c7c48f86cd11860f343b18b250a561f2c00b804d0eb62bf20e5cb3b15c601f40e78166809f056c0278b3500fa072c0ea812f26e21fbc9a8807d1676303496581c1078e2b8a0eac2af166201f42ff8235085e115458e891d259617e42558ae32c1e1b544258f808397013c59a807d039621745718b3b039f294456a41cb8c06013c59a8b1d1676072c3b58ae283971cf403e82af00de1c7c3668743101a0a52027c66d009e01f41578096809f01f4300804f0a62059c39e81cf2f0a072a0e7c07d009e059c29886010e820904315899d167614d40e5d2cb15c5013e59d82af00de19b403e871f0e721b2c3a187f9101a059c0e881cb04de2124097804e813f09d456a409b8e3a523a04ccae30da228b4bbf8f28812f2c7459a8b3b0132025c5924099966a1c6c59d86cb16622c742fc87390e861fe432d92cb10920dec4a3812f085e10e43108b18812f027c2304095887a146458e4049818a026c04b80490fb6224c02a81e28093026c04c897f012e012450d809500aa2ab497a895a8133026c4ff81fd1012225c04c8a5b10ba078a04cc09b012e07f49a8873d259629ec38e85fb11861b440f34097813627fc024809b143626ec0ea897f153e025c04c8f9303e251d4402812f04de20743f481ce83ab026c04b8099137627fca3a827512b5073e52d85f903ca4c1a04dc0491f2a026a0b9c3331af903962719554813705cc072809b1252001c3f5417381ca24a404d81d72e2e03940b985e1043a264a0b9d7170e42025404c87530e9e61dc10d86d707d6178c0fb904111a60e2c80887150cae264cb2a81db03aa0004813817311ca059c48c807d14a6055204dc0e5012e026c04c81cf125244c20e7c0e5039e075e39081dd03be1d2a0e7c09b012a0264494904481cb026c04a809903da273c07281cf208a1a543a99877142a5d920e7c1d703da) (ReplayFast.packedGroup 6 0x29627b84f3013e0ba40528007132e599482d80c501ad029617484f709e6027c93282ed01cd0026052903305da47dcaae94f10ee6502407789c302360022077c5cb1d7e58bc89981b702e2065c002915881d752eca7840e7932e599406291f701af1244a78877b111e02ee35c8681014f1464aac409f85d24914907809f20be0bd417691a32a3e47ea04fc2e9000d0216377801307da13cc27b861108a6027c2bb808505d249548aa916b22b60bb4b0c84e3205502160cf857705d2495404296190856137c27181c10172234c1be809b23c2482482480eb0033124400c408587da4834042809b87de026c918409f87da184404f875281370fbc04d409f833e0e4c9b283b5024a5fe204dc2e90136001c82b409b85d20bd4176919d2a3e47ba042c3450726087c1f54069871e0494a0c4043a9e212443bd888f0d02031435c4015872a0b62009c3ed09e613dc174834b0586004c377801521e643c4877849b2ab21a5c15e90d0802b00549029193057a0a948dc401580ea15dc9018ed30ae20e34521401389ee13ec008921521ea15dc908401189ee13ec277984126020af49eb90dd23b615dc8ea400581de010c10188d913661dd43bc878125e61efc89f991b045e17e40028013002a13cc37e813902261c7c1788010802b0124009847f0136001400a820301de26cc3bc87bf045e18dc3ba8781227e17e426598a532364bcc46c8043269a0fb43b982e909720c741a480e702a6021403480d7240e252427f848b2451004600289b30eea1e04c8d820301de1de43df822f227e17e446c8043269a230c009847f0136005431b84cb314a4bcc3b9930f0f3a203c03284ef019213dc279861314ca1bf4503813702724c1c0088115025a039c1ee80a7013e0a7c34086a90096195c4a4913902a24852053c06511b2080c021934d13661dcc3ba92f30f0244fcc8d80ef0ef21efc11785f9000a004c27986fd027204b4277847f0136005431b84cb1292481a04fc47f1292029a009c005040603bc4d987790f7e08bc3ba8781227e17e4c52991b0ef6223c9798043002604d409c811512561adc04f96dd0d75027e39386ba8027080c07789b30ef21efc117809f0136001400a87750f0244fc2fc98a532364bcc4148773101e2364021934d07da019438f80bb115e4b04425812d01ce054c042813100260bc419484cd2d2e0f72009c71f0fae498c1398012826317e4174960f02c20c7419680d79afa029e89c921521ea035c8dd4013814e004c0988444814f01240538136825b012438f88af109602ec96080ef00860bd41a4811306ea0584098836b09ae029e21a875881370124002820301de26cc3bc87bf045e1dd43c0913f0bf2132cc52991b25e61dcc46c8043269a01943088227025a0d1c17a82ed1e8e0d2438c816109ee184c5038113013628d437e87f91096027c26b8435014e04d4299836b06e9029e174813102b6007c053919f2a3e055a053c345014e47fc89980a30301029e1a281cb2286029c8a241cb8142060610d870282b7007c24d807d033e3db2089c1370272044c38f89bf017504b6002820301de26cc3bc87bf045e1dd43c0913f0bf26294c8d92f300864d3411380e7079e0214096809f0dde5f6c508848b02b315dc901412d8086080c9a689b30eea4bcc3c0913f323603bc3bc87bf045e17e400280e70dde04b2042c085136504b60a9820301de26cc3bc87bf0eea1e0489f84cb314a1dcc3ce8043269a4d64113812d02b613dc2798a65030242c40ac9120830306049079665242506dec14838f306d06060c081512c3215dc9064181a1e25994877415b80920f3c3ce8065097201a454983d72356055c8978a2901ae437a0a9c049040603bc4d987790f7e08bc3b9940900864d3495b98a707a6184c38c412d80922364174925513661dd43c0913f09961de43df98a5040603bc3b98065025a0cb40348fc902c213dc0a4815302a205662bb913482a7483c053921282a3048c10c83db0aee3b4a0a4d0f1014e43ba096c20313661de43df98a50ee61e7446c82e900864d3409684f714ca03ac0a8814906fa14842bb90d0825b080c4d987790f7e62943b9879d11b20ba4021934d044e04bc25c83d71c8604b43e891b8825b0ba492a82a1025905260a881490aee42c20a8d1b921e6098c1ca8fd2829349543e8812d917a3a6c10c812307b503ae90791b721de44d406bc3950173067cc144005802a080c07789b30ef21efcc528773101e4d84021934d07da4d6446c82e900ca035ca72800501d61bbc76c812d0fa202e2096c04900d23f2427b8e3b0aee3b52075c6ef0e721cf4759832915260f7416e84f706fa094412c8ed51fa602e2002c7390e7a4d841748edd02e63b1417883291d2e0b7400282591d5d035e39d8a07002a26cc3bc87bf314a1dcc3ce88d905d2035c17a82ed14ca03ac0a4812d2a3e09743e18ef8825b3ae47608e57025a38e20a4ce911d0e39440968e3281d73bbc741951f1d6d035e00a820301de26cc3bc87bf045e1dd43c0913f0bf2646c021934d01d6035c3778eee81d7080c07789b30ef21efc46c8043269a0fc440f87ff103a1f7439d8a07002a1dd43c098a532361dcc436930f0f3a0fb4075893d0dfe1bcc39d838725de0beca6380c90c3503ae37f86f3070a28a405c80eb1db238ec7678e5b025b0e4c0cf821f304d)))) (q (q (ReplayFast.packedGroup 6 0x315c3e585bf1a96007c36b81431a9a2fec0658cce801301543e24007845204cc00387a90315001e09983768003000400886ef001213dc27980150aee0ba400e9265000e008400c85710719006630884f709e600542bb801d05d249940038021033e006401597f9024a24fa015c3930ea5006627b861109e600542bb82e9003a499400389b700ea290c4cb80c1085602e41be80350056478400c9208806b410c82c804109225152015c4f709e60054b0c84cb0aee0ba49328997018200ec17680eb23e900867058ebd05da3b4a00ec2e924060074a8f800712f6466200ed20305d247a443782eb0142466200ac577241a0054015810d024a049c09191411e0a0ba438a925523f20bb482e80ff284e14b491c9231293a1ec49ac94f0802b15dc90680150aee483478282e90ae200748fc82ed05d641748d0809d00b226ba00ec5710aee3c1404c4015806a15dc1748571002a06148fc401580423c1417482ed05d641748d094270392515a004c07509e613dc04f800924563c349098015003a418c04e80ff007a14b485692351e8e534c8b8403d85d20074831942700ae555401e91a705d649948ff403d8322046c714959a803b0ba417a82ed234e547c8ff4015802a3faa009c2130b5d002627b84f3013e031c0098ed7058a3b9c38482e92556001c4cb8e0f05ea0024a8f8e8e802713dc279809f0026029cb32401385d2001c00e87130132004a00ec6910afa1c52009c8e72065004627d84f700021844279801d00260ba40038997007a010c21185772486480483282ed242a48bc24880108087000401e82e90c2213ec27b84f3003a001c009906123fa0bb4178921109f613dc91491a5132e48fc24880112b4a0a22008c4ef11be130c20185190022007a01ec4fb09ee004c174803d249a0254172403d85d215f403c401d81ce4942009cf130aee3c2a000c4f309ee13ec1748001223a447c88b849b009615bc00389971c960ba4af08079203a0a1c867400189e6000488c82e90c2228cc27986ef21e20b14052400189ee000400986ef21dd004e174809a80030ba4000955909361bbc05d90f28003030406482e90c221a0434b8001007a004c86d80430b06018c0408773261e4d1400e833f21cd018e2488a4b09be442a00ed345053e643c87340138c22126c2b780130ca6042447786e9255614f42f3401380021a5c340803d0026031c1748043003a38bc85a8063013242da031c0c105d24d1498787730102124485e9427201a1bbc17690b880870af416286ef21a100760bf876e80031a4421180a305d2000487f8e3d20e2047cc8a856f0cde026443e400185d2000483a991520361bbc87982ed05ea439ca8f90cc8003108c24d801d06b61bbc8378043000203fc271947680870ba417682f520da547c834401d8ade1a4421180a305d2645400e8725023e19bc37780990361007617499150356126c211801d0cf2018c932804280c750c4acd40438dde06c200ec4df30e5004e021801307da13cc27b84fb0182032427782e90c22021400e8f1324a648bc926842300c615f405e90af015e0284832800522e604240cb821300d2093c38a95b910f65992057c3ed084655642be80bd215e0ba48d480d7015e048cade40d785d24804178800720c902be2be8f1307da572c05783951586228494695b522e648541f79236815f46a42be868123b6094c14f930f0ee64ecc4d9817122e604241098069049e02bc7ca80cd818a295a05ec0a31e260ba408d99150cde0334832406389ee13ec00e924d245e13cc92983ed05d21254031811b0322645483280bd019b46a417a82f1242a05cc90040bdab3655749554063803a13ec2799253245e0fb417490af00c60284832800522e604240cb82130a3e093a031c4fb003a030423f84f7249a1254921804101021dec44791a90ce6031435d401d87da13dc27d80c105d2114c06b847f09361284914916f247e067c02080810ee64c3c00e9365019a48440858f0b3252475405e837d25de018c8fe40bd833e16cc1dc401d89ee184405e84fb003a046c07290ab000a418206bc4f70c22035c073c5770179035e27b84fb05d215dc0739061284e028406b40e789f613dc2bb9229033e3c2c1f6845322de028c17480052156046c073959b0aae4b8c33740e785d2469417a82f1242205cc8fe40d7a47e469433f95d8810b010c00984f309ee13ec88e911f222e126c00f8491132e443a021c01309e613dc17486110dde021402190f3223202ee93290e705da0bac80d80a12199010e02190ef093643c400f849121da137c0a4404389de0ba40218a33014b029480c94272212126c248801e814b0ba417a82ed2196547c872404385d2010c04dc09b21c6547c00390c905ea405a04dc2e905da0bac80b80a12191010e24d842329a2265cb3295bd01461ba4476853d0436010c44540858dde13cc27b8085014a52140ac82e924ca026c2bb886e8137028c1f6845301fe14b42bb809b22bd0296174922b24ca414c8cd80a180b20392042c6ef002613cc2778085014a484c05d91ff01420cfc06b810901fe45c483183ef000a48d43d690ac81af14b49ff9711246902ee78683ed05da418c04e80ff0a5a48d41f79171032e084ca2440a585d2001c05284f709e6027c05d904a800b05fc00240bb932e482c24888370ef6223c06280bb2cc9) (q (ReplayFast.packedGroup 6 0x2e46ef40b78e461c9428f851b00da117405340098146378c3a387210e4a0e246e7811b2ee6566c6e6831b1bb60bd40d280b70011032e6f2819f0322259a025c0a3041e012c01e83231d3503260518191031a2952063c2030461030624684911bdd02fe39087250ca64a5a024c06d0e4a0124b7840bd814603d40768e028177028c15e82bb1bc502e6345804c80c3018405187230e8e1c94143898d29e61194274816a816b028c3a3868881673b842748e0480eb01d405340af89223bfa053c0a711aa37aa053c483091637a2052ca571c35028e3778079804616fa02fc05f284901b603c803700d901e60628078811b4b2c037407980f2353c03680551aae17c40518c05010a0f3442e80192e1e0232051cc610e3e0ba403c8d4f147a028c653806d00aa355c2f887cb004a01346b1803b1a89028e00b806c80f331840368079180a1c7c51e80550f9600940268d6300de336432e802080f3180c1e6968700d900760628d9b003a028c03c9756803b029423f80a3175a03146cd8a6d075e2c8403d83831b32034c0688ce3003a305c51b828712520b444638f88814b03146cd873300d9028e06287351b3501e60628d9b2f0e03146cd80792cd2017203ccce3164200fc1148bad18e6028c60b80793005028e39e8b21007e08a4051803f00de03146cd87cf1b325b54c5c40a3818a27f46cd40a187e6027a024c5930091027e1e697c70c79007e1f383cd02ba5e94544835f003d014604f873300a1027e3a983ff0e6902764c484c681370f2c12392bb0166586c420409594fa025202dd6c900b5026605a86e0806f002c0428735006e0eb444f403781320064042873507620f3402a9715006d0266b5496ed10ba19e404280d50e461ccc961841f256651cc39a83b10032162409083da81030154b76806f007e02ac040867b0cf209bc21780f102824a1c39a83ad0fee4b0c42b858b2cce181c4e78b2681030f3439a805502820eb4042971500aa050400c8037806e1984331873329a253e201bc663309a0a0c01b8a1f0cfd016604280c5003261341d98099009a0ab40b287531442020404d80590e1e14ec29c82830cf5026e042984d003202643a983b3018a0ab4026816514425e940bb809b0e46109423e84470a76126c40d409bb09a1c4c388996506e619e4092849729a25ada04cd6110033613404281770032005c31a80c507b20aa41f5873525ba01340b2814c812b05b4078408f987a0a5c5ae408d928234e46848c611ac63364366808e810b460c1ae805725960e0c291885d10ea5f14988930b1305020e965802480f355ac9c6405d80f2344404280832bf20172042c079002e344203cc0791a261a9c5bf407980f2020e0628d1680f301e42e18d0100aa34443598b7e80f33454625806f198e01e45f88083099a1b343658d0b10ba3442041cc4b04de5aac45340798d9e1334137827b2d56344202ed6a9002e0172031c71f2d71017639a800b02860ec202cc6350dba64b201dc3670cba1cdc010852b19d9002e00b8055004a01bc01d8059018a0f6439a945f009a002c5e78b4f16ba19740108b7a8017017400b8059018a0f6439a8063007601340b280032f4a0154005842f00f223c4012806f0e46020c49382972602062413791d70cee32cc61e8081271260dc07e812f2fa5017600b8059018a0f6439a8063007601340b2805500065e94005842f00f20094037858b00ba020c4938297031219dc0af8cb3187a2f8466281bf0d9e1ce409780de80bb03145d98b6d179e2d3c5ae872b0e72197436783670612150c46b4059801623c400b80250e46506c362838301a6034429188ed01fe4accc398084801719fcaf5867923ae174c02c87230e1e017400b800b0102034c042817b062a0eac0f74085917e091cbe94081af4a03a428993e880f349f4391867f0cf21c3cc7e40639542243c01dc2d30f95009603197a5213662ec02a8017018a018cb7697052dc65c3401d89d9130226f4012895c8077020401d844b017d00ee29780170f9601e404096ed2f4a11f401d80850fe611ea042c55f049900ee29797a700aa005ccb183b3018a018c03c85ab29ba00ec2ba80850ea605a4a25403bb0a200ea042c575034205ba040c52f0e4609848eb805d0b72248203cc52f0e46204c02e80dc80d3122c2418fde80c713244fb8455002e5e9489d81291002071cc1681eb0c15017602e96fc80af0f8c49240498b3200fa023c049008d013e024828e809701248be404380921e4a020c049110100f6024933e807741ec0da803280530044014873525861c84b0892dd0dca1bd4c98403584ca5842015c3e5317d00a635986a51771007e08b80b1025500761c181c501fe4c2c09f40158b2a154a008c0c5002201b43998a911b561f2c02686a71775004602a8011002a28ac0148d4f18ae340c6a392c30b7e1c7c3758d4d2b5e00742e08b0f0452007cc5c85f908ae34ba00fc6cd0d9e34bc5fd89f70aaa1154188401d9a8e315c69d88512d52023200ac055003a00540dd87330f2231fc0268c231b5e347432e801f009e04f40378ced00431b3c1b48954803f01546d28c7f10a2051c6c6401d80aa146454889a315162a0452485c70b7a1ce43668909080a298a00ac1bb002a64ecafc804d17760ecc0458cb680336134ad0990b06ae1bc200ad84d121e04ea008c8831456) (ReplayFast.packedGroup 6 0x4c00084a700120314002800101461c8c3a387210e4a010c0228ed71d1e011c1608bb316ba295c09983130066635401381ad075201045c5404587120022021c013093a0002004c0c5000a010c0048044808f3aac38487211e0e1a7405c4009800206cc00440458002028c3a287230e8e1c8439292b1032a0c6c052404380021d143a38725008606540518747008a0c6c06287230e420292022c04325620002021c58b00260314002800101461c8c390870b0336069c70d8e2105822f2433999551c4d004e0008fbf0002001400981a7008626a2009c0130087001408080008083028c77a8ed707de39da01ec001010e00140cd81b301461d1c390894532b6060a009c0010e8a1d1c39280ac8013069c715400580020014253800900021c2c9c282b480130004392870b056a634c08d9382800b001439081cd00da00043a287230e8e1c940048ee3090e120c7738ee110221ddc0ce83c5035239b471e84cb01662994a7a913e8013001439081cd00da00043a287470a1a0024770848d1dce20440d7819d020a06a47368e3d0a4e2994265879f0f0244fc7df8e048013000439187251b91001639187210e4a147c28d806d08ba3b8406289048003001400080a32ac10016002852300462152002c00500da124c00280131ba200241c48dcf03223792009c06d000a162c0a58013018237a2009c0050b161c8c392870b0712161402f8dce800b00146f7801300da029c3918725000a010401e947b0146378c1608dda80831c8c39284e908b900f6392872308ba132c002947b1b9a028c6f187471bb60c6c0228321063e377c3e88de0800b000405187230e4a001402080131dae3bfc22e8931083615fc2658e0f11ee5b247238e2b058a02ec74740138ae60002002c00500da1c8c392845d00e9001603680750996000405187230e421c940028f071da6192427485c91c1605c4009897d05d20bd40498e8a8027028c76982bf00c23a2a002c48b00d90006385803d0b0200f40008043000a146c03687230e4a1174009400580860004036803d000a004e24980ae800b011c01e80130002010c05187450e461d1c392845d09d2106c265801b11ee5b2402d82c5023201247078e2b008a001418e859d1ced011e01e800100da010c05184931dad00f600080890e8a1c8c3a387210e4a02fc01e845d09d2146cb4081f880831244036403d800201b402180890026124405f80a30e461c84392870b1da239c401e84cb0a3605142e4857702e206ac7208e2714ca1e7c95087810ef244fc11294111c123a240d18ea4807b02fc73880a31da203d46e5858b00da1c8439287170e1600f403781450b9215dca3b81710356390407f8e271c12236c53280050f3a025a01ec03d008213ccb328efc808302fc738803d0aee39040bc85170a4a028c768806d00ca1d1439187210e1601047818023058a011c778834501d2086c2f38e610dc63bf42e78a071c4e06ac01986af165101062bb8e4102f218dc10180a31da203d40328721064a01043dc80c707da4ee201ec07500d9004e000806d0112010c39187210e4a1c2c0098e49007a3c442bb814500d63c2201ec00100da124c021401381463b6c03687230e4a124c2458491058a3c447848f01017e24c420d845d1cf23844b6484cb02f202da000c0890086028c29180c30936128437880011db63c0407a94f1058a1dec3f683f901463b6c05a8ef7064623441a98e7907da114a000c0a30de2128424d858b0a4611fc1fc814b016a00047688ed31d9a105427b820f08d620c499d87af007a03cc05e8e6b002607840e98eb11c4239641de93f4807b083c03280a31526012c758839531a9000600084f7058a00f4778949727d653c201ec4f701ea083c191804e800303d40328efb1de653c4107832326b227ec000803c81871c2c2c180a30de2148c0448753016b0e4c179852c8113010c05180c31d923bac05a8e6d0192148c0658ee701aa125477086f10112008c162877b0a5a1fb44688ede81ab1c2c2c040cb8a46028c764806509361bc47718023058a13dc29680471dbd032605a8e6d1dd6030c02187230e4a01b406480cb0a36117477084850aee3b8a065c06d0406028c76480f500ca1d1439187470e421c940e681930aee058c4f181a91dc61214770845d09be132c05988ed1dca44fc18e95bb0efd032603680b500861d1439187210e4a3b9c32a848f091207347708ee300be06fa05ac043018602d42298ee70192124c03640c988a6084c084851f049e063415a40b58146295406480a30e8e1d143928a77016a1bc2064c7450e8e03240cc81c30351030e385858307f2126c036804309221c2c2c183f90936010c05187450e461d1c3928e3d1d923b84498841b08ba5b2470288f709963a040d482bf01770bd417f40b782fa3a4a035c4850a36117478040438e16010c2c180431be21c8c390872507f2126c035851b0b6211746f48de500e6030c1db406b8936374439087250b9237940b8849b041a028c6f180bf0356375c6e780f708661e943f692f10146378c378806b0d021ba434b8ddf01760c84ca4934506a2376c1158de080d71c8c39080e0808737c40518de30e421c9406580091bde15dc6f5806b09ee02dc2e4847f0a46145425086f11bd2008ca4b852d1072379c191820f008603dc6eb84530426151c3c48343018a))) (q (ReplayFast.packedGroup 6 0xeca005c61f01b61a9c0058000801b187c06d801900f2013c03080830036022c1d9800d01025bec3f787fb0cd20f3c01680068037187cc9d40198032016400540198c3e036c000960d0da2006c066800d003200ac13c806b00e201d439e87fc805700340258053005601141e882b080370004368861f01b65834008801b25821a9c03480530bf222ea00dc0010c3e036c00d86a70095006e000861f01b61a9c9438052803300440464015a122006a008cf9500aa000428f806d2f661a9406d400d847e024c1e4835d010a004414988170486102c08397f701fe216c0b58f5f2a0a0032008c3c92596024c33885c900fe0044019806d010a006414988f9000a01cc7ee807b00d2005402787c1000d024ec42918306ba1454291854d317e0f2400881b903d216bcc8c4001818a0002047c0c5011d00ce062803281130314bff4073818a01ca043c0c51379020e0628caa810303146084079818a31b203ac0c518a101c60628c4480d7031461e4069818a2f0a032c0c5130101860628cdc80bf03145f6405b818a2802029c0c516f5013e0628ba6809b03145a7404b818a2d72022c0c5171500ae0628b6c802b03145d94007818a199c55f894119fe0da40038015002e0004023801f18690056062802b1a56199c67f836903f6005402c8044802b0314003802b1a56199c67f8369128200040238c3505265a0c1584007818a00ac695866719fe0da4003801503f6011661a87b3179d00560628015005634ac6dd8cff0cce001c2fc8cc505f23612015c0c5008a00ac02592cb1b3d00ae062804504862afc1ae98bf0056015c471809f2616216a022c0c5008a1b940268bcf0d4e002c000404b818a00546dd80350cce33fc1b4803321ae02640024045818a01146cf8035002a36ec3338cff06d23dd4025803321ae1b84002404b818a01143a883cf1eea33146cf80352e0a30d46c28cff0cce2f3cc0182750fea1fbc44487fb0cd2013417e80010d6610f4036867508f2195c34c4045818a00d4b828c35002a36ec6c285f90cce33fc04180a9000100d61e58044802b015406280010a4a005401a851f009a010e352806c802b031455f854e800f031467f80431b7600542f880068087031455f88c4802b03146dd8667002a031455f8043003e031400b89848087031433382b1099a30d400b827b0001005606285ef00de17c43f9800500663cac114897480271b5c0174007850a0012000ccf900022a6c0094001809600040198c8706d2001c0028db521ae0052000c7f31b36001c002852b0e7600046bf960d155e3704b41895924d228d430888970f961d3c36b8902800333e40008c871a4e37041498042809737040008c871a4e010e0258c30805708ec015403986ba027c1f281b880030fb455797a50706034c068800701360004050930b022d001e0278537000e349c643960d0c060abc3158f2b007233e40e0970f00862534438806f045204bcb6b404f80322612025ca511791010e1b4873d326e13340248743283a4d443fc82270782185c17583cd186100569658d9a8027366c31b8039000a17ccb038013190e30c43a48dc08003349c1e58015121636d4b0683cb1b8235fc5578929141a001c6cd8043000a256459a87c10a561b6c121806d000216d48ff854522ad012638f88c28087010c6938d9b10a2321a021c3cb0086011630780108087366c2fb8987190e04ccadb8cf880330f3400c40418082010c2e78102808701a47f340419fb6120c7f140018002027201ec001131100ee000866a8063000424f402980022862013c00131e900660009654802b0004be640138002193a008c0010e95002638d829c800f000445f400580265aa400380052f16004a003c007004e01b40048013258616a40378019000a00dc0088d89007a31ec21b836700290066014801902a900a600980370032009c03686b3165100667dd801280133e540094007800e002406780128013359400980371ae2009c63292c30b1601b47dd8b1b00122e7a003d6ed002500160099669000a004c0208027000a01b43598b80800b001c0098005002300a40094007800e004c2db92c30025001e0098029000e004c1f6978a800f004c01b800700262a140384007803200c401d801100262edc61092cb2f0e01bc6c48b290b1a001a01dc037002500c60098c1f01023682013c733002500660098037176e36a4528803a802703140088019002636aa00cc0311ae600643668dae803333b463f80270062015404280192dc63474b8782b0804f00c402a96e3054633b4013804d2d5609bc2668c7e804f010c68e8a0d1b1a1c74611803100aa5b8c00b8c7f004e32da021c017008900c60188c7f19da0da404192cb1b56308c13d92870fea1fbc44b9351022236ba018c00118fe004423f8d8d008600c4071804924e2308c02a88671b55010e021804980de000463f860f0e960a4cb868ced0796308c1b48d1d008a005c6d580478da6272a022cc7f19da0da46118cb707a21ecc5dd4043952212fa020c0371a3500f601b8cb4807700dc6744027807636ba009c6b31775002613c8174800b00dc63d400180f200043a3800500121c8c143805329e609744b480130e16028c0b5935f23e20004002874700121c8c143805329e609744b481a7014605ac9af80f9279e4fdc06c80130e1a0e941d3803c8013) (q (ReplayFast.packedGroup 5 0x162c2d48667001200646cc4007800200dc003800b050d001e003800300021cd41d69669006e0034002861f0022003c0c38b5712962b3c5de8b8516ee21442f8801d00424b2c5a4400f8026000c00087352586028c1f3861f058e003c0134013800228fc39a400f872215b43a94007800e002e00180012cd21cd41d692c300ce3d9400f40078cb61b2c38d800300021cd41d69669006e0034002873b0c3e00441438023001e005400582d101e201f42f88a39000e1ca40098c48802b1cec00a85f1168e1a9c61340158e361d0c3fc8095002a28e459f86a717e900560aa86a715bd003e0018001006e0a1c36592c30b161cd41d69669001a001439d80110156059c2f8800f17c6018c5e8400f8c3e008c00a800d000a004405585f1000e003a00ac9330005003e5b986a719b5001e00680050e761c6c36588c311262324426865b0146132c258811d2da6165c26c4001801a001439d861f0022036c003801500025834365801b001e0094055805f0be2011c02486a50e0a224c0368519002e01dcbb09268804b001c00a80010036003c005861f01b61a9c026400f801a001400880f10be2006c0448003002a003c00380010d96583430f80db0cba1ca495486d7096200bc00b401b8146000c3ef8a8900060054000861f01b60f9c3818042803333dc59989db1b650026037873b003227140048b4d02aa2f045c486d300c50026037873b004a006c5f58cc900122c1200dc3690036306c86b8ae080371b4c353801b166d00963538db6803301bc00c8279004a02ac01f83690016053c56e40258d961cec00d919702cd006e39d806300ba063cba440198d9601bc39d815500320da40058b4521ae2d1a00cc0ab00c62dba00bc08100c2002c03c4015802e000a007c0070002019402d800b010d0036001801700060f9c30f8a8925a25494476870301c21cd4c5d838b0051000e001889f00064b0c2d4803500064b0c012800d0eca006a006c0250006014402b89d10796003c1f297a501d2003401c80b112a100364e880250006014400783e5002a015c00d97a501d25b4c00c83af079600dc22e861f32760a1c1638155066a01b400a8005000600dc30f86f1001a1d3407f884700564b7c49f8041091603ea015c03b0a7626b42c4402593a20d8200cc7330005005600a80193175006e1e580510821006601e967a802b000c01b86010a32005428e81bd021e0242006c0312c61002e13d92870fea1fbc44b935106d20442001c61f3276000c149800c8007003430f80db0016023c00c80028017187c003800d0016200401280e080171c7c30f80db0cba0044037800b00a600840264019806a) (ReplayFast.packedGroup 0 0xc3e0044001800d000a000401b96690e6a0eb4003800b2586)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41413 : (runProg 6 (evenMask 217) (s41413,get4 s41413 0) p41413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h78 h84 h90 h93 h104 h107 h116 h117 h118 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z6893,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R Z4416 u93 93),Z7684,(R u7 Z713 7)⟩,⟨Z1640,Z5253,Z1640,Z1640⟩,⟨(R u126 Z2382 126),Z6054,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z164,Z3763,Z7082,Z164⟩,⟨Z897,Z4624,Z897,Z897⟩,⟨Z1820,(R Z5397 u90 90),Z1820,Z1820⟩,⟨Z2613,(R Z6362 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),Z4010,(R Z7254 u28 28),(R u71 Z365 71)⟩,⟨Z1103,(R Z4819 u93 93),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5588,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2945 57),Z6618,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z559,Z4248,(R Z7502 u28 28),Z559⟩,⟨Z1358,(R Z5119 u84 84),Z1358,Z1358⟩,⟨(R (R u107 Z2236 107) u123 123),(R Z5743 u117 117),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3373,Z6787,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3618,Z6918,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4472,(R Z7747 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5286,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2430 127),Z6126,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,Z7141,(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,Z4668,Z942,Z942⟩,⟨(R u104 Z1855 104),Z5447,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2665 u123 123),(R Z6410 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u84 84),Z7303,(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z4862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2074 104),(R Z5634 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6720,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z583,(R Z4283 u90 90),Z7546,Z583⟩,⟨(R Z1390 u123 123),(R Z5141 u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2264 u43 43),Z5817,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3425,Z6810,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z6972 u28 28),(R u1 Z39 1)⟩,⟨(R u78 Z795 78),Z4515,Z7804,(R u78 Z795 78)⟩,⟨Z1734,(R (R Z5333 u90 90) u93 93),Z1734,Z1734⟩,⟨(R (R Z2478 u40 40) u64 64),Z6202,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,Z7198,(R u7 Z306 7)⟩,⟨(R u52 Z983 52),(R (R Z4752 u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1919,Z5497,Z1919,Z1919⟩,⟨Z2740,Z6479,Z2740,Z2740⟩⟩,⟨⟨(R u78 Z477 78),(R Z4152 u84 84),Z7377,(R u78 Z477 78)⟩,⟨(R u71 Z1172 71),(R Z5061 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5667,Z2136,Z2136⟩,⟨(R u62 Z3191 62),Z6742,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4322,(R Z7590 u28 28),Z599⟩,⟨(R Z1469 u30 30),(R (R Z5174 u84 84) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2284,(R Z5858 u117 117),Z2284,Z2284⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,Z7021,(R u65 Z71 65)⟩,⟨(R u65 Z847 65),Z4559,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,(R Z5361 u90 90),Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z6262,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3980 u84 84),(R Z7228 u28 28),(R u71 Z329 71)⟩,⟨(R Z1072 u117 117),(R Z4780 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),(R Z5544 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6538 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z525,Z4196,(R Z7447 u28 28),Z525⟩,⟨(R u120 Z1228 120),(R Z5091 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z5700,Z2180,Z2180⟩,⟨Z3322,Z6764,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z689 78),(R Z4379 u93 93),Z7636,(R u78 Z689 78)⟩,⟨(R u127 Z1586 127),Z5220,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2336,Z5982,Z2336,Z2336⟩,⟨Z3531,Z6862,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,Z6898,(R u1 Z9 1)⟩,⟨(R u7 Z720 7),Z4432,Z7705,(R u7 Z720 7)⟩,⟨Z1649,Z5261,Z1649,Z1649⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6070,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3780,Z7089,(R Z188 u84 84)⟩,⟨(R Z913 u84 84),Z4632,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R (R Z5408 u90 90) u117 117),Z1827,Z1827⟩,⟨(R u52 Z2620 52),Z6370,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4020,Z7266,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1110,Z4836,Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z5596,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6642,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4262 u90 90),Z7508,(R Z570 u28 28)⟩,⟨(R Z1365 u28 28),(R (R Z5123 u84 84) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5762,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3382,Z6794,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z6938,(R u65 Z27 65)⟩,⟨Z777,Z4482,(R Z7753 u28 28),Z777⟩,⟨(R u65 Z1703 65),(R Z5294 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2434 107),Z6142,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3833,Z7155,(R Z269 u14 14)⟩,⟨(R Z964 u84 84),(R Z4680 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u116 116),Z5458,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2674 52),Z6426,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u84 84),(R Z7322 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z4877,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4290 u90 90),Z7563,Z587⟩,⟨Z1426,(R Z5149 u84 84),Z1426,Z1426⟩,⟨(R u107 Z2271 107),(R Z5824 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3433,Z6815,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,Z6985,(R u1 Z43 1)⟩,⟨(R u78 Z799 78),Z4524,Z7822,(R u78 Z799 78)⟩,⟨Z1744,(R Z5341 u90 90),Z1744,Z1744⟩,⟨(R u104 Z2485 104),Z6222,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u7 Z316 7),Z3876,Z7208,(R u7 Z316 7)⟩,⟨Z1023,(R Z4758 u84 84),Z1023,Z1023⟩,⟨(R Z1923 u117 117),(R (R Z5517 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2745,(R Z6494 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R Z490 u90 90),(R Z4164 u84 84),Z7399,(R Z490 u90 90)⟩,⟨Z1184,(R Z5067 u84 84),Z1184,Z1184⟩,⟨Z2151,Z5681,Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z6749,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4330,(R Z7596 u28 28),(R u78 Z626 78)⟩,⟨(R u126 Z1541 126),(R Z5181 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2294,(R Z5915 u28 28),Z2294,Z2294⟩,⟨Z3503,(R Z6841 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,Z7039,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z4566,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5367 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6302,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3986 u90 90),Z7237,(R u71 Z333 71)⟩,⟨Z1076,(R Z4786 u90 90),Z1076,Z1076⟩,⟨(R u104 Z1963 104),(R Z5560 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2858 120),(R Z6555 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u107 Z532 107),Z4206,Z7465,(R u107 Z532 107)⟩,⟨(R u57 Z1242 57),(R Z5097 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5711,Z2187,Z2187⟩,⟨Z3331,Z6771,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z693 78),(R Z4391 u93 93),(R Z7645 u28 28),(R u78 Z693 78)⟩,⟨(R u127 Z1598 127),(R Z5228 u93 93),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2345 u125 125),Z5998,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3547,Z6868,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3608,Z6905,(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4448,Z7717,(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z5266,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2401,Z6090,Z2401,Z2401⟩⟩,⟨⟨(R Z192 u84 84),Z3800,Z7103,(R Z192 u84 84)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨(R u52 Z1834 52),(R Z5421 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2651,Z6387,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z4026,Z7272,(R u1 Z392 1)⟩,⟨Z1119,Z4842,Z1119,Z1119⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5611,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2962 121),Z6690,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,(R Z4268 u90 90),Z7516,Z575⟩,⟨Z1372,(R Z5130 u84 84),Z1372,Z1372⟩,⟨Z2255,Z5769,Z2255,Z2255⟩,⟨Z3388,Z6799,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z6953,(R u65 Z31 65)⟩,⟨Z783,Z4490,Z7776,Z783⟩,⟨Z1713,Z5301,Z1713,Z1713⟩,⟨(R u127 Z2443 127),Z6178,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u78 Z287 78),Z3854,Z7177,(R u78 Z287 78)⟩,⟨Z969,(R Z4694 u117 117),Z969,Z969⟩,⟨Z1879,(R Z5469 u117 117),Z1879,Z1879⟩,⟨(R u52 Z2681 52),Z6450,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z450,(R (R Z4136 u84 84) u93 93),Z7337,Z450⟩,⟨(R u7 Z1149 7),Z4887,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5656,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6732,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z591,(R Z4295 u90 90),Z7571,Z591⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2275 107),Z5838,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3445,Z6821,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z6995 u28 28),(R u65 Z63 65)⟩,⟨Z811,Z4534,Z7837,Z811⟩,⟨Z1752,(R Z5350 u90 90),Z1752,Z1752⟩,⟨(R u104 Z2495 104),Z6239,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,Z7216,(R u71 Z320 71)⟩,⟨Z1032,(R Z4763 u84 84),Z1032,Z1032⟩,⟨Z1933,(R Z5525 u93 93),Z1933,Z1933⟩,⟨(R u62 Z2789 62),Z6502,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z514,(R Z4171 u84 84),Z7416,Z514⟩,⟨(R Z1205 u56 56),(R (R Z5076 u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5687,Z2161,Z2161⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6753,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4344,Z7612,(R u78 Z679 78)⟩,⟨Z1554,(R (R Z5194 u90 90) u93 93),Z1554,Z1554⟩,⟨Z2313,Z5962,Z2313,Z2313⟩,⟨Z3517,(R Z6847 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R Z7043 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z866,Z4571,Z866,Z866⟩,⟨(R Z1790 u43 43),(R Z5375 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2572 52),Z6318,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3994 u93 93),Z7242,(R u7 Z337 7)⟩,⟨Z1082,(R Z4791 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5567 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6570,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z546,Z4226,Z7475,Z546⟩,⟨(R u121 Z1277 121),(R (R Z5103 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2219 107),Z5726,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3341,Z6779,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z700 78),(R Z4400 u93 93),Z7654,(R u78 Z700 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5237,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2351 62),Z6018,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3564,Z6885,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z6911,(R u65 Z19 65)⟩,⟨(R u71 Z742 71),Z4462,(R Z7735 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6110,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,Z7124,(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,Z4655,Z928,Z928⟩,⟨Z1848,Z5436,Z1848,Z1848⟩,⟨(R (R Z2660 u116 116) u123 123),Z6402,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4035 u117 117),Z7279,(R u1 Z404 1)⟩,⟨(R Z1127 u118 118),Z4847,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5625,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6716,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z579,(R Z4274 u90 90),(R Z7524 u28 28),Z579⟩,⟨Z1379,(R (R Z5134 u84 84) u117 117),Z1379,Z1379⟩,⟨Z2259,(R Z5775 u117 117),Z2259,Z2259⟩,⟨Z3415,Z6806,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z6962,Z35⟩,⟨(R u78 Z788 78),Z4496,Z7797,(R u78 Z788 78)⟩,⟨Z1724,(R Z5317 u90 90),Z1724,Z1724⟩,⟨Z2458,Z6187,Z2458,Z2458⟩⟩,⟨⟨(R u78 Z293 78),Z3861,Z7191,(R u78 Z293 78)⟩,⟨Z976,Z4704,Z976,Z976⟩,⟨Z1897,(R Z5490 u117 117),Z1897,Z1897⟩,⟨(R (R u52 Z2691 52) u56 56),Z6459,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4144 u84 84),Z7352,(R Z466 u14 14)⟩,⟨(R u71 Z1165 71),Z4896,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5661,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z595,(R Z4306 u90 90),Z7584,Z595⟩,⟨(R Z1445 u84 84),(R Z5167 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2280,Z5845,Z2280,Z2280⟩,⟨Z3469,Z6830,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7009,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z4546,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5356 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6250,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3935,Z7221,(R u71 Z325 71)⟩,⟨Z1046,Z4772,Z1046,Z1046⟩,⟨(R Z1948 u40 40),(R Z5530 u93 93),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2837,Z6519,Z2837,Z2837⟩⟩,⟨⟨(R Z519 u43 43),(R Z4182 u84 84),Z7430,(R Z519 u43 43)⟩,⟨(R u120 Z1217 120),(R (R Z5083 u84 84) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,Z5693,Z2171,Z2171⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z683 78),Z4364,Z7622,(R u78 Z683 78)⟩,⟨Z1574,(R Z5206 u90 90),Z1574,Z1574⟩,⟨Z2320,Z5971,Z2320,Z2320⟩,⟨Z3524,Z6856,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3758,(R Z7058 u28 28),Z158⟩,⟨Z879,Z4582,Z879,Z879⟩,⟨(R u107 Z1799 107),(R Z5390 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6338,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4002,(R Z7249 u28 28),(R u71 Z361 71)⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨(R u7 Z1996 7),(R Z5575 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6599,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,Z4235,(R Z7491 u28 28),Z551⟩,⟨(R Z1312 u28 28),(R (R Z5110 u84 84) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2226 107),Z5736,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3355,(R Z6783 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4406 u93 93) u117 117),Z7667,(R u78 Z704 78)⟩,⟨Z1633,Z5248,Z1633,Z1633⟩,⟨(R u62 Z2362 62),Z6034,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3570,Z6889,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6894,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z4422,(R Z7690 u28 28),(R u7 Z714 7)⟩,⟨Z1643,(R Z5254 u117 117),Z1643,Z1643⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6058,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z165,Z3764,Z7083,Z165⟩,⟨Z909,Z4627,Z909,Z909⟩,⟨(R u52 Z1821 52),(R Z5398 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2616 52),(R Z6363 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u71 Z366 71),Z4012,Z7257,(R u71 Z366 71)⟩,⟨Z1104,(R Z4821 u93 93),Z1104,Z1104⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5590,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2946 57),Z6626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z561,(R Z4254 u90 90),Z7503,Z561⟩,⟨Z1359,(R Z5120 u84 84),Z1359,Z1359⟩,⟨(R (R u107 Z2238 107) u123 123),Z5745,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3375,Z6789,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,Z6920,(R u65 Z24 65)⟩,⟨(R u71 Z751 71),Z4473,(R Z7748 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5290,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,(R Z6130 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,Z7145,(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z4674,Z943,Z943⟩,⟨(R u104 Z1857 104),Z5449,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2668 52),(R Z6411 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4124 u84 84),Z7308,(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z4863,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5636,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6721 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z584,(R Z4284 u90 90),Z7548,Z584⟩,⟨(R Z1391 u123 123),(R Z5142 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2266 u43 43),(R Z5819 u117 117),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3427,Z6811,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z6975,(R u1 Z40 1)⟩,⟨(R u78 Z796 78),Z4516,Z7814,(R u78 Z796 78)⟩,⟨Z1735,(R (R Z5335 u90 90) u93 93),Z1735,Z1735⟩,⟨(R (R Z2479 u40 40) u64 64),Z6206,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3873,Z7203,(R u7 Z308 7)⟩,⟨(R u52 Z986 52),(R (R Z4754 u84 84) u93 93),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1920 u117 117),Z5501,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,Z6490,Z2741,Z2741⟩⟩,⟨⟨(R u78 Z479 78),(R Z4158 u84 84),Z7379,(R u78 Z479 78)⟩,⟨(R u71 Z1174 71),(R Z5062 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,(R Z5668 u117 117),Z2140,Z2140⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6744,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),Z4324,(R Z7591 u28 28),(R Z620 u14 14)⟩,⟨(R Z1470 u30 30),(R Z5176 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2285,(R Z5864 u117 117),Z2285,Z2285⟩,⟨Z3498,Z6836,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7023,Z88⟩,⟨(R u65 Z849 65),Z4560,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5363 u90 90),Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6278,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3982,Z7231,(R u71 Z330 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4782,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),(R Z5545 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2851 u63 63),(R Z6542 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4200 u93 93),(R Z7449 u28 28),(R u107 Z526 107)⟩,⟨(R Z1229 u84 84),(R Z5092 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2183,(R Z5703 u117 117),Z2183,Z2183⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z690 78),(R Z4380 u93 93),Z7637,(R u78 Z690 78)⟩,⟨(R u127 Z1588 127),(R Z5222 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2339,Z5986,Z2339,Z2339⟩,⟨Z3534,Z6863,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z6900,(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4440,Z7708,(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),Z5262,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 Z2391 126),Z6074,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z189,Z3782,Z7091,Z189⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4636 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1828 52),(R Z5410 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2623 52),Z6374,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4022,Z7268,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1113,Z4838,Z1113,Z1113⟩,⟨(R u71 Z2021 71),Z5598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6650,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4264 u90 90),(R Z7512 u28 28),(R Z572 u28 28)⟩,⟨Z1368,(R Z5125 u84 84),Z1368,Z1368⟩,⟨Z2242,(R Z5764 u117 117),Z2242,Z2242⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z6939,(R u65 Z28 65)⟩,⟨Z778,Z4484,(R Z7755 u28 28),Z778⟩,⟨(R u65 Z1704 65),Z5296,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6154,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z270,Z3835,Z7157,Z270⟩,⟨(R Z966 u84 84),Z4686,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R u52 Z2675 52),Z6434,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4131 u84 84),Z7323,(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z4881,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5648 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6727,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z588,(R Z4291 u90 90),Z7567,Z588⟩,⟨Z1427,(R Z5150 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z5826,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3437,Z6817,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6988,(R u1 Z44 1)⟩,⟨(R u78 Z800 78),Z4528,Z7827,(R u78 Z800 78)⟩,⟨Z1746,(R Z5342 u90 90),Z1746,Z1746⟩,⟨(R u104 Z2489 104),Z6230,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u7 Z317 7),Z3877,Z7209,(R u7 Z317 7)⟩,⟨Z1024,(R Z4760 u84 84),Z1024,Z1024⟩,⟨Z1924,(R Z5521 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2777 62),(R Z6495 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z493,(R Z4166 u84 84),Z7404,Z493⟩,⟨Z1193,(R Z5068 u84 84),Z1193,Z1193⟩,⟨Z2157,Z5682,Z2157,Z2157⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6750,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 Z629 78),Z4332,Z7598,(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5183 u84 84) u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2295,Z5923,Z2295,Z2295⟩,⟨Z3505,(R Z6842 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7040,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z4567,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R Z5368 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2556 u117 117),Z6306,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z334,(R Z3988 u90 90),(R Z7238 u28 28),Z334⟩,⟨Z1077,(R Z4787 u90 90),Z1077,Z1077⟩,⟨(R u104 Z1965 104),(R (R Z5562 u93 93) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6558 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4208,Z7468,(R u107 Z535 107)⟩,⟨(R u57 Z1244 57),(R (R Z5098 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2188,Z5712,Z2188,Z2188⟩,⟨Z3333,Z6772,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z695 78),(R Z4392 u93 93),(R Z7646 u28 28),(R u78 Z695 78)⟩,⟨(R Z1600 u93 93),(R (R Z5231 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2346 u125 125),Z6002,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3548,Z6870,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,Z6906,(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4450,Z7719,(R u71 Z736 71)⟩,⟨Z1659,Z5269,Z1659,Z1659⟩,⟨Z2403,Z6098,Z2403,Z2403⟩⟩,⟨⟨Z194,Z3801,Z7107,Z194⟩,⟨Z919,Z4650,Z919,Z919⟩,⟨(R u52 Z1838 52),(R Z5424 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2652,Z6390,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z395 1),Z4028,Z7274,(R u1 Z395 1)⟩,⟨(R Z1124 u118 118),Z4843,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 Z2061 104),Z5612,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2963 121),Z6698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z576,(R Z4270 u90 90),Z7518,Z576⟩,⟨Z1373,(R Z5131 u84 84),Z1373,Z1373⟩,⟨Z2256,(R Z5770 u117 117),Z2256,Z2256⟩,⟨Z3390,Z6800,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z6955,(R u65 Z32 65)⟩,⟨(R Z784 u14 14),Z4491,Z7781,(R Z784 u14 14)⟩,⟨Z1714,Z5305,Z1714,Z1714⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6179,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨(R u78 Z288 78),Z3858,Z7181,(R u78 Z288 78)⟩,⟨Z971,(R Z4695 u117 117),Z971,Z971⟩,⟨Z1885,Z5471,Z1885,Z1885⟩,⟨(R u52 Z2682 52),Z6451,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z456,(R Z4138 u84 84),Z7339,Z456⟩,⟨(R u71 Z1158 71),(R Z4890 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5657,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6733,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z592,(R Z4296 u90 90),Z7572,Z592⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5155 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2276 107),(R Z5839 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3446,Z6822,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R Z6997 u28 28),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4535,Z7839,(R u1 Z814 1)⟩,⟨Z1754,(R Z5352 u90 90),Z1754,Z1754⟩,⟨(R u104 Z2498 104),Z6242,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u71 Z321 71),Z3895,(R Z7217 u28 28),(R u71 Z321 71)⟩,⟨Z1038,(R (R Z4764 u84 84) u117 117),Z1038,Z1038⟩,⟨Z1934,(R Z5526 u93 93),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6506,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4172 u84 84),(R Z7424 u28 28),(R Z515 u43 43)⟩,⟨(R Z1207 u56 56),(R (R Z5078 u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2162,Z5688,Z2162,Z2162⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z6754 u28 28),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4350,Z7614,(R u78 Z680 78)⟩,⟨Z1555,(R Z5196 u90 90),Z1555,Z1555⟩,⟨Z2316,Z5966,Z2316,Z2316⟩,⟨Z3519,Z6848,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7046,(R u71 (R u65 Z127 65) 71)⟩,⟨Z869,(R Z4574 u117 117),Z869,Z869⟩,⟨(R Z1791 u43 43),(R Z5376 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2576 52),Z6322,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3995 u93 93),Z7244,(R u7 Z339 7)⟩,⟨Z1086,(R Z4792 u90 90),Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z5570 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2938 57),Z6574,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z547,Z4228,Z7485,Z547⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5104 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2220 107),Z5730,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3351,Z6780,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z701 78),(R Z4402 u93 93),Z7656,(R u78 Z701 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5240,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2354 62),Z6026,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3566,Z6886,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z6913,(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z4463,(R Z7737 u28 28),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5273 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6114,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R Z7130 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z4660 u117 117),Z935,Z935⟩,⟨(R u104 Z1849 104),Z5443,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6406,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),Z4041,Z7280,(R u65 Z415 65)⟩,⟨(R Z1128 u118 118),Z4851,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5626,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6717,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z580,(R Z4275 u90 90),(R Z7527 u28 28),Z580⟩,⟨Z1381,(R Z5136 u84 84),Z1381,Z1381⟩,⟨Z2260,Z5777,Z2260,Z2260⟩,⟨Z3420,Z6807,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z6964,(R u1 Z36 1)⟩,⟨Z790,Z4506,Z7799,Z790⟩,⟨Z1726,(R Z5320 u90 90),Z1726,Z1726⟩,⟨Z2461,Z6191,Z2461,Z2461⟩⟩,⟨⟨Z296,Z3863,(R Z7192 u28 28),Z296⟩,⟨(R u52 Z977 52),(R Z4714 u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R (R u52 Z2692 52) u56 56),Z6462,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4146 u84 84),(R Z7355 u28 28),(R u78 Z467 78)⟩,⟨(R u71 Z1167 71),(R Z4899 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5664,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6739,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z596,(R Z4307 u90 90),Z7587,Z596⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5170 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2281,(R Z5848 u117 117),Z2281,Z2281⟩,⟨Z3470,Z6831,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,Z7012,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z4547,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5357 u90 90),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6251,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3942,Z7223,(R u71 Z326 71)⟩,⟨Z1047,Z4774,Z1047,Z1047⟩,⟨Z1949,(R Z5537 u93 93),Z1949,Z1949⟩,⟨Z2838,Z6522,Z2838,Z2838⟩⟩,⟨⟨Z520,(R Z4183 u84 84),Z7437,Z520⟩,⟨Z1222,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1222,Z1222⟩,⟨Z2173,(R Z5694 u117 117),Z2173,Z2173⟩,⟨Z3318,Z6760,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z684 78),(R Z4372 u93 93),Z7629,(R u78 Z684 78)⟩,⟨(R Z1578 u63 63),Z5210,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2330,Z5974,Z2330,Z2330⟩,⟨Z3527,Z6857,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z161,Z3759,(R Z7072 u28 28),Z161⟩,⟨Z882,Z4583,Z882,Z882⟩,⟨(R u107 Z1808 107),(R Z5391 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6346,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z4004,(R Z7250 u28 28),(R u71 Z362 71)⟩,⟨(R Z1098 u30 30),Z4806,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6602,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z553,Z4236,Z7492,Z553⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5113 u84 84) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z5738,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,Z6784,Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R Z4408 u93 93) u117 117),Z7669,Z705⟩,⟨Z1635,Z5250,Z1635,Z1635⟩,⟨(R u62 Z2365 62),Z6042,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z6895,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4424,(R Z7693 u28 28),(R u7 Z716 7)⟩,⟨Z1644,Z5256,Z1644,Z1644⟩,⟨(R u126 Z2386 126),(R Z6062 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z166,Z3775,Z7084,Z166⟩,⟨(R (R Z911 u84 84) u90 90),Z4628,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z5401 u90 90),Z1822,Z1822⟩,⟨(R u52 Z2618 52),Z6366,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4018,Z7258,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1105,(R (R Z4822 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5591,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6630,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z564,(R Z4256 u90 90),Z7505,Z564⟩,⟨(R Z1363 u28 28),(R Z5121 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z5748 u117 117),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3376,Z6792,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,Z6926,(R u65 Z25 65)⟩,⟨Z754,Z4474,(R Z7750 u28 28),Z754⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2432 107),Z6134,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z247,Z3825,Z7152,Z247⟩,⟨Z958,Z4675,Z958,Z958⟩,⟨Z1859,(R Z5450 u117 117),Z1859,Z1859⟩,⟨(R u52 Z2669 52),Z6418,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4126 u84 84) u90 90),Z7309,(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z4866,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5638,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6723,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z585,(R Z4286 u90 90),Z7551,Z585⟩,⟨(R Z1392 u123 123),(R Z5143 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2269 107),Z5821,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3428,Z6812,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z6976,(R u1 Z41 1)⟩,⟨(R u78 Z797 78),Z4522,Z7819,(R u78 Z797 78)⟩,⟨Z1736,(R (R Z5338 u90 90) u93 93),Z1736,Z1736⟩,⟨(R (R Z2480 u40 40) u64 64),Z6210,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3874,Z7204,(R u7 Z314 7)⟩,⟨(R u52 Z989 52),(R Z4756 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1921 u117 117),(R Z5504 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2743,Z6491,Z2743,Z2743⟩⟩,⟨⟨Z481,(R Z4160 u84 84),Z7384,Z481⟩,⟨(R u71 Z1175 71),(R Z5063 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2147,Z5670,Z2147,Z2147⟩,⟨(R u126 Z3205 126),Z6745,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4326,(R Z7593 u28 28),(R Z621 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5178 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2286,Z5895,Z2286,Z2286⟩,⟨Z3500,Z6838,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7033,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z4562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z5365 u90 90),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3983,Z7232,(R u71 Z331 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4784 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z5549 u93 93),Z1957,Z1957⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6546 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u107 Z529 107),Z4202,(R Z7450 u28 28),(R u107 Z529 107)⟩,⟨Z1235,(R Z5095 u84 84),Z1235,Z1235⟩,⟨Z2185,Z5709,Z2185,Z2185⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z691 78),(R Z4383 u93 93),Z7639,(R u78 Z691 78)⟩,⟨(R u127 Z1589 127),(R Z5223 u93 93),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2342 u125 125),(R Z5990 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3545,Z6865,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z6902,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4444,Z7712,(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),Z5263,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6078,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3783,(R Z7097 u28 28),(R Z190 u84 84)⟩,⟨(R Z915 u90 90),Z4642,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1832 52),(R (R Z5413 u90 90) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2630,Z6378,Z2630,Z2630⟩⟩,⟨⟨Z387,Z4023,Z7269,Z387⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5609,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z6658,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z573,(R Z4266 u90 90),Z7513,Z573⟩,⟨Z1369,(R Z5127 u84 84),Z1369,Z1369⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,⟨Z3385,(R Z6796 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,Z6948,(R u65 Z29 65)⟩,⟨(R Z779 u14 14),Z4486,(R Z7756 u28 28),(R Z779 u14 14)⟩,⟨Z1706,Z5298,Z1706,Z1706⟩,⟨(R u107 Z2440 107),Z6170,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R Z271 u14 14),Z3837,Z7159,(R Z271 u14 14)⟩,⟨(R Z967 u84 84),Z4687,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,Z5466,Z1873,Z1873⟩,⟨(R u52 Z2676 52),Z6446,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z436,(R Z4132 u84 84),Z7326,Z436⟩,⟨(R u7 Z1146 7),Z4883,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5653,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6728,Z3071,Z3071⟩⟩,⟨⟨Z589,(R Z4292 u90 90),(R Z7568 u28 28),Z589⟩,⟨Z1430,(R Z5151 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z5830,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3441,Z6818,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z6992 u28 28),(R u1 Z45 1)⟩,⟨Z804,Z4530,Z7829,Z804⟩,⟨Z1749,(R Z5345 u90 90),Z1749,Z1749⟩,⟨(R u104 Z2491 104),Z6234,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u71 Z318 71),Z3878,Z7211,(R u71 Z318 71)⟩,⟨Z1025,(R Z4761 u84 84),Z1025,Z1025⟩,⟨Z1930,(R Z5522 u93 93),Z1930,Z1930⟩,⟨(R u62 Z2780 62),Z6498,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z496,(R Z4168 u84 84),Z7412,Z496⟩,⟨Z1196,(R (R Z5069 u84 84) u117 117),Z1196,Z1196⟩,⟨Z2159,(R Z5683 u117 117),Z2159,Z2159⟩,⟨(R u127 Z3257 127),Z6751,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z632 78),Z4338,Z7599,(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5185 u84 84),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2304,Z5954,Z2304,Z2304⟩,⟨Z3506,(R Z6844 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,Z7041,(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,Z4568,Z859,Z859⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨Z2560,(R Z6310 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z3990,Z7240,(R u7 Z335 7)⟩,⟨Z1079,(R Z4788 u90 90),Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R Z5564 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6566 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4216,Z7470,(R u107 Z538 107)⟩,⟨(R u57 Z1248 57),(R Z5100 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2216 107),Z5715,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3337,Z6773,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z696 78),(R Z4396 u93 93),(R Z7648 u28 28),(R u78 Z696 78)⟩,⟨Z1606,(R Z5233 u93 93),Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z6006,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3550,Z6880,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R Z6907 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4452,Z7729,(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u43 43),Z6102,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,Z7114,(R u7 (R u1 Z195 1) 7)⟩,⟨Z922,Z4652,Z922,Z922⟩,⟨(R u104 Z1845 104),(R Z5425 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2655,Z6398,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z396 1),Z4030,Z7275,(R u1 Z396 1)⟩,⟨(R Z1125 u118 118),Z4844,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5613 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6713,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z577,(R Z4271 u90 90),Z7521,Z577⟩,⟨Z1375,(R Z5132 u84 84),Z1375,Z1375⟩,⟨Z2257,Z5772,Z2257,Z2257⟩,⟨Z3412,Z6802,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z6960,(R u65 Z33 65)⟩,⟨(R u78 Z785 78),Z4492,Z7783,(R u78 Z785 78)⟩,⟨Z1717,(R Z5308 u117 117),Z1717,Z1717⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6182,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨(R u78 Z290 78),Z3859,Z7189,(R u78 Z290 78)⟩,⟨Z973,(R Z4696 u117 117),Z973,Z973⟩,⟨Z1893,Z5482,Z1893,Z1893⟩,⟨(R u52 Z2686 52),(R Z6454 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4140 u84 84),Z7346,(R Z461 u14 14)⟩,⟨(R u71 Z1161 71),Z4892,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5658,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6734,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z593,(R (R Z4298 u90 90) u117 117),(R Z7578 u28 28),Z593⟩,⟨(R Z1443 u90 90),(R Z5165 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2277 107),Z5841,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3447,Z6823,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z6998 u28 28),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4536,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z5353 u90 90),Z1755,Z1755⟩,⟨(R Z2503 u128 128),Z6246,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3903 u84 84),Z7218,(R u71 Z322 71)⟩,⟨Z1041,(R Z4766 u84 84),Z1041,Z1041⟩,⟨Z1943,(R Z5527 u93 93),Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z6507,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4174 u84 84) u117 117),Z7427,(R Z517 u43 43)⟩,⟨Z1210,(R (R Z5081 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2164,(R Z5689 u117 117),Z2164,Z2164⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6756,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4356 u117 117),Z7617,(R u78 Z681 78)⟩,⟨Z1556,(R Z5198 u90 90),Z1556,Z1556⟩,⟨Z2318,Z5969,Z2318,Z2318⟩,⟨Z3521,Z6849,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7049,Z141⟩,⟨Z875,(R Z4575 u117 117),Z875,Z875⟩,⟨Z1794,(R Z5377 u90 90),Z1794,Z1794⟩,⟨Z2585,Z6326,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z340 7),(R Z3996 u93 93),Z7247,(R u7 Z340 7)⟩,⟨Z1088,(R Z4793 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5572 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6586,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4232,Z7489,Z548⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5108 u84 84) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2222 107),Z5732,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3352,Z6781,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z702 78),(R Z4403 u93 93),Z7660,(R u78 Z702 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5242,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z6029,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6916,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4464,(R Z7741 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z6118,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R Z7131 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,Z4666,Z938,Z938⟩,⟨(R u104 Z1851 104),Z5444,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6407,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),Z4042,Z7282,(R u65 Z418 65)⟩,⟨Z1129,Z4857,Z1129,Z1129⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5630,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6718,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z581,(R Z4276 u90 90),Z7532,Z581⟩,⟨Z1384,(R Z5138 u84 84),Z1384,Z1384⟩,⟨Z2261,Z5781,Z2261,Z2261⟩,⟨Z3422,(R Z6808 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,Z6965,(R u1 Z37 1)⟩,⟨Z791,Z4508,Z7800,Z791⟩,⟨Z1729,(R Z5325 u90 90),Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6194 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3864,Z7194,(R u7 Z304 7)⟩,⟨(R u52 Z980 52),(R Z4715 u117 117),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1902,Z5494,Z1902,Z1902⟩,⟨Z2722,Z6466,Z2722,Z2722⟩⟩,⟨⟨Z470,(R Z4148 u84 84),(R Z7358 u28 28),Z470⟩,⟨(R u71 Z1169 71),(R (R Z5059 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5665,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6740,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z597,(R Z4308 u90 90),(R Z7588 u28 28),Z597⟩,⟨Z1461,(R Z5172 u84 84),Z1461,Z1461⟩,⟨Z2282,(R Z5853 u117 117),Z2282,Z2282⟩,⟨Z3471,Z6832,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,Z7016,(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,(R Z5358 u90 90),Z1759,Z1759⟩,⟨(R u57 Z2518 57),(R Z6254 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3955,Z7226,(R u71 Z327 71)⟩,⟨Z1049,Z4777,Z1049,Z1049⟩,⟨(R Z1950 u40 40),(R Z5540 u93 93),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2848 u56 56),Z6531,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z522,(R Z4184 u84 84),(R Z7445 u28 28),Z522⟩,⟨(R u120 Z1223 120),(R (R Z5086 u84 84) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2175,Z5696,Z2175,Z2175⟩,⟨Z3319,Z6761,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z686 78),(R Z4374 u93 93),(R Z7633 u28 28),(R u78 Z686 78)⟩,⟨(R Z1579 u63 63),Z5212,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2332,Z5977,Z2332,Z2332⟩,⟨Z3528,Z6859,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z162,Z3760,Z7075,Z162⟩,⟨Z885,Z4584,Z885,Z885⟩,⟨Z1814,(R Z5392 u90 90),Z1814,Z1814⟩,⟨(R Z2611 u118 118),Z6350,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z4006,(R Z7251 u28 28),(R u71 Z363 71)⟩,⟨(R Z1101 u30 30),Z4811,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5579 u93 93),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2943 57),Z6606,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z555,(R Z4240 u117 117),Z7494,Z555⟩,⟨Z1341,(R Z5115 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z5739 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,Z6785,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4414 u93 93),Z7672,(R u7 Z707 7)⟩,⟨Z1637,Z5251,Z1637,Z1637⟩,⟨(R u126 Z2377 126),Z6046,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z6897,(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z4428,(R Z7696 u28 28),(R u7 Z719 7)⟩,⟨Z1646,Z5258,Z1646,Z1646⟩,⟨(R u126 Z2388 126),Z6066,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z185,Z3778,Z7086,Z185⟩,⟨(R (R Z912 u84 84) u90 90),Z4631,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u52 Z1826 52),(R Z5406 u90 90),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2619 52),Z6367,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4019,Z7265,(R u71 Z368 71)⟩,⟨Z1108,(R Z4824 u93 93),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5592,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),Z6638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4260 u90 90) u93 93),Z7506,(R Z567 u28 28)⟩,⟨(R Z1364 u28 28),(R Z5122 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2240 107) u123 123),Z5761,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3380,Z6793,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z6934,(R u65 Z26 65)⟩,⟨Z758,Z4476,(R Z7751 u28 28),Z758⟩,⟨(R u65 Z1701 65),Z5293,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6138,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3830,Z7154,(R Z268 u14 14)⟩,⟨Z961,Z4676,Z961,Z961⟩,⟨(R u104 Z1862 104),Z5452,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2670 52),Z6422,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4128 u84 84) u90 90),Z7313,(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z4876,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),Z5641,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3020 57),Z6724,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z586,(R Z4288 u90 90),Z7553,Z586⟩,⟨(R Z1393 u123 123),(R Z5146 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2270 107),Z5823,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3430,Z6814,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z6978,(R u1 Z42 1)⟩,⟨(R u78 Z798 78),Z4523,Z7820,(R u78 Z798 78)⟩,⟨Z1741,(R Z5340 u90 90),Z1741,Z1741⟩,⟨(R u104 Z2482 104),Z6218,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R Z7205 u28 28),(R u7 Z315 7)⟩,⟨(R Z991 u28 28),(R Z4757 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1922 u117 117),(R Z5511 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2744,(R Z6493 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u78 Z484 78),(R Z4162 u84 84),Z7398,(R u78 Z484 78)⟩,⟨Z1182,(R Z5066 u84 84),Z1182,Z1182⟩,⟨Z2149,Z5680,Z2149,Z2149⟩,⟨(R u126 Z3206 126),Z6748,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,Z4328,(R Z7594 u28 28),Z625⟩,⟨(R Z1472 u30 30),(R (R Z5179 u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2288,Z5903,Z2288,Z2288⟩,⟨Z3501,(R Z6840 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7038,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4564,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,(R Z5366 u90 90),Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6298,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3984,Z7234,(R u71 Z332 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4785 u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z1961 104),(R Z5559 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2857 120),(R Z6554 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z531,Z4204,Z7461,Z531⟩,⟨(R u57 Z1239 57),(R Z5096 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5710,Z2186,Z2186⟩,⟨Z3328,(R Z6769 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z692 78),(R Z4384 u93 93),(R Z7643 u28 28),(R u78 Z692 78)⟩,⟨(R u127 Z1597 127),(R Z5225 u93 93),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2344 u125 125),Z5994,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3546,Z6866,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,Z6903,(R u1 Z14 1)⟩,⟨(R u7 Z725 7),Z4446,Z7714,(R u7 Z725 7)⟩,⟨(R Z1656 u128 128),(R Z5264 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6086,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z3799,Z7100,(R Z191 u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),Z4643,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5419 u93 93),Z1833,Z1833⟩,⟨Z2632,Z6386,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z4024,Z7271,(R u1 Z389 1)⟩,⟨Z1116,Z4841,Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z5610,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6670,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,(R Z4267 u90 90),Z7515,Z574⟩,⟨Z1370,(R Z5128 u84 84),Z1370,Z1370⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨Z3386,Z6797,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z6951,(R u65 Z30 65)⟩,⟨(R Z780 u14 14),Z4488,(R Z7765 u28 28),(R Z780 u14 14)⟩,⟨Z1712,(R Z5299 u117 117),Z1712,Z1712⟩,⟨(R u127 Z2441 127),Z6174,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R Z272 u14 14),Z3841,Z7169,(R Z272 u14 14)⟩,⟨(R Z968 u84 84),Z4688,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,Z5468,Z1876,Z1876⟩,⟨(R u52 Z2680 52),Z6447,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z440,(R (R Z4134 u84 84) u93 93),Z7332,Z440⟩,⟨(R u7 Z1148 7),Z4884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5655,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u52 Z3079 52),Z6730,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z590,(R Z4294 u90 90),Z7569,Z590⟩,⟨Z1439,(R Z5152 u84 84),Z1439,Z1439⟩,⟨(R u107 Z2274 107),(R Z5833 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3443,(R Z6819 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z6994 u28 28),(R u65 Z62 65)⟩,⟨Z809,Z4532,Z7831,Z809⟩,⟨Z1750,(R Z5346 u90 90),Z1750,Z1750⟩,⟨Z2493,Z6238,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z319 71),Z3879,Z7214,(R u71 Z319 71)⟩,⟨Z1030,(R Z4762 u84 84),Z1030,Z1030⟩,⟨Z1931,(R Z5524 u93 93),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6499,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z499,(R Z4170 u84 84),(R Z7413 u28 28),Z499⟩,⟨Z1203,(R Z5071 u84 84),Z1203,Z1203⟩,⟨Z2160,Z5685,Z2160,Z2160⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6752,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),Z4340,Z7605,(R Z651 u93 93)⟩,⟨Z1553,(R (R Z5188 u84 84) u117 117),Z1553,Z1553⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨Z3509,(R Z6845 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z7042,(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z4570,Z864,Z864⟩,⟨(R Z1789 u43 43),(R Z5374 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2566,Z6314,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z336 7),Z3992,Z7241,(R u7 Z336 7)⟩,⟨Z1080,(R Z4789 u90 90),Z1080,Z1080⟩,⟨Z1977,(R Z5566 u93 93),Z1977,Z1977⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6567 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z540,Z4224,Z7473,Z540⟩,⟨(R u121 Z1276 121),(R (R Z5102 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2217 107),Z5725,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3339,Z6775,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z699 78),(R Z4399 u93 93),Z7653,(R u78 Z699 78)⟩,⟨Z1614,Z5235,Z1614,Z1614⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z6910,(R u1 Z18 1)⟩,⟨(R u71 Z740 71),(R Z4456 u117 117),(R Z7734 u28 28),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6106,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,Z7121,(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,Z4654,Z926,Z926⟩,⟨Z1846,Z5433,Z1846,Z1846⟩,⟨Z2658,Z6399,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),(R Z4034 u117 117),Z7277,(R u1 Z398 1)⟩,⟨(R Z1126 u118 118),(R Z4845 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5615,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z2965,Z6714,Z2965,Z2965⟩⟩,⟨⟨Z578,(R Z4272 u90 90),(R Z7523 u28 28),Z578⟩,⟨Z1378,(R Z5133 u84 84),Z1378,Z1378⟩,⟨Z2258,Z5774,Z2258,Z2258⟩,⟨Z3413,Z6805,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z6961 u28 28),(R u65 Z34 65)⟩,⟨(R u78 Z787 78),Z4494,Z7793,(R u78 Z787 78)⟩,⟨Z1723,(R Z5315 u90 90),Z1723,Z1723⟩,⟨Z2454,Z6186,Z2454,Z2454⟩⟩,⟨⟨(R u78 Z291 78),Z3860,Z7190,(R u78 Z291 78)⟩,⟨(R u52 Z974 52),Z4702,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1894,Z5486,Z1894,Z1894⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z6455 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4142 u84 84),Z7349,(R Z462 u14 14)⟩,⟨(R u71 Z1163 71),(R Z4894 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5659 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6735,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z594,(R (R Z4300 u90 90) u117 117),Z7581,Z594⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5166 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2278 107),(R Z5843 u117 117),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3449,(R Z6829 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7002,(R u65 Z66 65)⟩,⟨(R u1 Z819 1),(R Z4540 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1756,(R Z5355 u90 90),Z1756,Z1756⟩,⟨Z2507,Z6247,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z3931,Z7220,(R u71 Z324 71)⟩,⟨Z1044,(R Z4768 u90 90),Z1044,Z1044⟩,⟨(R Z1945 u40 40),(R (R Z5528 u93 93) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2825,Z6518,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4176 u84 84) u117 117),Z7428,(R Z518 u43 43)⟩,⟨(R u120 Z1212 120),(R (R Z5082 u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2166,Z5691,Z2166,Z2166⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6757,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u78 Z682 78),Z4362,Z7619,(R u78 Z682 78)⟩,⟨Z1558,(R Z5201 u90 90),Z1558,Z1558⟩,⟨Z2319,Z5970,Z2319,Z2319⟩,⟨Z3522,Z6852,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z155,Z3757,Z7050,Z155⟩,⟨Z877,(R Z4576 u117 117),Z877,Z877⟩,⟨Z1797,(R Z5380 u90 90),Z1797,Z1797⟩,⟨Z2596,Z6334,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z3998,(R Z7248 u28 28),(R u7 Z342 7)⟩,⟨Z1092,(R Z4797 u90 90),Z1092,Z1092⟩,⟨(R u7 Z1995 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6590,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,Z4234,Z7490,Z550⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5109 u84 84) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2224 107),Z5733,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3353,Z6782,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z703 78),(R Z4404 u93 93),Z7663,(R u78 Z703 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5247,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2360 62),Z6030,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z6917,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4470,(R Z7745 u28 28),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5285,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6122,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R Z7133 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,Z4667,Z940,Z940⟩,⟨Z1853,Z5446,Z1853,Z1853⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6409 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z421 65),Z4044,Z7289,(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z4861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5633,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6719,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z582,(R Z4282 u90 90),Z7535,Z582⟩,⟨(R Z1389 u123 123),(R Z5140 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2262,(R Z5784 u117 117),Z2262,Z2262⟩,⟨Z3424,Z6809,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z6971,(R u1 Z38 1)⟩,⟨Z794,Z4514,Z7802,Z794⟩,⟨Z1730,(R (R Z5328 u90 90) u93 93),Z1730,Z1730⟩,⟨(R Z2477 u64 64),Z6198,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3866,Z7195,(R u7 Z305 7)⟩,⟨Z982,(R Z4716 u117 117),Z982,Z982⟩,⟨Z1908,(R Z5495 u117 117),Z1908,Z1908⟩,⟨Z2735,Z6478,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z473 78),(R Z4150 u84 84),(R Z7359 u28 28),(R u78 Z473 78)⟩,⟨(R u71 Z1171 71),(R Z5060 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),Z6741,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z598,(R Z4316 u93 93),(R Z7589 u28 28),Z598⟩,⟨Z1464,(R Z5173 u84 84),Z1464,Z1464⟩,⟨Z2283,Z5855,Z2283,Z2283⟩,⟨Z3472,Z6833,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7018,(R u65 Z70 65)⟩,⟨(R u65 Z845 65),Z4558,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R (R Z5359 u90 90) u117 117),Z1760,Z1760⟩,⟨(R u57 Z2521 57),Z6258,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3978 u84 84),Z7227,(R u71 Z328 71)⟩,⟨(R Z1070 u93 93),Z4779,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1951 104),(R Z5543 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6534 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4192 u90 90),(R Z7446 u28 28),(R u107 Z523 107)⟩,⟨(R u120 Z1224 120),(R Z5090 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R Z5698 u117 117),Z2177,Z2177⟩,⟨Z3321,Z6763,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z687 78),(R Z4376 u93 93),Z7634,(R u78 Z687 78)⟩,⟨Z1584,Z5215,Z1584,Z1584⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3530,Z6860,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z7078,Z163⟩,⟨Z887,Z4623,Z887,Z887⟩,⟨Z1818,(R Z5395 u90 90),Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u118 118),Z6354,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4008,(R Z7253 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1102 u30 30),(R Z4814 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5582 u93 93) u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2944 57),Z6614,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z557,Z4247,Z7501,Z557⟩,⟨Z1352,(R Z5117 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z5741,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,Z6786,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4415 u93 93),Z7674,(R u7 Z710 7)⟩,⟨Z1638,Z5252,Z1638,Z1638⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41413 ok41413)
