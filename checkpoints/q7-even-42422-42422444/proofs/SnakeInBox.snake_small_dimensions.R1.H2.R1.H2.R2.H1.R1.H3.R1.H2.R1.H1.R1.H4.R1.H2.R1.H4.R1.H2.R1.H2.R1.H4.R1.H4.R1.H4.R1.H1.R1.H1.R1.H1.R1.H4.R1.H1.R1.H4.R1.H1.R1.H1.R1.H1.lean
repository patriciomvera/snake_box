import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s42467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 7674737344151785357360) (lf 57349)) (node (lf 88521223381137) (lf 1026906483658752028) (lf 88521223381137) (lf 88521223381137)) (node (lf 58829979639883) (lf 1035951066443415604) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 8560081958509419560968) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112161730035853) (lf 900822189115768890) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 14227767350) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107619411) (lf 900822188511789114) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8191246158425383026700) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 131949851967499) (lf 86321931657363) (lf 86321931657363)) (node (lf 102266595197074) (lf 131957099724906) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558295504352788506) (lf 126452293746752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211543) (lf 1044936278686892054) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 1053925882802470936) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630403) (lf 119852807667764) (lf 1630403) (lf 1630403)) (node (lf 15638241507) (lf 9150593984532266614870) (lf 15638241507) (lf 15638241507)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 963856091224653852) (lf 936859785516154954) (lf 1597575)) (node (lf 12013838499) (lf 900805692213428252) (lf 12013838499) (lf 12013838499)) (node (lf 182524299550794) (lf 1008908577555300406) (lf 182524299550794) (lf 182524299550794)) (node (lf 69826572574823) (lf 8191291192222633558024) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 123154362794048) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 14227767360) (lf 96768634470540) (lf 96768634470540)) (node (lf 6376054855) (lf 1026930672914726976) (lf 6376054855) (lf 6376054855)) (node (lf 16712130791) (lf 7305631310497920057364) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 10201071640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 1116987273641361452) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 954873080621727816) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 7010483408616565243930) (lf 3195173) (lf 3195173))) (node (node (lf 2214830101) (lf 9150503878454858579992) (lf 2214830101) (lf 2214830101)) (node (lf 15369609417) (lf 1116994970222805044) (lf 15369609417) (lf 15369609417)) (node (lf 131407277777063) (lf 1117021358905032810) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 7305766427282834440228) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 16107044871) (lf 8560226103384309628990) (lf 1237127)) (node (lf 125355869642914) (lf 8486457122796149047324) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 8456241206) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 8191020978444014092300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 1080976068271767563) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 1026937269984591936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040033) (lf 8191246162823429537812) (lf 2040033) (lf 2040033))) (node (node (lf 1677910025) (lf 774702707247513624) (lf 1677910025) (lf 1677910025)) (node (lf 434221) (lf 1035922479140831276) (lf 434221) (lf 434221)) (node (lf 123160269340830) (lf 9150611991234194735176) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 7674701303260138422298) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 981868290106933272) (lf 6375612447) (lf 6375612447)) (node (lf 127007083520195) (lf 1008916274136809524) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 8559955857719852957704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359083) (lf 7305766428382346068006) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 116553870114827) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 12482723892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579145) (lf 123153758814262) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 7010483400919983849484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 117656200593419) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 14362329174) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8120868889) (lf 1117012562409111616) (lf 8120868889) (lf 8120868889)) (node (lf 3326217) (lf 7305649325995941199894) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 1008889885857595416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96114251527134608856825886) (lf 8043744281021662281772) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 8855401042256591503444) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 828759099197227040) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 1026937269984591924) (lf 5436416009) (lf 5436416009)) (node (lf 128108608659657) (lf 7674566185375712411656) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359091) (lf 936849888971980842) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548869) (lf 83567178874887) (lf 8560226095687728234544) (lf 548869)) (node (lf 725166411895472272) (lf 1116978477548339228) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 99740291233317385788735498) (lf 1035953265466703924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 936849886690279432) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1053944574500093963) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 16643981366) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 954865384040333370) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 85772108734610) (lf 702645109048705048) (lf 85772108734610) (lf 85772108734610)) (node (lf 11437260579116744491030) (lf 16644030584) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 1117024657037197376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 7527172385566955733016) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 128649974431796) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603428) (lf 9150666042126304673878) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227993) (lf 8560226086891635212320) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106663500726406) (lf 1105972) (lf 999913478834339920) (lf 106663500726406)) (node (lf 15235080355) (lf 981870486714056732) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 1116994970222805046) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 5534689831825006821388) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140957193) (lf 128649974513675) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 15301640256) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631495) (lf 1117002666804314176) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8560054943508725055508) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 123155503644696) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454634) (lf 900814488306368556) (lf 104466155454634) (lf 104466155454634)) (node (lf 105785658228184424664186958) (lf 8855401035659521736776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227943) (lf 7305649328194964455450) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 8855392002071987912728) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358017413314) (lf 117653516058676) (lf 125358017413314) (lf 125358017413314)) (node (lf 131407143526599) (lf 6272523563778688778248) (lf 131407143526599) (lf 131407143526599)) (node (lf 3514795) (lf 8781587017975575740452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 1106046) (lf 8560226107782356140102) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 11543150636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434569) (lf 1053952271081603126) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268718) (lf 6051207673089068548108) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14026940553) (lf 1026937269984591883) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 131955086458956) (lf 16040452267) (lf 16040452267)) (node (lf 5839167513) (lf 1117009263874179136) (lf 5839167513) (lf 5839167513)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139))) (node (node (lf 2214797321) (lf 900803493190074392) (lf 2214797321) (lf 2214797321)) (node (lf 35738356244535) (lf 7822320301741961707564) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338081) (lf 9150639012831959007304) (lf 6510338081) (lf 6510338081)) (node (lf 3391797) (lf 7674755346455666966554) (lf 3391797) (lf 3391797))) (node (node (lf 4228112407) (lf 9150593950447406153752) (lf 4228112407) (lf 4228112407)) (node (lf 1035937878814244998) (lf 1117002666804314164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 7010438362724686807048) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506539) (lf 7674737338654227218470) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155085) (lf 123154362794036) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 14227767348) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178579089) (lf 136347898544182) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 7674593209172499939340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 1080983764853276683) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 131956428636256) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120770585) (lf 1053965465221333056) (lf 8120770585) (lf 8120770585)) (node (lf 3326221) (lf 7674593214670058078230) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635262088) (lf 7822257240352062128152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819316894) (lf 981879285223211052) (lf 12819316894) (lf 12819316894)) (node (lf 15369789603) (lf 8855446078252865290324) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 855785095008075808) (lf 3162443) (lf 3162443))) (node (node (lf 35736342732825) (lf 774704901304713244) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 1117009263874179124) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 828752500516749320) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408249) (lf 8560181056392919564330) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 1008889888475185176) (lf 999903583229689918) (lf 286731)) (node (lf 1008894837821472912) (lf 900805692213346332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314768067) (lf 1080990361923141684) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857656139946) (lf 7305766411889671651336) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385055) (lf 109955995140107) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1008908579568877626) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558702772373) (lf 8264843990133075312664) (lf 116558702772373) (lf 116558702772373)) (node (lf 1515672) (lf 918828887084269612) (lf 1515672) (lf 1515672)) (node (lf 122060489179290) (lf 8265060189303468556360) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621714) (lf 8265042148516679974936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235375299) (lf 102258876825652) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1117015861346893920) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 1105984) (lf 1071978769453793374) (lf 1409392645)) (node (lf 1351717) (lf 1053928081825726492) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 117653516058678) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 8456241163) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 16643981376) (lf 3154468903) (lf 3154468903)) (node (lf 122609976533143) (lf 1026932871938015296) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 855785094202769428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963857191877664902) (lf 136349643374616) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 855786745484361882) (lf 837764092986343468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658223678075989245982) (lf 8412724213885960978504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 7305703371390492999706) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575444) (lf 8265105198911463276568) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 126450682822708) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7674476113383164837896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 7674638259462424887334) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143286557491204) (lf 963864887317676076) (lf 8781695123058330501190) (lf 9740205143286557491204)) (node (lf 127005338427555) (lf 117659287601196) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192781) (lf 954875276826345526) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 6272586616372495335436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674638256168252833928) (lf 1008923973335646294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120885321) (lf 1035945568885194816) (lf 8120885321) (lf 8120885321)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 1026904284635496472) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 8486403088396713525292) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 8855392030659290234956) (lf 15101321425) (lf 15101321425)) (node (lf 3162431) (lf 7305649331493499338784) (lf 3162431) (lf 3162431))) (node (node (lf 10805829783) (lf 1116976278928293912) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1008918473160097844) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 5903651732698609958920) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 8191291208715307974694) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017453136398098442) (lf 136347495333899) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167038635) (lf 15301640244) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353681) (lf 1008908577555349562) (lf 132506252353681) (lf 132506252353681)) (node (lf 16174948529) (lf 855785093665898508) (lf 16174948529) (lf 16174948529))) (node (node (lf 29139004497941) (lf 1035951068658057312) (lf 29139004497941) (lf 29139004497941)) (node (lf 131953275027600) (lf 128658162139236) (lf 131953275027600) (lf 131953275027600)) (node (lf 12691900407449786056728) (lf 1035953265466703936) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3260687) (lf 7305703369191469744150) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 900803493190172696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592305) (lf 1008900882987483180) (lf 4362592305) (lf 4362592305)) (node (lf 15772442819) (lf 9150621005030519259220) (lf 15772442819) (lf 15772442819)) (node (lf 3391821) (lf 999900283084193824) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293657) (lf 85765531271196) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595147913) (lf 1035945568885194804) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 7674593206973476683784) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3187075) (lf 855785096081817648) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 85770967187484) (lf 936857586492899398) (lf 548899)) (node (lf 2885984291) (lf 85770363125788) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173263995074) (lf 131949851967540) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 117656804573248) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 136351925076026) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647124) (lf 954873077803057216) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800679) (lf 7305604288900155785236) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 8855139800492854706200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513944) (lf 1026915279751774252) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701915) (lf 8486457146985404858440) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 8560226081394077073430) (lf 3211553) (lf 3211553))) (node (node (lf 2214830107) (lf 900803496814116888) (lf 2214830107) (lf 2214830107)) (node (lf 14295867587) (lf 1008908577555300404) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643271) (lf 9150639029324633423974) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 855785095276511268) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 14362402902) (lf 8560181067388035842110) (lf 188423)) (node (lf 125905692565667) (lf 8265042150715703230492) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 126450682822710) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 7010429357724455305228) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 1008916276754251848) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 999917328870719638) (lf 112158642372672) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720444884563640414) (lf 1071957876316946452) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 13745439023113) (lf 7895981166252251250712) (lf 13745439023113) (lf 13745439023113)) (node (lf 483357) (lf 954857684640202796) (lf 483357) (lf 483357)) (node (lf 122610245099679) (lf 9150593976835685220424) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309867) (lf 936849887898239002) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 8456241204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 828743704423596040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178857) (lf 936849888703545382) (lf 3178857) (lf 3178857)))) (node (node (node (lf 900803498022609030) (lf 9060220980) (lf 8781695136252470034526) (lf 900803498022609030)) (node (lf 126455515504774) (lf 128654404042796) (lf 126455515504774) (lf 126455515504774)) (node (lf 101553901350691461298487312) (lf 1008923970718318646) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662138960) (lf 7453178237092054122508) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812127763) (lf 1080981567373705302) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 123159664394326) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967253) (lf 117656200593472) (lf 8120967253) (lf 8120967253)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349909) (lf 837753097467379736) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705567) (lf 8855355984270085161004) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709957996704) (lf 1117004866230616140) (lf 123709957996704) (lf 123709957996704)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 102265050841116) (lf 12819095707) (lf 12819095707)) (node (lf 7047028807) (lf 112158642372660) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 828750301493461000) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408241) (lf 8781650069469870669862) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552966797) (lf 123151745204235) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 16643981364) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898653840) (lf 1116994970222854202) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 1044936278015803404) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 128658296356966) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 125352782102592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 981868287690801176) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047604256) (lf 109955995058228) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195720049893474) (lf 8412724221582542372950) (lf 195720049893474) (lf 195720049893474)) (node (lf 3211601) (lf 7674701306558673305632) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919787536) (lf 918820090991247388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035209) (lf 1008926169741606964) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 828759097586614280) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3383707) (lf 1044936280431722544) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 1105931) (lf 8191246178216592326704) (lf 90117)) (node (lf 123705863938201) (lf 1035913683047710748) (lf 123705863938201) (lf 123705863938201)) (node (lf 99739700883462732043010058) (lf 1080987063388209204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 855785093397463048) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139275) (lf 918836583665713163) (lf 139275) (lf 139275)) (node (lf 1053944579064422562) (lf 14362001462) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430150867) (lf 7822338323837052616762) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8560181039900245147660) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 15704506474) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 1080992560946430016) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 1071957876451164182) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 1080947480969347096) (lf 102815008776339) (lf 102815008776339)) (node (lf 1663171) (lf 123151745204276) (lf 1663171) (lf 1663171)) (node (lf 128108474425509) (lf 1008923972731666518) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391829) (lf 8191246169420499304480) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1008892087498440732) (lf 999910180299456586) (lf 1335443)) (node (lf 15235063971) (lf 918820090991345692) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 1026922976333217846) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856897103) (lf 8560226073697495678984) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 123151745286155) (lf 1433759) (lf 1433759)) (node (lf 95119165653132) (lf 14362001472) (lf 95119165653132) (lf 95119165653132)) (node (lf 6376054807) (lf 1035937872303685696) (lf 6376054807) (lf 6376054807)) (node (lf 16712130775) (lf 7674566191972782178324) (lf 16712130775) (lf 16712130775))) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015911276699) (lf 94566456131628) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 8265105225299742343240) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 7305631313796454940698) (lf 3227941) (lf 3227941))) (node (node (lf 2214830093) (lf 7896161310237346398232) (lf 2214830093) (lf 2214830093)) (node (lf 15369674953) (lf 109955995140148) (lf 15369674953) (lf 15369674953)) (node (lf 135805324288199) (lf 1117024657439916144) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 7674701308757696561188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 16107233392) (lf 8781695118660283990078) (lf 1368199)) (node (lf 15302230181) (lf 8265105201110486532124) (lf 15302230181) (lf 15302230181)) (node (lf 7449862223) (lf 1008916274136809526) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 8559955859918876213260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940557) (lf 112158642372619) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (node (lf 6510272597) (lf 1035944469373550656) (lf 6510272597) (lf 6510272597)) (node (lf 1974497) (lf 8560181044298291658772) (lf 1974497) (lf 1974497))) (node (node (lf 18143619751945) (lf 83566508015640) (lf 18143619751945) (lf 18143619751945)) (node (lf 434205) (lf 1080958476085624876) (lf 434205) (lf 434205)) (node (lf 122610177982622) (lf 1026930674659786824) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260721) (lf 8191210137324945391642) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 8412724187497681911832) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 1026930672914726964) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 8781316786604770230280) (lf 1908841) (lf 1908841)) (node (lf 3391851) (lf 7674701309857208188966) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 117656804573236) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 524340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724066449) (lf 125352782102582) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074417) (lf 7305631306099873546252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111059) (lf 1008926169741606923) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 125358956118106) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120967241) (lf 119855223881792) (lf 8120967241) (lf 8120967241)) (node (lf 3195149) (lf 7674584207470803320854) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635278484) (lf 1116976278525100056) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96114251522628260181950494) (lf 8265105209906579554348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 9150548947436481200212) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7305703374689027883040) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 125354795368476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 1035944469373550644) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 8191075019440519381000) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391859) (lf 999900283755282474) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155655) (lf 900803497418096664) (lf 891817192172601406) (lf 155655)) (node (lf 8264866511433774596240) (lf 85770363109404) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120410282221763) (lf 1080989262411497524) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 999900281473581064) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 1080966172666970123) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1032246) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 8265105217603160948794) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 8191291194421656813580) (lf 1728691) (lf 1728691))) (node (node (lf 954848893111279762) (lf 7526974227183351070744) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512784544503578662) (lf 94561624293420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 131949851967552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 8560145016600784257046) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759250) (lf 7822320290746845429784) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14161600707) (lf 131948911968308) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1080981566769725526) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 8781587015776552484896) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 1105974) (lf 1044949475108126800) (lf 872488965)) (node (lf 12013887651) (lf 1008892084880932892) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 109955995140150) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 5682263784414951669772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 131950455947328) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 15435874368) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631447) (lf 109959619084352) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161192) (lf 828759098391920660) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 104466155454618) (lf 1008900880973873196) (lf 104466155454618) (lf 104466155454618)) (node (lf 105784551419033653416149022) (lf 9150548940839411433544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 9150539907251877609496) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554284226) (lf 119852807749684) (lf 125358554284226) (lf 125358554284226)) (node (lf 131407143526567) (lf 6493884492663606050824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9739988966106397196292) (lf 94561490010123) (lf 8781587036667273412678) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 102266124582956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192783) (lf 1080973869248479286) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436235950) (lf 6272568601973985820684) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 117661971955796) (lf 12819226791) (lf 12819226791)) (node (lf 6510272585) (lf 116556688949312) (lf 6510272585) (lf 6510272585)) (node (lf 3252619) (lf 5903651740395191353366) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929301) (lf 954846689523826712) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244511) (lf 7896107278036934131756) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689952801) (lf 9150666034429723279432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 8191291202118238208026) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 1008889887871205400) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 109959619084340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 7305586267904576503816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162479) (lf 8191246172719034187814) (lf 3162479) (lf 3162479)))) (node (node (node (lf 80999653353768227677749252) (lf 125351036878859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 14362001460) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353737) (lf 900822184887844922) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 828755799320117260) (lf 16175145169) (lf 16175145169))) (node (node (lf 14161240211) (lf 119855223881739) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027628) (lf 136354475212896) (lf 131953275027628) (lf 131953275027628)) (node (lf 12691900407449786155080) (lf 1080987063388209216) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8264979098121896673304) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 8486511174787770613804) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772475619) (lf 9150593983432754987092) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 891813892027105312) (lf 3195211) (lf 3195211))) (node (node (lf 53328528777241) (lf 6862963500321660567580) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 116556688949300) (lf 13490512009) (lf 13490512009)) (node (lf 132506789388489) (lf 7305649318299359805448) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424633) (lf 8191264189316566958122) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 1116976279532273688) (lf 1044939579503476798) (lf 548875)) (node (lf 1008894837687255184) (lf 954848888547098652) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 119860459299010) (lf 1117019159478976564) (lf 119860459299010) (lf 119860459299010)) (node (lf 130857655943338) (lf 7674701293364533772296) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647199) (lf 112155286831115) (lf 647199) (lf 647199)) (node (lf 3288702989) (lf 117660227125306) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 1026922978078392378) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 1237015) (lf 1237015)) (node (lf 2031801) (lf 954857684640104492) (lf 2031801) (lf 2031801)) (node (lf 120410617757850) (lf 7896161336625625464904) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 8560181045397803286550) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 8633977029991542095896) (lf 1286173) (lf 1286173)) (node (lf 13758963907) (lf 900822184887795764) (lf 13758963907) (lf 13758963907)) (node (lf 61029808136231) (lf 8855473108646722584676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 7674593222366639472676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 13422878792) (lf 1071984267011932264) (lf 2483134469)) (node (lf 55528894341157) (lf 1080949679992602652) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 119852807749686) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 954873081225707592) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1032256) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068439) (lf 1035940071326974016) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712016057) (lf 936849887495585812) (lf 16712016057) (lf 16712016057))) (node (node (lf 963857191810515078) (lf 774702703086764056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532539) (lf 8264979109117012951084) (lf 532539) (lf 532539)) (node (lf 123710025195735) (lf 8486511190180933402696) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195179) (lf 7674638252865355120666) (lf 3195179) (lf 3195179))) (node (node (lf 87971467575436) (lf 8412679151501408124952) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 128649974513716) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 1026915279751708683) (lf 8560289163674697580624) (lf 9740205143287027277830)) (node (lf 95668720124038) (lf 119858310889516) (lf 95668720124038) (lf 95668720124038)) (node (lf 62128917192777) (lf 1008922871206674486) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 828747003226963980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1008923970718318603) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 5839069209) (lf 1053959967663112256) (lf 5839069209) (lf 5839069209)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349911) (lf 1035911484024455192) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025113761) (lf 954875279644983372) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 7674584212968361459744) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 5436416071) (lf 1026932871938015284) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 7305604282303086018568) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309935) (lf 8560226090190170095654) (lf 3309935) (lf 3309935)))) (node (node (node (lf 95118293082253) (lf 8456142859) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 15435874356) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080987069898653896) (lf 1026922976333267002) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367650955440) (lf 891813890684928012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190542357) (lf 1053965465221333003) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275011216) (lf 131956697071716) (lf 131953275011216) (lf 131953275011216)) (node (lf 12691900407449651839000) (lf 1053967664244621376) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3293455) (lf 7674638250666331865110) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 918817891968090136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592289) (lf 1116987274044571692) (lf 4362592289) (lf 4362592289)) (node (lf 15772442787) (lf 9150639019429028773972) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 1044936279357980704) (lf 3457357) (lf 3457357))) (node (node (lf 87045020344130017658339344) (lf 837755296490618908) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638077641) (lf 1080981565829988404) (lf 15638077641) (lf 15638077641)) (node (lf 1117024664621465828) (lf 6494019600652427411464) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3219847) (lf 891813893100847152) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85766202163211) (lf 999907981276201030) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 837755296893321244) (lf 2886000675) (lf 2886000675)) (node (lf 128657491845314) (lf 900822184887795766) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856929895) (lf 8560181037701221892104) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 117653516058635) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 12483280954) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 963880277192015936) (lf 14295916693) (lf 14295916693)) (node (lf 8523800663) (lf 7674539170375017906196) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517438318590189256710) (lf 94568200896536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513944) (lf 1035922479140732972) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701911) (lf 8634031099575349706824) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8781695096670051434518) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 7896125281440327368728) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609411) (lf 1026922976333217844) (lf 15369609411) (lf 15369609411)) (node (lf 128108608643239) (lf 9150666050922397696102) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162463) (lf 936849888569327652) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 15033491552) (lf 8781541996272953114686) (lf 319495)) (node (lf 11544076450) (lf 8265060165114212745244) (lf 11544076450) (lf 11544076450)) (node (lf 6375989323) (lf 128649974513718) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 7305577262904345001996) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 109959619084299) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951382) (lf 963886874261880896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640382) (lf 7674701299961603538964) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1677910037) (lf 8043555118842196099096) (lf 1677910037) (lf 1677910037)) (node (lf 532533) (lf 963864884029161516) (lf 532533) (lf 532533)) (node (lf 123160269373654) (lf 1008916276150272072) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326251) (lf 999900282681540634) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 918844280247222324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 7305577260705321746440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3228009) (lf 999900283486847014) (lf 3228009) (lf 3228009)))) (node (node (node (lf 109960827576454) (lf 4295393291) (lf 109960827576454) (lf 109960827576454)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298454544) (lf 117656200593462) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662138928) (lf 8191048000041778364428) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 1080981565829988363) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 125358687682646) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510256153) (lf 1008926169741606976) (lf 6510256153) (lf 6510256153)) (node (lf 3227913) (lf 8560009908611962896406) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 83567179120664) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672815) (lf 7896161321232462676012) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 8265105231896812109908) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674593220167616217120) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 10469507100) (lf 14966579355) (lf 14966579355)) (node (lf 4899528713) (lf 963886874261880884) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860028488) (lf 7010483398720960593928) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3441009) (lf 7305703380186586021930) (lf 3441009) (lf 3441009)))) (node (node (node (lf 94568470151309) (lf 128649974431755) (lf 94568470151309) (lf 94568470151309)) (node (lf 837765199746654370) (lf 1032244) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1080987069898621072) (lf 102263037624378) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 7453340366678639755276) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 123153758814219) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1053968763756265536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 909828289865531414) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 1008889885857677336) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 112155286749236) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 8486511197877514797142) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 8191210140623480274976) (lf 3244369) (lf 3244369))) (node (node (lf 88521357631641) (lf 954848888547082268) (lf 88521357631641) (lf 88521357631641)) (node (lf 1044949476249747592) (lf 1026940568519524404) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227)) (node (lf 3408255) (lf 1071957878195994672) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 9060220939) (lf 8560181059691454447664) (lf 155653)) (node (lf 123705863938193) (lf 1053928081825628188) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 1117015860944044084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 891813890416492552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 981886979388424203) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 15033172022) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8265096210403906191418) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 8781541968785162420236) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 702645108243398680) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 136355548954736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 1117021358502264896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 7305766419586253045782) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 1116976278525181976) (lf 120407194820755) (lf 120407194820755)) (node (lf 1728707) (lf 125351036895284) (lf 1728707) (lf 1728707)) (node (lf 15369789605) (lf 9150621006130030886998) (lf 15369789605) (lf 15369789605)) (node (lf 3424597) (lf 8560181050895361425440) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 1044946176573243466) (lf 1597587)) (node (lf 11476983971) (lf 954848888547180572) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199564) (lf 1035930175722176566) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129856897071) (lf 8781587002582412951560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95668115996806) (lf 125351036977163) (lf 95668115996806) (lf 95668115996806)) (node (lf 96768634421388) (lf 14630469696) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839052823) (lf 1053952271081603136) (lf 5839052823) (lf 5839052823)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 837764092583657516) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 8412679177889687191624) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 7674566195271317061658) (lf 3162407) (lf 3162407))) (node (node (lf 1946329101) (lf 8265096191712208519192) (lf 1946329101) (lf 1946329101)) (node (lf 15369674957) (lf 112155286831156) (lf 15369674957) (lf 15369674957)) (node (lf 135805324288167) (lf 5460866824533992112136) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342687) (lf 7674737337554715590692) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 16107044875) (lf 8560199086184591867974) (lf 1630343)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1026930672914726966) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 8781316788803793485836) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10805715081) (lf 963886877550231636) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 5839167561) (lf 1053958868151468096) (lf 5839167561) (lf 5839167561)) (node (lf 16644964576) (lf 8191291198819703324692) (lf 16644964576) (lf 16644964576))) (node (node (lf 2214797333) (lf 837753097467363352) (lf 2214797333) (lf 2214797333)) (node (lf 368669) (lf 1116987273641459756) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 8855473093253559795784) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7674737332057157451802) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 8486511163792654336024) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 1035937872303685684) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 5903633718300100444168) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441003) (lf 8560145025396877279270) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 117653515960331) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 13422362676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353741) (lf 126452293746742) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 828753600296828940) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013723795) (lf 1026940568519524363) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 125359358771296) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510157849) (lf 1026943867054456896) (lf 6510157849) (lf 6510157849)) (node (lf 3244301) (lf 828753600967917590) (lf 3244301) (lf 3244301))) (node (node (lf 828746454143238280) (lf 83571339870232) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844126878) (lf 9150548925446248644652) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772459235) (lf 8486511196778003169364) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 7674638256163890004000) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 126454307012636) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 1053958868151468084) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 6272631650169745866760) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 1044936280029069354) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 954846692946640920) (lf 909831590682116158) (lf 548871)) (node (lf 1008894837821505688) (lf 837755296490635292) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129206375243971) (lf 1117018059967332404) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 1044936277747367944) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385035) (lf 109955995140103) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 12482773050) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 963872583295090746) (lf 14430134467) (lf 14430134467)) (node (lf 135255098540210) (lf 5903633724897170210836) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 116558434312338) (lf 7895909108658213191704) (lf 116558434312338) (lf 116558434312338)) (node (lf 11437512784544503578646) (lf 94562295382060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 136347898544192) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195163) (lf 7453376400973216923670) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615122) (lf 7896107267041817853976) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15235342531) (lf 136347495350324) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 1035951068054077536) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293529) (lf 8560289137286418513952) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1409359877) (lf 442379) (lf 1071971072872398928) (lf 1409359877)) (node (lf 15235113123) (lf 1026906483658850332) (lf 15235113123) (lf 15235113123)) (node (lf 14027432077) (lf 112155286831158) (lf 14027432077) (lf 14027432077)) (node (lf 61030076833839) (lf 5903624713299868942348) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 131948912050187) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 15704342592) (lf 4228259887) (lf 4228259887)) (node (lf 118211661586583) (lf 954875276826345536) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130793) (lf 7674638249566820237332) (lf 16712130793) (lf 16712130793))) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104466155389082) (lf 1116987273641377836) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424664121374) (lf 963880279876485192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 7674611231267590848538) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 954846692342661144) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554316994) (lf 123151745286196) (lf 125358554316994) (lf 125358554316994)) (node (lf 127008828350631) (lf 828739306377019400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 828759099599880230) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 94562295316491) (lf 8560289158177139441734) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 11543248940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 53331750395977) (lf 1117002666804314166) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 6493929530858903093260) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027071633) (lf 116556688949259) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 1008923970718318656) (lf 8120967255) (lf 8120967255)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 963853888912785432) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 8043681230626878980140) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510223393) (lf 1117002667207360584) (lf 6510223393) (lf 6510223393)) (node (lf 3408183) (lf 8560226083593100328986) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 9150620972045170425880) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575462789254) (lf 954875276826345524) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243913) (lf 7674521149379438624776) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244399) (lf 8560181054193896308774) (lf 3244399) (lf 3244399)))) (node (node (node (lf 81000833945388945089052676) (lf 126450682724363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 14630469684) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085524113) (lf 954865381221597242) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175145137) (lf 7453250294686092181516) (lf 16175145137) (lf 16175145137))) (node (node (lf 7748434236364146507923) (lf 1026943869403299936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 15033417824) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691792315561036808216) (lf 1117015860944044096) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211535) (lf 8560054944608236683286) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 9150422813661565763608) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819218590) (lf 8855446056262632734764) (lf 12819218590) (lf 12819218590)) (node (lf 15504007363) (lf 1008922873220038740) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 909828290536620064) (lf 3342667) (lf 3342667))) (node (node (lf 53330676293661) (lf 774704902110019612) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035271) (lf 1008923970718318644) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 828753600028393480) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 8191291210914331230250) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 85770967089180) (lf 1071961177267748926) (lf 286739)) (node (lf 1335331) (lf 963856087936057372) (lf 1335331) (lf 1335331)) (node (lf 128656552321218) (lf 126452293746740) (lf 128656552321218) (lf 128656552321218)) (node (lf 129207784521898) (lf 7453376393276635529224) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647215) (lf 116557292929088) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 125356808634426) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 1035930177333149754) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 828747003763834900) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650343447) (lf 8486204919017992585240) (lf 30238650343447) (lf 30238650343447)) (node (lf 16644513944) (lf 963864884029063212) (lf 16644513944) (lf 16644513944)) (node (lf 1826911) (lf 8265096218100487585864) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8560199059796312801302) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 8855337958876459368472) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295834819) (lf 954865381221548084) (lf 14295834819) (lf 14295834819)) (node (lf 108203214782563847118798886) (lf 9150621013826612281444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 7305676355290286866468) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 13691314252) (lf 7674737351848366751806) (lf 1105927)) (node (lf 10773132750418740527108) (lf 1116978477548437532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6376005711) (lf 123151745286198) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 963880280480464968) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (node (lf 135804116066455) (lf 1080976068271767616) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708339384) (lf 999900282278887444) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1253401) (lf 7379472332187444281368) (lf 1253401) (lf 1253401)) (node (lf 483381) (lf 837764097147093036) (lf 483381) (lf 483381)) (node (lf 123710025195679) (lf 8634085142770878251080) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 855785094605422618) (lf 3244331) (lf 3244331))) (node (node (lf 86321998758028) (lf 8486466127796380549144) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 131948912050228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 5903624711100845686792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 891813892429758502) (lf 3359079) (lf 3359079)))) (node (node (node (lf 110511187435657) (lf 102258474123275) (lf 8781650092559614853200) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 123156845821996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553310987325458780586000) (lf 1117009263874179126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 7010456379322219577356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1026938369496236043) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 136353669906516) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885273) (lf 1080981565829988416) (lf 8120885273) (lf 8120885273)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 1080947480969248792) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148527) (lf 900814491930394668) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321377) (lf 9150639015030982262860) (lf 15101321377) (lf 15101321377)) (node (lf 3277119) (lf 8191093047033168429088) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 10469408796) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 1080976068271767604) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 7674539163777948139528) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 8781587019075087368230) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112710479126669) (lf 4295409675) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 15704342580) (lf 129204361715875) (lf 129204361715875)) (node (lf 1008921229187940496) (lf 1035930175722225722) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1080987063388209163) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1080989262411497536) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8560081966206000955414) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 954846689523925016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 102258474139700) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 9150666041026793046100) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490125) (lf 1071957877122252832) (lf 3490125) (lf 3490125))) (node (node (lf 87046200935750735069642768) (lf 85766202359836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399305) (lf 1117010363385823284) (lf 14027399305) (lf 14027399305)) (node (lf 1080992019110461640) (lf 828755799051681800) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3416479) (lf 936849889374634032) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 918820090991050763) (lf 1044943977549987910) (lf 1204359)) (node (lf 11208532131) (lf 9150422815860589019164) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 954865381221548086) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7674755336560062316552) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433745) (lf 119852807749643) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 13422362688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295908500) (lf 981894675969933376) (lf 14295908500) (lf 14295908500)) (node (lf 8523800631) (lf 828750302298767380) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 10200973336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1053936877918650412) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 8855392028460266979400) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 6272613645666841002010) (lf 3277089) (lf 3277089))) (node (node (lf 1946378253) (lf 8412634115505134338072) (lf 1946378253) (lf 1946378253)) (node (lf 15369674947) (lf 1035930175722176564) (lf 15369674947) (lf 15369674947)) (node (lf 135805726957799) (lf 1117019159881777254) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211615) (lf 999900283352629284) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 15301640203) (lf 7674755366246876266558) (lf 581639)) (node (lf 125355869642914) (lf 8855355975473992138780) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 131948912050230) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 7453151215494289850380) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 981896874993221643) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (node (lf 1108003719927611542) (lf 981901273039798336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563509310) (lf 8560145015501272629268) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619768329) (lf 8264916047727113371672) (lf 18143619768329) (lf 18143619768329)) (node (lf 532525) (lf 1008900880973955116) (lf 532525) (lf 532525)) (node (lf 1008928926708973726) (lf 8486529204579442917448) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178801) (lf 1044936278955327514) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 954873077803057204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 7674512142180183867400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309929) (lf 1044936279760633894) (lf 3309929) (lf 3309929)))) (node (node (node (lf 109961364447366) (lf 109960223064116) (lf 109961364447366) (lf 109961364447366)) (node (lf 1400875) (lf 11543756844) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 1035951066443415606) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792259289136) (lf 8781343810401557757964) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 126458199326806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120868937) (lf 1026940568519524416) (lf 8120868937) (lf 8120868937)) (node (lf 3260681) (lf 6272631657866327261206) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349897) (lf 954846689523843096) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216672799) (lf 8265096202707324796972) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913040483) (lf 8486466160781729382484) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7305676353091263610912) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 981901273039798324) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404901) (lf 7305631303900850290696) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457393) (lf 855785095679164458) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112160656195725) (lf 131948911968267) (lf 112160656195725) (lf 112160656195725)) (node (lf 1053937981860438178) (lf 12482723894) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1728595) (lf 7822320309438543102010) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 7453376395475658784780) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 125352782102539) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 1080990361923141696) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326229) (lf 936849887629803542) (lf 3326229) (lf 3326229))) (node (node (lf 102814874558611) (lf 1026904284635594776) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 116553870131252) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 8634085150467459645526) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260753) (lf 8560145022098342395936) (lf 3260753) (lf 3260753))) (node (node (lf 123705863954589) (lf 963856087936040988) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 119855223881780) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7674638242969750470664) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 7305766433879904206896) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 702645113813434392) (lf 8191291214212866113584) (lf 286725)) (node (lf 123705863905425) (lf 1080949679992504348) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385855918090) (lf 123153758814260) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 909828288926007304) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 1026922976333217803) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 15435874358) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8191264172823892541452) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 6862891440528599253016) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 16107159664) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 128651317035072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 7674701301061115166742) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 83571339952152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1859779) (lf 126450682740788) (lf 1859779) (lf 1859779)) (node (lf 15638241445) (lf 9150639020528540401750) (lf 15638241445) (lf 15638241445)) (node (lf 3178841) (lf 8191291205416773091360) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597603) (lf 11543085067) (lf 1071967774337515594) (lf 1597603)) (node (lf 12013854883) (lf 963856087936139292) (lf 12013854883) (lf 12013854883)) (node (lf 14027432139) (lf 1053944574500094006) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 8560289124092278980616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 126450682822667) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 15033172032) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1080973869248479296) (lf 52232641372183) (lf 52232641372183)) (node (lf 136356019618006) (lf 7674593213570546450452) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 102816351084699) (lf 94562295398444) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418639) (lf 8634040106774604464200) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 8191075029336124031002) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 8486457120597125791768) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561924391106) (lf 116553870213172) (lf 116561924391106) (lf 116561924391106)) (node (lf 128108608413863) (lf 6051162634893771505672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408225) (lf 8191291207615796346916) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 16644104312) (lf 8191291226307494019142) (lf 1122313)) (node (lf 56628540203047) (lf 8855446047466539712540) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 1035937872303685686) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 5682272791614206427148) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 8120885333) (lf 1080980466318344256) (lf 8120885333) (lf 8120885333)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 83567179104280) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 94566456229932) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 9150620998433449492552) (lf 6510338129) (lf 6510338129)) (node (lf 3326257) (lf 8560181047596826542106) (lf 3326257) (lf 3326257))) (node (node (lf 6375596059) (lf 8855446045267516456984) (lf 6375596059) (lf 6375596059)) (node (lf 963880284776317062) (lf 1080973869248479284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 8781505954281794551846) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 119852807651339) (lf 614411) (lf 614411)) (node (lf 96218878664867) (lf 13690830900) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085556881) (lf 131949851967542) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 7305658327697637818380) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 1053962166686400523) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 126458870415456) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967193) (lf 1035951066443415616) (lf 8120967193) (lf 8120967193)) (node (lf 3260685) (lf 7305658333195195957270) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635278472) (lf 837753097870065688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819316910) (lf 963864886713696300) (lf 12819316910) (lf 12819316910)) (node (lf 15369789635) (lf 8634085149367948017748) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 8781442900588476366880) (lf 3342663) (lf 3342663))) (node (node (lf 35736342749213) (lf 131951865233436) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027399367) (lf 1080980466318344244) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 6493992579054663139336) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 7674737340853250474026) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 963853892201398296) (lf 936853188446388286) (lf 155659)) (node (lf 1008894837821505680) (lf 85766202376220) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 129207314784459) (lf 125352782102580) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 1071957875511640072) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 647179) (lf 109960223064128) (lf 647179) (lf 647179)) (node (lf 3020251149) (lf 112162668904506) (lf 3020251149) (lf 3020251149)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 8043483061248158040088) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512784544503480342) (lf 900814488306352172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244826) (lf 7896125307828606435400) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 981886983952629915) (lf 8043681219631762702360) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14161633475) (lf 8456159284) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 9150639026026098540640) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 828753601907441700) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 524295) (lf 1044957171689521246) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1035913683047809052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260748) (lf 116553870213174) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5435957261) (lf 136347495432203) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 16107044928) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 981896874993221696) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 8560081965106489327636) (lf 16712130745) (lf 16712130745))) (node (node (lf 963853893275631750) (lf 131951596797976) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 102816283967642) (lf 94566456148012) (lf 102816283967642) (lf 102816283967642)) (node (lf 105785658228184424395685918) (lf 8265123239698251857992) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 8191120065332397817882) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 8043744270026546003992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554317000) (lf 125351036977204) (lf 125358554317000) (lf 125358554317000)) (node (lf 135805726941383) (lf 7305541231908302716936) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424613) (lf 7305703377987562766374) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 900814492534374444) (lf 8781650087062056714310) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 109959619084342) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 7305586270103599759372) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 981902375571374166) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 6510272537) (lf 1026938369496236096) (lf 6510272537) (lf 6510272537)) (node (lf 3318163) (lf 8191048005539336503318) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 1008889885857579032) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356211759) (lf 8265042159511796252716) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457250336) (lf 8486457149184428113996) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 8781587012478017601562) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 9150666008041444212760) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575395639430) (lf 963882476215304244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 8191029983444245594120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260783) (lf 7674755353052736733222) (lf 3260783) (lf 3260783)))) (node (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 15033172020) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178546321) (lf 963872580610555962) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506789224625) (lf 7305703363693911605260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 126459138850916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900401952093700120) (lf 123153758814272) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 837753102030815256) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 9150593961442522431532) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 8855464092651374805076) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 936849888300892192) (lf 3375437) (lf 3375437))) (node (node (lf 35736342700049) (lf 8264916049926136627228) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455614601) (lf 1026938369496236084) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 7305658325498614562824) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473785) (lf 8560226092389193351210) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 85765396856843) (lf 909835988728627270) (lf 548883)) (node (lf 2617548835) (lf 1026906483658768412) (lf 2617548835) (lf 2617548835)) (node (lf 128657491853515) (lf 1117024657037197364) (lf 128657491853515) (lf 128657491853515)) (node (lf 1071985919098699946) (lf 7674737322161552801800) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 81605370723245044590002182) (lf 116553870213131) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 126456320278586) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1116994970625966138) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 8633778871607937433624) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513944) (lf 1008900880973856812) (lf 16644513944) (lf 16644513944)) (node (lf 53332690034775) (lf 8412670170690432434248) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 8191291199919214952470) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 9150485864056349065240) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576643) (lf 963872580610506804) (lf 15369576643) (lf 15369576643)) (node (lf 131407277777123) (lf 9150666049822886068324) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473755) (lf 7305703376888051138596) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 14228185172) (lf 8191246185913173721150) (lf 73735)) (node (lf 10773348923200854310916) (lf 85770363207708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449747535) (lf 125351036977206) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567638062) (lf 828743704692031500) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288604689) (lf 1008916274136809479) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951430) (lf 1117004865827602496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826438225983) (lf 1044936278552674324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768341) (lf 7822194189957278826520) (lf 18143619768341) (lf 18143619768341)) (node (lf 483373) (lf 900814488306450476) (lf 483373) (lf 483373)) (node (lf 123710025162911) (lf 8855446071655795523656) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 891813891624452122) (lf 3260715) (lf 3260715))) (node (node (lf 87971467526284) (lf 8855401009271242670104) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217785703672605851654) (lf 136347495432244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 6124985639985762959368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383)))) (node (node (node (lf 83572548509830) (lf 4295393287) (lf 8781695128555888640080) (lf 83572548509830)) (node (lf 126455045701766) (lf 126455380754476) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553901283135817486237712) (lf 116556688949302) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7305604284502109274124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 1053959967663112203) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 14228111444) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510256201) (lf 1117010363385823296) (lf 6510256201) (lf 6510256201)) (node (lf 3178761) (lf 7674566193072293806102) (lf 3178761) (lf 3178761))) (node (node (lf 88520954912905) (lf 83571339853848) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 8265060173910305767468) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 9150666036628746534988) (lf 15101206689) (lf 15101206689)) (node (lf 3309887) (lf 828753601639006240) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 10469425180) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1117004865827602484) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 8559982879317617229832) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 8560289140584953397286) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112711552868493) (lf 112155286749195) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 16107044916) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080978823225868432) (lf 1080966172667019322) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 999900281742016524) (lf 974931) (lf 974931))) (node (node (lf 46731190509573) (lf 1117015861950873696) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 15301853284) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 1117018059967332416) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 963853888912883736) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362477601) (lf 4295409716) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 1117009264277127252) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7305766425083811184672) (lf 3178833) (lf 3178833))) (node (node (lf 87046201075363972919820304) (lf 900805692213329948) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15638012041) (lf 117656200593460) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621465800) (lf 7305676339897124077576) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359103) (lf 999900284157935664) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 954848891969896476) (lf 1071965575314260038) (lf 1335431)) (node (lf 11476967587) (lf 837755301054070812) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 963872580610506806) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929871) (lf 8560199052099731406856) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 123151745286151) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 13690830912) (lf 96768634470564) (lf 96768634470564)) (node (lf 1761367) (lf 1008916274136809536) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7010483405318030360596) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 102264782405656) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576050203) (lf 1080958476085526572) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 9150539933640156676168) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 828750302701420570) (lf 3326241) (lf 3326241))) (node (node (lf 18143888187405) (lf 8486421091800106762264) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867593) (lf 1080966172666970164) (lf 14295867593) (lf 14295867593)) (node (lf 131407277777095) (lf 9150666053121420951658) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244383) (lf 1044936279626416164) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 15436144742) (lf 8191291221909447508030) (lf 1122439)) (node (lf 15302172834) (lf 8265096193911231774748) (lf 15302172834) (lf 15302172834)) (node (lf 6375989319) (lf 136347495432246) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 7674512144379207122956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715085) (lf 1053954470104891403) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553853078) (lf 1008922871206674496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2040049) (lf 7674737328758622568468) (lf 2040049) (lf 2040049))) (node (node (lf 2214797335) (lf 9150359763266782461976) (lf 2214797335) (lf 2214797335)) (node (lf 532509) (lf 1026915279751872556) (lf 532509) (lf 532509)) (node (lf 123160269373598) (lf 8855464086054305038408) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211569) (lf 1071957876719599642) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 9150566928849641881624) (lf 4228128799) (lf 4228128799)) (node (lf 118210990497987) (lf 963880277192015924) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266164902) (lf 8191020976244990836744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342697) (lf 1071957877524906022) (lf 3342697) (lf 3342697)))) (node (node (node (lf 900803498022609030) (lf 112155286732811) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90067113590792198824411146) (lf 442420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556937) (lf 1117015860944044086) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194345) (lf 828750301761896460) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 117656804900950) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704851481) (lf 1080983764853276736) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 6493992586751244533782) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 963853888912801816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96111964126363120197550110) (lf 9150539918246993887276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 8634040113371674230868) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7674611234566125731872) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (node (lf 7047094345) (lf 1008922871206674484) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 7453205256490795139080) (lf 136904835916005) (lf 136904835916005)) (node (lf 3482023) (lf 891813892698193962) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112161729937549) (lf 102258876825611) (lf 112161729937549) (lf 112161729937549)) (node (lf 1053944579064430763) (lf 524342) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6107603027) (lf 8265042167208377647162) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 7674737324360576057356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980840616371656237074) (lf 128651317035019) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550824083) (lf 15436071014) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 1117019159478976576) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 999900282413105174) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1035911484024553496) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 117653515976756) (lf 6644359235) (lf 6644359235)) (node (lf 195720049893412) (lf 8855446079352376918102) (lf 195720049893412) (lf 195720049893412)) (node (lf 3293521) (lf 7453376406470775062560) (lf 3293521) (lf 3293521))) (node (node (lf 123705863954585) (lf 1008892084880834588) (lf 123705863954585) (lf 123705863954585)) (node (lf 58829979623499) (lf 1026943867054456884) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 8191147077034557440008) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473791) (lf 7674701315354766327856) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p42467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc04b86eb0fe21b5c0278007237d454617380a48a631adc2984761812e454408d46ef812e1bac37787f10fca1b5c3b0804d00120ed2580cafb160218ac58351e980860afc05251e780a647968b681f8a3bb071403191dca3c708d48f0c33b05b9477e1839122a3bb03648edc30722d14766015806ea3af1b6c39a51d5816610e48e151d1886200dc1be91d0a3a700dc8e8c3d7076d47368e68096a39f1ddc22b511ba236025a8e6c6ef0db6013a37ac6f5012d472e01b813d023547262fe8408a38f152c84851c58db61dea8e1c3dd0d9700dc36546d18da20eea8e0c6eb012d46fe88a824aa35746ac04b47e38fea1f8c33f4a7d869a29f28dec66f05e146ee01b802f009546e618f835ea36f1b6c3a051b5885a01f28d9c42d08e946c609e80b10556448a8d7c37505c546b62a5845aa2ab193c1785123806e45543d1872d049200540039122a2ab00dc36f870722a9453e8a7824ca3571bc43aac7d10ea946a633782eca24f025c89381f8a34f1c0c38747398f461ce28d2c23f2347087c15051a181b645ca3b3c7590ecd467e3d18712a33b087c11d46ed8dda025a898c31f012e44c40b85091812e116c84886eaa33745b40f95199806e02a48cc437386e607ca8ccc06b009a465e36d86e4a32b036408c425f863e097a8c9c4810a2e13f2882c04322094646160836aa31f019412f518d8e061c6a8c5c7d10e6d46263c087590dd1461e060829b05d14616060829b00f51b3e367878084a70afc12951838136027c02b5105857e44128c0c6910d5545fe3fd87938fea1e4a8bec7030e691fae3f687ea8de71bcc04b47838fea1e0a8bdc69b0a361af28bcc1d906dd45262e39074a20302fc8a447f78ff21fdc8805177818a054402b5175843a08ea8b9c04103ba04aa897c2610e67025c89787328e631fc439851718436164c127516f8fca1ca28b6c71b0db71f9436d5165807645928b5c13d03e545a601c809722a204828b3c0bb012d1cfe399873f05bd4596016804a8dc71fcc3715163a21a0b7a8b0d0690f55455e032803b0436455c130872722bf1fcc399514fa29e1ca28a5c03b22ad1c96056829105bd1b463b386cf812e1b4437a46c78e4a1cb436386cf0dae1d948a5515d8dde025a365c0970dd61bbc36386cb0dae1d848a5d14b009d456e3f28760a2b31cb43d18764a2af086c12551558096001408c42e185c2025a39fc7f30e7d454e8a88096a29b453404b47038fca1c0a8a8c703229f1f94377514d8de2430c08c42e18de60b843a2c6cf0e89452e00483b6a29306b403d46ff8fe21bfa8a3c039005e02c409e91458096442e04b910b0dad450e16591418086094a89fc7d10e2144f61f383a8a2771d7438b511fa23e1c9289cc1c3023144de3f88724a26b00fc02b470d8fe61c323aec7f10eb944ce04b91318e1a44be3f986eca25b1b1c895c71703e9446e88d86f2a253025c893d10b0e2d449606d812a8e0b1c143e8872aa247046402591218dfe447e3f886d6a23b1c6437cc7f30df1446e12491198d9e1cb288bc7fb0f871fd43e151158e5a025c36786f2a227086c124511181c60642887c2dd221b025c39e910b8fe21baa884c09b013a0dba883c0430596441610e825280bb00fc02e47dd8ffe196c36ac6d50fb941ae013823a86d31a44835436786d2028c1b35103844e08a434651018d221af287fc7e90e931fd43a450fda17600a287dc21f047943e634e86bca1ef080487ac107036143ce24190f1820e127258cc33b16311e163f687848f231fe43c846d381960ba2186c6d30e9e0c32877c023004a15d2876c22d059209f2875c2c704f543a6162827ca1cf1ae432c87f70ff21f5a872c025074d438e110821f065d4386195832f043e437e163827ca1bb12c425480eca1b700fc0638056a1b3037c08450d78712104a86ac3890835434e1e48e2307b2385a868c023047d433e36086c30bf1433600380010556092c865c2df21931c943f8873ca18f077c258853c8ea31fc43a843c987be0f4c70d43c7808a0f2435283c680b300fc062815700b143160048005000210cc1e984a5076a046c3b190c38fa21c12860c045079242fe2cc85a30d1942f60ef84b3026542ee11082230d1912e635284b9217301141e450b7808a0f1a85ac151041142ce3408687097542c60ea853ca15f1a8435a50ad88621162855c025021d153e28c854ea15303140e881510415429e062803f02ba015a3cdc7f10f3542960a580db0215084e04c809f041d0836109809b0419428e01f83f900b542862a9847aa13f0bc484ec0a3041d426e2fc85f50d421a3284cc03f018e016a84bc03f07ee016a84ac0cb05dd424e06582f0a1231fc43bb508f8586192a25fc4bf0d0612e2846c47b2117026c29f508983aa0822843c4bb09721a94842507d870641f2842c04507ce0e041e45083807e03241fa805aa10307542a9853ea0ff00fc06483f500b141f62138412a0f70fbc1e3507987de11ea83bc4ab02c541d6355857b20e71fa43d6c7f50f5941c61ff8500a0df16cc12d506d88da0292835c6ab0d761f9c834c7f90fed419e075818ca0cb1a1c34185bd0b6e0b341294d69a0ca35a42638d7ea0cb133426c8d60a0c7121c2448028a0c30b6432e425b844a0b1412d505f8a2e120427d505da0ba13342688c9ea0bb326c2718ccca0b7335c67684cb1951) (q (ReplayFast.packedGroup 6 0xf3c969c5a90b5e1a32968c66905e115d62ba868c87170e341c5868ca263019415991308e670194159831f0e654b3e8af8264a23f447c12552cd860e465438282489df73bec80652cb8aae19c4179807908f145f68be8264a397472c13252c988fe13ea963c2172376447c12452c5868203ea8dec0cf23794b0e1f490b8a58310d43e352bf8082077405252bd85820ba295dc55304214ae68cb806ca56f036c0a78108a56b077c09552b383a60292958c67105e14abe0aa9134a2571bfc89552ad8586198c176520f8082483a955c41d00d94aa636182f0a54f0ad48ae52a589ea05d2951c1d5041d4a862a9820ea53f10dc3e3529d85820784900529b83c2489294cc64b0c9215ac30a52978a9a115294ac0db02654a4e0ee804124494a462c590b8a51f1b8c38c528d849600641db452589ea1492945c2ab0b1e194c31a52898aca1852943c06b01f61bec37252858df203f2941c3e10a9a014c940d16d03e949fe2ab84748b07160c346522d8db61bec381922d009949ee37d86e324f549f60ad8310a4f703ec1a0806aa4f3009c11f52778a9a07d293ad0bb047d006e08d90c3003549ce33580bf237d49c62898542a4df0e041d3526d804e0ea2934c7c70dea1b5c3b39268a4d70f840295269809e00241da518d8a92128c0fa918d0235499e155858f0ca6432e865824aa4cb046c37f86f6a4c7129c09052618f8e44aa8e7c7c7239d497e167864aa4bb438c11d525b850a01fa92cc21b0e6248d41325257893e49562c583ce8e2305c43888264a4a70c740b85251a1760902927c6db009d49361c090b8a3bb02cc1f091dca49704d4924c0c52269472e8e58734a48f036c095524587020f3a39fc2a90e7e0982921c3ef00b54906167836aa47f0e041f483aaa47b1ddc22a523b8b0e0eaa8d9c3d1236548e62c3823ea46f030c8da5235863a0d92919c381075148c6061842d00fd48be1c083aaa45b03f4262811aa4230e1c1c2868ca3eb071c3e351e78d660c4a8eec655086e115a8ecc2cf06d9475606281572269474e0668474a39745bc8f951c9827a44e28e0c33501f546fe2ab847aa2b345641db4521839a14828d8c03723cd46be01d91bea29f00ec8a751ad80ce4752363c03d0d8d451e0de9146897312e425d5199871243028b3c03b22cd097e032825ea2e310d48d65157855a46ba869c067239142f603391f48a63110c298509f856e477282dc03d22e11fe603091988feb170c86947f38196427a3f8d05d20b51bc601f86f08fdb011490047e5837a472a3f0c1bd23611f7e21991d28fab01848ec47d38562455a1e4c3e107911f4602090bc809f00dc027404b806e012a028c03700a1013601b804c80a700dc029417180c605c2124c03b049101be030806e84c30194130417380c605ca0bac06302e90ee601e83b8876f00f41db406b80c201aa202c06708090ed601e83b4877b00f41de43bb807a0eea127c03b049d092e01d824a849b00ec12641218072048208dc0390235047601c811c823f00e408f411980720462201c0670805101e033840680db0184036407180c201c2132c06504c91026033840884c7019413140578082015a3e5c15324211d3e3f6874e8f5f1fb43d747718fea1dc23ddc7e50f751e263f287888e471f9439146fb8fca1bea3e3c7f123811ea63f887ca8ed31fc43b447998f521e623bac7a90ee91f063ef87c68f6f1f7c3db47738fbe1dca3d8c7df0f6119fe3fc867e8f7f1fe43e047b58ff21ed23acc7590fa91ef63ac87be8f4b1d643d2478f8eb21e3a3c0c7590f011e8e3d187d28f431e8c3de478b8fa21e82390c7d10f151c763e8871c8d931fcc36446cd8fe61c8233fc7e10cfd006e366801a8d931b2400d519b816200dc8cd51f3807647ca89cc0d9007244e290fc1bb243d48ae05e913484a7010c129507b808a41ea83cc0c920f1428606690a0a0df010c83742578086095a12ac04304a909660218258825701040954131808204c2099c0410265017e01f805e825f0104097412d808204b21e5c04507950f3602283cca453053c8d05227871242da851c0c92145096e021825aa44b0b3c0525223808207440a9812aa337466c025512583a201040a59124a44305240fa521f80c6035c0ca8170a3cf15341f091e6a43b15c4014521b8a9207e290cc42d08ed45960599164a42f01040e88151025546ae15680b706ea0b72880c285220146560e2803b060e4652292c55321611486290916902421494383875706c51486291852123560d8a8dcc13506210f3e02283cea33f1c0c3a9518b8a7e1504889c48b0a251c468c587108eaf1e8c3ab4729856e00ec0e291b90e52444a396d19f0e59459e15b81c5063e444c1b187298e521f943a94efb9f6e0c1c77d476d8eb21db2385c7f10e1544b603080ad052200cc03546eb816e019c8b3854d225a1baa90ac0250759484e0ed9200a423010c0e8812aa41f0744052520d804e0eb2905c21d047d482609384bca40f0f0c25e47338e660992902c2c90c99016e01f805aa4070cdc50d46f18bca016a04bc6f1012d459e2189166a403033c0524a0d941a0d4450d5177808245da02bc14d00ad47fe32a8456a3fb0dd40f951fb80ca45a28fcc75d0dad47de8c681f8a3eb0df48e4514fa29e025a8f9c2b1222547c606791eca3df1d7c3b5c7f30ed547b615e80a4a3d7) (ReplayFast.packedGroup 6 0x158c2de543d803e08fa9f5c09927d550ee26884cd106611ac41d54398dba1d8c1eb83b500120132306c60b0c1a16da97dc1bf25f550de15591ae8d8f1b1c12554358d0e1a2c1175433842e50c615c824aa49f1154927877aa85f02f402f542d813a1932a15c42b28530e0c209542781ae066c0b954258a0e0642a11d1032281508627c8174a83f070c06c8120a83b00e40e586f2a83702fc0d4807a87230e4434654198132505e1c18028a82b052c09654138a12435aa08c2b1049d503e1fd83a8a81b039c2568132831f13d40c9831d02da063c6ea540b83920482a04c0bd00b50b6e03385fd043646bc12587d30e5e0b6c3ac8634a7bf4f7c31a4b9f86762e7aa03d4030d1950160d981b701ba0642a01c60728030e4420a53f98086029287fc7e90f631eb42bc474b890e0ea233ec55f0af119e62ea85788af7174433c87b10af619d433e86ab21fe0c1233cc74b0fde0c1433c86aa8f67074c9c046778a321ecc33d86770bfe445c35c47b38a321e5c9fc47758eea1eca9ffc56504d618429fec61d27f7157c3e285fea7f3146427d53f78c3615842ff53f580f20a829f9c39700511f6e7d58fb70bfa3efa3d7c7af0fb5447e88f804ea7e33f9473c828b1ff14fbe2278658a7db045c77f53eb8cc211ea9f4c3010d194f9e83486baa7cb0ffc82f53e38c321aea74ace9d1d2a065c71b52078d4a481a9f0c43d0c724f7e3d186f2a7b30d5c1b45307890a144a74fc02b0095165e2cb868c9d2f10e49834e619d2e4f6474f819b1cc10c3618687fc9d2f3a5c79053dd8a3213f29edc02b009a465c3ea4e979d2e067c72a53d9832a065c71c53d7845608b434653d580ca0aa437953d3843a09529e8c541279f026c23c53cd88720df41de91ef08114f2e1c28483075a17841d353c9819e11e2961c38125854f1e21e837d0b260ef29e2c59307754f0e06c8760a7834d4420d53bf80ce10ec3e353bd856e07348ae53bb842e08d29dcc141023d4ede2a3852ea76b030414b807ea7670764192818aa7631a6435d53af81964aca9d6c0cb2757075405253a9857a0a549d3c21f04f535162ea85d11a8934fe2e585cf0b8e34fa3fbc7f70fcd41d62af9074a74b17442bf9073a0e61aaa9c9c04127254e8e245932ea72b4e5418c53a18cb64e7e36a87eea72b074c9ca539d86fa10e41ed939ba5ee0ed29ccc1411c514e5e8bf84fca72b1b041085393808a12fa981c0cd017e38fa187c43307ae4c0c1dd4309861219e41875377a6ee0c429c8c02b083e01b29c7c3d707754e3627c84028e771d6439d538b8b6609529c4c1c301b205c29c3c58b21094e168e28456a707465c03552ab815200ac950855308ea064c9555381858e02929bfd07d1c794df630890d4a6f7035406c8e2aa6ef4ddc1b3537981d206429bbc2fd05fe0c8c342868b02a612f425d81d326ee15548c55377808a4dd61c480288ec300e43b0537381aa066c9b8c1c302e2469c08d51d7a3ae463a9b7c28b26db086c8c7536b870200a29b4c09d0c914d9e03b82a0a6cb0aa410c828704c14d8e220858d076d4d8632a82e2a6bf075c0718132a2a706f48a9811ea6bb0c9487546018c020d1c12e83288f2f1e6440087970f8218742ff86750d710bce060807e85d70bcc04e82eaa6b301e40db535794ee29e42e88a70a6ab4d649ab833506664d529abd35726b20ccc19a86a317521a0c24e84c3174d4d6e03e82a0a6b34d5c351868326b20cec5cb86c1173212742618b94a6b34d5c9ad86a318de1a0c24e84c318d94d5e351935726b20d0c19d8a1b18de041c63684c326b71b046385359a6ae1a8c5cb8b91067e27cc0838b9509861b045cc5357866a0ce419986a313ea2ea40838ba709864d563608baca6a715742bd47b58b2a1ed43d553518916143a9a7c0dd03154d3630e86baa6970b1c1b65349818611e29a3c38921711f162bc87af0f894d16061807ea68710ac9a0c383074d4cfe242849ca67b103c97145038a46140a99dc18103694cc69988602a6730e141d353378906127299ac271065d180e30e8602a667159430753318f7e1dba997c1810a1d4cb62b48028a657146427f5329858e0daa993c5690ace00a2992c4850a1945461729150a64708140fe80a4914f09c4308486d914e0cec43653218aca162298fc27106511dce3b98796a63b087c13e531b80ce0184211531980ce019498a442388a2108a98bc47101494c562af8604a62711fc2805311858e0c948bc530f80761d948ad911922ba0044125530d80ce10f43e3530b817e02927a1c38308353b3e76781c326153b3e7678ecd03963d0a767c1c9038a073476752a1819a4a82985c1c7038a3c22984c6e30ebd4c1e1be83dd260b0edc981d1f9009d14f60e784a925e2141c102853ca603075497fc0cd01494bf60cf806aa5f70ab41ba835ea5f315ac3074757855a0dd4379875706bd4bde8fc804ca5eb122c28652f383ae038c0c552f18a0e419a977c09d24be15ac32452ed8ca2163431a528f80d64a3c0fa52eb818e425a974c14f0255466e1ba81bf23354b9e0e4830702314b962c3849d07594b8e24585330a194b860b4812aa5bf03740e781a703154b761c084b1216d4b6e14382190e7d446e031803b056e071488d51cb8562086c18f830723954b660e88210a5af127c297521d8ae64872968c2c325a14b5601280df01c2))) (q (ReplayFast.packedGroup 6 0x3e4241dd39310752146022803f0fea14549c980411c2e372c70d85470946234441dc5590d66056446e84e9101d208e28a9393008a01041ed83e111be3c3a402c80507b61124411880511b214549c983d101320114021804110763b9c1f284a310a23f3241dc4491046201441d83d1013201140208035003e3b0477883e501660aac789866b2472155c23b8ee11daa109c017814903823c3402593bf0dad2146335885108ed3b0622485152726237a6ddc0b305561f1c3b086d7000a012a41dc515272620e4265883a91b3201402284490a2a4e4c02083db11be3be2402c4490a2a4e4c0228041007e20147028dc707b238347609460900b36ec224851527260f44402880b02b23f2c0228041007e3b0a402c4490a2a208c9c988d9100a3f2e2508838900b0114020803f1b96386c25186c10d86201246cc6c30a2a4e4c0228041007e23646e588df894620e246cc09907a211dc28a93930942214646c8445003e48e421682a510a2170c35988dd1132237c830939f230136ee224851527260114020803f1b7636cc25388389b6f01147e583db1b6d3f2e022803f28d636ea7c8c5491bc13b0e6e58ddd094615244684ec18aae059c750d46f1bb13a460228ea11bd70f6c1f090189047011401f882311da19b46e188f10fea386a6e1c045007e0f6c3fa83d31c45208e05080992561201646c85d711b911264118805089122ae10d91ae90930ac48a54843816601140218f911cce00bc14887d5232e012a402c0a1008a1b0c40283db1086154480183e5237a4132421c04511da0f84800480587b6011402188051f9615446e048058556201405983e50282210c0e491de90871b0442487f7108d201602280411e220f842a88f0e8893208c0228041007e007c6e18e910fea3b046e08e171b96386c91c8deb042e1b0c360855511da37746fd80b910860dd440284491155210e01f804511da37ec4218849108e19541b44805855606f401a830706ea092440291149d83011401f87f51b86010c02083d31be2373425286c30d8215544768de11bfa04fc4248847016e00d434891810fce41a435c86bd08820dd440291528fef1fdc8c04ea1808a00fc74cce0507a63822748c8230aa2370a6ffc13f037a07e26e1c3d101420264022803f003e38649c9944907a60f647108e2724721b0c8de889908ee23646ff842d05b20a9442848ed814202641784869a88a17bc43488f6904751142f788f7104621a626e88c6904751142f788f711da13a4408810710460d0c4344dc1808a010ca268fc89b7f0f847d248f187c20f9482448ed91da011401f8dbb11e236de1f08ebe91e300fc02288ed1b763b040208e9107a202646e08dc30aa605840a08ec3101e1314406933f1b7e36dc0228e9911e23a82761c03f008a36ec0208e910282154c0b08ea100424cdc29983a71b7e10b474c88f1835e23c471d4dc3a88a20ea6e0c03f008a36ec1f28ec291db0f6c4764dbf813e026400e818d036e36de335921891e3065c40348ed91da1b042f748eda8d200fc0218db71b7e51141e8809928e64fac47b8dc3260a37046de85910baa11ec478945511d9370ea22803f1b7e51a4a3993eb07a2370ca3553eb808200fca3681609b8700fc0218db7008a01049f58dc30b2623c435285c10d0e12f2a39c03f07a636f42a8881109d223daa34c03f1b7e0f44a34880b007e01046d9946d28de36d2a38c67f0fcd51be09f84a5101d51b62a9946b87a636f2a34c03f1b7e01046d9944528d236d41e984a51b7a154c4685469807e01040f28160a8cf1d8c8ad90c322ba003c08d54458a8a5112a32c5630b11518e3438681097951861e88fd8a8bf0adc8ef5445a8be17bc27184d709ca232c409810710de0d0c41245bf86fa10e404f858b0a8214fc24f84f5288a0ef22ddc5bf0d0216eaa2fc5ef09c6135c26588cb266e2372a2ec3e507b6407291dc0212475513e022803f07a6513c1f08e04a87b161ca1e545b8a1a0632a2cd4591e46066c7315459833e065472b544f87c2513aa2bc04500823b5409c8ea0a8ab17743529440a8a71a4435c5451881e183a8a9c307056e454aa27c3d30bde011401f84e309ae13942a684cb11ba232c4098ddd02b24cdaa22d1ef08054f0e1be8402a613070c9e15305808a00fc6e083d51b75220600c8007260920de1a89010906b217419a888090674c24036482ba3761b5c12387c68bdf20ac2228045008200fc41d9445097e20e426184cb106e20cc1fd85ef073e210c2288834a89b0114021803f07a60f846f748b5a89a130c26b88b4a89b22e426288d0a897132c26b883910c620daa23d1b705bd20aea22882a9017202ca2388d109ca22d2a23c4cf09a622e2405c8111016132c4074863808a010424184bc9057218ca24804110563c5ca2586bf288d512e04c883b09861afc41b839f08f120ae021804510c612947e580a1013e20ac183836d206d51260228041007e373c2528e1890c7010402284bf11320cec43154478082011425f809908f63c5c82383db094a22d2a22c09f008a01042a0853f0d46122c25e5443827e371a82cd059027a050c74750599d3a04e4768504f849e1c140904fd9813219ac23d4fd7a09e3f5c7e5858d1fb1413e82c904d0b1e413a82cc5910b264162450c8a1067621a2418c181036120a6418833b105151060228043287f) (q (ReplayFast.packedGroup 6 0x5947ec8553272636bc80d4843900e05b422480ef07a2026402280410042214442181471de20f841f29001200a211c23a83a70aa64cdc46f9002908f01149398e6f0152107442386d9237650f47cb4847815201140208ef100863ebc016801d0dc601b4037943d0326066c7cb8f31051a374c7ed92c727660c1c7fe4843900e11240b6884323ce01141e88099118e49fc47848439c2e04e405980ef07a2027c04c8045008600d442188f1108e37dc1f28fcd208a0aac8b286d70db21b8c9558e1b209937de0108dc1884e41f46dfd33f074d211e1f28e829087385c09c80b3005a0f4402288431b82459436b86d90dfe1b8c366943d1b7e211c1f08e7e908f085c0108df70522107411b85770751210e07780990042210c23b83a707524cdc2f488392876211a421c427083a04e4059802d00961b5c36c86ff0dc650f442182ab1bee393c33590a09bef011400f806d00de066c46c8285051637dc794935d1f29393e02280351d0239f470dc1cb277d385e059802d008a0f44020801f07c2051c1f28f0f00963c4c36c86df0dc61d149398e4f1c2e10740378285052220ec7704e17808201140218ee70556026401084770752193c2c382df05223b8270ac29100d5384619e82de9bef01140208ee11f420354973485190a201141e888f10132155c338847a91ef0724a2f48c7885a23c2403c16d008a201c4638f6307ca21447c248c78892011402088071daa03540218f5901de05b4a2b809f003a459415586d70e621bfc9738f77118e064c47b8e6328b24ecc0c58f5d063a4dba47bc44902da201c02288c7032603bca2b80431eb2459436f8745055602cc04c807b050a0cfc16e48c7808a010476a80d501de515c0218f5922ca1b5c37f92e71eee1b6436686f90dc602cc01683d101fa125c4638f81008a00841d3841d085a01b473148c7808601147ac80b307a20264010801f07c63e1491d83a707563d4420e8577042e01b411b8e63050a0a1c03d8f5d26ba06c2403c16d008a010447b8df7100e231c0de83e11e1d231e0b68449028602c40168045008601044638fc91e1e400406a91650dae3b0437f854520c21f92463c16d0892050c058802d118e386a6f7c49701f9201e6f78806918f15144634807900e37dc47b816d089203bc02080451e1e03540a180b1005a0f44050809900420ba49ac804b074e1b6424b9284900f37dc0b68449028603bc020803f100d37ee19d81f29bef23dc0b68449028602c404f8099008a010c020801d0326067c0ca8def1f923c3c73f8f45037a01ec0c58285063a37dc8c282971f4a3f9c8dd82170562475a6fbc01d013e062c18e8041008a3c3c0218fc92002374c8b291df0dae40d439893b326da3f9a6f7c3e102d9374e022801d05560adc1588ffd27663f6a47bc8f7037a010402281c11e2205b42248551008201140a180b1005a0f4404c8475083a012c21686d91c9e1b8c10948f782da11241e8809911ee11d423d8dd31bde10740a180b1005a011401a86710cca012c36b86d90dc6084c7378e850556109c9868e7c9bdf02648d94dd381320f4423a816d008a11240218dd3085a399a6e9c041008a010c77380d5013211d420e8143016200b40cf8213245a1b9247bc8f707a202642168dcb8d8611da47bc16d0892050c0778041007e06dc47b880782c2201a47bc44902da23dc0cf814301de01040228e4f007e15447408161272636ba47bc19311ed36be251880e91ef02648da416d889244540b648c78a96513a109c19f04251b4e032821b0d91084e055806c82db05b426b84dd0da6084c01f80450082372c09d80ef013e00740b08e11101e20446e984bf0a660632109c2130aaa1b0445ad39311b91b4e1e8816d092e011401f84dd09ae01046e5813b01aa1b4c45a80ef036d22d646385152726203c10188b4918f011401f8e190aaa23da369c3d100420e9c0218045007e37bc0208dcb268610b403c8e151c2e019c1e4843110a237ec15580bb0ec206f40e18ddd2836374a0b6c03f008a01046e5813b01de027c00e88c50da636bc0b68dd3031a06a46fb416d807e01140208dcb027603bc46286d31b5e03540e1811b0e021c344638e112296454c467816d28563854a108e190aaa42c28a9c045008212fc2aa8212a297208499b881e9c2300fc02280411b9604ec0778ddd02c2065440348c7807e01140208dcb027603540e1811b0e021c343698daf01de064c0b9942b1c2a13e470c88c71bef05844069337101d231e04f85550a7d1b4e01f80450082372c06a86d31ba6070c93292188da700c401f80450082372c06a80431bde028404f801d031a06440c980fd0dee1bec37f86e525ce046c7088085037a0c940358ddd1bee0a1414586d31bf523160228041267e231425f85150a6617bc46384e311954456224803f008a01046e58e0501de44548a58e1702760f2425184d122a6386290cc031033603f28a9c041007e1acc2aa81611025452e88a803f008a01046e584a30aa2386288ac03f008a01046e5906189463e4626584d111ef17bc47b4f0d808a010c35285bc9d870c1c3f04ec1827a386e940804a9b6f1a9426048d9852201ba428c66d11d920ee2c3823c8d9f1b3c22c48238c420d449d848058d161a142604449889220147488db7104621446e1851527260f4401f83d3094220ec40588d102b2) (ReplayFast.packedGroup 6 0x28ac1a38a371466289c8bd91170c054b3626b84c31a4d46c635f8a2523570d0c19d8a3509b228aa5fac50f0d160cac1a3935104ba0ff48d591b10d8228145058a070c0618743e087ff0d761a4434d8bf4940f281c19f8bb4a3630d1c51283fd140a282c966833f254246c44fe87c10ffe45ea970c6030c3a1f043ff86baa3574d4436186bf144a4b3419f91ab13fd4b365d684c31751282e505833f17713ad67588eb90d6e3ad23f5c7eb23014b1e31093b0a563073c05252aba5424aa61a1833b14554a864ff833f17592176010885c916b136426188b490332064941528f857a0bc2942c66d0b114a0e50d89f2a50307ac4be4e9d9d663a742a58eb4916700844594a2593f60d0c19d8a2493f727ec19f8ba6940b281419f8bb2903309b40c4840b0052205640c8814a4ff132c6af527383e22412932c225058a0a0a927c0dd021d34ae26b84d9098634aa91dc4d709862632910c4cd13454866608862b183120661a1833b1031286e19d8343066a286a8ebc33b068628c28d9c2c90c9146c6503860314152e4e3488697171d27ce4f98b92a35713642618bf493e70cfc19989f2a3530ccc53051a789ae13645e44b9393ea0ce45c8485997460ccc5c94815902a0cfc42c518d839e083a8c2c0b5249d45c6055928ea2cb077c970515783824632898c1c52261454e05a92828e670714399514b816a46c2703c0b51c0d1ed62e287b48bdf171c2f7480d816e203288ac0b5287143fe05d9360a1db00ec9de50e98162488285ec435276d0c3e05a830ea16311049765061856e4b3282fc0d72431236601988d88cef187433b505b838e508282cc02f2775400e22093c49a8b171c6a2500185824eba7fec0d926e13f9e06791a89fb700c497e45038902140a12fc2b304bd3f6605c91709f9b02dc8ab4fcb887a434a7d7c439217914c60e685309f4b0ad482d47f980561fe27d0c22704ad23160ed88c49f2f076c35848138182204a109c03104253e560e894149f2317149a94f81859a4e2a7bbc35121f13d8e0f091d89ebb075495047d581521f5270bc1db1c2d3d660ed92f09ea318248764f4587061052798c5930d8d3ca60c085109e230604787c50f0d160cba77cc2c901493bc619d8ee7866a21fa426c33b0682213246bc06711ae417c4734ee18d0a0ca276ac1811ba93b0610e91409d430afc12c46ef8dde000c009939a9d23087412b4e85827a517a741c0b30d8d3a06098929502d139fe14391aa91030b2430586468d8f22043634e7d83c214fa737c21b2821399e19a8333128d398e82c8dc720b204fc6ec4e4f819e032c2ac4d418ba635026cac5d30b9a175c6ca48f19586172c55e47f591e21fd270ec0c705e1386e197829521c10f2647883c91c4523c61ed88f09a8f2aec6a0c5d715e934fe2e285d30ba2351a69ecd411a7e34f2467c02b119d385e07594249c2b00fc05e92249c0f0f842a6845a9bef1c1408f4df5842e0adc1244de9817a01f26eac4850a1d374e0ed934e9b9f1a349088dc38ade00a26d8c381216d36be197836e9b5b167c85c49d38c164f0246ec0c907f2017a468c22521d1233e05493830095232e075850b03212316284853e9133038c8b948958ae21034307486f93a6278c11989d490d3032c9548210907f036c97448398b6e1a94099482583ba0db2410c271053d1ed62ae93530c421ed240fd1a702e9204e14b807a9023132426784d51ad5203e1fb805e8bdf1a4c2ae90ff0d551126a3886aa82db164ca184021889205b401083db008200fc07783d31b9a17bc2a893931f96373a2f7c5ef107212847c8480d833e3852391c6e50e4608da403c1a900f91b4e10b94368d9318f42dd46b18a1206322dfc1bd016e1d820c7d18f0e724f520afc49f0fc900860b683db02da112407784a502be370c0c785ef11a2138c01088d111ba1ac4a25418f82da112409d84a5031e1b0401f80ef0082204c46e816104064cdc41288cb01f221ba0c7c16d07a600fc0af844902761294077804109ba23140c79337101a05841018895067e207a0c7c0ef013e010401f801d101e233c0b08203104206340c78dd526e636c4a158e1d09f21554710415f889204ec0b684a501de16fc0af86c90aa6080c9c98899067e2082364c3d1013211ec2f788d109c61afc46e45ef808a010425f93370a2a21a20afc0450082203c25f85150aa6057a2dfc13b094a03bc0228041007e058440784bf0a2a15440afc8110bde138c4094035852e0bb2010c449004204ec0b68041007e0f6c6e340219d22112401f8041100e371c06a80431bda05b41e88099118e36b40188021083a109c703843906fa057c23d80350e0236bc0e58e0b0cd638342df8591107d00d60308043007e37b40508035003e1dac37186c90da6101410b8df50bf637a413e8285052a01bc0568df89b5f201c01f84490082371c0b688df81aa129408d415f80421074224803f100e0f444638dad006201046e380d511be37640af81bd0426127c37287030235237e403816d089203bc020803f0aa605949c988de8043201c0b6844901de0f4404c8041007e008423a83a7266e057c2a9816511bf382c250880e82bf00fc02088071b8e05b422480ef02be3a82463c09910a310b46e58474908f072c421c4a70235201e1ed816d82da1124020804510863be409c8807007e03bc1e88deb28ba)))) (q (q (ReplayFast.packedGroup 6 0x31925ddc45108a62eea87bc10721ee01fc0da54ed899a2efa8a4d3f7170d2c2e19e8b0a9623452458854eb8d2e1a545bf4b15962a0cf45d444fb87fe13eaa74ca63067a292258fcb1f067a2ed2a73c4e7099a2532a72d4d30656538e0e981b0a9c329dc2eb8a64a9bf536419554dd89ce1334271898ca9b7536c26a84e91a45536e4c884d113613deea6d903f0a9a3deaa6dc5490a8e3de2a6cc2fd05fe00a2a6bc201036e02f40b054d58ad208ba61ecc3d18764fdc61c54d3836206d405f8210a9a30af413e4c598d2a1a5c62c4f5186523d44346511d81fa44740fa54cf874a3d12a66c61d28a5532e17e85690d1953261ff8676a98f133427384e3133243cc69646018ac218ac30093b0a973139c27194b921e6264aa62c5df0d69530e2b190b8a98318842e586588f2f42dc2de44fb8902148c3cb84faa97f0b3432454bd80520bf46e754bb89064fb2a5cc4cd09c6349a8bdc35122f552de1198a5496432c845db468f8d1e3d0a86fc32f21be0caaa5ac5d5153952ce1a08b36a9630bf41b68328a95f1a2419454ad89a235e2a55c6a50d191a3e3478ed5295352a419d941aa953298ca53c33f13a9506e1a189da97cb506c5f2546f89c63262839d46f096d27a6839867c8eeb1dd44f454a584662932586c38f096d27a658689e88eeb0cec1a18774a9471e8c3b24b4586762d1258bcb1717592ee631586990d712d161a08b4496430cf45904b17867a2c5a591cb2306760d045a34b2396460cf45dc468f8d1e3d0aa50c3830831516619d8ceea6cf09740b582f5065d452619e8ba48d3f157434991488cff0bdc34f867ea65b4cb42c4468fa9421a3c7a2945926ce1dd419d94a18d1e3d14a2c936713d1516683a81811e22143c345832b058e10ac13e81b328b2007c3d94bb38146082259fc341167d2c7658e833d1765516603a81b328b206d2a4fc6a5078612daa4ec48b096d1dd61a089ec8afb10943ba857c9d3b1a4c74e549b8c3251a24f4c9e9067a27d21c8c38f072152662dd91050ce517fe2b0862b0bfd2c3619f8b0c96730cec1a08b38a92f080c08653678d1e0cfc1a18b0d868a2c328d5c5890bd60e9a4ffc33b13fd20661a18bac8d1f1a3c35f91ab103228928d5c68f26ce1b0c40c91aaa77b158c2ee858893f327e419f8ba4a6cf1a3c40c86c3277941d624981890a1d3a762e386aa94871a942db4a358712105245cc68b065520660c0850f071e1052347c8191e221a3c7a148b5839e074c19648b3898e290a40ac23f053d1a3e40c840b1e1e06240c3868f0d8620541d088b9116a22ca45cc021117122d62058f0f0312061c40a86bf116920568a8802904720a7a347ca25102a206478781870d86525c0c4850b0d7e102c8a8936700520a7c150809d044208c40878429231a0ca416783130ce642ec2e1868f140a4aa41a1833b1d3a41d451a5497944a1afc9ded3bd25414d9e8a89367014931ee63d8872a92b449425f54938b9e2bbaa48c1ed03d2270a2e0c6a50b81523e831849d0706041401454898ba217545e35281a50228b26c3cd87291234d427389929b0f35246c784cb1b0d523624e80dd282d522e1e4885990b20cec19a8c6aa913138c2688d7c911f00844474c77866a31daa43c2bd05055216012841aa907032402d5481804a0432a3fc55b0af151f619a8c7098f70cec63d547b866a31e263dc33518f551e626c8ce8a8ef161c152547582d606caa39c33b19ed0c1617b8304a8e3118c052546f8d0e16daa36c33b198151ae26e8bca9803136460054698d3a0d4435d5461864e1a32a2ec1fb01495166100810ca8af13745e354558f32200435c544f888a1962a26c6a5096d11262b08693089108b6116821f0b1150ee501833f176150c6a1d94308fd71fac3fe544b89b2137469a4d3789b2137469b54498d0e1a0425b544583ae038c0c6543d819a11eaa1dc343067628d2a1cc5d10cb550c6504833f176d4f169e28a06a84b1fa435553bda77a0cfc26c8bb6a77b13645044a0ba77a282aa10c5df0ac6475aa0dc33b198950563ec8658a8231a6431086b8a7db1a8c25b53eb819e0bc28ebc6a10b6d28168eb8a04a78b0d0c19d8a329d733ae432a8eb2a77b0d0c19d8a36a477136c91d53bb8c3a18ac60853b7899a138c68953af80520bfc9c1c48f0d191fd62638bec87931fd41e4537389c62ef2939d2a1067e49ca9b8c3431459206640c8f42a6df0d0c507536da0d23dda9b0c4cd144d4c162919010a22f02ec8e74e9d945a03e474e4a318a464fb250dc7912625206640c840b00f2286c982817b02fe28c488b92ed00f20a9472791eca60b06d40d9850f09264d8497680cb23da07ec0864a319462286c205817f0a1605ec03c930526c3445c15253058d8a4bb415e91ed0506032c06393d726b2043435786a325fb3a040b35117843e445a976c01f01420a0a518c40b25da28c25cacb95066a0cec6364b95972a0ccc5d34a31943601e40da81b30a1e038451852f181460842518d117021a07ec51852ed8816286c03c817f02f6445c518c01f043e45441524a1b80f209a40c081b30a1e1a2c19589f383a60db240cc8191462286c51889f2a36317042dc85e7216d1b4e2c980bb0da5445e14180a100512fd683492c69463143c345935106562fd451886c1144a0d0c19d8a35098e289a518c25d23620cec1a18a3107fa) (q (ReplayFast.packedGroup 6 0x18c414f8079074e159c9424631906a4bb403994090c62041c79f849cab4b14ecad285409e7f041c8318267014a07ec613c31302d118c612d8297106a01e46ba807328120e9c872802707020e1414180a3054e0b1c36184751a4218c4289850d035206ac2a086ef1f392ee661d862b187120de8c087f70fce0d341a89069184e2ee461246ef89660582318c1910a7e332409a86311a56127c18986ef1e6a1adc79f46ef8ffa10d403181c70da63efc80f8e0f1ff600ec1e980b30ddd1ff681686b7201d18c6695849f06261ff48188631106d56be2c987fc906b35d42b293330c2209bc41a55ad9dfe3eec7fb8e0b20223b0c7b855ab8d6e1b4c0318f34ab533efc7078f031ff64054059945e8da71adc7cc900b201e3fc43698fb2ab4f324419a8c06906b4d0ca478021106956960bd81fb036135d66ba95a50cce0a7aad2c2c90506197c1164d758aca197c2c449859aea2612ad1c177020207ec0d755a19ee6383478090131ff23b0c7de559f90ba2ede8318bb70051446e88d8ab2ab3b1b0cacd55958b9e2992a95ca7906762ac2690d5952a563482acdccc906762fa2accc1fb03c5565e19d8bd8a34f01e42174c1f869a0d4460f4ced89b23072664d1a71952332426b8ceca34f469c26e84d9193d56566a68d7709ae3642a95c4dd09b234eaa88c2030ab148eea88952a92df0d244b749af935e26f429189b0934748ec4d149c19382564e28b89ba9f3b0c049084837906e3e72a3dc03d0ddd446e1998a9a976f041424e4ba1976e0cec1998ba0976f51ec5db4f9d9c1640447dd8f3b1fee3e740598217223556466368357185d563e1a8834d18511ff67ce8e0b203640a4017830e8e9f1d3c3fe558d81be0384346558b81ca1a32a2ec1d50a810806100945cab1320a4014558783aa06c2ac2c6a70d19560e19d8ab2ab030cec553557f84361ccaa02d323014a01cca02557d8926143aa27c203289e1562abdc2c305e155e678791a9aaf246a4531557986760cd45465577867629faabac33b155d55ce29a8558aadb2ddc1ab8b909e1f159413886112ada06047878f63065955b6ab6856504e255c6a148614aadf2f542268bc6aadb159413886150c2201e49fa840d05460b0c333823905e20264065802902fa06caab5c4810a011fae3f59452aad30cbc194817923b1559e398871696c301cc150493b96c22d34269893a930b26146644d759aea131c6ba84e112ed55962488414aac70af4176556197e613445e3555f86e20da26c4c4d5135135d665d84d512e9273e6ba89cf099236224c2ccd7099226124a0cb5509a213a44a08b66969717441a88368926f252c2748bbc926b24dc26e84e1126924de5a484e9126d24e6aaf8b4b09d224e2aafc4d109aa24d2aaed55d098e138449c555d96b6135449b555b86822532aacd55909ba131c5a5555996b613445a44d5f9abe13742638d269abf346c2688d5eaaaf32642688cbaaaab1a942dc52b5897a4ad425b5553a26a0feaaa8c33b166d362e34886951b15319e348869718cd213e010884eaa9f06042894b658522233a596c6550d9d28c604e809b06d924fe5b28b73165a28c449f554d982e174c5e4554b8b92366aaa4c5d50ba22b02a0ac2c106d92e2619d8b8896871a5c4f44b1f963e2d0a9cbc53327451ae63d694148d371a6c2918481272e1ae2aa3c467014955161a886bc9b8715b46e1554389c224a2a66c5d10fd65332aa0c6a51b9d25068798940aa7f1e0438f4b15899a2c52a9ec4cd09b22d6aa9dc181274614e4a82553986da0b3c16585baaa6f12342b694aaa2ff14646b6917f21f154d619d8b84aa67462422a418f8552063aa98c0bb0caa0abc8b1552f8b8e2b9aa96c4e1098e26c2a95c9a51ab6134c68a53e7a7ce1f5aa94c3470d79549e04b878b0a551af634d84810a464e5c35e551984225462a92c33b197d548e1a08a7aaa43548419d94e8aa4329341a094e8963f0cec58f4b4396862ed2a8fc33b181d26be28c851b135d2d0e1a08b42aa3b053c0a981b0a967008c0864ca1808a029224ac02709292f0e5e1833b19414c1e0c09306967f5474a594b1996322cfc5d754b3a9662e8aa8ec33b2a1d2c6619e8b1896230cec588551b889e1082a8cc10d0361344e16694229347268c68984cf13155446a888d230992264268fc4e51a3d545e1fe93f6aa2b039c0975513819a11e2a86c2d915412c76a868b1c962f543458b5511898a137c4d849a3899613944d1550f867a2c3aa86c34106762932a85c61d28d154267a28512aa0f0ffc9fb5505865e4d2c195550394aa540616c8aa6a9ff08742de54fd8c3a1a7435c54fb8ac653c2a77c6a529dd53e652182cd228153de1e183faa9a3087ca6854f18786290aa77c3c30b7951be0d881b5017e01fa9eec47f20e14ede01383a69adb11fc9ee4c059ada223a5a2c4d909ba13844c84b21968a2c8259ccb39180935b626d84df1a7134866b684e31a4126b66b684e713594dce17e8328a34f51bc65f4c0596260cf45d34be9a34e2f2460284d717d1469e9db91a726e54ede5e084dd17bd223e4e4899709ae26aa42ec88f10b934aea788d2b276e53baa7ad4d9065109ce00f822f04e60292a78d4f729ea53c2a7bcd5b1ad6134468a54f5898e137469154f3a16e16ea447c33b111d53c669c84c51b0153be6b184cb1a3d1a4e34886970d26) (ReplayFast.packedGroup 6 0x4140da81b7039e0b9c17295b110d1555e2b482390b115546a90885d2b3a099c1ce9551054209a4aab55519e1e0b94aab82a304725542aabc26d2aae548aa3bc66d28ed561e1168282aafb02749785571839e0642ab4c1b71a1b06cc06e810c96e32dc468646d3a7520a0c04e82c90da5555e988836d03a606ca5bac33306a22dd2aa8d4d9005205f470d5523805205f4a6f551d86762df2a8cc1d32a0953ceaab84c709ba326aa6ec53326a1536e02d8160a99f041c99f54c78c7a18429c1c6a5270552e6a168672a9170784195545986a20d345925113a226150428854418b765554913539382fe55f297ad55529e546ae15e82c30c212c2e19d8b0aa2a7026c23a50f783ae04b279fc22104753b3e0eb8dbb81c604aa6c3c023047531fe3c8932a91a3234463f84dd1909234626c88d09aeb009c8d54d158a921adc2a38f8a992f046c00787c698fb035408d4c6d8aca55c24b4c4d912d131a61638282987f17f41304c27871e104a60dc97106762522602c09b0a852e9e167864c96e7129c9844b71992e0d246344b6f88224cca5b4c31f123d2d9e0148b5f892605fc20a851292831a1434584b6927f029449dc539066f05ec287426784ce56741d2839d066e17744319521277a1b0c0398299053655a45af48638d0a5104a6c4337aa42099c78780732b3a0e741d286c310c624ec14c829b0da655a419b94d89277218cace839d0b1215a4acf486384ce56741ce85870cda0a7c136959e84cf1b0c13385dd277a502449d8285246224fc1d2839d00fe026404d80c1176e19cc01182210c7a533c431819128de43dc24d90bb2a8216bc1e48b0f158524fe4a0893b84ce17749de8b672462566c1d2839d00fe026404d80c1176e19cc01182210c7a533c431853f032251bc87b849b06365504099893b161e24fa5b3c2670bba4ef4a04807900e608e423a8b67073a2edc022948a96cf099c2ee8c2696bf17743694b53ab1e30fa584c34d18350cde050864c84cf0cdc133828524625024584839d21720f24599ca9d14cb0cec5324b21805a0132584c33704ce0a1459080c100fe0e6c1428b0896430cdc1338285246219cc9a1884f050a50b403f839b161342e49188b0895372f2c19d8caa866f19b419b4a8b81aa06f43b043378d860cda52bca8b15360d2455943378b86099c0348a5707fa10aca918285164246043f48771066e10945474a578b0e099c1b383132a46295c5a98a7d9aea29f453f4a5784ce2ccc1d2828500fe027452b4b539fba3e641438ff0966725041334b0fa9ba536a52bcb6704fd294e5d3833518d9250619e8cc891a3138c63e46ef81ce1a32133c26724621bbc060807f0736234485c9409079225023fec7fd2051293e1ea83e31c092506aa88b0e91a319b4377c26724621bbc33988d1268610aca01942b0b12121403f809d01360dac05f823b0046087485d940914b60c4c35390f30256568452785cf14ad234613386ef24621b0c3399409109e50b403f83a5073642e441b83c9118f2d3c26c8b48909f159430a919d0b111bbe13386ef268610ac03f809d013602fc91883130d860dac4638a4b14aa29341a68d6a8ddf1b0c37783a52b3520de5a98b6f09ae2d7a405c1df02cd1bbe32f8267109e1bbc2c38581281201fc04e809b017e0dac9618837073a218c5db853f0046064487b946f0636126c12c880a918f25045b9480b804608bc34284b7025e56b440595ad14aa1464529483780fe027404d836b268a50241d3802704aa20dc6958d2117d2127c1898c050ffa151c19a8b32906f50248c58837118d1bbe5b3826704fe027403f83a50d864b0c2c3827f013a0b1c16480a305022344695807f085a008ca04849f0dde4bd40c89519097e54746028d210ffa151c52a46efa81214fc8c5848b035206ac9eb86ef118d2d9e32f9332918f24d4447480b96e22da428b8b6684cf099c9a19579299d099e133829925120a6c2c382391a2a0e7440590630142231c326867290171b0c6c390f11015361e5db849d013e4e4c0d5918a9aeb0d441ab8a8c9a3f0b3412a4d1584ce161c3618c2780e601e4613498b9a3e262c2738d149a3f138426c8990984f11d461342db85720b6a613c3a707022c26a04948a906f06a40d58c26906b00ec6dd4631a8b2301a133c83504ce533c9a142678d86099cace839d0c6220dc33685890ad2202e4058bb690c7121428981ab267d20de133959d073a19b42c486810ad2218c5db47f1ab0e534a133c0791aea01cc13386d388ea19ca133c835053e4bb4ace839d0c6235d43698267176d1b4e2e1866b053e0a0c0398b09106e1b4c24d86a727ad1b4e1e5828300464bb412d9409267e0c6c29d8367025e029475a81b91a3e361c3f8862b0c5e21b43698f3f202120de14192ed04b601cca048193093e120c1b3831927ae4cdc0d581ad106e454c25a95ad1d9e1ff4a5c86b72b52383c0a08f02a9733da463c8e02a2a7301405287fd037210d4ad58e0f1eea31e60a49152906f145463c883728fb51f45d64837906e2baa63ccd6b1e7e52e461fcc7906ae30faa5cc7eb2972138c3158ca29e7f20dcac74d6ba01e15347b44d1fab52383c09c8f029613569ca638b08980b3eec80d95af2061223e602888f1a3e35aa318c631053e3cfc083866d0b121a1c24e55b1805202940fd817703614a160bf85129e7f))) (q (ReplayFast.packedGroup 6 0x399e19d8341066a2cc24a2ce6712ce0cec4a256bd863e09926bac027045235d41d656bb9f0216cc01383cead7306f4252811ead6f10cc2a683d308b55ad60d6810ead672aa4b58c33b14e15abe55489e3867e278a9edc0a927b55ab65398a97866a2a5ab55c2b923d55aa655a84d915715a9e05a83e108b6471402656a5824603b2b51d18908ad5a862219146abd718f4af5569d8ec2519c730c0170769290675096111ae1280e19781d9065107fe0ff8558922b245452080f5140525664ac895a93df39844f74903ad3a240ab4fc6890c1236ba610c34d06a23082b4ed69d03e207ac4ed569d954e07a44f04903925224840f68902ad3703a40c54b0986a22c22644cc5719120d246654c8d991a316c1a48cd8a94b298ca528aa8ad33031c02f5697804e0eaab4ac0db021952ae24194aaad270fac0b04de7a28216e26d5c6850d1216da6d4cf69027a3bda6d3cda91bce369c1438daa9bcf0a2c1468de69be7065c0fa4de58ece59226d4cda91bca0a446f952ed85460a9497691ecac3b144cb0e850ca7fb10bc1fe93fcad235a3c13694f4ad1f00a40c494dead1b009413882ff25120cbc0c48412ad1709c441096898546030403e5687859e1842b42d1970fa95a0e8f485b8ad03035408e567f885601f2b3ed279075552dea5b8ae4acf71d743c354a3a9460eeab3cd1f92ba159de21480c308ed59d6155824aace71b5c0255671a3f20142b37c54508f146d61fd89c1236920ce05795d1083e20cab36c1c918f959ae5f6833b1999345e68b85d11a3935966b284e7134d555626c84e11389270606180bd07f526be4d789c11395443605d910c8b8355542e083c30bf159a62b58610accf3ef47808307202559961c785050835598e2898dd30a195986136832eacbf0b2ca11565d92f60cec4a7565b8682253aa45c1db291559662458c26acaf070c0dd81c71db1595605986572c2d594e2a581f6aca302d40588f64a98f00dc05982a9012d007e00f94f4a36f46dc8dd54538a32514a88ec0d5037a4472729c69113d135c62b594c695fb35c457e8e52ac9f198c44051e38e4e45bc366874123c5593606e80e10a1d439e2e286210d32439a97fc63d25f1361616492fe9ae3067c72949cda01616447d944c99b0a27342648d7098eb0adc1264c399a0231d41ab8c389e631104798564b8152013ab24c1bf01721bd2b23c2c90505394e72f81951ca52bf60cd8f1e95eb591c57a8b050b8a2bf2b23d64715e6172c57756478b8e174457d472380660a4439188d8ac8b00bc0265643859e1922b20c71d0e85510e0a49442ac7f00ac035563d81b2046ab1dd58d021158e606c8172ac6f190c13a8610ac6b4f5c13d56338a1250a2b18c2250b420952b17c52b01a658b627a818ca36f46dc16e562b855a449a766c1bf1d9958a638e81f8ac4f1294276562587ce36c2b11c37d08720edab10c02b0099587e0738132ac3b076c0c5561b83be04c2886c2af221a43fab0cc0250751472e71c8e291c5638c48e58e329f3b009c0128f9ca3ef06f48fb8118ac2f0aa417156159f6a0c1c80552d9818a4b6293bc0b924ed584e2b185df0b11584611282c52281583e06d918302555836760809d2269582e0639609857e0bc2a69d4d303a206c287bc0e321ed581e0628210ac0b0e241e75603a61e0edcb00c0132bff00648d7490dabfe07c40f6890cabff25dc0f58a26a52f0f4c94b54a3a94618d2afec4430c7557ee2078512abf3053cafbc0db025d57d61668258a88f0774098520d8166511c0274241a41a0902af9d58d021957c635186b4abdf15b41e285bca8031a1ca008512abdb1a2c34284ba8f3b14ac0b9870d0f391ebe32c87af0af157ae2b585b88f6f1edc3ff55e988221432af3c1cd06b6443a8b0c48f09793e4696391611f21443e05d8435221d569608390f32b494d262149348abcb0104a6f80e30051578e27c8f2a9d07164c2c7901c8aff0aac74143038f5a1e0c2bf830309310c3634e830d21f157860e7818aa3ff02ec8ff55df835606328e6c037239957762d392c2abb700b406b8195016205ccac7804cabb3072c2518c7cabaf032401f81e1014957561c490d526fa15ac1e755d3858a0292ae8c43906fa0ed2ae7c3e725b9573606b81bb02e5572e2a481c121d157260718f96ab8f070c08d52638396498aae2c60b2365570e2b28610ab8302cc02755bf8dba0132adec56b114d22e60c088b8ab7740542c9900aab730ff430755b78c1610529cfd39f0d5556d66f685931c0956ce4538271295d1ed634c87b4901b00c440651158866445287fc2af21fd56c609b95b09c2b078470a48d9815a23627edc0ab1fb53e5606d8f94905700ec415522d827648b2290c0390a414f8603393e0a29b00e48a64757837e1d5a965c0c3259549661589258a8cf00e4a3351598b2645640b655b1837a31f2ad7c72b0dba012c003824aa73704f488a83d721861f9400b8005273556b60319308ab57119431e841498771eb42bf4b89971230eaa25c2c32759357e6af85332896346c2718d66ab53146487c55a7a3560bb2ad0d0b90979567e3208672ab3b1a0c34280ecab3702f403f558f8e1a1b62aa8c5b10d1951de23f849892b30d344ac486983c20daa133d59d074a1b0cace955110ba548413394772aae21a415082a52af21b4a434d521073a099ca3b95570052) (q (ReplayFast.packedGroup 6 0xc740c9818aadfb06fc15687c6adf70194159915cadf3054c71b51f185560ac471a91f11c655bde1c4907aadeb08747aa56f383be04b2b78c09d0c9558c615382a905560abc7198e312c623912b77d35f1c555bb61438e32add703149818da52dd30f4cb73c02f2dc15b960998e28adc7087471796d314ab089411880c50192031c71a829d07d6089471982871c7e38b42a68027216e45ac2ac8a54a81b10fca068e40adc302d402756df8f1e13c2b6ec0bb0cae116ab6dc28705bd5b667608e2e8e770ad4130873b0c695b5e1be96d59c765b4e1f5805aada300ec37a91af0eda006420448ab80ca22aab67ce33262238aa86fc0c921be5b361e8805aa1bf437c05b8e2d22b3429c71b50dfa146390c32982b90882164cb6487cd0c6a17ec31c87412c060b8c1a98e3921be45641be96cbabae38f28e7d0a31c7d0b862c9844101761954b558da51c6e429c71696b707a61dec8ad83b707760df417084a11c7a473c72056c98b2611048ad916f076e00640b656ab81760ae41eb8f30abaf109c7a2553183aa3902a09c0b7038209faa06c4332bae38fa933d2671c66212439787590c6a17ec2fe8e3d2697142486a526783c200fc9c080c51c5a06f4714916389624d7a44cc0850b1e2124397875922c617ec2fe8e3d1132435286fc6530b1e0aac01d821500220064003821b1c660b1c13e8283050a0c9416f8e2b0e82456c36d9363009e38ec6d292671c82110c0e390dea4cf011416381e12bae4e0471f80c5086e54c40dd8e2ca2c74a2c2218e4103c2458c10d934b1c65458e329858f0556499c125916f0e820cf417150eb8292014a13fc6530b1e0aac86f806500c600447198e2b24ce092c19282c7050a1cbc13f87590bf618d286fc2ab007646bc3799163042a086c3d182851c6618d49ae90eb0bf60c8486f53778b1e447cb5548998372024c44c844525ca4c0c71681bb03824dda972c0450ca6163c15593811c66212439787590c6a17ec2138a349133194c2c7809303720aac71f90b11c7601141c492e5281a38e444c93811c66212439787810eb247fc31a841d2d9550360e681c526ef39042848e2aa5cb0e2432990d7083610742fd845725161e8c3bf48999c7e42c471d80450c320b4c2e186730ca606e415588991c5606ec0e181c71c5a38a472084b12c0a04c40a98207215e4cfc6b4cd69160922662c780930a1239040e581c11c5238b40718899276638cc424872f0f021d6422d851f0c71226604e82011131447e0018011223d42862c581d5008a16cc2cf8e311c860aac8509301014a38fc0628da507c6503471e92e526ed5036033843123d54b960ea92e528194dde0ea8045214202940628da50b6638c41559227096212a48ef92d31c724ddc71b50a18b3e390c2d98e310556162c16782c90c86190471c8e3300ca086c42491af0e5e1e04a0990a11c7e10c471e8e37244e12c485391df1b49504e0ea83d1078615042a285531c7e195c218845d1c7a107451a540d870216cc714940d082a504c2fd860b2d92472aa06c5b31c620114a258e350556162c2138e3f01765b2471c81c928195b260ea91d8a81b01142d98e310706075471c96c91c56142420d940d0c86477c05280c51b495b2671c85b31c620e0c0ea940d1c52477c06c83071b4a31d406283eb0e5642dc02f90c3093e04d408d540da5ba4b961e192cf8266503407292d2a3bf38a49cc91dea39f07940de81bb1c5243fe71581b72b910dae20e836b1c7207140e48e2b1c52572410288c486d7021404881b924be2e9c1b5864f0bf6182c18e84571c664b3c3bc47bfa5ee38da170c37d1c7a004c1bd90b11c860abc32a80bb086600f437a86f3239e1e043ac8739083a0b8431a858b0b2638c43df8e41285214149728e2f26ca096c71947bf817619542a3845a85c30df41bf8019002602ec219803d084a1dbc3df860505120b84199818ea16342c4b6490fead9717ec20a56c9a1620abc32a80bb1c2142c61ea82af08661d0439e874722b61ea43c09363216247fc1bd837d0bf6107420a8e3c91bb0f4c1ed83d91c7e369446e8e42ad8f38dcb62c1552d870f6c6d2569f859e5a7c5d352ef8866110471f8e452536500c23492eea5ef4bdc716922302a6038c71581c51c7228c49ca52f7837607040df8e2b1c8238e49af84ab09664bdcb2f8e30ad830c748c752f7a6be12c49888e331c763b3c0aa8da507b6127c09a92f728b33d8c72252f7a8b2400c00492f6a8b3110410d91589eab48440144e959d2a44d23e7c2bb086e42dc85c849f0962162c72086b7039a18e485e878b0f9d3a560aa8e36992719443298e3f1c6a0b043f64c8f82a2017a5a2c29b2461165e2ce859693170fa46d6488f911e262c5a284e909c62692643c54d0a8e3d52639cc8709b6323a632cce509b2330257ecafd1d29318e5ff84d917c130e661c8c9506923192612cc6319f20d246494c23984630dc1ab8c7298470d441a68c22968f30e41a8834d18492cd659a8b2716620d5c5a34b35a8b22cbc1a48b34a2d712a425791028e7f02ec39f496f92b225bc4c34ed98b6657d24b2ced70a8e3b624acc95912c92dc66ec81411da12d4e5a98b7099db45ac1a68c2106a233b28b5d59109b23b7e61a835718e13a360a0814702923a32726c0b122d53926724828d050e3932724ce4905163b7ab5fc4b50d19) (ReplayFast.packedGroup 6 0x54c20f1cda51c52079409e816103c5292e10e8e2f005e08947198065044e06e404d8e2d039e074c71583311c720c7c15989d9255a4b447218e3f07c602d421a91cc93b338cc7178e35053a0a1c525409f8146450471681d31c72073c71580a3013e089c1128e3306620c7c48f820113b20cfc546573da2b238b405191412c22089c719973d03c2076c71c8e2b035e0cc418f819913b15cf6b0880a32282089c04d91352dc638ecb9e8e29094a45647168e41097e152456c90830ab15cf671981dd03ae077c0938e391c560cc4720831f09422a4ab99c7090ece0eea76cd1bd1c692da68418da483c736940dc821d1c5e00bc0f18e3903a607740ec81e11c5a38a49bd8e410162128c02591210235078e1128e33044e0d1c0f18e2d039e38ac1988b6883c7089471982b3068e369410e80651c5e00bc01b81b90162012c8a286df0e8a39fc71a8ed9255a390472181df03c638a276cc43f1db238eab91d2e51b4a04d48c152e5a73205240e88e2ca28f129c1dd45a585e238d21fcc6190136028c8a0961104b208747198e2f00ca0ad48a385a507f236928a3d6111c660ad403280a32282087471782590372026c8a3805b2dc60f4471d8441094a5a7405c9728a28f36940f191471c8611042d38e3aa55b026c2d092ad2473096c1514e97843a48e20f1d2e503c639146d280b11c7206e40518037220a38bc01795f522825844025858b0b6216cc10a8e330dae1b6c8818e3b05665bec3988e97087e38f4720966503b617ecb5e8e2aa86f472471552e583c639140518e352387369471c8375055a02c47608e2f005e46dc14282871c660894837825b04fa38ec2c5860b1d2e38f20f1cda5016238e405181e31c6a194c7e687411d821b6c8dd8e2e83c7369405881e31c56076c9728e41088644147179147045358440328e3283c74b940dc8da500c6078c71d858d0882470a0f1c1e5022605ac0f1806325ca18646d29437004e08a410e822522d638bc1e785b5228e440c21e973d1c795a8632982e2a86f028c8a052e581460ad471982252281226602280a527020a9c16582c11c6638c471a806504365c8c12580b3286e1cbc44c875907c64a2c71f85fd25ca38f2b38c58d07ba59c41dd4839816a47322d2c1d303c238b4b508e4087f3016cb99805b07a245647169135044a38cc72282b500ca15bc011858b07621104b9f83bb2e8238a40aa81dd10725cec2d283f9220638fc83b80b91c82070436857418ec6430c09a91591c5a06f4a33811b016e4dec71a81d923d15cfe011849f2e765ce2b9ec6112cc95cee0ee8132ae6f0aa4b9b5739894a38a2b9bd6111c655cd60e496faae670fac71d57318196483ab97c3f11c855cb61be83b6ae570fbc71f5729a10638fab93c0c5212d5c8e2c79225a44a39129efc58b222e38fc1628e3300ca0afc71a82cd1c8a00e4153809d27aa5bec3e387a322b61c5c9ef86390c76193c32985fd1c8638f42d38e3b07760f44b77c42708ed4f7e05186b71c8215042a285531c5a0dd409f81f8a22f0b147198065057e38d41668e4500720a9c05180bb086e195437a86ed0eb21c3431a86390bfa1adc71e8e410a8613d42848e2b26f6352618f81748f9f391432a84370176162c153849f07861f3c71480390392413c71882c50b5a38cc9ea87a30c6a18e42fe86b71c7a39046a4937ca09f072401c83071b1e45748b4916f002a093a6c7c00f0022413a6b9c2cb05c238c23e7c3c50f9d1b4624f858b07a20f0c71d803d0da135261e2825d1a42391424f858b00ca0a9c04e84b10a6614247148e2b0072070c6af8e351a9211d420a8e3f0bf6195405d93de9a93162c2848e2b1abe38d40e1937b267e13d403282a7013a10746a48e3f08f61afc44781350b7e046c71687010e1a05cc0c98f5c9abf0a9c15f82c11c6238e410d83071abd35260e180390caa02ec6a486cf09ca56b26afc24f0e0a507a6a4c655222d3486722809d086e1104221843d1c7e38ec7208e3d2cd20f0c86a93370a6611ec35f8d210c5e357c6a48d8f09ae35ca16dc43d05b50c3e2d98e3b0b42390c053809b013a0c3c6d280c9018a5c0c71f8e2d1c6a195c154828705be1d1c3c096b6861f16cc71d85a11c86162c053802f07ba013c74b86d70dbe38f4398830f0e8a38d4154828726ca0b7c2fd8657070638fc2138414861f033c71f830f086610dc71d85b31c890c3e0658e2d019e38fc053809b005e162c03297231c760c3c24f96ef05660ad471c8e450b5616c4b928e29094e3d8c720572582661bbe07286eeaddf00dc8a387c71c5206ecb775723819638b40678e3f005e169c72183e32dc2162c36b86e1226e1e04b918e310b66169c7228e430ca2381ab91c2190562092a967c0cf1c7e026c2188433086a10dc71e8e3b1c82391425892cf2c095c862188433086a38f471d8e4122d65812b8fc135027a5c760958e28ae370aa41439235231d5c663ae906f04b638ec2c585a107760f747215717896239028e3c435238d5c561e880a71c7e4c0c0648e2d21d63692b89c4371c7d5c460f0860b24e14ca619281e126515c3e8838e2eae1b031471680c91c7e031c71a805507e2390c32b813f0a9a24bc3618928ae17005c00c811b0e0a092ab84d337074d5c1e3b187652186446408d9705802a092a64bc77b0eee1c0c64b5703807e5c0606380a4adff))))) (q (q (q (ReplayFast.packedGroup 6 0x4f028e2d3471b4a0f842a391c51c6a4c24a33c3e91c854c264e98053086a274c370878108b6193c328908f1c8947166d283e10a8e10d44e992c31c86014c8e296dca5cb07048e3521b886e110471f87ed1c7547de21b82bb22b9465671c81c925ee38a28abc09f21db0b0cb8146eb894604fc01d8067038210d42a689d3013e0aac37586f526121d840c987a52c5e38aa830c49f09ea14aa76cc2cf007e027cb804e85858602926fbc0b11beb05240264d238bfa5b2a61fc72f226e1d9c36b83b7001201425b4c2b5187d1176a3383b487f30e048ac8e2d217242dc24f84b11c520fe471885b30b4e391472185a52e5210dc22e45a5813e0a9c15785a488bb06f401c89d30a9a19441ef8c9708b50fe61fc90831c7e4564716809f08ba0a9c15585a5ae0638d222ed0b90b1642dc24f84b11c5206f40f18e3913a622acad68e33265238aa1fcd0831c7e456471690b7096238a40de849f2172162c21b8e4503c60bb67b18e3883c70c1c6fb8c7483334464737409f8332369404f83d10136016a0ccc09f05da0f8471f409f813e38c41768e3f033210d472081e11c72077c714830703aa38b40ed937b07f238ec2188e3d071210dc72289d30a9a04fc97391f70e1216943c0864f08ba107451a90d70c7a14e41e7419985da38fc4e98b691c5a078c71c81dd03b207847148e2b26f6390409f819922ad078e1768e3f13a6078c6918b691c5a027c718803b03720adc04b871d1bea38a40ef8e410a96471c32785a52e4607e22d2c09b01460dd42d24df5813e38c401d82ed1c7e274c69181b9056e45748b78307049e005409f914c9a470bb471f89d3013e38c4031808d1c56075c0ec81db1c5238e472084a3209d2da61768e3f13a6027c71881b922b207440e781d31b4a38a4715937b1c72018c15b830725ca45324e9c0b5017254c20f1c58b07f238ec0f18da507d60fe49268e3a83c7274c04f8e31056e091c71c95ab2242078a4e9c58b07f238ec97292c31c863a14001973c9087013400483b687f3210c1768e3f07f238a40e88e2d03be39042a585592e460f4c2508991024e348a421c2ed1c7e10cc1fc8e2903ae38ac03181b9013e38c401d81d11c5a02e40ee8e39056e45748ad81df1c82028c1e891c70c9e12841dd90030b16192c72243f985da38fc219809f1c6212941fc8e2d22b2073c0e98da51c5638e405a909e87f30bb471f81b90172153409f83f90e061c6c93b833f03f10fe609f809f1c625ae442196bc85db2da41768e4313a638e40e981dd03b238b4714937b07e60fe471d8df521861f9424f8db09beb0bb472189d31c72078472095ab03b2074c71680b107e60fe471d8df51c56018c04f8e31007606e436e91bb1c5e3b6404b4df5888610ec7228df51c793b6604f8e3101460ac4155906087f3274c71c81d91c56018c0e98e2d0162078472081dd1c524decad582ed1c86027c71881b9014610fc2538847106a2dcc8618e3505621b7471991bb07f238ba4e9c2ed1c86028c4e98ed89beb0e246d649d3a5ca37d471481d11c5a02c40ef8e4103720dd490d92e51bea38a40e88e2d0162075c715806303be390404f8e31056e00ec0dc87190e2e1c748af87c72b5e5cfc21f858b1c8a274c71d4df5a5ca027c7188307037237d48ca811f1c56076c2518e409beb1c1c88c809f1c620c1c1768e430372028ca2f8df523e602cc71790619c6638d41fcc2951fcd0bb604f8e3121da02c471681d1039e074c7148e2b1c720c1c97282ed20c21c1c861800722321b741fc858b18e94a96334847aa1db4a9404f8e31037243b471d859107ba580c15b8e392b56210c890d12100a543b697290ecab57074c0ee8e2d027a38a2876d5ab1c7a019c9528e85813e38c47428e4107ca014c36b86db0dfe43b471c81dd03b238a471584a326f6571aad5c3e72b555cf6972809f1c6200ec0dc914500c638ac0eb81d92e795d0e15c9376ae834f5c14155aba44e109c99b9340a54b026c044973f1c8a3a14720843f087638ec71e8389254a0f449a3842722a656ac23b52a5ae7e39140448e851c8210fc71d92a50dae4b940294e85813e38c40dc81df03c207547148e851c715cfe0448095013e38c40dc84431c82077c0f0973da3be38e2b5ec3071c714a9689b870b0dfe025404f8e312d7a162c424824b049a38cc10a8015254a38a41838e3903a607847168e4109461f92952c1b90146075c0ef8e2b1c8210ec71e83890c160a0c20d831d25495af637f87310112027c71881b92d7a38e44e98e4103be07547148e859d0a38b2b5ec1d303ba07640f08e2d1c524dec72087e50876127cb028e3c93a7022404a809f1c6206e428a843b1c7a0e24b0291df03ae38ac9e089d30bf638cc10d96bcad4302dc05995319c5a45646d24843837207740ec81e11c524dec4218e40a86f0abcb5052d1816646ea1fcc04b00a202d41ee8e3f210a38ea176c1d1039e38a489c8e2a83c7074c0ee81d91c5a50dc714409f813e5cf46d2409fa5ca078c04f81d11c5a02c401b81df1c82075c71581dd1c7206e404d80a300961b5c36f86db0e621d148a09611042a08747198e2f1cfe5bec12f8e35088610d414282ed1c8a19a471f41e3814600bcb6c409f9c52078c722973d1b4a4b941fc809e83c7028c0f19140a55b38a4546d159149704fc71641e3ae7a36940f18e2d1496) (q (ReplayFast.packedGroup 6 0xafc7198e310d961c9c379858b10911bce365872707960b8471a82bf1c620af4719821b0de605b471d46f387960b8471a82bf1c6200ec6a480e31c56018c13e86cb2b8e1bb44e98e3f058238e415e8e33063e03941988025079e42e486e83ed1c82390c35b858f19291b2e0718e2b07960b8471a82c11c720af4719831f057e38c410d8d4904fa034c012915f0e1a09940ba85fb0bfa18ee27a841b1c790b8607380e500460b84718863b1c7616d412b463b85c238c4b50863b1b4a110471b80e31c560f2c1658e39058a38cc18f80e50662352403180e704fa008c12b858b23e21b2cb62891e8c770f2c04e8e9485c35a846a483cb01c638ac031827d004a18ec72084432afe36941708e3b0de6162c2c7972f21711bce1708e3b22b238b401d96a10de61d1404e88ab1c660b1c71c8fcd0ca65cbc02d42e185c2437c71f557f9a9200ec0718e2b00c609f48ae915b0de6446404f957f1c76164c0b68019000e0ef48a2849f026a04c2abfcd4901c638ac031827d01ce0394012913123d70f4486091cf87ca390a898d1eb2e86162c304463b8c7610dc2208e3f2b9e38ea31dc03b2d4235241e580e31c56018c07380e504fa00943798745223218ec71c91311b4a45647168fcd0ca619548e78e42a263352401d80e31c56018c13e915d004a44c471d83db2d9144c625883cf216e162c1e891ea8c7702741638e3304363a540b68da50c7638ea6a4c3cb013a038c71580e701ca09f4012801d010a024c0e381bb038a39047168e39253645641658e451b4a38c431d8e3b11bb0f6c798463b813e22642588e43217e0f3a304d2c31c850f2e00e809f014a0f2c204ca311c710f2e31d913f079614c40718e2b038a0d1ca988e3100c6039c072827d0046027c204858b25a638ec4218e332b5618242fd860b1c8238f421f84f92da1210e0e2827d01a6009410d831f115621240ba84390e4e13d471e915f083617ec1324743ae063692304d5ab0c12182c34685132c5d102600e809f014a18ec89f83cb0a62038c71581c5068e54c471880e701ca034c01280230e86102471e88dd2b56106c71984f51a91102601283cb2afe1cdc71d853101c638ac031827d038a54c4718803b01ca039c00e809f014a1d0c37a876d0de61ce41a380d300460df420495ab1c66086c898834504bd102601d809f0bf6102427a962f0d1a1824421562f8966150aabfc3cb0a62038c715806304fa0714a988e310076009407280e7003a027c05287430dea1db431d913f068e034c0118e412afe38f427c905b063e38ccad586090bf61a34204837d1c7612d41e7557f9c56237485ec50f0835237601d85fb0c16210eabf8e328e871d0c720843f087638ec71e8607879e181cb5f4743813e1cdc71d84331c7e1d0c21c8e3c8e87192c234847128061a3425985408e6f12c41e7463b879614c40718e2b038a54c4718803b00c6039c072827d004a007404f86dd012e029439b8e410c7610cc2188e3b1c7a12c496996048c77009407280e707961b740718e2b038a018c13e95311c6200ec2988097003a027c05287430e560d1c0118e3f260648047168e3506ea0b8c327863b1c7610e471e864b0b162124719860b2b551cde21a843f1c7618ee9699715217114c600e809f0a610f2e00e809f079614c605380a4879739140718e2b038a54c4718803b00c609f431d95c7012e45743c5915b0796127c09285311c7623748014531893e038c71581c5004a007404f84b11c821adc29890bd09ea13e471f8e3d217251c486b43cb81c638ac031827d038a54c4718803b2b8e1bcc3d180251086390439b85930b1e38ec72183e907951cde35b827d2bfa17ec39b4843ab8e00941e78e3b1c6e54c471885930076038c715806304fa07148ae86db22b6586c09a81552d8a210c6d255c781ca038c2218441087a390471d8e3d21ba581231dce452a6238c401d80e3004a007404f858b2c5e1a9409887370c76110c21b84411c8238fc71d854120da42da31dc5fb0b16391471581c500c609f437980970f4644fc38e863b0d6e390409a81c501a6007404f80a50a86150427a8545040e05d4716834d03f11cde0718e2b038a0d1ca988e310076039413e80232b5638cc10d831f0e6e09942fe8e3d2b8e22aab17ce4501c638ac0e283472a6238c401d806301ce039413e80d3004a008c346856b2b5638cc10d831f0e6e09942fe8e3d2b8e025c89f81752c0713d420d55c781ca038c012801d013e110c21b8441082a390471f8e3b28e2437485b473780c609f4069873722be44fc3768175088210f427a8e3b21aa38f2ad5c32b050516d62d685b50d1947c68f88e450882162c031809f026a04c4352868d0b36390c1ee87bf0d9509f61538023228209f2aa8c01d01920292a98c02322814c2682d8e3ca3e316acaa8427d854e0074011809f1c620ae415582b11c8a38d471991f104fa454432451f19c620ac471982b71c724c241928025003a536415c8e450046027c30491f11c824f0424793af096603b29e0d7110926150a8f8ce31056238cc15c8e450c1638f42fd82b71c724c241928e2b063a0aac71a809f054e5c0c6d2801d200238b48f88e3f012a024406980250a9613e482d870f0e2a1b6c3b687a5081214ac004837d093e38ec85b83d11bed4c26718809f054e0adc1b28e38a3e3027c8f846078c0e) (ReplayFast.packedGroup 6 0x46c24f90b7023a027c1f68e43094639041278e350a4e11b42a045278dbe1d1436b91370112093408e801d013e02942938e310b660b2cae98e451c7238cca1b834902bd149e126858b023a039c714801d013e0c1c42483619c724e04719424f81ce38a400e809f049d093601290b9049a0f9c71f424fa53a033c71c91e9060e38c2126c0252172039c714827d003a0934720824f1b4a4e641b081bd0392070c7168e391c56400471a93291c660fa46d289d307a2390c02986570dbe1d14708965486c300941e780e7049e36949cc89d321720f4424f8e2901a60b6e890811a849f00941f590b8849b274c222802521720f441e7848f093e039c714803904fa034c28a81cb086a09346d2915907e22a347168e43097615643b08c971fb21524351886d0b9623e2126c02521720f441e7849f01ce38a413e80d3049a046c3b090c3000656fa126c0e727310476126824f1c7e0474a418da4823b0b6c71a96a1004a093485c858b216e039c13e9399023a430c36e95af1c62169c72183e500a50b6e1278e3f004a093485c90b7003a027c16d80cf0fda3a148f68d20849f009412690b90b1642dc0738e2904fa274c1b08e410d9636942da811d27320f8471a87072186149c88c86dd1c620134003824e8d97456452583f88b6b009412690b701ce0474861939907c21b74365436193a6009412690b90b1642dc247849f01ce38a413e80d3039610d48b480631b1e38ac71880e90b69093607383d1049a430c36e83eb1b4a0d8471885271c6a4e64365d6a100a518eeaee8e428a43008c21b85208a4f008c04f82db057e149a1b0c3eb1b4a093486186dd0e0e44641e8827d0b060d8471a808905b50d861e8827d06c2013a2c1d5c106c3001c124424d87a2039c7148025013e18ec71c8583010a024c0e581bd038639047168e2b22b203a40758da506c238c408e83cf049a4b4c71f93031c8a0fb444c8e42823b039c71480d3093e4e6408e424d85b638d413e8025013e0f3c2c592d3049a391439786550f02116c2a2854086c30b2c1b0458381ce38a406985828c77039c71480d30392160e08c8a8d2732369216dc0e71c5200e413e80d3004a160c16182bf05820af47228e311c7238cc0e4806505b645744e98e3f0c760fb4721858f1cde44641f787071b4a4e64973463ba16e42e424f858b2816181e3828e6e8b07039c714827d01a6009400e809f014a1fb4b8180a7019638fc6d28e2d027a06f408c914d2186018c00186dd1c56013407480eb07a20f8c8608e4286c3007404f80a501ce38a401181cb037a070c7208e2d1c5614f407485b504a9057e0af8e3506c210047184527a4364e2c7224401857e54c21b0c0e71c520c1c10d815f1c6a0724032803904fa034c012801d013e0b6c39a875322ba09941b1862f1c8a0b0c8ab80a51b4a032c716813d2245057e0738e290392019401c827d01a600940af8e2b06c238f42008e31060e0b6c3a9915d25f610c421d8e2d1c7e39047ae817f210110060af8e2b01d203ac20045219f0239121b0c15f1c5603ac07483611c6210062da83ca86c3057c71580e71c520724032803904fa034c012821b060e0b6c39a875322ba09941b185fb269647cc720872b0a4e430ca0542db8e0645bc09092571cdd057e0738e2903920d1c12e80d302d6057c0ba84f506c20b6c71e90d50bf6472a16dc0d301ce38a40e4815f02ea09f403284f506c238c418385211c82086c01282db079e127c8b4941f080245f216dc58b05b639bc722872b21421d5497d8e2c86c309f40738e29039200e412e816b06c24f543d180231f0239141e5858b0b5a169c9be8e431c7a194c2fe86348797008c12b436180463e047228443087a390471e95d526fa1a2486e415f81ce38a40e4825d00ca00e413e870f227e1b6c381809705c238c40af82cd1c8a10dc71f9085059a391421b8e3f01ce0094690907b216e36941e88331a732014a0afc0e71c52034c012801d0046027c05282550b66391421b8e3f26065c54aa88e2d216e057c6d242e18e1e45bc10d823d860e0922073c27d01a6009407180e501ce38ac03183cb1a920b8472282c3059e0b241668e351c7238cc71896a1063e00ec365823d1c761cdc72086071c7a416c21d9132847b0f2c04e82e11c8a0b0c71a82cd1c6200ec0718e2b059e38e41648e33063e086cb508d4900c609f40698e37255e369411e81352d8a054c0298e2d0dae1b7436f83750e621d4438587c70e3a1d14171836103f209940ba84390ced08f604f813107960b8472282cd1c6218ec1648e33043609f41618e3504961644721803b01c638ac1678e39063e5a8407283311a92018c07380d30046276437981750e2644fc39c809704be10fc1428e41047a12cc2c146f387960b8472282cd1c620b0c71a827d00765a846a480e31c56018c27a86f30dda10e42198e3d20fa38fa379c3cb05c2391416182cf01ca038c16483311c5638e4719831f059a38c44ec863b043609f412585911c86008c8af825f050a20ea31dc3cb05c239141668e310076038c71582cf1c720b24719831f04360b0c71a96a11a92018c13e80d3004a1c9c8b7915f0e1a45741328175087217ec31d46cb87960b8472282cd1c620b24719821b058638d4b5082cf1c72038c71580e701ca09f42c592d31c76210c396824a85c30f2c1708e35057a))) (q (ReplayFast.packedGroup 6 0x57c71580e71c5209f406985091c7a019c1e584011c8a0b3c71c81c923b510061e5815f1c560b8472085091c7a13d42cd824d1c62047471d80e71c5209f42c9904f279a38e42fe82c71c650f2e2cd82e11c82039c71480d3010a274cb508e3f1c6a093c16182bd0242391471987010ed616d2126c11d1c76039c71484a5049a38b48ac8da50796162c0738e29007254c415f8e352d4209f41628e3300ca0b2c71c81c922ba456c0af8e2b01d603a408e8e3b27be0eec35283dd08010936a9883cb05c239041628e33059a3914032827d057e38d4b5080e71c5200e41658e3903921bd43b685b522ba1c0c069809f049a1d843f293df026a3694368805c8b6b057c715811d1c7613d42848faf1c79166e08e8e3b01ce5ce2200c68d0b36390a1b7c50920f90b8601182e11c62450c71c82e11c62100471a96a101ce38a40e5811d1c76129c28a815f1c5603ac0118257228236dc9ef42e181ce38a417083070c0e38e2170c2e11c6a047471d836f1c8a164c2da80e71c52072c253827d01a614c46c791688c0f0b8471a811d1c760dbc72285930a4e16d608e8e3b01ce38a406982bd058238cc71c83070c0e498a1b7c2e11c6a039c71481cb023a38ec253815f1c5609f4069809f058614c4141876122d20dbc09a83071c5a38e4065836502fa0822141c15f1c560094011806500ce38cc1418e3c86df0b8471a82c30a62039c71481cb023a38ec253827d01a61d848b4813d060e369476c8e3885c3039c71481cb023a38ec253827d01a65a841708da522b238b42da8e4506de1c1609f876086df008c03280671c6638f41b786f38c16591a2dad6a101ce38a40e5811d1c76129c13e85218b2605d21b7c15f1c56047471d80e71c52034c18e83251c720c1c931919f25f50b86b5080e71c52072c08e8e3b094e057c715827d004a008c0ba85931c8a0b8403280671c6638f416482838c160a0c0c4841a85c3039c714827d0396047471d84a701a64e643b04175a61e58041de415f823a38ec0738e29007209f403181c302be38c42da8e350e0a5a842c581751c82129c21f86f50ece57fc1de41758de638e42da8e3505c2007404f87050a4239140af80e702d6567408e8e3b004a05d421c84331c7a38fc97785bd0cc2571438941758de638e42da8e3505c2007404f96a1014a039c71481c300c605ac01c827d01a60094376870d06de0c74a6c817501da13d42478c048de716d471a815f1c62039c71483070de516d62908e4502be38c40738e290386018c08e8e3b04fa034c00e809f058614c405297030196033c6d28e2d1c7e04f42198b73229a16d472047059c6a039c714815f1c621c141838e3905c205ac012801d013e1c4c0738e29013e05acace85211c8a38d4170870502be38c41838e390ea2390400e80a52d42070c13e806300721cb4376870d01a6027ca16836f0c160c749844751803a02940128023285a5a7c1b794d9275e4f04197472d81ce38a40af8e310e0a0c1c71c8e3505c21484722816b023a38ec012801d013e10e40528e3d285a182c389c36f29b236ba382ce3505c2057c718811d1c76039c714801d013e1bcc71c87050866503405293031b4a1f8471647059c6a5a8438246f385c25a840af8e310e0a047471d80e71c52007404f8433014a38fc06493031b4a3b0c71642e1ad421484722815f1c62039c0b5959d1c52070c08e8e3b04fa034c04f82cf059238e47198307063e0b843828175087e13d472091610a8514860af8e3101ce38a40e1811d1c7609f42c984410e261cb471a96a10a420c1c3798e388e5b1c4c08e8e3b02be38c42c980e71c520af471984a51abd1c4e29880e71c52057c7188521060e38e4293c09f06d9148608e85271c75057e1e580232286162c71c815f1c86166c2d085208a4f11042934705823a38ec293c0e71c52018c0e180d304fa12948b44521823a38ec722844101ce38a40e18063007209f40698025013e100471a96a12c221bb437a8e330e1a1d9c18f817509ea184420d8e3d06fa416c1de8e41049b127c2a1415f81ce04740b585c302be0b34a98415fab3a36ac2db868701d904762938da5049a162c08e80e71c5209f4012815f1c620c1c71c8521010a070c08a8e2b01d203ac9888e330436092c89b86d723d6014a290c0e71c5204740af8e31060e38e4290824d0b1609f404f836d0de70b041638e351c665a84455415f8a42093408e80e71c5200e401185b30b4e094cb0891411c8a390c71a8e330596194cb508e390392057c9ea83490e8a585a293c24d0b1604740738e290046456471681bd0de638e41838e310a4e45041e183ef222e38fa379c52701ce38a48ac8e2d037a148400e809f07de0fc4b868e3f1c8602944e982cf05820b2c7228e3504fe38c2293c52701ce00941fc90b7078e123c25d452181ce38a42908da50e0a38e454686f28e0b14846d28093049a162c08e80e71c52009401183071c6216ccb0891411a42445c83d8e3e8de714846d2824d01ce38a4012801d013e1bcc0529381059e3484722907b2e251bceb8680c907f238fc21a8e408a4f039c956452181ce4e642908089012609342c580e71c5209f4069802500a60f4485b849f0236430cad78e310b4e473a290c11d01ce38a42938e3f086e10d47228e410a4238c42dac30705d9149e01280d30126039c71486d70dfe) (q (ReplayFast.packedGroup 6 0xec01f801d0e821cf48b7930d049638f410a937483df169401f809f018e47b4b818e33058238e40f783071c6e38a40aa82e083df212439587550e4e1dac063801d013e0d7c0f791670eda0d8a0f7c8490e4e457c10d91591c5a0d348c78265050a17ec31785fd05d622ac71e89d303de28d471f846107f10d7e00e809f0e520d7c3b6ce2b063a064427a85091c7a10f4b6b90d28ecb4564716801d1f9a38e471b815522e51d46155843307aa1644b6e877b22b645bc94646eb8dd6456471681bd055600ec1f88e430cae5a841ef91c71c820fac36546eba2b238b40de82ab00765a841f88e4300ce023c0088e3d07120f7c09f96dd0ef6325c8b7849f24aa092a1f8c6eb1c8a1d4471d83f1070236b23a8d2eb1c6a58c48518e3f13a6456471687511c521cb621981bd027e0f4c252872d00265a72375d2eb1c6a58c48518e3f13a6456471687511c5206f401c84370caa1bac71d813f2d6e129464b472d827e0f4c39646eba14638fc21b92eb1c6a58c44e987511c520fc4aee8e310dd6019403380631c6638f47159227268e127c2c5904f262238e2375c3f10ea238a437586cb1c811bae8518e3f13a610dc3a88e2900724bac71a963122b238b40de86f50f4a577471883f10caa152c367841d0dd638f4913906121ad1bae9758e35214638fc3a88e2922b21bac71647539c5a07040dd90ff1c811d461fb8e3702aa01723a1d1590a9a38b2396c1bd094a1172389d15b09420ed2382c13502551b461c083cf22d6095a303d1651c8109f604e93d31c5e1b7c3a286d70e6200743038e390da238a43e5827d037e38b2368c6d70e62181c71c809d27a638bc36f8745039209f6053809d04fa095412d97211c664c0c73f8e2c8c0f02749e98e2f013e095412d82152e3638ca2dfc01d013e127c25296e48b6b44dc3ae816d00324d8a2d0c01d026a45cc9cc459bad42007404f86db00a604d409593988aff0e04b5096dd08b6390c32a898b1c8914c671481c923bd10061ed92c31c750dae01782af2d423cc40278e310dae010c398809f055e4d947988e332ba638c2010c401019236941b58e351c8638dc0108e2d0afe0fcc1bb8a9c8803390c71b836b1c6a425c6d280211c5a5a8433081490afe014c36e871d07e65a8404f847b10ba151405282cf1c72057e0df815e80430334b5086610042166c71986d70e6214c471882cd0801166e8ac8da5003a15fc0299223273115fe1ed83cb1c7514c600e809f226e21248f9858b244638a41838e39059e191c2fd9258804345646d280cd013e0b246c2920f008a00847148e3b2732129402991f92ba238f430595d68803027c02185a12ba64f4c3238e331c5e17ec9b243cb8702262a1b5ce43058646f2043d6a11c6a274c71f809f008e04643f68e3b1c5212949cc8e292d4238d44e98e3f013e011c08c87ed1c760f740448085010e48040218e310b225c2cb8383b682333694b508e350112007404f82c3057e0af47228e311c66163c424872f0ece046471d83dd200630fc24f8135025a4e6208ccda5016238b408c96f905c3007404f812a823338a49cc96a11c6a0afc71882c11c720c1c1618e450b1e0af47198849226e1b5c39590c3010a078c08c849f000a0144141c3d11b6109f601b825b27a638cc7178065056600bc8a2424f832238aa126c3dd26c506660e093be82eb15240afc37503f1039e7168da5027a039c17680890126010c090d45f1c61039e04f80e7023b0b0c90040e79c5a369471a81211c62047471c83751b4a039c09e8089012a470c7608e431c5e16848db825b2dd904767168da5024238c404f80e702be150408e88c51c7a10e471d85b322d6095208ec09f01ce4dec71592350239057e7168da5027a044c04f954720da4c5c0b0925f0b6616c471d83db087212944c68e3d2cb212f2090cec305d9047604985411cfa127c27a881f0fc9039e16682cf1c623b0c71c401d813e007401280e71c52047471d815f1c560484220843f087210cc7228e411c7a38fc2848413210223147169547059a0b0c1678e311c6a38e48418ec31b4904860af8e2b01ce38a413e80d3003a027c1708e410b3604840ba8e45050602940cc8e3f2606484c0648e2d1c6a369409e85be833309340cc8e2c849b04840ba8e4505060b8472085310b360934718811d1c76039c714803904fa00748ac944b07a6369471a9269049e1d943b391190dc2160c08a8052849f047471d824d1c620f4c00e81751c8a0b84720944b1c6a45646d2857f0b16039c714827d0072166c0908531050649a404f80a502be38ac01295d1076a38f400c850906d6104a0ccc12102ea391414185310b36039c714827d01a606f4382417585c2390409085310b36057c715811d1c76039c714801d013e05d471a92131c7e0664716939b0e85066609082e11c8200740ba93ad1c6905d608e8e3b049a38c42c982e11c820484298859b01ce38a413e801d02ea06f4716915926023694b558e3e8243166c1268e31023a38ec0738e2904fa0f2c09084011c8a164c8278e3905820b1c71a8e331ae6212471f872f0ece4f1c9bf41218b36093471882e11c82047471d80e71c52034c04289d32d4238fc71a824f05860af40908e451c661c1c2c981988803166c1268e3101ce38a413e80d3059e0b2471c8e3303920c1c8fd43cb8b36093471882e11c82) (ReplayFast.packedGroup 6 0x10cc0f78da507ae021c15596a1006e007404f82870f8e457493486d722de127c0298249026a0c1c0968e28850f072471480872d421efa08cc0872d4207bc6d28119054e0b3416282cb1c8a38cc71c82e11c7e0d6471d83d721620a1c3948e4286b357741ac8119059a391404382e11c7e195416981ef1b4a390c33983e315810d6608c82cd1c8a021c1628e33059638e415396a103de36941e882871c5e0874021801d069700a41cb823e85c30464043836b059a3914170865307e6390a170c2a7059a39141628e33059638e41c683d12d4207bc6d2801d05c20d2c36b873d00a63f3471b8e2d0f964e621a5c0652d4207bc6d28037013e1cc43b487a90f8e5bf431b81cd038a38b41ac8e411c56154c29f8265118a13d400c8fcb1c790b861668e4508820f9c71d428780ca00dc01782870432013c36b86df0e621d149b2918f05c20b741a5861f0f8d0dae08c82c51c660b3472280872d420dac7218653070e38bc96d838d8bf6348a1c3c36b1c86010c00e821d282e08740f78da502320b1471982cd1c8a010c00e8e3d0bfa00a41c083871c76185c1ee8abe86d704641628e33059a3914043836b1c76169c85c9347071a38f430b85fd1d2238cc1698e2f053a198a1b5c119058a0b341b58e3d2bae0e0c21395c307510dae08c82c51c660b3472285fd010e07bc6d28e971c5e149c1b547299d2e38ba375c5b11ae2575a331c28714b10b8615496da8233027c9fc40879c6a021c721811905c238c42d38ea08b5717f439d42e19c6a0464022809f23da38dc2d58e3f1c6a046402282e1013e38cc424916f014a38cc03289d303de369401b82c30582391471c919523ed16ae71a80871c86046433783ed08f638dc36083128233021c72181190cde16acb048e308b57021c72181190cde16ac71e85b187e65bba2d5ce3b010e04640108e450882390c33782e106fa149c1db875f22be0bc417582bd050a38cc10d8b688a4f07bcb6143f987b61b1a08cce3b1c7e10cc0f78da507ae274c17080871c8600dc00e809f23d238c41fc85271c660bc408c8e370582391471c91952df6456c8b783bb1f4a127c18396e48a4f027c47691ec87f3021c3368e4287e3584488282a285c70f5cb7042e1810e390c08c8e4507e238c42c98e3b0b16493404394668233198cabd4087810e162c1718087013e163c2c88e451c7602861618ca0810f046404380a10a4d021e0f78da5008638c402080871c720adc298411983de369404f83f11c6247b40528e330232212489b86d705c207bc1f28da487e3027c8f442e39d4238c2170c053026a0b849cc427f87ba1b1a0f7c09f007e07bc722827f0ea65ca413f81ef1c8a0fc4721803f013e195c39482cd014909fe1fc81ef1c8a1bac71885b10b560fc472180c71c6a032471f827f1c760f54219858b013e0b8c71487432dba1dec8ad83bb093e5c92171c3f90dd638c40648e3f018e38d4053858b04fe38ec1f88e4322b238b4b9b81bd07aa10cc01e82e30eba1f1c00983b685c7195c39e837705c51bae13f8e3b07e21d4472143f984fe38ec1f88e4307f238c43758751818e032471a8e3f0e861d42375c3f903de391401f809f0dd61ca43a9ce851c691ca6718803f013e02941f88e4304fe38ec2c881ef1c8a456471682c9059e38cc71c884921923f32375c27f1c760fc472183f91c6216440f78e4522b238b401f809f0c9e1bac71a80a5059e38e41ba8aaa8dd707bcabd8e4487f307bcafa8e4484ff0fc472181ef1c8a455c71a827f019238fc32b91591c5a0fe43bf87450d973f3420443f987f20fc472181ef1c8a455c71a827f019238fc32b91591c5a0e0485c83cf07a25c347ec85a5ae2e38a21fcc1ef1c8a455c71a803f003a162c2d98e3105560fe43a0916f049608549b543f983de39148ab8e3507e2390c2d98e3104fe032471f865722b238b43b28e290a9a1baa13fc1ef1c8a455c71a83f11c864564716803f013e029415382cd05920b3c7188e331c72086c13f858b049645bc3a08fcd0cae5cac02d427fa2b238b40f78e45059e38e40df82c91c6601948ab8e3507e2390c1668e3100760a9cb5083f91c7e195c7e687410e7a45bc3e391f3086210d41838e3d1c8238a41c4873683df0fc4721803f003a07bc2c7858d1c6238ec13f83f11c8607bc2c68e3b0b1e38c42c585a5013a295412a45a587e2390c0f7858d2da90fe6064924283df07bcb944363855e45720f7c36310da07bc71d83f11c860f5432889d3088200f48ac8e2d2d6e1dec3c0915b076e0eec1be84a51c7a38a43a985a50de90d8e0f78e3b07e2390c8588e35018e186404f91e90b750d7e3618ae684ff38bc10e936a83df027c0f78e3104fe38d406391e884ff07bc71896e322b238b48a18e39037e0dd48418e3f086e0fc4721865305a6186471f8673108a210488641ef87e2390c2d291591c5a07bc72081c104fe38e41b18e352d42194c1af8fcc86c707bc720827f1c721adc8ac8e2d0382110c2d2803f013e031c8f68e33109222ac395872f13a61e2c3ac8e3f0c7257f41f7864f0bfa11ec71e854525ae5bda13fc44307e2390c8ac8e2d013e504c71a82c12e0507be1f88e430b4a4564716809f03de024c0df81bb1c7238ac649926683df0fc472185a522b238b40f78e352d42194c1af8fcd0eca38e4714827f086e38fc1f786ca86bf)))) (q (q (ReplayFast.packedGroup 6 0x51ec0e092f70c0d045e043875d004200640678e3f04ca127c04e81ef1b4a3a842c59423095a38ec967938e810f1b5c0108019019638b40678e3f014e07bc6d2804587c243aa00cce35008a38c415581ef1b4a0084053801907c20f9471f93031c86021c71684010e3a05242c595ae8033099400c8e3b096239040f78da51c6a166c38d877b010e38fc21a85470afd021e13280191c7612c47208e3503de369401080a7019a38b40a481c10a9207e41ba8408803338d40228e310556099424f80870dae1d7489b8527022e09fc12580190771045e0f78021003a03449118e36810f07bc6d28021014e007404f812b026a5b1c0294045803a027c0958265004202740228e3b095a12d4a114045826a0084053809d03de369402286d723765b62022c265026a38d424f8021014e02740f78da5003a1d7471b87cb2d8a3b0406895d11c5e38f48dd827d0b160eec2208e452bae0c3c3058e328083133426c8cba804307bc6d282832732010471d8087023238c40b782831c52072471c809f008a072c720929b1c8a045c71f8655270238cc01082ab2d4205d436b86df226e1d1442482df2db6162c1428e2f20d60f3a141c02104cb007404f8132849f162c92241758042010471d81ef1b4a021cb50828300a5008608b8e3f008238ec02281ef1b4a021c08c8e312d42027c0ba8e39270238cc010858b109244dc36b85a124d500860ba8e3902de00840208e3b008a07bc6d2809f049e38a40e58e412536391444c8608849f045c71f8021008238ec04381ef1b4a12c472083e10a8e166c3bd857e82eb05bc0208e3b039207342d2416f82ea38cc08b8e3f0042010471d8045010e046471882ab03de3694b508037013e0e040b7915d00ce38f49c080a51c720b24722824f0b161f3c88f83d1244d093e0208e3b023238c4961886d0b1e390a0b7c1751c66045c71f80411c760114043809f02de42e49c080a5216e38e416487ce82eb00840208e3b010e046471882ab03de3694b50803700ca22ac8ae858b070242e40b7c1ef1b4a021c1e8859a822f00840208e3b008a021c08c8e3105565a8404f8117014a0b24719816f270e22aa0b7c117008238ec022809f014a0b3c1438e38822f010471d9387022e38f472280411c76027c022817505a20b149c08e330bfa0464718821b0042021c155801d10921c9c397915f0ed61d641328635063a193c23b841d080e13d40b7824e85a3045c71e8067008238ec0108045010e046471882ab2d42027c16888ab05c20d82168c087023238c415596a1022e38f403381ef1b4a008472280411c7644c41688e430b161002170c021010e046471882ab03de3694b508037003a027c8d7914f000e0c1c8a287051c510b4608b8e3d00ce39140208e3b0042021c08c8e31055607bc6d296a1006e027c329858f113238e416293e1261a453c1a8873d286d0b1671c809f039207340df8e291c8238b425885530a8105d608b8e3d00ce39140208e3b0042021c08c8e31055607bc6d296a1013e0f441f6859b2262390c3a087cd0ca6163c44c94370c720d4c71c41179c8a00840208e3b010e046471882ab03de3694b5081171c7205d4b02934707a20fb4721853126ee12c40e68e4082eb046404f80411c76021c72281171c7238c415581ef1b4a5a8400e858b02ea0f0c099853082eb046404f80411c760114052808705a6391408b82d11c720e240108e3105565a8400e9227078e127c8278e29095a4f5c0144117808238ec010804503de369404f93811132390c1f686eb268d00860208e3b004238fc0ba90848043045c7208087023238c415596a103de369401085311c72010471d8045086e4a6c7224175813e010471d804502ea391421e8e3d014a021c08c8e3105565a840f78da5004214c471c93811a420f9c9134175822e390404381191c620aacb5081ef1b4a00842988e39008238ec022929a822f021c08c8e3105565a840f78da5004214c471c80411c76011404f84432449008600e809f0256024c0208e3b03de369404396a1003a027c09a81330962390421a84431c7e391401083e52526166c71c871b1c6e054c0ba8e2c8083007404f82c50126045c020849f02650b1608c8e31058a38fc13f8087055607bc6d296a107f1045600e809f026a0454b8e427f8b260b82020c117008209fa170c5910042391213fc1ef1b4a027c05283db058a38fc04381191c620aac0f78da52d423cc472280210592164471988490e5e44dc3b386d707720024ae04117858a38fc1d88087023238c415581ef1b4a5a8404f8e29022e162c1708e450042170c1ee827f087e39040738553094a0cc471c929b0a82518c7864331860e31d4395913721861b5ca0580052b810b860f78da5010e046471882ab2d42237208bce29010e046471882ab03de3694b50803705c239142c984410a4221b48d7914f0f8e001c08b967285c30b1471f8087023238c415581ef1b4a5a84010859107ba46b471e82e11c66212489b86d706610b863328880858b021c08c8e31055607bc6d296a1013e5aac1eb84331c8a1b1c2c585911c860b1471982c9014a010471482e1100600dc3e3915d239a49a436b916f000e014c08b824885c3072417042c5823238c40f78da5010e0aac21996a107ae1b1c2c88e430b165aac72282c505c338e432f925e858b0464718821b00ca) (q (ReplayFast.packedGroup 6 0x165233ac25905960ca2334c279045d198e7ab8ee5027a37b231dcbf50f5518e62419337075200941c084b7097a077c9744637949a0cec524461f8ab619d49f186108c2f4694121460da43a1852304c4332735181e0de81f48bfb051493b45c98286576a2dfc5bf13da0ccc4f545bf867a480a2d3c0691c923b741488eea8b4b0e2c85b45a1813a2eca2cdc023004e4cb41d540f9922a166c07980f912a5166e4d380f117c5160e2f585888aff0a548ce453d818a1eca298c43f0a9212841da967b09d914be1a483571955149eae5916d1bed148621d938c881300dc1559144880f48145d38328880303740c643f981ba073c0c643ed817e01f21dccc1f18610ece30a942b05450e361c685c50b9a2aea1c6cabd0ba62bba1b5c5c915e5007600e8d9506d617542e78d9286d736541b58d96870f14d419b436b8aee3654aa54281804e09ec14082c911290d8e2e8836886c309c4151435988a219621a9d2ff1ae2435c30643318c7a56f2187c63f01490bbe8098fe5063e3cf2176c3c3287d0b8640882e109c2139c6ad42e3aaaa3592170c8111b02204426d8d62858b0b144e489ab098626e2168c2d11d1e051c6e342d1828204ec6dc42c5858a54b44d242c589b24882143cd1f0c210a0e2e2855d0f5d09f602196f4849f033c23d423da8862dc2114c683049e08f411484d521e2596a114c23d0d06093c11484d521e224f2114c23d0d061a14352822903de093c31888a109aa0a0c8788395137a2edc136832f065205aca9442298d4a09f41148c8a850743c4587427d84fa0a0c26a896a8507093c34190f084ff1044307427d849e1a0c26a833521e2253a132d3212a11093e11e84c7049354945ef41af82fa0cbc14c81ae847b1a94b354229866a2fb20f7d32f291615020b7c1e10a81048613886148233103c30a4115886a07343e340e7859e4aca04fc0dd2bbd026605b8362810f25644b7835106ae259a024c2c30cd20bba022c0b92581007669e8d451a7e352a00cce37003207bc00e802182c20c4200ec01d0042032c71a82a91c660abc72282ab1c6202540f78da5008a38ec02486d70b7e5c62024c021019638d40228e3b003a0ab471c82ab1c625bacb874045803a0aa471982af1c8a0aac8378e30803b006401080a703de369400e8045260610d421b80871c823914718853105d9011600e81ef0132008406880451c7a38b40248e3b003238a46d2809f1c62039c36b86ff226e0f9c9139347093e162cb8287e4808b006471481ef087a10ec02240e79c5a027c71880191c5207bc6d2813d01320084068801d009238ec053804b07ce00148428db10b16127cad790c30fc9027e010809d2db2006471481ef1b4a04f404c8e350042029c04e809f23761b5c36f87310e8a039c7198e7f022a38e2073c6df0e8a026471a801d009238ec010825b20de169c7228e430ca61b2a04cc01d012600647148021014e02740f78da5013e033c065921b1c7e38b47228435010e04f47208e311ec6517c71c4087809238ec21a84371c8239142d986d080930064714802103de10cc220843f1c7e4c0c022ce4501ce390200ec01d026a0c4471b401d804202640b786d70e62006471481c31c56012400e8e31010e011471a809d013e4c44719970f022b0864b8d40998092007471880870042029c0f78da5006e08a48a2401d83de369404f801d1c5e085c01080a7013a012404c86d7226e092408a8731023238d4b8d8e33049600647148087262220ac0e18e2a822b0074717821701321b5c89b82490092008405381ef1b4a00dc08a80870f8d026600e8e2f03de369401780190042029c9cc804a803b00640f78da52732046471a8049003238a401081ef1b4a021c09081cb037a3904716930302de1b5c89b801d1c765aaca2c401d8042006471481bd1c5a072c72081c31c56026400e853d070200a410a90bb049612bc127416f8042006471481bd1c5a4c0c05381ef24d63692090c1191c6a00647148021014e07bc6d280370f8e45748a288350dae45bc003849f00a6092c1e883b30b160f3471d411980920114043c06500c65b3a022c0191c5200840658e2d037a033c71f80a703de369401b87c70dae0112024c0191c52008405381ef1b4a38e40e480491c6a032c716813d010e0482024c021014e07bc6d28037003238a471c81c902de45748b787030f8e1c5c36b80871c620c1ca2f914f0b0608f408c858b00920054171940b1c76127c922408783de36940438229805e38bc10e802102eb02748a04087803238a471c81c903de369401b8021014e05bc3e386d7013a007404f91452e3e38b49818ec1010e38ba0b7c0191c5238e41148e31060e20b2043c1ef1b4a0084053804f2dd6021a08cc0191c52072401080a703de369401b801d013e38fc98180cf1c5a38d48e483750eae38acb7f8e4c810f38ec1f1863a803300840f78da50032032c7168149010d045e2a5852e810f006413280871c623a843528116810f008400c80cb1c5a099408c8e3b0962033c71f854d03de36941f08e4f010e2b9c1e18ab8810f008400c80cb1c5a033c71f8265023238ec2a684b11c9e390404380a703de369401b858b238a38f40cc824715090466043875d004200640658e2d019e38fc132849f014e07bc6d2801d07ae10cc80195d10776391471e858b0b22390cb278e330562) (ReplayFast.packedGroup 6 0x1f46f247e187ee296cace434b87ee1f841f59083043a00fc8bb910714460d2c7199611220a4504748906501460b34339920b0b0a0e8c73f8e851486348c6908d689a4749c42ac4d219a4634841ba8ff50ca23fea742c5850746290c5588aa1098e2a8a719d0af1d21296eb06821d047e0e848ba834b07d6296c4038de5ac2244141504a5b9d221fb46ca49d3960a296c16c8ab08697087401f834a8fc3420c4e987e11bca3c621a5c0e3069537968418a2320551f863f091051d0a0f441f589d31c660874b0891412c1a3a440518de5215e0fac8418673007e08ec11f96690b0a0e5c1d083a327e6290c1508de916be150ca888ff9206619546b44de59d22162c10e9141054e441c219803d214e288c76d8f151e16019c6f2972c9d0b08743f09611047e39fe1c183a11cdf570c20a4e339e26288c80e4d85886e195422d49d393a60fac84183d1043a3614b089105228258348838e91059a04d47198f85214e4072719c58b007239fc2198e33094a0eec8ad8e851d523abc7378ebc9d0b59b47be90a7202539fe763904120ae1294b3684412e6539be05d97349c671c243b38e329b0b0fac8418d851cdd38ce2198e329b0b0874b0891052282441c15382cd1b0a02e40de80390a9a1cb47f4903920a201941ba8437225237fa737c1bd13a60fac841821d1d8e412409b80d5094a584488291411fde402415382cd00ca02dc3b0844120ad38ce25283ba9b0b3a1480249d39b0a0fac84183d1043a00fcb089105228258348838e9113a6419415382cd02b6481c7378f1b1e323c4c7858e331dea3bb421b80b90caa00f40df8065212139be80e8e7f1d0a12947374e858e5a402273fc72d208139be1ba8aa29b0b4754b06815b1ee5288e0aa960c9413361439d49f993f20cec5114207866a2822068c20701a1393610d82b104c138064c5958f1a7137f66fe8e010caa388a6fec6510ca637f2725c57304de184216dc14105b5392672481c3037a07247904e499c9206ec0e28ed29c933b347654e4584e20a82721c5ed2be136262638d889c83124c0764e3f80c647d271ec4a310b9066621880b9033248f271dc1d906465a6a71cc2ab016643349064a1f81523cc2507c09b08f528365068a0f143d38de2b8857317e938d634793249c67153478c4e3189ba13645a74e2f8a92151c7c4417582ea016a716c48b097536468198e831f7914f60b5853d1b221a1c2aa850e9c570b1cb434bf797ee131c5f5453d8a7a0314714c1d3041d14f6062803f02d614f40738e290a1e1a1c3084e299b221a242aa81d30a8254ec1b34d91807e031429e80e70c2135de6bb84db1b2137ce1b394d92a09371e2528fb49b6f035c0cd92869a7300b4058814300952a2603282a922b9265e24f8b0f1a72133c4cb4757950a2a2426c8a808eab1d5c3aa4db3951a47bcae84daf8bd636026d4c2712b85369670b8dd30939368e25084a31e09368634286890b71367e0a9820c9b3b46ac9f54c81961232026cdc0c500b53666aca8a729b2f1784a324d958626058a6c9c13f1b65363ea5a8aa89b0b190c97c4d81aaae4fca6b9d6df0e1135962c3923e941b283c5064a19816e0b74b2081f8941f286451b8357141d358e0548e9e9abf0f440274d5b8906421a6a5c0ed1b853526055806e9a8b02c447b41e38392078a69fd4892a9928661a68349143134f683493b09a47348c7b286531f15348e32b86511ecd34868078ff10caa4052511c343144532ee092946299430fa42c442b3856e0acc7d54919938e260c0f68918992f122c9a892f30971325612d8255059a570a612c6850979308e6118c2499271a14345974099170394b9d4c5b8d2e1a4462d4c75867629d261fcc9b06762efa318c5230c612fd60818028913306ec44c436b8b9a0daa2e4c1bb0b912ece21f91468e5b02e43964ba781725ada5b9c1bd1c992dc603294c6961b02cc0294aef83aa4aea573c43723fd2a3621c93c294b30f8cb734a55819e4a9229ec03f0a79293614c90fa9497033c02449ed8ade58da4f5c0b32ca12766054962093a70534b0749ab8056592a4d2c15125b1268e35295ee931b04ecaec498b832a5732021c0432ba525be0d683ec87f3069c1fc495983ae44424a7c03f21f91b4e10f86d284e70bf4139493d81aa48b248fc43f16e524561c48b0c91f31a848d848ed8292452a2b3c567298523762ea949291570f9c23a48a1890643cca2d4807817e201a44cc0ab1be521760e1963c90930a2cb1f4845870610ac1d4484383b24e02420c509083520ee164860b263920d60828dc290570b2c12c4811870244f2401c61705491fb63509421287e51943f0c2cd1d811f3e03980d08f9749141fd47bf8d461ede18886b48f631714a08855d0f621fea3d7c20303611ea6b0f929509391e2e9d086aa8edb0f0c83944b787861a9424184b68ecb179c85747578eae366c3158d9e8eaf18743108d988eab36746d1861b1b410ef66d48e02848f02a4015804b0dae1bfc3ae8061006e072c21f8847094e451400b811f048e0ef23a9c217052202b401991e28ea31a9425e47438d465964346474181ca0c0239ec3a104cd1ae630e86b90cf91cee30a860f0e5f0b24325472ba7ce1962394c62105051c9e4d1923a8dd7019489745a78b4e392472546d19b0e043a365c0cb04211b1e25e80db2569165631092c70f6e))) (q (ReplayFast.packedGroup 6 0x2eda8cad33f1baa593497995e102cd45f657284cd15b545d6555833b14e545ce54a916b8b8e5ab28b4d1690b8e54bc273892ca2d324ac2738ae4957b54bc2668abc995313645674b318b8e54bc26c8ad08b7f16fc6548339068a2cc256ec25b27a60a7a55ec5c715b924ee245893a91bb237455e88dd1575459ea418166a23b016c0b34f7d81361502794c4850d193c36235834a9dab11bc0524e978c7a15ac453877486970d2c56584cd1599399e73394e89c8348ac03b940e9a7f06dc3ba4a7bab0629ea69bd051093a0e645fa456d8ade15b2696c53b0a82076c2894d298d0e20d641a849c8adb1a1c2b68d1797ea1272654c33f0b7d328e19f833b13a93276b5485d519371374567494989c213744a44c4d89d234b24a6c94d129613545ed494d898e13844a64c4ba57e059a624c1e101492f161ca958897470b0c05249c7974635fc26a89c69747139c26689b696f3041c0db4b4d872a2fd254dc17f1c812a5654a8333155122e619d8aa8912333cc9a68cf88f1730ac19d8b788a07123489744ff8a323b545a6435d81ba042a12ed0371786312c45c8bc315361e2c34b8859230209743f48793178a329c448888d193a2e8c1a08b3719460d1c1ae835b0a0613fc6524503868246043f786d50c3a53347be8f0c89ff09c47f4832d06520ff40b5868b09fe140c878851519363b3caf648b997862a6c3c588591892097468b85d11a6e131c9cb8d2884bb060434b91810fd21f0c6268ca717460d0459b8ca3068e22e419683fd04ba09c498a8ca4994746043f3906906d24b1c9a68619194656f46524c4d8fce41a43f487c303023ddc28a932f1e223ca412e83fd262a20a463a4c499892312e69f833b195131268c087e9178a327464c8ba308fe0c0a5e2ce9723021f9c83494690c320d4434b8823269a0cec5e2950e988f04dc88e4bc5978a2ca6ade8a7494230cfc508478b988a31346258859189e1a44615833d1652311caaf878a988f1864310861d188e56f46245165897e12e41e29346990301e40d94c6bac225102584c643014914be5848c2b161214bc6354b0999020d245848c4ea2b3120c8975157a0a212728a8ce0327b639c284ec09d21393e367c681b497932f244a484d5177d343e26a8d0e9f3b3e741d4514fa9da2f028a6c26f0c29452e14f82a3228f03041785143a5a642e289ececf29a53bb60ec94e2905320a47764ecb90523b2a77cc8291df144ce41492b09ad320a46b44d4b9052352a690c8291a4138de4148e369d9b20a476650fd905243f25fac82917e936be4148dae9be720a46f94d819052360241ac829106924fe414893e908720a4421460d90521832898c8292755166e414859a9b8720a46e1512f90525502187c829061d3d564148f54823b20a408e40e79052039a894c8292d21448e414968ea23f20a4993511990524eba88bc82929e94446414944a96cf20a45b3510d9052548a100c82904012ede4148bb6a1ff20a4a0250eb905251c286fc82929b1437641494dea1a720a4a5e50cd90524cb2864c829291942c6414948ea14320a4a0b4dcf9052373a848c82927e51ece41487b2a10320a48f6507390524eb2837c829270140064149000a0db20a48a8506590524c2a831c82926454186414929aa0b720a494e50539052484a052c829014941464149062a09f20a4832504386762f0281dcfaf114d40de4fb8a2194420d0c5d149f786760cfc4fb50098cf615e207dc70f0df603ea802c0790545313662585d1189932a665385d119512af62e38abca0070ffc9fd4495804612527f7c8292bf6062420783250c193fa613894af02413f964148181260e1044a6f48b99172553a014c8291a9657a40144fcb9f5e1a327e3c2ff02113ebe414921c9f4b20a4788932f04da352a7c6d571036d073e0e781a704113e2e4148e4504e204843098689140604727c2c82900f23c5417282e726b24ac40da4f8181964a3a096c0db02591bbe377812c943f0ae450f4f7da21e19626d3cdd91c16152c70445a79b4e05042d34f6788660ed2793c4f508253c8627a81729e37410c7e3859120753c2630d8a749c6738cc7844f1580f20a92042c08500993c4e0e081f49e0b58547824f0d8ba21a5c3c54f0b820e058277ac55d0b8a15e2776c68b1a9609e41974eeb84e24cd4196868903c247644534edd890a419a76dc68d064e58d276cc6890d0a1a2c2de8d131b55324e1638c929d9b532c9d74ecbab1a126c87e4ec38ad208742c44b63aa7a2d8c2638b5c8fab107c3ea4d47a96e29ba6a0ce79033e3dca582cb052a92351c5794b05960a35045614ebd9f1a153482949ef966a3dec4f74eaf8136491a754d33702eb51941d5403f843a00fc0ba4e9f994e3a5e19d8bc688bb5a74009845c9cb301840338e589d2b14146134db78c1e36da747d733023506662a581989d0b3dc473b81971e75356622083ba98b718746ac46958d2a316a170c431083e11548c4806e858b0b84162491f80c6247a719c4a3094a40da581c61b160537960c98f9692cb14542a489649b6f49941504d698d1a352e24984910051348e0188db69a431a1c6a5403f807e583252dc113037a595c0e58f26807f00fc7484a23898e2fca3f0ccc706762f9a1a5c4c709b22b6201fc21d047e0fac10e83f7007e4504166858507424fcc2db834b00aa08743f081010476) (q (ReplayFast.packedGroup 6 0x10cc80583c30695083e86f868f10821c1a0bbd52100ee083c0bb8a650da636bc0128b5f0d862b341728ad6959b54842e186d30d861aa403b8daf062619cc32680a30a7e2b341a58101024a12fc1f5816494cb05dc83b48f186a2297a0bbc6a92a42170c10780770da623c46d79557277a00945af841502ee0b948368253230e0bb4ad187578d860b120bbd3bd0da654846d785c32aae1aa403b86c30ce619048a082ed0a7629941b3875700e60294162817702465662532c025221a28c45324c39ac2245041138a02980358448a08b31843a0a7a478c6d30d8623c200fca0302f20a5c00f9001036516ae2e186732a4241b4172858b050a193cb089141044e009c10a8a03082a295c1b3900f201a40547ee84370b552b5e3548acd18a60d2a107d521041e1b4c03b8daf004a2d7c23586a9159a0d2c629848f024a028c6004a65804a22cc0be82ff1be60cbc0e982990365083e369846b166219c4369846f2a42083c32080a508d6170c5328ad706961a941e18b470ade53fa5a3d64710292b5e2e184c11e192996369846f2a42083c32080a508d6170c14f9611069629940938d74948738e470144c1878646dc260420f88d6170c1a583c3148501dea9086d30b86083c04e809b08de0b9c339836d15ae01dc15282a1085e087cb2383932252106a56bc20f013a5484369846f0b860b9c339864d0d8623c4aab914105da0d2a478c5c306961a941e188f09167009488b90dd04d2060c052420f8d86083c02088b314491d5e2b187570c8236dc64e4757ab0e0a8200fc5c3003e3684195401fac22007c1294707a9165412107c6c3159a1b4ca908d6f1b5e04942e1904f0d521c1c17f8757041e541406e8d948eaf0bfc092848f0146060ca45864d210e42cc3398e1b0b051c1e2e186d32a4235bc6d7904f0d520c4c09281352aae095c0698577093e193c1e883670eae083c6ca8167249e392453e8ef702361c1c1f589cd0f42176253eca7d15ad1d5e369952106ce1aa41898d6f1b5e049409a85c32aae413c12b80d3093e0f4405181b90c9a2b5c67690151dee3ecc2c787572016110474747578d521b4ca9083130b8635bc6d7904f06ce028c3268ad719da561c01283a100fa105415086710eae07540ed89e19ed23cd47388d6b032e27823fecb4718711d5ea9085c30da60d9c35483131b5e049409a955704ae0a141e883eb0eae2b5c77d87fd19da39c420f9150a09f555c17683a12c22094c9ad4d6faa421b4c6b790770b860f0c8e786c323da130676c86a52916280c136904f09820774767832aa3db0834354831714ae0d9c4818f689adf548436986a9062635bc83bc6c3166135be1e191cf1ade049c24784bf03aa043c83b51cf8b8641b40528641148546de1e18d6f0d1646da521ca430b7615bcb088814a36f049ca4584be9953171c4d94c53820208040928d9492c325842708c52980314fc84347578d521d5a496c4e112592bb66008be295af2bb426c8ad696632cc4654952f15c946be8798ecd8d4a0f0c24186c7266d366eaae833d1309366624692b49b1f07840ee84be9aeb0f0c3529215256a1a1c8278d750b7935be35283c3241132762dd83e70ce5295e53e8a56961f53fc8274a658b860d2c4eec6a50786518c2de42ed8d4a0bb2478ced924220eb246ec341068a2752369c6d311e2237453286d313b9299636988f114ca237635482670da62372532c6d31b321b4c2e791ba93bb36641a189dc8da732745878d6f0da6170caab91e28da71b4c5328d8e9adf1b4c81b4b3f817e0a82587c6d3167d218e2b186a509060e7476646d3a39e1b0c8d78c9d0b8635bcaab839d0da6218c8f68b0f0d520c4cac4905117ea47fca82935f1b35398e88b82a105ca0db2369d1af1ade1aa42e183132aae32741ce958920a20e949de82670da6398c8db90b70d520c4c33386650542502452751b7993a1aa413385630b860e741d293bd0da646dc2e19200a36f0a6c8db520185420fc497a4e6386ce0e749de85630d4a3b2c34680e51b360174481820d1ed2398c0434a4f949e38241ee9018a3f32fd499b4d6f8baa35ba8d7d1f90d5246ba8ffc1832d4947eeabb8a5ea3f3175458c46bb8d221aea64ecc9d239d47de1a8934ca3eb14542229510993b32743548267295147c6a0d8a62a3db158c35291eca35f099c3ba4a39a35e28e28f7cd4b030a144a8f6d211223135beb588d8e993b1aa48f68c9d04ba175c26e8d6ea3db1aa42ea825d193b1b0c64e51eb9b8616e28f4c0db2de5478e1ce8bb6a3bf01dc21751cfa9c20cec8e751c9a392472a8edc3810f2d473e55785d71539472619d91c89537040454d4ad39a961432568cad10b962b4a565d1cf1596135449251cf898e13844934a77aaea29da8e5ca730b9629da8e3c027238d472655785cb1555471e01290909583027423c48f1a38e1aa44788ac0a38f175c2e78afa850f096c14351c5954e470e19d8a6e959b470c56684e71249470e26c9542a37b2ea41998b969a3f01f406094b884ab095468f93fe997f0fac01f943e9167136419f88b28083010466684c7197d28feac68164916722cc51f51bb868627928dbd2370ce53cfe3448f3ea19b0e6c8664f3f9e7e16228d8c5171b19366e0b28d9b02c511a623480a4a35f0d0c5e049a7a35e357426a89a6a35f138426389b4a35b2d3499f519f872a) (ReplayFast.packedGroup 6 0x25c47668395067619f486f8c0f0c0230224b8c697003e0cec4f48bee928f139c34b86ab0fd21eb419d867d17fd01de03b894500ee251c17b8697003e1aa44b8897512ce261426c897b272e25e44c3847f230211243f4897f0fc6157c260897c92e301dc34b801f153a1b0c4c186ab0fde1b5452983a512e6261c30e93ef074625c254ec97b09c625c41d18a5393d225f203bc4e1153a294c54e84e709d21a5c00f807716161b0c35586970fce41a41d18ca70a5e4d346554077953a1a5c00f8c9f0d861aac4f487e720d201dc67a4c9f953a139ca3e4b0b8746327a54ec4e1154213a426a8697003e2a741d186ab13d2333c6788cf8930331d44c0495b84da445a4a1c95b0676250a516cb0b145a2dda484d36f16ed241648289089b43158ca5541e983d207c2499c9330682251a6cdd3590bc33c547c09004898317842604d998546521c152490586762412484c9090686251a6c4c3a304cd361685091a690df0cfc4374905867e2412678c7e720d21fa43e191af072a33c46bad0df0c0132f619f833b13e12ee65dc8c4096af114c5ab4cad995a0ffc65e4a3394660d0c5da4d6f952e2ec26b5d371175d34a603980a49a3f2ea41a18a2699db4144136943483e328cc0f88a469227244ca48928119c90976354825c998302ec6c248498152212208bc435022d2c9e05c8b26918f02e4463460981621822176c5e105d907fe29b81fe993b0b0484a4aef819a2bba5afc02516bd32660318e5899270c84649475385561d4a63bc03722891026059840898a71104b38479d838e1e7249ec02d127930e62ef87ec927f122c49f4c23805e466a0d7c2ff035d269e05b96fc808b070402241178382045a264c9a709912d7615c8f30964f10cc94b48c78382594a41bc8c7106d24563518914945b0d045934913945a244c0f88a44918f231c71884e316b9300649a833d12cf259c27084dd12e1259e4ba84e91931241e4b3833f0666241a4b3c9090672259a4d4c4e913512fee35283c309064ad2557c68d2422126c1d349a989a225da448c4dd09d226a2369c025078a36621a5c4c7198901de6118890803f2abc00f86d30b861aa403b9521074652a48e484c11b0204041a58bd384062af2496c33b154501de557801f0da6170ca9091c90746130449687e1098e01da496c92d155d2f163548d9a973f43c4694868307d616f25a6d535186d2d1e5f7833b199d2b5ea368be095a30e7ca678bd327ca2fea557c01f0d524d5c19d8aaf0d52007c9ab85d111712b365668c7717692b361998b9e9597339419d8bfe935f333c2638cc0925b172c00f86d30b862b2c4d7892d15a12af66ca935f0361299690c8a7485e70a6c1794a59882a4b8a4f2c9e70b962792521c48b0a66527a4b0cd891ac213844db495d92c21364273895c942f2e0c26c8b7c935f53eca5f82ec8feb13643fa491797e613544aa490b8d524d5a03bc07719a91a3e601864189b22f9a30bc33f142d16ae8dd943a89830f0caab856329f20bb2173c16901b6059a0bbcef70282380a04fc5d1278901de19d8bf2803f1b4c03b82e70746007ca90917307461b0c0bb9337072a2edc86f826d2a76280c197809f1cc50b9e03b86d3073e01dc36983a32506007ca9080770da61b0c26082e702ee01f48b485ab047e0a5401382fd1406398a2d5c07d09060a8c136820e8983007ca9080770b86130436989af1a3e0a92260c68f2505118619d8aaa82ef2af48be401faa42118403b86d30746162c3548313003e19040bb8a5706ce13020bbc01f00ee548436983a30b56199c11f817721c6060e0ec91d882ef185c11f829926e5007e2d581772a42118435483130da6007c52b8367030516ae03b81772a42118435483130da60e8c2c5890b14ae0d9c2d586410983199c26045abaa42170c23086d300ee05dc48583670d520c4c52b8f99201e162c80a85ab0b763ecca1991370dae0fac52c8e028b57548423081770d520c4cb0890050b55242e00f86671215007e2e1867305ca243c48b85bb20da0f0400f491798725844a5891408983403c142864f1fe230045a380bb1f66085415590ca8307403c2e183d10ce6526480a82e505ce461c8828437014a39c47d981b9015e5d0c1f58e0282ef4a0c48b866700ee1b4c1cf84610b86548403b891705ca243c17386c30d520c4c36985ab20da16ec2608a03291628d414b826d1c6a2f1482888b30306083c80092bf02ee44d411e4917aa4201dc36983a3122e0e7c4d7d0d1178a185c013826d00fa28c488b4917aa4211842e1867300ee1b4c1d182a5053e09b41cf85c300fa2f14828802505fe4b4c1078e40921f1a2c34294231b411186369952100ee170c23091af074619c4332891718025844128881488c319c403b86d307461184237890f00fa185a487c90f2a420d9c3698a570d520c4c230846f0b16193c1e88ff1050a4d6c15296111bd2290c7d9490f8da601dca9083a30b861a3c8d78665121e08fc10e8917ac4a16ea487c67112170a7c136919e8d1f548436980770ce211bc23083a326b609b411f92370549083e5a6849c82ef26bc74290231216243c1ff891680ef05dc36983a10d1e45cc369952100ee05dc2308393041e469a347c1770da601dca9084610726469c03c841d041e0d9c52b8193050a193c1e886a90626403c73886c3015e01c4374878108ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180600f876d0ac201dc00f86010d2e1aac4f48cf50c0a33e2300c077060a007c34b860113d213646724601a1e62a822b0c6c30ac211241d286a90e7a18023f1c3431451158636187e3003e01dc18285610c03180426c8a248fc7007c03b8305089215841cf86c30c02138c81b45618d2e43cc36189ae889311243ba80770ac211243f18697003e2c8c58f86050d55112634b8449003e1aac3f390690fc61fac19d8a072a16282a3f5c077060a158422487e321e625444ba8697003e1aac3f39069067626049cb87eb0d2e007c35587e720d21fa43e189e328d2542c53284c128ad278e60c8bfd07fe4fdc26e8c1509822f2a4c0d11b2a162b324bac697003e1aac3f39069067625ce3f0950b17d5254600f84490fc619f619d867c8fd72f64a858bd48cfb1a5c35587e720d21fa43d6867d0fd6542c605494d8d2e25323f5c6970d561fa43d6867d2a3d1f8e3618560889311248f845ff89ba40da224c5610bfe0c1434b8077003e1aa43f1844904ce1aac00f87eb0c0a332c40cc4dd19551fae663867f89ba329a302c7e720d21fbc36a860489ef4b8c299848b0fd628d4a2644498d2e1b0c26086ab0fd21f9c33f87c320d22e9465c8cb519661fac9fb94fd05ee32bc27b84488cff1b0c3f487ef0fce1f0c36a90690fd620644a8867f0c0b187430294fc8cff2ed466f867f19f925466718d0b2a0e34023f5d39725c62b34a8b8d6e8fc7158403b801f0d2e1b0c4f48cf919ea1aac30e87ef0fd61b54302c515289d17fe2b0830500ee43cc34b801f13f2282c5a18d6b074640dc3618a33273e25ca2b0d5210ac2007c2ff833f067618ac27184d913ee28945a183a3140117fe2b0860109c6136481b8a2513020e8c6b545618d2e01dc18290f3003e25d435587e90f861e4c354833b06662fa44fe89e312a2130457685610bfe13645cc8bf908fe0ffc9ee87e326ce18122ffcbdd07fe17fc5f549fd979a13645e849e38d2e1aac3f487ad13c6136433e8aca93c71a5c4f48ad692eb01dc18290f30d52332434b801f13c61aac4a884c10fce206426c8bad12ea339a40cc7e90f8643cc65688191985278e34b89af93d2319233fc56108fe19fa4bcca310cda4d6a4bac5610cfe11fc66d495196be36bc36248198bfe332a3fac7f509ba13445ed47f5977e131c5de430592f2206418280770fea26bc3fa8697003e1aac3f3906912ea131c361895117e526be4ab83a3067e40dc26889fc8feb1fd44d783a3229d26be27184d117d9265605a804c930f502497582a493072edc2fb955690330c1400f881906762d0c5f784c717c125d63fa86c317ce2546a858bf68feb1fd45ed84cd17bd20661828077103225d44a84981803e2d0a4bac6a912fd206640c8697003e1aac3f390690fd21e4c4f4897506762d1c5688aca92ff041c5e9497d820e1d2c5fa497986760c124bac9751af2138c692497589a234c48bd8d4290330cec19f862b099a27f2182c305103228942638d1e92870d0c531481992862064182801f074640dc1d286970d561fbc36a89f9141628cc4b9c61d27dd250e361894290330c1440c4943860a250c1a193612551250e5d684cd17511d2e17e826d065e280c20047498a12076c2a1461784064d643a590f0860b185c03b8697003e1aac3f487e70e921f0c834894312ae25cca7982030d522af407784c717520cd41828c6f0462365c1cb8cd91aea33424b9caa112af080c08383a303624d7ca6b94da9287185c03b801f0d2e1aac3f487ad0f26250c34b86ab0fd21eb433e89ae9287080c8788107267e11f40db81b102d619f466e907109fa32c428a842d2a21185e020869700ee007c82e9425299e1eb43c9867d073e0e8c6588ce5199e4f9466e407780ee260403b84e117ca185c274807714ea0cec03b8ca51d9a0e8c67d85ef19e5185e26a807718ea334a03bc61700ee250a30bc07709c2255c30b8c2f067e284a30bc95709d201dc30b8973074628424b9c3a31855185e4ab84e709d2135403b801f12e625d430b8c451ca6313a30bcecd0d2627a430b497589aa0cfc50a4973986230ac61a8c37073e3b341ca8c2d177229648018c3292af138427484d500ee007c4ab897300ee54724b9c07709d225cc1d1878a92e7007c03b84d509d213844ab897186762d347298b8e92af30c46158c2f235e1a4c1d189e9186d01de03b952092a70d045d4494b91222652482c99b09a2262203bc94b00ee24124a5c07709c228942748077129625441d1903692a31a5c00f894d8d561fa43d6867d13c5252e274807712960e8c510494b80ee206600f876d8d2e27a46b5462b867e27fa300c819145501de34b801f00ee1aac3f390690c0225444b8894d129625244ab83511eee51a49a685150c3218ac4aa89530d4a17943b64971867601da4a8c697003e1aac3f390690d520cec4a389511b1225548fb8956928f007c4f44601803e01dc300894709c21a5c35587e720d20cec5f58351269a1b0c5f3494789ce138419d8bde8c0313a434b801f00ee1aac3f390690c02251c1d18858928f251c27486c3074625c4431833b17964eeca34497189d21aa419d8bc8928f139c27483a32085180627484d50d2e007c03b86ab0fd21eb44a3860110b21b0c4b88ecd067619f460793bb27b22e6a300c01f00ee251c27484d50d2e1aac3f390690fd21f0c3d686c304ba) (q (ReplayFast.packedGroup 6 0x4a84a538077175630845bb4c3380ee1a7c3ba89e72505301e13889ce965f09e488b4a378d221a5c51b8b9288d311a48ef4a3786822cba517c6192b79279e20781211fd21a1c7f7464384e256f432189ce92874d4c69e87aa8d3f1a7c19d94a70d3f250c51b8be104621a7c00f8c068d3f2f84118869f186617444f38a2f0eea0cc49414c3397c208c4603d18118761fa25ffc0a3058e2e0a522ca4506862ffa4a4cc0709b22faa49bc949126d307e0938c1e8cd315cc3344b7f8bca2dfa13bc57104ed10362b8840c93df0d9c4f74c3181724b92617c3f7197d30b6209812098571a5c62b4c21ab52514c1a386192b652cb61578b2c983f14e425f40d188da015406847f5aab20d043fa4c1d85e2301472744c18406130260ad0f30ee92b4e8508ad293070e744c142e1815e0b824ddd3ef2a361864adc44c1898206da4ccc9bb09aa13444cc49bb989a26ea5b1c041067a2d8a607c3f70b1105a608781689813077c6ea4905920a13a46874bfd872e44325fcc279176d2f5603b95212af22f525fbd39300510e1e0c08ad121ba20a41c38df297df1aa43624a3d889a28f25eac6a900ee1dd45f08bf717de0e841d29321267a2f543624bf780ee4c843548be1073615943ba8bef081e514408c826f2b12352c28980e91ad2165c3534bef80ee1dd42b29283076709c41d94bedad0a358a50cc2ad06ea28625f2d40925d60a725f0c0770eea5a2c9414bdf8d4a44625eec16902ca07440994a3389b228ca5ecc59f21ae4cca5eac65f0cda4ccc9a182a492970b041784891929622442708d1c97a718f46b892ff2c22435c2dd4bd1a7d6142c8d34bcd84de0eca56acaeb1262136c56a4bcba23e35a25e4d1d507f52efe91590db05412ef6833944509752ee66f4880702c115d685d857492d3139c4b4496b89c225aa5d6d6112cd124a63448d20924f24a427384cd124d24a656c84d512512e6e1678b80971f1a043418e2b170128ee229844f14752e2630886130ae2104a5c1c30f0c212e068bc88690a1d09fe7d7827f2b110d261a48c211dbd2dfe31e856b29e12dee7d78f28969b4c744e74b47968e052409f8dc8968f376c0a08ed2939f0ca4501836c92c325844e74b4398b6355258ec1471c052c3e0c2850e9017202c97e4b0b9a96143a576cf73027e3c0256bc53300512b460c084910822144a565c1d32c0d2b262c7858d1f810a062b8828108192af614588ce86933244677834918c10ee664683b906ae307c637427784ee103254ec3890e752996b44829e94b314cc64b4a53991256441a683511839254630a89510c1d293e1878908881b103430a4a3389c2272a515c5410a1d28a66bb89d087170e2c25e4a21a49a0f2250bc40d251128563aa903294273bf480783071f7128462398604940f0f1476c4a059d9e06ca500c4f91c3d27fe2b58503a706140cac449fda8521cea4fcc56b295527de01283aa93d327a42268453159127a6574844f1589278e49884e3125126ce12e8ac2935f058ca1749818c7a4bfc6358d7092e325c46f6497f82823b924bac839239a02a473a497392e6163c2c8901e92e73ed42c68fbe92e33ed41eb8fb892af192c3084951859209ea4a6d08f12133ebc3084819815202c472f47eb8156449a146cf8f1cca0a347d547c3a0223bfc1838fba8f1700940854295852a534200cc02d005600623c1c0b103f11db63438683161d181652786048d271874395467f9bd63a6233ec3a508e5185e253901e8c0b383481583d72039158680f8fbf0b2240ca27bc4f71a4e346c2618d3489ef13dc96684c51af913de93f8d66898301fc9a28c050ab1126627484d113650ffe083861686970e0c289430582fe562203bc30517120c1451683050932181403b830506960e841ff434b860a181433e8077069613041ffc78b09ba15821a5c3050cfe0d2c33e801f0d261aac3f487c309ee0ffc19d8b8b16f62e1ca838b8087ff0ffc61e44f7a5c64e5c27b83fd159a0cec8a4467f8d860d2a1ffcc2d07fe30ca33ec077060a19f419d8b7f098e2df233ecc2f098e30c233dd0f312ad181600f83050c0918ae19d8b8e8c0b2d344b88e5318811586a8e8c2e80ef01dc182834b09321aa4879897e893332f4484434b860a0d2c65e834b060a126419d8a1689330d2c03b90f3060a0cec5bf84cd17050d2e182807716ee4dbc61a84d9185e43cc2668c30860b0d2c1828b1c88931eb43c185790cf612621a5c34b060a28121a5c34b060a31d21a5c3050ac20d2c03b8d0721e633142248d030d2e007c30286ab0fde1f9c36a906909ba32942608cfb298247d4a084605860a01dc1a590f3198a33cc1828697003e29d435585ff8fd20c0e3d690090605158618280770ac20d2e1828cd3099a33a403b86a912fe0d2a224c6c3060a01dc2248561a1e651e46624449860a334c3618305099a33a2182c561089217fc1d283050d2e007c355833b0fce41a41d0897328ae542ca3545ff860a158400f867c860b1aa422483050e7a17fc2b04601a81237b22ffc5ff0d8618022ffc3a514490c1600f8077060a15842ff894c8c03136431545ff8d2e0cec4f486c321e6318a2b0c4490c020e942b083a10bfe28922b0c077089218042b0801f0eda0e9434b86ab0fd61a5c355867f0c0a0e8440c467f874219fa3f5ccc70c0a332a3b6c4490c021aa41d283a11991) (ReplayFast.packedGroup 6 0xd4a4d1cf29233e21641908fe492bf179400f863d0d8635c434186850d4a257c08289a303de09fc1378e669347179400f85c304ee2f4a4afc6830939179603b92ff0aee257c2f2827724da42c24afc56b0c7a4bfc6b886a9171a42c4011822b044a09e48ac95eb0b760d9c36186830452435c87884e7099a268c18a966712bd2e364c08225073e510250fcfb31c06402c7388a1f20292d7625490c092c74cd4344812092c336a4138840d222e437c1678c069247041c10181b691f330a419a8b8c903325744b147bd895612cc85d47bbac0a1d5e25784a9217517662cf83cc8b6b02b4544457fa1e21a0c35a43d582ce08f449142b9a64217ec2bb8f752b864ccc15c83d51ed50ae699983832b863dd42b285771ee60ae42bf961125e915fe999838326423dccae1821f2b123dd42b294f107460f9c1f58f6f1bb242bc17386510afe19cc4b042b98bf6096c92690851eae0f447b782b90b1e194421b86350bb21eec3e6457fa6660e0c99095c3043e3dd402385651ee64ea486f857f1ed644147ab85b5248a4934842911907a23dbc25784b5016a10dc7b88ed103965d0a2dad33307064c847b995c3043e56247ba85652882140c47c83a307ce3dbc17386510eae25822bfd3332b863dd499085fb0aee0f562208f730b6a376401f8f570afe3d8494587cd2d920f441ea8f6f0192109cb7787b98d8611d22dac58d07ba16d42ec86530ca23d847b79105168a3d5c40c8b5c8b6b163422087b90f7a1d7437083b7001216d47ab803f220a3764ae08f60988b0c8c9bc4c3d8dfe1d74253843f1cc2211a24ac495217530eeb7892f10c95309e0518c26986b3a3461a813b028a371261ace8d1b2636d2619cda31c65243648689b0984f026c1784c138a9226c256fca5115460b6456f45a78b4e2cd2604c6cb0146424a600d51906552fbe1c88412979b027423a4b598886110480d4b579d723aaa226cb57089a113c5b64b5796ae2d625e2cfb5087e3eea375c03b0dd5246e497891b05b224825d5c26d29a91bae10d82b10dd52cfe1518f8105492adeaab958894832cfc9ad4a37873e46b42428895a17622522cac6990b2928ae2b2895694171594a284287843a0a1a233c39f299e119a502c39f09a127e626184d7156d0ade2e293530c423e443da87ab0f5a0adc83487d92822196432d851f221d268e87b8c090fe918ee31d8ef493030e645db493599fe0cec60949279a120cec60b4895a7ae2992448cc871f4d1fd62428a2a8fc72c242dc466da77629d2334c0e7121116ae1378bf68b4b09b49b944d1820e533c87883950d0e12248288a0b17991306051864c897341441074467820e43cc260445f82fe0404a37427780ee027c13b952100f2117c72282e50cce301c34488a688bf027ca9082770aee117c3388b9288bf548413b809f00ee15dc5c986c30cce392c336906d148201e46c2823f2b463e1406f80db08be45ac4ff892688bf1aa418983672cce47ea140c56b130109de03b809f0aee2fbc13b80790502155c9ac81b301ba3ebc6ce8b9285032c5c8d3840f0502434411f8faf04de392c110845f27ea46ac60e89f9211d117e03c956920c646ac5d54281a34e103c03c82032a22434411f81b31c9608840ed81911ec64c7a13bcbef013e1aa413b828108be119c268810721e643c4244805b06262f72140c57704ee027c5f78281073e12e2140c6a921e60e7ca6790f12a22301412e86830d16016c18985a50cfd09de1758bef0d5215dc13b83190502117c12e85f9126a552444884dd2a1a3fe2140c09f17de0a0410281fd04ee300403b86a90aee2f14619856b161216aa140cbef0ab2027c03b827718020e4c5e28c570a6e15ac3528c3b085630f213bcbef04ee117caa485770d5217e404f82eb0626090c7fc8f9f04063dcc233845f026a064c2a8805b205e3834ae5916d25a109de03b86a90aee19a41408895081a0e4c13b864b2c2217e44d187f48cd3027c03b8bef2a22080c2bb82431cce309c3f190df291656241b682cb0cd124e603c8d0d26b113462bb8bef08be097426884e9013e155c2a889391ab648c450244b98aee097427484d10baa0e645f78077013e28dc35587e90f5a24e499b8483186a44942aa84b8986b0e642ac8bb7186a008c29b8c4f085606cc0c88c4521be27e249cd55b127130ce03b8bef013e07f41c98e6721be30cca824c5797de2f1429b8077013e31147334c4fa8fe30ea626c26f200930ce1c9817d1865311686f8c3302fa541261ed5f3036d30ee217860f0c2a01d477c4c3782fa0cba61ac40f0a6a10bc03a80a514121a1c7d7817f2bf530ce7d78b2f24be1f8a58bc0790bc2401478a9359036609ac13793eb01ba0bc4a0c842e94672c5c26c8b38935b28cc4d64c2782fa308608081b0975b52140c84a9d87822a725d5d3f51e2a09bc11f4b93a7ea3c5410f823e965f225430882792b11282e6168f8d053225ae613861492d325a44b58c848fc72cbc88645c19d9e04ac17f832a8b572eb42e04363a072164c7e2409f86c6027c94180771d2e0d8c2e385aa86c71a7c03b87e32506282c3ba93c504e210345c98363068e2eaa5c9c7750c321884ade85aa8fc71dd43618c3317260cec3ba86c318661a7c5c99283255201dc610834714161fdc28c87e2984309c42068baba1be4c7a5c9cb930d561f9c83492831416))) (q (ReplayFast.packedGroup 6 0xac03080cd1eae029c2218fb508820f6c6fb86d70db21b7c3ae87c70dc61d140e081bb037a3eec7958ee512323e3c896829103ce0b7248cc0e31232127c25984ab076a0dec87e49198192033404d8e8091f304b4752473d84263a92221d62507ce0e041e39085019e3eb41578619019237b40618e65005601840668f570292110c96e8ee50e7a10f47db842720fa575c299856b08e616e42ee83a88e7b06f40538c76888703246f680cd1eae052424f80cf1f5a0abc01b80c31cca0184053809b1f76152422181c124c2549c0c9819709ea2ef479546cb9eae37b43318143248e3a922fbc07927fa111435c45e1830209c450e45ab9a964a14ac445a184722f2a20dd1b30b710c162d5829e848f077c2a040f193be29a4078892481db1684899920f01d907a60f48918840b08149ac8c8101ba178410293591902037420d8abb040a4d6464080dd1e2a091c1cd958904da2902123cf15057a0814640935901ba091c55d830503022f44ba04247957608149ac8c8101ba0c1403c86830d0a1b2c39e8f15219a0af435692eb07420e6cac4826d044a2adc0bd8ac7108246642fb912f262201dc0998b53062623e41de90111e0a39c477b8e03048e3eca563d1a720a6143255bcabb0d960814640935901ba1cf41cd958904da3c54520cc2703211cf610293591902037420d46cb840a4d6464080dd0bc3401420dc39b12b90c161cd895d189a5622102d57900f208140fd841b085e0e6c36581b50bc208e44ae817d060917867c285e08d9708141cd8101156e1b2c2f4873c8d9708141cd8101158d106e36586bf08351b2e39e841b840a080c1d0943c840b106c1028027004a155c6c242058836155c03c842f083608140fe8f430aaa4e4c7d2895d25d9106e55d86c515761b2c1cd841a8d97469c0668a4088372aec56386cb08352b1e4ae85e08d9701e40bf8493272606d4a2e81d501be1a8c365868d0b0a3c5255dc6bf0e790c165d6839b060929068d383a108f528a68d5935a943b3bac7884a1784d20a82503d6f1211e4d6a4f1d31f04e21a244ab492ba1d6469a144d6af15ca2b6c26784c3099624ac5678abb13c6533c268828893c72b9456d89e309962aea4f1c39f09862b3a4e8c4272dde49b4b0c941892cf02c49304617a062185c7814937926e0cec4b349ad8a12104a4b6cbaf0b8a2ed24b4cac10f95252e1b385a78b4e2d1a40cc065254d18b631684048f7713d429d474f81ae13e43ce42fb832e39e217cc2f905f6297a281ca070a051cfe0f0906e8c7b1a84a62446f8aca09c44538a17222e437c321925e88bf1594787827107660464b45430b8d3a0c2c3a790f887af120c351849d073a42e436343578ac6177c35087971d820b3485b9420862b28c44a5401987ae0062144caf7158e2bc45798ae529922b8a040c38308260e0c021846f0ce6500c20a85890c7a0a1c021846f0d7e19cc04083a304ce0e0cadb9117250502064b48383008611bc33995b72806162488b84150c7e18f42fd86bf0d86193c1d3828906ae0c5459a804308de19cca018589070656dc20a863d0c7e25a41d3864f0d861afc2fd911705120d5c18a80811b0e428418982151fe23f748078e7105161cfa1abd5790402117c0d990a100fe566c4e087cb0f764d4218aca4126b636bc189805505cd0a2618a8819135a0d5c7f88fdd1f66403c10d82890e7d25a6021846f0ce60e0ca0186c3118a56dc88b896927264a0a4b4c5891cce257611c9588840f081c50e401980320132237c46f0a161b0c462838312ba4cbc894877492bb25749d483830cce39ba4aec38326421052237c95d08de16224aec5652801206640c895d18aa136c62f435786ae25a4639896c935b26b4514446f8cce0e0c20a85650c2243749d440438d86575c4e883e72852278c021949d2bae50a41c1804308de4d7c990856521ba1d045878d688e8308843a0446f93a2575c02186bf13c650a423783a307ea4c845c18e2d058a0c4c0b24b8387061594ac6958921fa043c086821f0a1656645c146a780fe01f411c8bf68087274423795d7264250a44f1868300861a9c587c21f18511a9e1f386c90d0650a4850850f01c612fc3534043843a32548508d71161e010a4e8d5d7264250a44f19341090a37544e8821d219130a633295c293a3575c1c18565264250a49a0848513c637545e683c70d922744353c6bf0d4d2746aeb8565264250a49a0848513c637545e6868522a61a8c13389d10046087c194818a93a3575ca149341090a278c8648dd492db27441ab896c979b1a3485d80e92141278e62b86c308ea032499094290706159461486c30a82315c5e69341267e3b2c3428da127a61b0ca14856518ae4d0499f8c5b07064c8476586bf1852474c2a084b30cca1594308822d17ea0c5411e89e298b7315c9a094290a1219941c193210aca3b2c1e386bf04ce48dc308822d21ba2fd418a852f143d315e61493210aca11bc76a830f17064ffc8ce4b35966a0d145064c4f8162014a614d4290a12075433280a326420e0c2b2861121ba4e9c14c81b325052f4e01e8067087245725c6c0db242243f23a9c2170ea659d257dc6530b1e2bea4d1c4bd097e122c845495f85460a9415e8e1c83e3460c09841e983e207ac0f48cea8bcb0bac613908105450d4e2f285c3003e17542b58d7112be57ac11289a304ee) (q (ReplayFast.packedGroup 6 0x3ee421a8443014e189431486f50ef61e7c22a852d083a1c1627a94288deb110c04d915b0db635645d989d9093e3b9409a814311f11b3e6f6802b1eae01840f38fb90886011436b8df68027018401e81e71f7210d422180a701360abc32a8cc118621dec3bb8f570db61f1c71f80c503963cac6f68ee513b2038c3824003809e3ed401e8fbb0886079c7dc80c1017e3eb47ab80031f6e019c0098fbf055e195461840139f763edc1be80bf1eae07040608fad007a079c7dc84350886029c0098fab0e262a22009cfb7017a37b40f38fb9013a004c2ce8299263a43ec2c3884e8b3b37b4b748f8e8027079c7dc84350886029c36b86e10eba1e048e8845b0b16193cb784003817e3d5c0e080c11f5a00f40f38fb9086a110c05380030dae1b8436d875d0f022a24009845519823eac1bd841d2b6e3efa001c0bf1eae07040608fad007a079c7dc84350886029c001845508b65b74660841d0c9e3ef47df83911f562a24367915b00250e46adb88810b3a0e42367c0bf1eae02f46f68443080f00246fb40138886079c7dc80c11f5a33047df8435014e116c32780bd1bda1f7c2c596f0800702fc7ab80bd1bda00f40f38fb9086a110c053877b0eee456c2038045000638fc00981350cc63cac1da849f21ed101e0608fad017a37b40f38fb9055e0aa47df8fab0c1610ac20a802706f61bcc3ef858b080d013e7dd86cf0dea3edc1c4804f1cca03047d682af05523efc7d5842b2b6d013e7dd81e71f7210d445b86e50dd21b6c3c0804f1f5a032c063873d1bd922de7dd86cf0dea3edc1c488b71bda031c0628fad1eae0abc1548fbf1f5656dc305841d21aa23641098f8f1d4a593410f9588916f079c7dc843512323eb406588b69233110c027877b12071b6c4d548b78dea3edc04881e71f7210d422180a71eae1cf436b86dd0dc21e6c38e878108aa116c20e90d709ea14ac296849f0c5258147df92d30a16572c41dc1971e551cf67ab802b088637da37ac1e71f7210d422185d90ef61de436d86e30dea3eb406080cb018e39947ab8ded005637da37ac44303ce3ee415682af05523ecc7df8fab0dea399420f88d91f1e087c4d58ded018a20ec39e8f5690770e041f589252b111bd622180bd017e37b47ab8b0d1a7204d433191a11d49176622181e71f72029c22a841f1cca03047d682af0bb11b3e0f38fb91f7610d4221800d1cca02f406080bf1f5a1b3c6f68f5703ce3ee422180a70292000e01b877b0eee1b6c02280030099013e22181e71f72029c22d8cc12dba193c7df8fbd0b3e5bc2006c1e71f723eec21a8443014e01840068ee50072072c3e386f50eee1e9422a841d083e3edc86b84f5094614aa006c1e71f723eec21a8443014e02740068f57018a5cc46f68fad0056013c37087810d9f33042ecd6dd1f7e0f2c7de45af826a3b3a236cded0056079c7dc84350886107c8c2400d80c2079c7dc8fbb086a110c04e846d093e16bc3b48045006e00040068ded018e3eb42ec8fb7083e0b84202828505220a2c2fd8f8f263a3eaa2ecc0371bda489c02a81f08b5f110c0f38fb9014e1b5c3bb8455083e3edc91383eb1bda00ac6fa446d9f76070403081e71f7210d422180a708da1f1ca93877709ea115420e841f0b5d11b60f2844303ce00dc6f683eb0ab222da221c1e71f720f441f083d307be37b47da8fbd018e02f4062838107963eb47328f57216e3efc32a854d093e0abc2368fbb0886070486085d9095a00e4772446d83ce3ee41f08ded018e3eb41e98fb507be3ef41e58fbf055e10dc1e88381216e127c0628f570a9a02f473280610caa029c04d92dd1dca00e409f81bd0d9e11b4930841f101b3a94358c4711f6d110e0f38fb907c237b41e98fb50702437c0628f570a9a156422183491f6517660f38fb9086a018405386cf2a4e107420f84f50b5f435c7db446d833e44acad844438136027486f836483e70e0cadb841507523eac2fd858726ca3e3a0f3c0a7018603247328ded0056079c7df844303e60f5402641f383ce3efc0648ded03e60f561f283db1f7a0f2c7da41f383ce3efc0668f5703e607040df8fbb1ec63eca0f9c6dd0e3a1b6437186d70e16110c0648ded019a3d5c0618e65019e3eb4053809d07aa3a940cf880d1fb607cc4248f8f050a0dd47d593a7043e3ecc18e935d243e3caa1eac1e71f7e03240618e65019a3d5c0678fad014e16bc1ea846c88e3064c0cb8f2b01ba1ac2236c6d90dc61b6c6f680372bae41f43058fab151221245e281970a123caa231d3db11b20a141458f8f10763eaa1eac1e71f7e0324066838908c6489c9a38dad078e57c42d4958d15860f542ec84ad08e226cc87e8bd488c70e2436c86e30dae1cc40f38fbf019237b40668f57018639940678fad013611b423195d72b6e17ec7d582a910920a2c0c9819704c6240c795831d05ce062a2d7cfb712323ed41f38fb712323ed40f38fbf0b5e0094492c0df01c2450a48cc6d70eba079c7df80c91bda00dc0618e6500c203347ab80cf1f5a10e4b1189a70b163ecc332925e8b5f1b7438e8443019237b40668f570186399404d85af0a8a22648748f2b0326063497196248b5f079c7df80c9019a16bc2eccf5707aa2ae425885491f7516be1e685d9187e16bc35a8ab9099a2b0a221c0c91bda03340a48f5683cf033c7d682af019237b401b80c31cca) (ReplayFast.packedGroup 6 0x1a14345844303ce3ee44ec86d70e620d3c20e841f1f6e0e0c4d684151e5617ec28387f903363a9406f958921fa08ac7c793651f55141e001809d050a0a441458f8f1f56088486f827a869f110c4ec86d90dc600ac00186850d16029c04e93db11b201b4142828b02be3e3c0c98fab1e560884928827b0336437c1ce90ab1d490a3e09a86ef12fd057e00186890d0a1a2c04e82850516141a049c49f03ce3ee40af8095012610dc21984311f7e3ed47db83cb09623b9414785211bda25fc1a745219f660e04001844307d6437c297434f9f7a000c34486850d16110c0f38fb9014e026c04e8ded069e3d5c83290731cca3eb4015865705b6483406c828505163cac283cedb1f550d3e6f681e71f72153414986d70dba1bfc38e87e510ba43a40698de51e550a4e6f68443189d0a3e0f38fb902be10dc7b18fbe833b4494752415f9462127c00186890d0a1a2c22181e71f7202747d9815f1cca06747ab80c520e637b47d682ad03e607140e48f2b1dca12c47da85af13b21b5c3ae8f672ba20dec7db89ad179a107429041f39bda00ac0308443014e47320cecfb3033a37b40638fad06ea0ab40df815f1cca110c0f38fb9013615340f98135028a04fc75292471dc907ce03087eb113e22340688808833b06fc0af8e6500c2127c001844303ce3ee40538037005615340a481431bee1b5c36e86ff0f8e1c74159834f113243a49dc8f2b03263b9419392f282bf079c7dc80bd018202fc6f68fad1eae0dd40df88ec828715340a491e51bed000e22181e71f72029c00181f31bda050c73280c1017e3eb47ab854d0292057c149819d051e37dc7d986dd06ea06fcb144293886e10cc2188fbf1f6a3edc25484af0856501a147c15f028639940f98ded017e3d5c0a481e71f7215340608fad0886029c0ce8df72d4e1b8432786550cae1e047df8fbd08aa497c20e93cb0b2d06760af849f0286399405f8f5703e637b400181e71f720014016802f1d4a3e3c0ce8fb50c123b9425984ab171906760af849f0286399405f8f5703e637b40018443014e12c477281bd05b5057e0f981431cca02fc7ab81e71f7203047d6809b033a3ed40af8fbf055e1cb47408ee482bf050c73281f31bda02fc7ab81490886313c0f38fb9033a3ed421981431cca07cc6f680bf1eae05242a680c11f5a000c22180a70dba1b8438e87812dba381c7de864f051e057c7d9428f8136301492f96430b2e49042838828833b07cc6f681431cca02fc7ab814903ce3ee40608fad08860e0485b83e91f7a195c58686df0e8a3f345188fb282870674001809d051e3d5c8398fad03e637b422181e71f720a4c4ec93db0dc20a14148828b0f023e3c7d591dd21f64c747df85870c16050c2dac4311f6d0a4e0ce8003013a0a3c7ab907303e637b40f38fb9013604d44bf81471d4a04b406d84b3096212ac90890fd0a423ed20cec003013a0a3c7ab90731f5a07cc6f6844303ce3ee420e841f1f6e0e0c4d68f2b0b6a0a4c0ce87f88b6b07cc6f6813512fe051c7578ea4851f07cc6f6802b0006110c0f38fb90a9a37dc0a486d90dba1b84371871d0f02226479585b5083a107c14745b58886079c7dc80a70136084c03684551d4a10c435841f788e23a920f9c1f31f6a031c7d680030886079c7dc838107d642e485b8b5d09523ef496986570ce63a7a0f9c0bd1cca01840628f57018e3eb400181e71f72029c0f9841d083e3edc1c18e951e8a50a44d684f51e56065c0dd81f7131605cc75280d301b23f2c77284b3029a5bca0fbc433007a153438a913f0e161e0404b8717174e0b5c0fb41f383ce3ee421980c51eae02f473280030886026c593877b0ef2456c3b586e304263a940f98009076a127c2528ee5029a04b20f9c0bd1cca03147ab82131d4a029c04d806d03e6064c0cb84f50b3b100479545219f5a3e3c2ce919711b10e46795828fac663eda0f9c0a70136084c0368a8d1019066624f95d08007079c7dc8fbb0a8e000a0a1c44303ce3ee40538fbd1356195c9c2404f8a8e3eea001cfbb009e3ed40018e6502863d5c062801308da3eda009c0c51bda00ac00981e71f7210d4221918501963eb40628ded00c200f40f38fb9086a110c053809b083a068c7d58383055210542fd81990e6a457c39c86db0dda50744ec81c71dca04d46dd8f2a83330a2c154803d04c2085485089030b6a071c0e58f2b01c63b920a1c01300c200f40f38fb9086a110c05381c1028630c4022915d0dda1ddc08b915f08aa37b420e841f018e3edc7d686571f7a0fdc0f941438026079c7dc84350886050c6f680c71f5a0ab41548fb31f5606643bd877922b61dac371828f1f6e0df420f95d10a42100c2538f2b09ea3b941928958851f029c04e860b034623647c7821f263a1bcc1428325107601c20d1c41d070656da0ccc44303ce3ee4053845508b65b7420e841f0c9e3ef41c88fb68287004c0f38fb9086a110c053802b022e1b943bd8455083a107c7db83832b6e3eac14781a300d5045e01584430db637da009c03d03ce3ee421a8443014e3efc0098fad0196031c7ab8ded022e3edc1be841f08aa06643bd87790dea1dac31641179f7e004c7d680c71bda032c7ab803d0886079c7dc809b0d9e18947ec877b0eee1b6c37a879b13b218cc08b81350cc6050c24f88f88c4b004c7d680cb1eae07040638ded03ce)))) (q (q (ReplayFast.packedGroup 6 0x128477282471f7502460fb83f51bda0f44060800111563ed424d84971f6e09ec7dd84790122127c6964091801a57443b386e1161a024213dc37d001a128429881c71eae08ae4b78e6483ef0304000847483e7016c6f6415f9f1e00346f6815f0cde3eb41488bec82bf057c6f641e7829a41fa0e3c3db031d068e42e8f2a833b0f6c252818facf2276208bd5ad1dc903061cc80c10206107424b842d073e126c2138fb7031e055c0a68f57033a41e484283c7022d06760008fb5033a0f6484b8fbc833b3b947da84a506fa00342988c3f1b663eec25e84f50d0a14fca458858831f399400680011bda063c7da83db06fa10e44ec86d70eba1da41da8a8d093e128427a853b1f75063e84283c708f6045e335866523d5030600080c11eae41fc216839f084e37b47328fb70056045c7da908508f61afc97f866b02bf3ef41f2801f1585045e00083db06fa10e46fb86d70eba11ec1da86bf132d04564da8ca9137103061cf800d084e3edc577849b0a1a3eec1fc8f2b09f226f44c784e3137e024e35f943c812319c47d64071a3aa3d5a037c2c3241d00360068f57026a000489a8ded12fe051c0ce4033815e5a8c0364013886e10d47df91111f75003609a8001029244d46f64007800244d2001c41f08a9000604d80130002399405e80330002399405e8ded006e03047d680071f76004c7ab81c103ce3ee42a5800d086a000c22180a7013601c47d5806f050a313c50c86d70dba1b847d9871d0f0231140fc8fd91e560b5c71f4071806e070421a8a890db6313a037c0011cca02f46f6803701823eb40038fbb00263d5c0e081e71f72152c21a80030d121a1434580a7013a08ac13d8edb06423cac7d9806306ea58aa000c0071f76004c7ab81c103ce3ee42a584350886029c030806f08aa1de43bb877d0dc61c7404888c703ea01b409a8001005601146f690db1f5a0b54038409181223a940098f57001a026c0c981970b3902460f38fb9000e3eec0098f570a9610d422180a70062067c037953300d901be00681e71f72107420f94291f6d004e0038fbb0006026c04e9065019639947d680131d4a0244387806f050a0a2c0af8fab1e56071c115827b0336035c929406f81221b9404d809d20ca39940628ded005600340f38fb9014e1f540378fb7083a50a2048c0131d4a026c04e90651cca03146f684430db6051c4ec4013801a001c7dd83f91e56071c00180130442026c04e90651cca01840628ded0056032c7d681e71f72001c7dd8435088626ac4ba86d9055a0abc15486e31f663efc7d58c93064209ec30582850faa3eda009c09b013a41947328061018a37b401580cb1f5a079c7dc80071f7610d422180a71f1e26ac4ba82910db20abc15486e31f7e3eac3ea806f03463eda006c00700061a2c27a850f001a064c0f38fb9000e3eec21a8003013603a471d818b1f660c9c0e68fab0026399405e80c1017e37b47d68f5716e2152c1ba871d0f0600ce09a86ca8027000c00681931c763ecc074809b03160c9c7d580071f7607340f38fb9086a029c0098fad0196031c7ab8ded006e045cb7d4013800600340c980e90136062c1938fab00ca38ec7d982b3000e3eec0e681e71f72029c0098ded018a3d5c2a5811506ea067c0fc8ea5026a3f1a009c1e71f72001c7dd8435088600ac41c400d83ce3ee40038fbb0a8e024c7ab80c5006639940038fbb031e0244006846d1f6a004c7db418f83ce3ee422180071f7610d40198e6501263d5c0628ded01963eb40c780030a56127c0fb8ee519163ecc15681f2831f240c3cf409383ce3ee40038fbb086a000c053809b0a9607040c78fb301263b940fb852b0f4a1c7c09f81f483ef001c2518fba831f001c7dd81e71f7200cc7328115118e0dd47d680c72b9637b208ac0071f7607040f38fb90a96018421a8443014e1c5c38f879b0f0214b47ec84550d6e193c20f8fbf26d23edc30582b3001a1f1c01e8fb48067079c7dc80071f7610d400180a7013602f406080bf1bda3eb47ab80370a9600cc0498fb306ea0ab44638717022a1564451409381ca0704645849f025614ac09a87a50e3e07d2019c1e71f72001c7dd80bf1eae152c05e80a71dca198c303871b0db60a4a003c34f1bda02f473280c71f5a000c049828f1eae16bc22181e71f72029c04d854d0066064c0cb81f71e563edc0af969b08620b8418e83270002001c0c78faa806714841a78ded017a39940018093051e3d5c2d781e71f7249dc38f87810a0e00cc1c083831f6a3edc20f8b268a0f079c7dc8521051e3d5c00180930b5e49dc38c86e30a9a0d3c6f680bd1cca031c7d680a722e201b428385d9883e0e0c7db45af837e06f47d98c8b1dc900ce05e8e6500061a14345803300623e3c75280df129d14861478f570126000c3448685013604d409f86ef1dc90d3e1478f570126000c34281e71f72026c0238037069e148477281bd02ce15343048fb5070242dc1f486b505261b5c36e86e10e3a1e0487481930bb23edc0fb8e650b5e10ac1108be1126107de0cf81f68bb3079c7dc80a700ce10c42ec87c68c13129430445af8006110c850942b01be03a427a8ea50b2f172479545218006024c04d80e502650d3e147809300061a24342809b026a1bbc331428f8126000c3448685013603146f6828f013a41cc7d6809b20ca39940628ded0006) (q (ReplayFast.packedGroup 6 0xec44d8835d097e3cac1f582e91c790ec677284a303ca151c28a816707d612fc56c427b800e00341ae883b1221050e0e08fb9017210d42a3824707a2003400080571bda00dc1d88fd908aa193c20e807d1cca018401589d902861b5c13d8044876302e4006832186421dea1adcded001a0c8636d805285ef02e42a58c3d0e2e181a174cded001a448213dc2a705ae0bc47d642738bf22c147de4247800209cc7da82e9048e3eec250827a848f001c174872704e63ed417b8fb907a630fc25282471dc90bde2a0945d03be459a174c49f05d209cc7da8007001a0b6c6f683db0642107417b90c3069e3ee4219835b016a3d5c1d887670dc22764b5a8e64876310741398fb5000e0034ae883b51f6e00249a1804d1cca1b6404886e31e5601b442e8193214a3b921adc43307b62c9c3bd915b0db6101c1da434f801a10b42138e65038e3eda190c2731f6a0f6c003800d00020e9c1c18fb7038e5744732876312de01f40d5871d1eae064c79581bb24ee11d47dc431fa2765742174c2731f6a001c00680e101b603748728ee51e5610740e182e9093e2174384870321861e0438d84bd0d462fa417b8ded00b23d5c5938fb9085a39940cb80ab1bf50bde36e800d07b644544ec8fb9085a3992174c0db1dca09cc7da8001094a09ee61f83db03e509ce003922f04e6043c06f924d0ac64e0cac686a11a5509ce003922f07020e9c10282731b0e09ea170c7db132509ee003922f0ace48bcac685890b464932139c007245e0e041d3827b1e560004ac4911f00b60814170859b07963efc10a857705ee166c00082e901460af4160827325863eac7d9863d063e234454c42f79bda3e3c20e800d1f5a4b4439186e11cca1e0421691dd1f710b860008d651f7a016c6f683e5156a2ae426c89f92be22b0a13dc00701ba043c0008007245e0e041d380dd0122082cac481ab040a36c485c84ad096a18f49eb90fd051a20da105c0dd223a0432048c0dd034e043a003c00d01223ee40038293041626440838a3884eb127c85b420b84ea3ed41c0849b01223ee41708ded016a001c13d8ee505260034000854d0a8e3d5c7dd81d5217242dc1e3849f05ee3cac42e90c30dba2764b228e651f1e06b43ab91f904150bde0d380dd21a6374a170c00705b7000402d429380020f840f9427b81223ee4000827b07be0f847de8ded029a203a13dc0911f72001c13a8fb525ba3eec2a3800d1322041c0a682931bda09ec91342939f6e3eec9928d2f288a578a13dc0911f720f8413a8fb5000e125c006849f09623eec2a3899109da052c3c48bc11eae1c6c0e0833b0f0509d60488fb904f60a4c13a849f01223ee41e983b1000e3b9425f851505aa37b402c8f570a9a1cb45e08d3b18860d6c17b830a85ab003488a860921863d5c42e83f91e550a4e13a849f01223ee421983b1000e003400082931dca12fc29c80a5054e1cb47ab80591bda02d4154d5ad1e56069c8c6429381223ee413dc00104f615342a38f571f7607540a5821084f709d424f80911f720f4c0038497001a2644276814d0e4244546f6427581223ee41e98007187e12842528fbb1dca077c94a412b894a061c0a68ee4800f04ac00383d101223ee424b800d00020e7c24d839507ee0fa46f68fb503ee39944b7807d1eae43c42a68187136107de00689d90dba1b8438e878103ee12842528fbb1dca3e547ab854d11322c9c795841f135a3eda0fbc00d13b21b7439086d70dfe071c2768fb70a9a151c7ab8fbb1f2a26b40d18ee48257001c1e880911f72125c0068001093e120c1f48fb503ee43c4082880f1bda4454861872109da15342a38f571f7607540d38f2b10ba04ac77241f78122001c1f48fb5073e127c1e88fb9092e0034000807d1cca0e541fb8ded222a071c86187211f6e13b42a685471eae3eec0ea89ad04163cac0a5885d1dc9001e1e880911f72125c0068001000e041c0fb839f00fa399413a83bf17ea09ec39086dd13b20fac6f6427b893e003427684ef0a8e2f843ab8fba84eb3ee40008107073e01f473280af2be2120c7de83d1092e00347da83fb08660e8c0ab814d1eae3b94903854d15ea589c327878904e907de00380911f7207dc7da83fb02ae05347ab8ee50a9a129456c42758ef6116a0fbc3a3000e041c0488fb900020e7c03e83eb1cca0f446f6800d13b21b743908497000207dc7dd854709e61a7c52241f7a546202a003cfbd01223ee40068001073e0e8c00381f707d609d43e5827b0a9a151c7ab8fbb03aa084213dc9c31392174434f8353138d09d685787ca83ef3ef40488fb9001a3ed40c3899b136211444db86bf13720454364801e830f12842528fbb23d23b92003c091073e3ee424b8001000e554c000807d1cca127c1e8800d07d637b44ec86dd0e4213b42a685471eae42247dd4007abe202441cf83a31f7a3ee40068105233e001c1fd94f7030e07dc7db841f1cca25bc7ab854d138627142e389c883ef57c47de800121ae28d449d893f04ea293c57a4187933a26842e3899e8183371c772409181820034000849b11563ed40fb83d107ea0fcc1ca8fbd012241f4aeb847904f60a3c0518293066e3eec6ea81872266075c8ca8f57210e304a149c1b91bda26b479581d503be3d5c77280b101b20b6a147c64f0bf63ed400080a5061e0a9c7df89730882528a13dc49f094a) (ReplayFast.packedGroup 6 0x244732807d246e3ee406f827502361c243c081f301c301c491b8fb9000201f40018545016a0f840fe40df801a0f441f58ded016a0e42048c0db1dca037479581c300c600e41c0800d0002037c1e883eb07d20f9c6f68fbd1f7202a44ec80910dae065c37f8f571c7a21747dd849f03aa4b540528fbf054e4a7a06fc0db1dca037479581c301c2037c06980030a8a003413a811b0e06430c38d86dd11323d5c02c8ded13b20f948608fbc80e301c473281ad1eae06ac79581bb0326000c000810b085a0aa411582f7a10637b2115cfb50a8a003405881f50e361c7436d822b1f1e0f6cb22422ba4622d1414c85511f5a3eac5e28b70821701c473281ad1eae06ac79581bb0326000c2a2800d1f7202e40fa871b0db6042c1158ded12e2313a115cfb902163ed421980711cca06b47ab80030a8a00340c980b900020f4c115410b8002042c16ad6d31bd9042e0388e65035a3d5c0d58f2b0376000c2a2800d03263ee405c81f50e361b6c0858c4e83fb107421585b508a9042e1f08fb880e3000c0c9854500e237b40858f5703fa3ee41f08247815200344ec835d0dba3eec38e8f1283fb07f4795810b1eae01c46f680030152064c2a2800d0002091c1548fb507b6276436c86dd0dc61c740fa95cb037e3eec7d9884320b60b167d588491f590aa61f386c11022099c23b4247805602a420e806d0aa21b9c7dd871d2b9507f6085806928e9042e03881930006069c0fe8f2b0216449477241439f720f846f6410b801a070c08585531f7638f4380870d2c7213d427c907d1f6d042e06c81c31bda02a401b8061001a3ee40488fbd02861bfc085811b086610c424f8fb51f6e0fa491341439f7237b400686d707c22762085c1c3001a1bfc38587c722724e241538355063a0d947d94091838600ac00683e30112276420e841f0dae3edc38587052c7101c6038810b1f72000c048800100d2064c2a2800d03ca15640d981431f6a0f4c219822b8416015c772420b837a181c252827b0e2d050e1f592dd0416041c02f410b8006024400081930a8a00341fa81e720fe016477281071eae181c38d870302163ed41c0820b04ea068a085c1e71dca064c00680030a8a02441fa80591eae181c38c86e30e361c0c0de8001094a046c002806d083a372a04acfbf055e3eb2048c0af01563ee47ab820320fd02264ec80a92571010e15380a4800f3d740b340038006091c1e88007001a0fd41f383f31bda3ed40448ee5094a010c7db818f2ba239943b19237218606ac0d140439bda3ed477284a5069e3ef400095d707060eb423c80430d7e0a3c0e98d8f02ce0b12044c24700060fcc003800101b60224aeb842707063ebc23c83ad00862ffc95f4089800e091c00182f71eae0f9c7da83f51bda0f440068fb70112075c04a8193035602447328fbb031e127c2a04095801a48dc732818f093e4d7a044cfb7000e091c00182f701b60f9c7da83f51bda0f440068089246e042c732818f093e12844058fba81130004003824700060bdc7ab8f2b03760f9c7da8fb708720fd46f680b107a200340c9808901223eec0ef80a5054e51ec24f880a8123128418f95ca8113001cb4a4003800e3ee4001854d1eae0bdc7728fb9000615347ab81431f76091c1e8800d01123ed4252809107ee37b416a911509ea430c42e8f2b0a123edc6d9818f083a08aa048cee50112091c7dc80030a9a2f247ab4089848e3ee4001854d1eae02240a18fbb080e0aa2044c3d1001a02540448437086610c4223844b00263efc7da8fb71f5a0fac6f68b0d0db21b7c371874508c60b7c8808e648007050c7dd8fb9048e001c000800305ee3b94048843708663efc7da83e922623ef40098fad0cae2ba435f863f003e2baa048c1431f76000c0488407893e5172048c003000e0aa47da8407038602447954441883e3992154c1431f7607547dc8247001a00041f58ded016a029415382a8880f3ee412383d1001a431413d86d7080e26546f64407a3aa000e7dc824707a200340008f5700060fac1fb80571f6a3ef477284a508661cb40de82a704f61ddc5d396dd0c9e0ba670e8fac84f71d7437f83b5002e046a001cfb91eae02e40a18fbb048e0f440068ded05d20fe4732827b13b20d740b386e103be1e042388fb70862000a1fcc0b9001a000403e8391883a10ac7db843106421152174cded1f723d5c05c81431f76091c1e8800d03260d7473281ab1e5606ec93b871d0dba59147c782e902ce59721aec0b9001a00ac4ec86d90dba1b8c38e806d2722226420e839085d3036c0c98ded02863eec7dc824707a2001c00681ab1e5606ec93b871b0e321c7c38e86db0e1a1e046fb800502e613d43e890c71f6a0fec88a8b270b0e127c20e8a4d04861254179881482873ee4000814303260ba477280571bda0d747ab81c118f10d7600382e91dca0bde06d814b02190ba60a181931f7210d42a3824707a200340e584a305ee37b417486ff06ba046c7ab80050a4d0bde25181130286064c7dc85470a2a091c1e8800d07d63ed425f82f71362055c7ab41439f7210d42a38515048e001c00681431eae429477284a306ba0ba46f683eb02ae12fc4d842e987a2003417443b187d23ef21aec4a30396003437f879b1c7a14ac79584f507f10ba605a86d700a5050e7dc85470a2a091c1e88007001a02e40a18ee50946))) (q (ReplayFast.packedGroup 6 0x13b20e2c38300063a944d69429082a3cac27a898b284e3d5c0e2853d1f65084e7dc80af003207dc1c18fb5086601b420e8497074e0fdc1098fbd05aa194432b8fbf1f5a0b0c70e42d59f723ed421981f7048e02bc0018ea50062003422d877b24f61de2109c41d001a00042a2854d0a8e130c7ab8fbb226207544d682a704223cac0a8811680db3ee47da843303ee091c05780031d4a00c4006800100da00cc37286e922b61bec3c080fd08aa2c9c24b854709863d5c7dd83bb2262084c1fb8fbd0cae25cc1618fac8427084c61f424787a607fc7da41f79f7202bc0018ea5006200340008fb7083e01b437286fb01fa07dc6f696cd001a000c75280311f723edc20f81f71bda02bc03686e90f0210c40008455098620ccb698fb483ef0f8404440198c9e3ee40018ea50062000400c838103ee3edc20f843100660f441f083df1bda3ef437890b883ef00641c0864f1f72000c7528031001a07fc0fb8fbb0a8e10d401996a7083a37b486b83eb1b7d07de00c81ff1f72000c00082d51eae15341238ded07d6017c0fb816285ab00640ff838100020b540d1c0031d4a00c400689d90112107486b89ad09ea079c79540198c9e3ee405780031d4a00c4034800d1f6a0f4c2198033083a107c7db8383058a3d5c0d189ad1d2a50a420a8f2b093a13d41748ded03ce0062174c3830a7a0eb41d385eb0101068e7dc8fb508660f4c327800d00023eec2a396a708b637b43bb8c3d03463b92162c43300063a9401883d30066107c7db841d015e00342a68ba70efa1c740fa889903823cac4d68fba852737b47c7800d16ca3eb2139c003266e0004215807f07060eb403e9579082908ae0018ea5033e152c1234213a6863994057822b07063ed421980031d4a000402f83a7083a09cc0a88f57042646245934273893e3ed4001800d00023b9425f946302c644c4153845d2b5a07247958fb310821ecc073861084570f4c7da41ff87a20e0c91381ff07a2000cb8441ff87a20004213805b028507de258922683cf000c752819b01ae1b5c36c870b0dc605cc0018ea5033600040e28fb30f66400416241a382a244d20c3c0031d4a06540c381971bd9066600682c3059e3eb40958fb2832f0e0c1fa8dc0830f000c75281bb0bfa3ee40c395cb1f76573c83e8fb509ea0f6c2e441878376000c75280d71dca061c6f680b1127a1c3c0708172830f0794001816320fd04ae05b91fc822b000c75280d7087e12843ce80e189ea41f2050c41d074d0246000845b2dba19447d680a11f7d01c60018ea5001a077c0ea81db1dca3d5c79581950c0d000e0388003001a02447da80e11f7248dc73281151f6e04ac6f681c7093e12840c38fbb0aa6202a095c12b01223ed408a8fb7087201c40708fb9246e39940018545001a0fd40f380591dca3d5c25280ab041630fc0cb92e3097e14dc2ce412b81223ed40708fb907b60bda08ac0e11f7202447da90831bda0f6c0708fb9210637b403892371cca02447da800d13b21b5c36e86ff0e3a1c8408a8497021e036c06e8ee51e56129442e411580e2000c2a2800d2c4e13b4772849f0942036c7ca8fbb1f2e07fa070c0911f6a01c4006800108660f4c070877b0eee1b6c0958fb72cfe39944ec8ded00ae44d40ab8ee51eae12940de827a81c302447da811503460f4c219844500e2000c2a2800d03ee37b405a80e1033211547328fb7083a27641d383ad0dba0fec38e87210b0e2f84278849f094212947dd8ee5135a3e540ffcf2b11323d5a0fbc0911f6a0f4c21980030a8a00340008057226a055c7728f57094a1cb40de80b9174e1b0c153827b0e2e37fc16b82e883470f4c219807100020e0c3c58fb702561dec0cc8ded00b6055c1c98f5700fa110459341998006151405a80e108821152095c3d300e2000c2a2800d22b61b6cae8849f094a04ac7728ded1f2a27647ab83f91cc904567da83d3086601c400185450002068c012838307323edc03e8e65015e107c11584551bda1dec08a915b0331068e24b8fb507a6068c08a8ded016a07dc1ad877a83ef02d41e984330006151407084551cca10740fb4115892e3ed41e98433088a000c2a2800d025630fc27683f70d820e7c1d187870f123ef43ae877b2dba57441dd8fad1f6e162c4b9811521da50a40ab95728347125c7da83d3086611140018545001a127c27687870f121d743bd95d11f6e07cc29981a283e752542ac41a3882650ac20e8e65015e1152048c071000615140068001070202440f98ded07d6017c02c810f029a125c772827504e63ee42ac829309da30fc3c381ff0a661bfc20081a284e707cc6f683eb0702000402f814d012201c4087800320f615446ad41f3812201c400181f31f720f9c360810f063e11941d28272863f0f9c00180011b9507ce0f98e65005602441c080710006151400683e113b21b843c0822b083a107c7db90a121ae28d418f96a70c9e0c847df86511f7a0fa4961810f24da42dc4318a588643151400083cb1f7a5b74abd8fac863f000421a84371f763efc299853516120f3a115c00d07c2276437087810dba1c7436c86e3015201c4001854508aa10d421b84311f763efc7db8f9708c63cac7d6889900263d5a0f9c071001a48dc7dc810b1bda02d41f0832101c1042e00096d281230e0403880030a8a003400080d301b603747728f2b0386) (q (ReplayFast.packedGroup 6 0x3edc0069231246e4184624828503263efc3ed82a716d2098c00a91c080df3eec0258fb700063a9400680011f72002c05c854d1cca41847df806f1bda00b41f08df72d4e1b5c37086550e621e047d681fd00fe4ed417982851f563e3c10c8b6880df3ee40008fbb001639948308fbf03ca04542a680891f6a012c7db837d02e23ef41fb806e82e319440b8936280df002c0374171a2b61dec5d34089800241847df81e10112029415382c11f5a330432a877f0f4618d41c083eb2521045600183d107a650bc7da80eda5ba058a044c04b000238540f0906f0fb501bea048e648017000c752819f001501a600086570ca23eb45d18fbe8027028c7dc8ded016a00dc00080691f660724037801321025bec7d5406f9f7a3ee40068fad0cae567c49740699f7a3ee400682cf20023efc3398651125d012e001806f1cca012c034842b07d60712034c06f1cca0004b3f81711f763ed42508bc50096000c75280891e56035c0378e65032610ac0cb8fb90a8e1c143ce404b82e23eec0448f2b00de39941fe80011bda012c07680b31f723eb421480691f6a48dc0c981150ce259ba0b8c06f1cca10ac044806f1cca000c000827300fa06c40ea85550a8102a686f832e811301bc73280891f761424a15408981123ee40378e6507fa000c752800d0a8e03b40c3817103523d5c0e08383017207d438d8703131a3b940eb80e30856000405280a9082905c60378e6507fa02240b88fb8830f02247dc806f1cca064c1fe817181da10ac6f440ed9bda02d4025408980de39941fe800108520dbc7dd8089032637a46f6804b01623d5c2ab918c81130224285806f1cca0dbc0768337246d03b6000806f1cca029491b808900de39941b78fbb08520ff40d493931eae07041c18415015237b4058804a815317ec153959b2b120a1413582151c963eac130956703310226037942b1cc901be0018ea500de3d5c0cf808900163eec054836f1e5502a60378f5700063a940cf800b01ae06ec0c3871920fa1c34790406f80063a9400681711bda03b47da83db13b201bc795819b03ce0384005406f82e20ff40378fbb0a1241f405440ed87fa05c40378fbb03aa00046f6800303463cac28481a50016064c833818d2b9203a40b280ec834b14242a990c702ca2bba0d1c38900063a940cd81ff034503ae1c49227078e03ac7cb8e2d031903ae1c483c7268e489c01180eb01d212ec4ff934a82e3000c0cb80a88287000464740a980063a940d2800a81130ff403780031d4a067c0cb800a80df37b4054804a80d300041f384290f7259da025cfb700963ee42a38ded07c210d400680031d4a00b402686e10f02115420e86d70dfe26347728037000250a427a933f00d202941538e3f1e56038c03693b7214101b66f68fb907c2000c752800d005a013436b86ff131a3b9403486e10f021e6c3ae8547086a5a9c0368fb507f612842e18f67077614ac294837f039a1652036c091076101a60018ea503a2075c2cb8f56809714540018ea51bda00b400680010096109c23a847907a2013436b875d0dfe263477295d711560fcc7da8bc51f7a128414783bb037207744b9947b1f66182c159404b884e000c7528ded005a003402586d70dfe1e6c4c68ee50a8a37b4001907d267e01a483e84f50a2a000c752802d001a00042d896ef1f7a0f9c7da8bc50942314c2958fbf039a4a4c7d9406988d64d02024d679009900666f680191f1e0034000864f0cde11943308fad1f7e02cc15792d10dbe1d1439282df24b6399200cc58707e6433a00bc00b05ee002c0018ea500620034000808913b21fe420e86d70db20a143ae870b0df200647d680171e56417c24b82410092000c75280d7000201bc9d482bd063a02940dc8170802f3eb414280031d4a0034034806d1f7e01bc4088fb5049a0dec00b8def075901be7df85c30b0a570caeb8fb700de3ed41f3838125ea4212037c37d049901b6000804880d33eb414280031d4a003487d8295043e161496280031d4a034c06a90a11dca183c0eb811c80674284307400b801a01a40198ded00163eb44678019850a0a2a005c033028600cc0fb82851bda01a40018ea500da035c79580d51dca002c06980191f7202bc018800d000202244ec841d083e1b6c7db8383214226b410f8fbb1f5610d41158f5700de32747df8fb3039a2062019c0031d4a01b406a8ee501ae3cac0eb8fb90002425c7de80330ca2195c7df90ed1f5900ce7dc800100da000c75280d51dca016c1f58fb5086645dc7ab83d100620b142ec803280d3006403480011f1e084c142828d0522558c7d642139f7202bc0018ea5006201ac372915b048e3ef4109806d01aa3b9400b800d0002016c8bb83d107d63d5c7da854d22e210cc1db81bf038225cc7d990611f75091e1098001212d084e00c821303ef37b400681430ff101b600c8fb900063a94018800d03ee0e0c123806d1bda02244ec87f9083a1b6414286f901fa125c149821304820e9c2c383fa8527000c7528031001a3ee40fb824700da37b44ec86d90df203f424b87f9050a022420e8019146a084c120858505263eb4145c28b233a3eaa149c0012b4d084e142806900020a4cab1828c80db0004b69806c838b0e0c6df90d680db3ee40fb824700063a94018800d1f6a01b420e821301fa1bdc37e870b0f1e07147dd84a10a8e) (ReplayFast.packedGroup 6 0x14ea035c00b0aaa3d5a00bcfb51dca129400b401b864a31a200bc04b1f6e3ed4772801700d657441e882db0035010e00090610096010a035c0031d4a03540258fb706fa10e400680010ebe1d8c3b590c3080a211c42e966d1f763cac7d9906100874c443ed401b9dca3ed40258fb700063a940068ded005a0304021801b2ba1010e6f683db1f69006e3b1876721861b840428c7c802f3b9400b8fb9083a3ed40058f570002006c73280431bda0fd4252806f1f7612fc0e58c3f00d60f640568fbd25d63eb2037c55308e901ae0218ded094a0fd40018ea501aa012c7db843900ce00340008c7d0ec21c243b395d107b23ef403584768087012c7db800d0339006e77280171f72012c7db8fb50872002c7ab80031d4a003491b81a91e56070c00d8fad210637b401680b3006b0f6c252804d04f61b5a00dd2cb246d005e20e80031d4a03540258fb71f6a0df401e800b1eae019c0068001083e39941f6807f100e064c79581c3002e02ec7d6829705363eac7c784a5218a086400d40178386000c75280d51f6a002c7ab804b1f6e005c38087030e1a2f4c0b982a709f23eec0ea9064802f070c0018ea51f6a003446f400b801a000400b81c100863ee400580b90a96399401a841d00fa064c0fa871b0112005c0218fb90a9602e40058e65000200d420e807d032601fc037851503ca012c0018ea5070202841d48497264a06c40388ee5188e00b4300407192b2038c86f8bb712ba2eaa01ac043001639940378035006e180201ac01700863ee42a580b900963edc21d81c100ce000c752800d006a068493040358086002c732806f002e3ee42a580b900963edc21d81c10006003400082a700e23b9404a808901563efc15782b51f5a3eac01a88130c9e064c22c953f03e902260218fb91f6a0f4c0258fb706fa456c0218fb901123d9a055c381249a0f2c85b86a50b520294256868d02523aa486f822106010256021800b1cca005c7dc854b0172070428a804b1f6e000c752800d00021c6c3bd81f503f242b40c9819505ae01ec7958fad052e0a6c071944515a650d42864071854e00040388fad22aa025201ac2a70086002c7328001056a00d47d5409580063a9402180171f72152c05c804b1f6e10ec22c877b0e062632038c0031d4a0354037801700863ee42a580b900963edc21d81c100ce00345968fbf00e211643bd87032b62211c24f8db11f6901c60018ea501aa005c0218fb90a9602e40e0800d0cae0b5c7de81f907961c6c7da8703108d01be0378fb507a2010c0058e65002e3ee42a581c100063a9400083eb1bda01c406f809480df0f44021800b1cca005c7dc854b017207040258fb7001a00041be84a11ece1d8c8ad871d0ef601bc93b4095832601f2044c4a1002d01ae33786610129010e00b80031d4a010c772806b2b62430c36e90831a7237b2035c49f094e0222021c06b210637b40558f2b03ae00dc0258fb7002e10ec0e08067001a00042a4804312cd02ae6f680031d4a012c7db801709f23802044d6251f6901c60168df722da43a2035c0031d4a064c0cf8031a46e399200bc1e500963edc0018ea51f76005c21c8431087a3ed47dc8fbf00d600c46f6802d1bee1b5c37f83e725ba0e0477282752b6100c60f28fbb00963edc00b84391f6a10c47dc800307de00c2035c00307a20f546f6803181da41fa00bcfbb03ca00c47df801707aa37b40358fb900160454732406b80623efc00b83d505ed005e0188fbf002e3ecc0df8fbb00963edc03380031d4a00040358ded005a02c46fb81870db21b7415682b30dc61c747d68ef9011201c4732854d052e48c47dc406b80623efc00b8fb31f7607940018001025605c405582b31df2077c0b1907f00063a947dd80311f7e000400b8fb3025605c405582b31df2076c795819503be3b940f2800d1f72002c2a68e65041601ac7da41719f760794001803d1f6a05c4005806b1cc905c601e8fb50072573c772412b8172420c7dc40ab9f7600c47df80171f6606fc0258fb700ce000c752800d00021f1c38b80ab032a3cac0ed80a505863eb41ba81f90a9a016c1fa8fb8815706fc0258fb700ce1f1c38b800d24c204ac93b85451f5a3ee41fa8a54811306fc0018ea5001a067c0058fdb02560a145258fac8063005c7d981bf00963edc03380031d4a0aec0448e65006202ac005817105ee061e01b818682e3000c75280891cca067c05580171f660aec0df8fbb00963edc03383d102e237b401b83db22ba3ed449e92dd1dc905c61e880891cca002c0018fbb03ca000402f81632b9e3ed41ec90a31f7902267dd81e5000202241e8818d1bda04547dc842d02e1063600083e107b63ee47da9237085a0aa44554089802e3ecc15d81bf00963edc03380031d4a02246f68037005a02c40c3d10b1bed022600b8fb305763eec0f28003000201ac7da803d01123ee421683f502e3154423a4089837e012c7db8067001a000405c854d2c9249843c0806f832607f403e406b87d64b744d7401780de0bdc7dd81e1000201bc8378fab00963edc03380031d4a0034058801707b60f547da8fbf2c4a573c15a849f15163b9200bc0b100063a940168fbb03c20004037906f1f5637dc36c86e3011239940cf806b10920a141468fad002e0b047f38fbc81131b6437c86d70e62000c752802d03c200048378fab0096))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc92489fd05c614cc2ac4043808600c2034cfd320ae164c824404b9faa164482540439d06158200bc3eb07460e840128023007e0bb40058017245644d4924809b0d860c645188081009612fc06d80e32bca44f457e8043141a013a025c3190a7e462c0bf818901ba010c027806916a5010e3fe80f91d61005e1f583a307420fd4012803f05da002c2bb83d1026a049402a84bf22c21a14021804b2b3a056c0ab81010da201f4b4683670d86005c03487fd13c101a61b38a7d009f27348094017802e24d2025c1db135a0c3c9994043824a01dc49a8313007e00c474185610c9a130490282c30d8614fc6c38a9b26b5005e327803f01a6127c01880170b1e012c021902d1ec622cc5a9900e80973dd47b188b300932d4c7b440438a9a13c43c687a10bb5005e8158f011ee615340de8d730235004e310861d15f1002eaf886a30016004c02491608027004c761909080270e8caf88013002e360485383a12b3634fa00bc15b0219004e00586a3074657c435f86c107f60e8400b84bf2a26004c0a7810c8027002c35f86c10d46004c00bc3a107f611e44d19091223e12ac85d85888027002c1fd82ed0d7e1b041d08ac10c9651249f684bf0b123604345848b268a41f40db9333288a438400583fb07424d140db85be8017002c3518013002e12b402186890e821622021c6a32be21a340218049824a0c42021c5692121005eaf8831100161a8c00b84ad024a532c84840178d46004e25d848f1b025482005c3bf0d461b0425884a900161efc009853f1cfa076c00b90fd21ba04049414019954a0cec536401783aa5a4a009c3eb09521a8c3df800b0eae12c41df83a10b0a424411d868d2232563407481610a26105400981b52505004eabc83ec801712a425883bf07461afc360800b264232841d083eb0d12004c00b820d0032422c29f8e7d00fa179405181db291656ac6cc894b120d0066132958903124a0a00bd3210d82005c1329589249e2ee40c48d990b7d005e845853f1cfa01f405181db291656ac15185be80270efc5b3800d0a7e076c0ea8c212b1100361f487be801715a46504003813a0b0cb414001800200340018ea500963edc0058f57002e00c46f6802d00260f441f3838107d23ee405a804d0db21be400c841d083e399403f83ed0326201c79580d701fa125c1d680492aae3eec2d580428093005c00983e71f72012c7db8019083e399420e800b1eae201c79580311bda02d427c806c8087002c7ab8019083a005c00983e71f72012c7db841f1cca0fb400680311bda0f440018ea5005a02d402686d90df2064c4038f2b01ae03f4370878107d23ef4218800103aa15540528091218e0a9c2618116803300340188ded00260f440018ea5005a005c1f38fb9016a0134370878100963edc21883e91f7a002c7ab845508ae151c7dd81d500d1004e00b838104ea013c024804300323ee40258fb7002e004c1e58fbf087a0e040188ded001a0f840358fbb0a8e34444c8806f21e60282035c0191f7200c46f683e1009e012400b83810006003425884a902ca262424e80a0809f01240188ded00323ee405a804b1f6e005c00983cb1f7e10f41c080031d4a00b40058f57001a000420e83e1009a1b843c08ae708aa3eb42a38fbb03aa12c485c816521024be4170404980323ee40188ded07c230fa021c0430032012c21780030a8a00647dc804b1f6e005c00983cb1f7e10f40058f571d4a01240c981a90aaa3cac3a78fba809315140188ded07c201ba021c01700260f2c7df83810096000c85b92c325c64cdc36080a11aca0ebc5ea8bd9277a2d0c6ab4019802600c4000804308ea006423b40438002005c4288e65210a589402580130796002c7ab8003083a4be499b8d65237e00c42f1815e802700c46f6801700023ef40098fb9210a012477288511cca0f940018ea501aa00c46f6804b001a00044ec86d70dfe046c42e966d03963cac7d98fbb20c2010c97c8abe8093005c84296251f7a0e040018ea5006237b4016800b1eae012c7db8067001a00040e892dd07ca483c7dd95f1054e10ec0248fb3039a013c08e8fad016631da027cfb31f763efc97a86b70ad601dc6a6404980163d5c025800125261ecc97a87db0ad62afa009cfbd00063a940188ded005a005c0058f5700963edc0068431016a0f8c02686e10f02004c77281d125ba013c0484013801a00c46f68fbd07c6000c752802d016a013436b86ff0db6111400b838100163d5c000811310ba3cac85c913302ca004a018c10b002f002c7ab8017009200c40a8907e80633ed46f683db00063a94024803100d6012c7db8fb500163d5c006818f2ba239943b386e1164202cc9658fac809301240058f57002e0f440a189708093002c7ab8fb9002e01c405a804880e3012c7db806b1f6a57443b386e100163d5c00b80031d4a00345908049a2ee37b2018c06b002e3ed40058f5700963edc0018ea5001a00c47dc8071215237b44b8802d016a0122038c00b1eae005c0e880010a8a42d40188fb900963edc7da84391bda25c4037403180163d5c000801703a208240058f5700d6005c7da804b1f6e00340a88ded038e00c2037c00b1eae012c7db80031d4a003401680b5009a1b843c08455083a107c1f68e6480d7127c7da84a11f7601ac0058f57002e0744025961f26be144c2508fbb093e) (q (ReplayFast.packedGroup 6 0x1c63619337072a001c1cf919f04de392c107908f29ba01c415040b58a8a0f4424f80770eaa191449a84eb0f0e1e243ae877b03e6528481395d1203e0fa41f383eb206640b470785c5016a10c422d41f3a5c614ccaeb8a3503e5055e1d182c082170e8c15a82c081130ad41d1808902165abc1d18395073e120c24e919f020a082c03b82bd1276083a085c089056a001c1ca848302160b1424e919f020a2e8486f826d053a273c0388156858b0ad4044810b286101261b38048857b09bc7258a4f0cce2d82085c39f013e01dc8cf826f1c9618fc159866716c224fa044c2b5072a0e8c1cf8483058212740829589057a0cec1998a6f01122a5460690df00ee54ec159408981120b145d0893517ae437c228953b0506083c08542c580ee17bc15985e117390af615a83a3058a2e8454a82bd0bde2ec2162c3a3056a0b041ca839f176e437ca9d820f00ee341449a8927196e33dc670861b0b8a400a160d431013e5aba15ecba1152a17bc54b42b5800e120c35193370d8e0fa43db42b3804e083e2b9820e800f001c1ca90f3073e4cdc15986bf1c6e47e41378e4b0552299432f863f0cce28dc11082a1180e0c4c6f491b5095e4652159d337000e0e5471b91f9000e0e54879839f04de392c1548a370d4a281a107c26f0551001e0038395041e256c8799282853b562486f9660800f43cc1cf82b31b1e001c14e82bd000f0e5424180070d4a481c85d81252b11001e99b83a321e6001c1b3874b047d001e0818007072a0e8c879839f090646b487e821f0d4625e42f94007a66e0acc6c783a321e60e7c11f821f000e01546f480a505820a82003c2b3056a43cc1fd95d7058a001c25f42c5874608fc08182b31b1e0e543de82c4856b0acc8798483266e4adc61283950746120c2ba86a306250ace1ca839f146a0fac15982b5073e28d41ca820f00461d5c162c8a11be5083e241820e856b0e7c87982b5053a0af625c839f21e609b4532429da212464403e906f05390ad61cf83eb146a0e54159c1d303c20774992816112fa0d9a084c26702110abe29990fe855b0e64ac442a98826185214ac20525050a4e2d29520851f1a94369428d8a922242145d6111d420a7a13dc11124564754ab442758ca629da139c25b1f4219d2132c48b20cd01ee14f807a84c70174126c3cd0791091e01190ef223108261049618817302e450f42419786138ca568bc283ef07dc542422b89061b1a109c5650c2228acb788a28841751cc6064209804634dc4fb40f582fa10347d7911703061842078c0f101e603d44ea4207847a03f20ffc3a307ad03f607e891c83fb148c3d841f986662a420fbca7f03da275a0facb3f036d079e3608348839330bc6cb41c59d2248e20d2d1c724f1068e01191ee8113022460b41a187ee261a0cfc48d071506761fb8be4833715c454e41998ac6555c2818bde832f0bf440a418f98ba36341a88ce6831b159409090a112c25a320c5d50b28d228bc53a41878fba51a20b9c5dd050105c6199811482bf1eb477a415785ca285a0a8cf5928c1050e04a845e82570b6455941299602004c581411da7ae0a8a08bcef50f5a1f643d590690c424b1c39494111046579c32d411597320cec638410b9e12305a07ec33b1241002e2f6800a81db46ac8a340e9ac22441c14f40df890a4ce2060cf3d05f63dca05cd00b07b6380a056c9731b21028614f826d2b11024658495bc81132b340448091014229d42b28b1f024211bca1440ab810a1a3a050c5fb00ed02269e28acd0112300c0428be7272e288a04ac565024208e4b4684112b110246605890b2a422ed45c58c6700ee1aac60c87e90fce0d443d690690af22b34138861e81131904042d3c5010a300c0448bf321e6139c4aa4089810a13346014085810a024460580891b16245cab093c508ce134404a40898122302c042808921e61a7a044c08912aa13a47668e9e812b251c53a4089811202465ea809107460e745e384e912aa47e411c8b1e81230e8cab04089982217bc6054085874a09dc605407181ba06ac084401380262c02036d5b51c1d01ae767961b2a2a143a02bc3e9079900c6018805707d601ac0aa94630b1101ae02b800b062d015e01880570b120fac65d911e80af015c01894651d86095a02bc05700622f54990800b05da44d449a809d0c8e0fac021405780622f54005858307460faca31911f024a1b0c56a403f9c5e3af2018c03100da0fac84883a100ae00fc176800b043e0884189806b21c6060c194406b86ce0204037860d00ed015e018806d007e0bb4005911f1b024244013821f07ea0fac3088673018e4af488b8077062601ba018c585072e01b401f82ed001642444ae8057043e0fac308803f0061015e01f806b00aa0e841cb806d12ba01fc848821f07d60bb40058031109e50a460f805680df24d45a9804e80af0c4c1f5925f05d60fd488b806f097e015c90b81b70ab2062c4f78afd27e22794103403185d601dc189893513a600c47fc85911fe501ae005913500da0c6c1d183a107d6447c064803f05da5bc4021806a80db00fc176800b07d60e841d18585002e01b4038913506325bc40214071801600fc17683a10746161400b806d07d6049425f80710e761914189804280e350a4037c5330d8901b61f583f5004a24d403b806b024a12fc39d89ad28525374362406b926a) (ReplayFast.packedGroup 6 0x57147998f4f0ca63ce43598f4c82f74d249e7911282e321fc19a885a815717847d2851502e2224c45480ab116105c60b8806700ca05ec45f88770d3a0d44970417ba63602ac3b7936d10f504560338065114623d447d82e30bc20b64479403f8d7e00fc08a818105c605ec0bf82bd030201e416a42bd80e63ebc3078ef90c29045635f807900ce018408a82e303fa1dbc162825d88460b7a0fec1fd113a0ccc44241fd8f22018c033932b18f5045601f817902fa07f429f8114841f018c0338061084602ac3b78c7f11cd07f67d78120822b00fc35f806300ce019408a88f311ea23ec47186030c3a1f2434d879911a64c4c0198248822b01e4031806700c2097408a86a3006607f448088eb119a108c3b9931283fb07f447380ab11d107f603380650a323fac193832504da4844886409180c6019c030890111d623842118773232500fe35f8079118a00fc16d825d0122106448a8115822a055e0b888b0822b055c08a88ac82af019c030842301561dbc3c888d6822b018c474887d2a8a236a048c25d03020af201fc20f0532231435f9349035206ac03980792af2024408a9393030205ec2858bf708223ebc484822121762c243a186ad0d5e21b41e7935f007e058c1b58bbf2aa6055a08ac20f2af201e40fe8c7b118a0b840318115114a221c47288d5069a1af2170c95921ae1a8c4028bee822b0a6408a886d0d4215ac4b58bcc822b08c408a82df8452224a0fec079056605f48504171867621ca08ac06700c215742be4091aaf2231435f807300f2228c47a88fb11de05c447182b3066604540bc817d01225624436891503fa234a0b8c8a3030205c2107c6bf05be0b8410782e382e2228a170c07302f205f4138882101222532107c2df118a1afc9a4807907060b8414f820f17ee104a107c07300f2083c725817b1612423a170c1a904d645e452b8f7a85bf1afc03c82db04ba0af40c094a085b7019c03288a311e623d447d82d98c061f043ff950b10f10b5612e82bd857a0b1645682c18666222a15ec2bd11120ccc45442bd815631ea12ec0671126230446188bf0cee22f40c082298666220a105c343103902ae033806100ca4cc421140498aee01dc13b80410416586493682bd10b2138c2bb804100ee082c13b926d2c320af42f7811500920ccc67340498aee01043548077041602ac04f82770092062c9369619057a21642ea8c590d561fa43d686790ab608a49f4420b8416027c055804104ee09745958b4f0d2e175435585ef0fde2dac36a835316da1134a81865c84bb082c0558041145a027c2bb82c109c6097459b8b5506a60d445a885c70fed0b0628a809f09c6216427f8b54857b42840fcc2711fd2258c0c1861283171224242848705665622055c0ab0492010403b820b0aee17bc26e8b4f04ba34cc198885881571364271804100ee082c2bb825d10b22d242f783311a3101060c580ab008207e4055807704ee027c10584cd09aa2cf4268897a83f3062c05580410156062c04f807704ee082c59d84d112ee139c66640aba38613340c5820b14a2027c055818b04ee01dc268833b29cd02ae0c582bd0ba2171c05582c1098e07e2160c0ab06662a4a055c2c116c60cec26380ab09b235ea160c0770416092426682c0815701dc19880aa858335746b0833116b50af60c5833b14de0ceca7586ab0fce41a426c8bdb16fa45ec5f5418b80ee082c15e82c10bde0b145bf82d505b246043f3833b20d20b6c0558b13172a062c5be42db89b229ba16cc0770bde0b145bf82b485ab0cec4a442c585820af48e1833b09b22f8a160c2bd013e082c00e91af0bde0cec58d42bd813e082c15e801d235e17bc5a042bd857a33bc26c8cca857b2a8403b85ef057a13646738b7f19d50af62e884d923021fa41818a6e855b0ccc64140a997f202a2105c8dd04160ab4879834114de139c48e42b58ba229da157c33b19d50ab61428341162a29ba105c2851465069e2c9875282ef0cfc40b415786ce14bc0bb8c1a80bf08f402f410bab1a562202fc67f18350126160801da66e001c879801d0066017c085804902ae14bc274808682af0d9c18c8e03128a05dc0a491251ed1012618c894506ce2d4c701817702924494024410b8906041400e90f3053a0e0495a86850656363ca8241098d3a1a4a02fc05900be02f40d94033a1e64cdc24186a30d8e0e04082801d000e562414e90fd27ae40147ce961303fd007687984831d9e4cdc08281ab003a1a8c25e83812b1243f408e401da66e06ac0828483003a1a946e194ab00660c04110811c80671a9487986d321bd00760858033266e069c8798ecf000e04240ab85f1003a2bb460d969904164d1c1c09085234e0ea2105c4bf0792154412741578066001c4c14109a66e042c08480330356001c0ab82a503e708e48f141578c8a17c400e80771429042e87983168213042499b81051f5e00cc085827104de0c04ac482ad15ae54dc4fe410ba1e63b3c99b81051f5e06ac00384830542185448491ab216245940c193730a6e0aba084c6c500674cdc08281090d7e199ca9580771f5e2424137803282134cdc0d582a5020a0224ac486bf000e43cc0849278816b49d414f4071908a0a8a003c0071d9a01c2044d1a3054901c615a83a3011202d4085807100ee082a05ac0890d864cdc15a800706320e7c24b80b502ae))) (q (ReplayFast.packedGroup 6 0xcc04e80a30a821a9c0c6823a806715947219321050e1afc32580332d59013e1b38087009e5ab2035c2011c8658149908565050e0e5c35f86c1026a01ac89a809d01365bc47be8a2b02620db408b821f224600cc3fe406b8402390c1d086bf00d50b064b4895680d704d4360806b0f96544c11e42018d7e1b045998201026a0174857924d05821812100d0af16661afc92680fd0582080402d83c884031afc2b29321013a5bc4515873b16de282c10f8201074d0b062b2847300e6282a15ed12302de41d2100c41104010ade26f8b32852f135c59942958b8a0042145c2710652273c1678b8884bb1734599424b89ca2cca123c44f166508a61f583cc841f0d0c5b9418d84d646ac15041779e1e05da0bfd15f231d019e0338a6e82e305c4aab818d02fd03e60f689d48157137405540f193d22cca019c033266501b60888db900da03e2034c11114ee03f40788b568097012c034420b800a1812100cbf5267d045e619812b022e3c6a0fec36714ae30cc49641d5971e0202025c04b0b1e16347e441b5904a57920bfc6bf00ee54aa0bed07515a505c62c3817082f342748998c0082e317a45ea94310bd617a41334157ad1a09c49448d81268104ae668833b17e1045e5648362822b0cec55040eb9d961622060c2951ccd02ae2718248801f003c15b4099801e102204bc00f134d02460078098808b003c022408f801e025a046c00f0f8d022e2c38f9a81072c1c0958a5c80e75bc4322864b2dde2822033cbbb2add0196748828a80c353bc1e18cbb1b8500fe787807680730a4c8864009abe21afc2fa4005a81239e402d809b014e032406380c520563fe4032805d026a01840a6803f001e3dcc78081bd0072153473c80050326030420080eb09ea4094218841f00121c643bc86ed1bfe0b5c85640098ed61b8c20180091a9100160de91710c0e001438d87031b62127c08d406180b6017403280c51ee6031c06494091d6e01846a081631cf23adc7ed86e70e3a40ac2fe81c125ba40ba032d01d00b60324815806387a62cca030cff91cf200fe142829127e246747cf401b858e1ecc6254011822e003e0ab803f105a018400781b501561fec08a94690c3236a4413400f836a003c00d803f105a01843f486970d56172c43685d101561fec08a88532b7a526c47e400f905a02ac03087fb022a00fc0ab835128d23ddc30c800f00c636a4039400f80c200fc3ad874d022a17ec0418011001e023c045808d0c6a1f343ac870322de1d1c12583090946046c09f8e1106f1018e00d80610fd23a7441e4061815605c40bf8061022a05f400d803f0676018c04f886b0aca050c1ce8c2c80c705f43c9806280c305c40be8115003602ac0328f0f00c209dc4644065815605f408a803f0036258404f809080c302ac08a817d04e2006c354806100ca3c3c03c806712460c64735417182fa1dc408a817103aa07f42f081790416217a0fec1d50ee205e416f41d583aa05f20b8c793092e05c2033c03f003601240484063822a018c033801d0bc22194ab5886683ab04544f380aa836b0cf401f417f807e0cec430417d80e600fa0b8c03f067605c20bcc06700c210920b8c06300ce05c20bbc27112c2084a0b8c8612626219a01fc85b109a006c03b803f114a05c41a1881a82e33c3c773403f803621d434b8077007e22b40318067013e174435587e90f2605c42f0889d2626140444b8481003a226a01fc6c3007e045603b801a807f006c01f8049114900fe42d811510360cd443f8f0f1099006e00d803f103604561a1885a807f006c19d81768037006c438801b067622ba00dc6c1003600fc039c33d109a212a01fc01b109a216a019d6050159006e0558033007e01cc00d853f0229006e35f801b00c6018403281791ca209c47a14115807e00cc03986bf0036018c0308065022a394472d8c81036a09c413495c521aa397472b836d2a0a449472a88051c8e1adc25388e0822b01cc08a8325282a4fd208ac5a502fa00fc01980731b0a1afc213801b840a019c0308065085e39b464c8f8b04da09a40bc801b0c9224ac73d8e89211a3a1c35b890111fe22ec47e93190abe174c3e24073806600fc033806100ca04547368c99064a09c40bc8e7b0d7e018403380651cda46cc29f8e891d0e1adc0398900822b00cc01f841706c20acc787823e806700fc05581810bc200cc0c08c9900c601940308e5104da09a408a933b030232640d9806300ca018472882690402520420a4115830206cc99d82050816080401981152cca51740ea80a50d4650641d5824701b6481a08ad33b27260432019c033022905eeae2908f054104560d98dd503aa1fd2055cef110b60ccc42a403f8d7e00fa048c33b10d500fe03c80ab022a01cc01f82e300ce01840fe876f04b901ce031806711f623ac4618091263600cc3b78a1b119900fe01f80ab022a01cc03c817b2386228a0bdc06300ca05ec99a896304e20bfc9a489091e5a0cb433490611e3a152c797417b80ce083c45e8677117d0456031806711ea22b448088e9265614643cc88011eee21f2055c03f022a01e40bd80ab115a0b0401f80790bc22d7c14e8491069502ae03c806300ce0194055817102fe08a47a48f2d1e820a6414b82c710d22e04182956484531144114417f80f205fc22888c3069a220a0bfc06300ce01947a48f2d052e) (q (ReplayFast.packedGroup 6 0x9dc5508c511aa2354c5a586210c32353cade82ac802f027ca90807700921b0c13b80170bc20a2c34488a70c3201a4550814300661fbc3f386d520d21f8419d943917d60dc435d406980921b0c15a809f00ee548400b85e1003211fc0fc83fd050a138406f87e90ee21e4c1818449084a108428080af1a45005e04f80490aee00a4354812102c6131c2f7814309c20cd4199801700d21aac3f4844901de5ab448e8a43040604643d7416382420ccc550412182422a420a1c0490d860ad2090c09f009217bc26386c30aee00a4354911b159a5ab434885d10d5613843f48945060611241018b9701de06c4521811992b23652082c50d0031038e6ea80188153060456880a881bf1aac8c086970c5601a203dc07b054903469d1801881571314599408590620062040ceeb12c64cd486b894080f3126c1d5406b8d7e11ca021d0f10ee901060ad805c807f058461a891a802f00fc66b8017007e2ccc0218cd6807f335c0358977007e333c68f8041073e01dc02484d108cd010666b803f199e01045d48aa119b217fc8c0403f92a62cec5d48cd7066a0d0c637803f144d01ae03c806b199d01e609a86a9130a1aa403c406b826a01ac35481350746261203ccba919ae012466b80770102335c68f83411676193c04286870316121403c89810112063460e40859a3e0d0459d849d01de04142bd83351f5e08c463785e1076501062e8804101031b0c66a407f86ce045c1dc83490ffa145c7eb406f88fa13f2036ce0b02923dc2035c017126d00c632a8e0e802f00a400b803100d601dc2b28775250608e4090968d2141007e5998067068628ec51e8a46802f00a40188587003e0e7403580170cf611cc87986a9166642dc0368313041501b62eb8a76803f01b4014807700d600c400b86a9003e11cc18c856516660e742c3823b0046087c110805d05522dec1e38604803f01b4014807700d600c41ce823b005200c42c385450d520c642b28017043e0bac00f95c305523fe430c838714ae0da4041406d805207cc018406b874a00a2019d18118561aaa018cbd50051005e00b8b330d8602aa00bc029002e161c5ea40178052005c0b98076802f00a4354803117aa01dc1d2919d18da0c4c00b403180521aa41338171250500a6014803104ee0eba018c0290092027c03b8031020e00ca018c02904ee00c40358b1100d600a413b809f003a2412035cb330052175403591810fd21eb43f786d50ee200c402485790ab601dc19d86c313760212035c9990052027c00e8b2280d31a4434b8c4080632ccc018804389ba2a82018c0291666027c0188107008613a449940438052027c0188107166600744d440318052012404f8077006200ce878892304060ffc3438845246206c430a91570ab209e470b403196664cdc4d4402996325abc014801d166612641ff82408053326c599401f9666175c2e7801f14ee0a041af401780520e5c08c80330aca4c8400b86110c1e087c848806b0102448c362804300de1594308932127524e9c052829901a200c2021c535030a2c2a018d3210aca184414c821f04aa0e8c03f82b92ad200c403480fd07ce05240364031874600c41f58043099101fe2ab906300d101be9ff823a80d700a41cb93210aca005c308821f21220b1c6a58b8102fa062486f8706802f005c92f806b002e0b3c08c86c302de01bc06f917902860c8c0f7877480df143c414836680d7005c990848b1736060c7b190e302f9005e014839702324c8403586c301024a2410f8d4b2122448c2d585130a1a598c0c280e30a82005c03f406bade200a41d1839702321594990806f07d60f3c245873b0e5e445c035850f0d4e2f340bd84b51b0e01fc08692df02cd01fe168816501f901ae1cb83cf07d6159499087570e6e12bc848958d00d60b4407e406f82c64c84b7880290746046401986c5211e192c39780a300de55e403f8d8728de525c0d9406fa6421594143803300520e5c36294dd0e76437408c807d04263cfc0d185052c3e01bc0ea966705de4fc459241d583fa472a0d1c6c529ba56120b1d3210aca5bc4014839702321cec30596330c96445c353818d1ccd037e99086830d16124c28585a1109d00a608c856516664934014822d2aae213cae180df0102058a06fc11901be068c2878029045a060cae141a3805208b4ae193212aae213c08c80df21761594926850921c60754599816380e65bc402d86048053046406f81a3166600cc2b29589214200a413f839d2512144c39d866503b61b0c133830f1a5a58749d98121064e3d442598a21018a043c0b1888e8347046406f81a30a1e143401190c921c9068e9908d870232037c87282bd0346008c012924d16660b0416282011a2e098a162cb3323f214cc02e8a1085830af41b380808347009401185130b56369208cc56526420e6c2078a0b02320b2410f8d4b2b1257ec0d181891df22544234873a84030804b26849c857b279c0a142018aa24f4204ac2d1128901ae34690bb21be0c043a08a3e809f03f452b83bc806742bc35f85650e760804721960507421b04990806b00660af404a804e857b4c842b28e4307421afc15e404fa64215941438e4307421afc6c0804f05ce544c3e542bda33a0b02019c2010d7e1ad43428033045a39fcb78925f226a0ca49aa403384020e5c72183a10d82159499090a1057a) (ReplayFast.packedGroup 6 0x9de00b86c114de1a8424e839521a6040c267891c80232ed41d18baf10ae25b41a2801084cf09640004263844229ca0f7c1ef048e2b12049c093002d09765508aa309862a9a12aca83150a130c540424d9e06128c81841db83b6564c4e541db8a46076a117c4a5025508ae009812915fd081e7018201079a402a035c06b002d07fe00b85e713b9066e322819b079d076e28c89b08343010408c418ba08e0804710417d8d82005a07fc6fb01fd058e044915682a3437c7e5414d824e44c20a5d61f2b150076ac481830039049e051854081d703ac0c5411d83c20642075c17d1b024ce2071c4f91e6d02566f080631bb9013e1cc80070bc6179c35086c10d66013c24e80952b1234dc5db80db00ba0834103409580464f5c85d8dcf033a0a7c80290d9184e1fcc97e404f8d66178c36080070bbe179c350868b091201e482880dd012a058c0d08ced17ba08340978367009d02562f1839920a2179c2ef8079006612240038029012a02744f68db108f6580c8d38bdd025e083402f4095843e177c2f38029000e12243458bdd000e04bc4e7809481bb09f41128251229501ee598881480e304ac29191b0803b10540c4400d9b7a076c7634007800e005a004c02305fa438c10f8a032c59001e99b80eb0d46001c004822b24661a8c004822b0d7e001c075848307321b0418895f124ea17d42cc90bf2c76437c00e836701fa295c7cc824b1a8d002636086bf182a040c24190f1000e03ac3518009001a51343a8812724ea01c48c590a1108a0472038cdc30d46120c979815121a60e64532400d8012040c24190f10d460f1400684bb00e2434c6d2407189061a8c00684bb01d6305400483c517ea43c4003927527ae01ec038918a80f7026c613807a801b03ac60a8009078a2fd40818dc3090643c400386a3256e049c0a5814d096257c484d93d70b3e437cb4d80b52cd20d9c071824f217a03740f28e031b4e079a004c48321e2001c07586a3001a0e64ad092b70011010e0f28e04801b001c07586a30c720022003c483000e010c351800d045503ae075822f03fd03ae11786a30bbe158c14780eb266d08be24190f1074a1a8c99b839d02063054104c8952b1107f601180270ae6562413c8f270c2907a613880af0cb2186481d40dd81ba40820c5cf45031101260c5804900320e3c14e418b8302062a096ce271402375a070ce751fea0a447cd40dda05213e479c40938ac61a841ce83a30b861fb485b93371d965192034c0170d8201a435f824c80d301a400b809301ba43c42e187bf2c4901a604980dd00d220d400b80dd0b8601a435085b71a2616f206ec069002e1a842e18687090600cc35f962501c216dc2de9611059a4a62049c5c3002e01a435086c101260e7c1f386bf1582037434380330b6e16f40709611253103760498069002e0f9c35f86c1073e2b0406e85c30d4212e42b68ed924ea508c9eb822e81bb024c00b8069093a0f9c0f484b70d421afc360839f279e0e5491b9083025a58ec2b585c30d824f3ca9c93c92a262b0432491d70b7636ac2b78dc32416037415290dd2b56169c4a241e98b8642bc35086bf0d820e7c56093cf27a2029499b89a301b6053c5fd40938126005c03486a10d821afc507847313a215040c883992316120c99b8255269d024e2e180170d82024cb1295f109061afc99b9087141e20fa049c0170d82024c0fe8017297607a42e1801700d21a8484186c10d7e082476c8a0f0266373c24d816083d3005c360807703d107f600b94bb21061afc12e89d101c6098c13381fd1efe13e479142679ba213e46ef425d802e1b0403b8a0f04ba58b401180dd22ad098e6f181fd1f05097600b86c100ee283c76e89d10a82041212ac18321a507a648981b703d101de35f801680d301dc12a806880ef095419d807684ab1afc054c0a914ed09361d1867c815302a4120c5c522e902a605483a32d6502a632780a908e60e941c6423b80661272054c0a9074608ec1208a710b8a29ca120c46b14ed08ee23588b914ee0cec116c5c5155502a636080a88443097453b40a9815209743618a7680a30f44028404d87a20132029c3d100a5027e1e8809e81030f44040421387a20ed2105c3d1077508061ed8b3283fb0f7459941f987be2cca0f9c3d9166507be2298b3283cb0f8459941db87ca2cca0eac4d3166506de2e98b32834713d42a1419189ea14fa0c6c4f50321006628780188317144400c41898a2600620c2c4110031060e0c480188303060400c417d892600620bdc48b003105ce0f2828c8007028c0014079870a01e20b8c153272904a62c5812882c73e146cd414389962cca068c5150a320342090caa315c20d445414119849a2cca076c86f2949037ea04805d029a06da057c2ff186d005e00b952a8153005c49a409f802e13c2040c01709e501de00b8a7880d3005c5584049a7260062019c485003100a6a0490992349005e03b80172a4200a453191a906863c3c4ed4029aa4201dc00b95791945005eb59801704ee54842bb802900ee012404f80070d86467c34a82b304de15cc054803304624e945664033853e03b4151401780921b0c15a801704ee2a7c00b82772b2e00cc00b8077013e548413b91810fd21e4c03485e103f200641fe92c92626148c0b5833b01022f3a034c01704ee0ccc5474033802e548402480770d86)))) (q (q (ReplayFast.packedGroup 6 0x1afc1fd8baf176a179c8738bb0810706747bc406f802e01240458029068e01bc0ee882506ce28c4a0a82cb02e2020c4fd808f1d9e4d7c191813502aa1a8c132868d0ab602d405b851f0a3a27542a48f651d463d6c6f080f7013102de7c380f914c502d600b80291d9e05549af851509620a5c00586bf07f6179c2e1827d21f21fec3d685792d5d023e0148a3102e20d9c18e8825059e0b2c15381dd20de50540898347011e02dc05a85152a0a0bd41868a5e816f322c19740b582f60062047c5450a3206447a58f871d8a401c7e88fed20aa06ec05b8195243e035c01d821b0e2244fc317808e810700a40378a3102e20d9c1a38049011629a40d8816b030245fc52f406f8116012404180b501aa005c0b583470a8a0d9c5be81810a320474ad486bd0ff62f6c3c986a300de12ea06ac1d9262205ac1a385450986035409a836706da0c740c082a70596146408e917f1d8a3c5c7e88fed16ee5a0419e821b02fe1c0206ac4db123902d60418049011615144fd84c3016a247410680d513ea49cc07040b58a8a28c4714829702c229ac00b81d906da0b3c1658367282a38ec98886a304ca002c35f81ff033e12ec08e8183129e054405a866d01da3ea2041c08b010627ec09484c30a8a28c47148367063a04d41a38a63067e27c406c8ffd12ca0c3478b82f50e7e0cba06cc34722fe069a06ac1eb01e63a8a041c04901161514041891d099e035406c87f1003103662a2868b02f653948de40d58a8a146408e8ec51e2e04dc09c8f8715963882041c1930092022c2a2813506ce0c740418519023a3b1478b8f4b01aa3ff49c484c301fe1c3a041c3670a8a3bb4a82868b03960062024c08b0a8a00a4041922906ce05b406c81c303960124a9041cb802e05bc0f0918b0d4605ec25e83891be5070e06c816d010600a409d891d02b248a404589fb09860d9c18e81a793aa069c0a0819d1e49069e76b819d83da298a0a0c1c3028103660b68083005204ec48e8367063a0564914808b0a8a146406c89fb0986047400b8f171f0e3d2c7fe81ed15461a8c859958d021d03660458519010628c40c980d9033a41ba06cc017010600a409d891d06ce064c045851902da0c740ac92290a8a0cbc34586852cbe1afc0ce836d03220a9c1678f1714b63d2c7e88fed20aa29dc06c821b0c3a1c420cec16d010600a409d8367063a48a404581e11e2e3d2c7fe84c314d105b60418029027624741b3815b0116151498881d9282a493c0c98181035614640c88e211d16401c55e8fec8283217406c881e810700a48dc8082827704d4094c3110051047e4788a628107005c014891d023e014404582970106056c35983fb070200e41fd8381249e437208fc91d010600a40ac814f1e0e3de418e808b14c629a452f81ed098627547fe8f41021345fc0c04083802e00a40ac814f011601947bd851514d2297c53082f9052e130c1858a6b048a002c35f81ff010629da070ced7027604fc751408b82fa29ba041ca7121ce29ca032cb752ad90146550835116f9004600889d48053005c014808b0bce54841428065000203841fb80172032020c7cd821700ee29dc014808b0bce0504704802f00a21b5c36c91370d9a05b411a823705061182070c08b07d200a2045c01700ee020c014902b0d8257c43b286b501161a042c44083802e1afc00b80290eca005c041802901c240ac2f690d104860a14084849f023e40a40949019097e4fb421f823f03ae05ec10a821f043a06347f08001063a1694158918f0e6a456c105859324be40b2094c02901c20fa4815411f802e00a436086a3093e17b404188c520420fa41218285010600a480c843906fa08fc1098215043e087485d875f1fc2000470b915f05625b02084c08326be005c01480e1205617b47488efd24f2090c041823f043e088c08f9029079e1d2480c84a502121cec322411f9fc2000477e82850282072c25181090c8a17ec726864b0e6a0b3c3818a13023d0426095902d0c2204a2070c0170052170caf881088107005c0148765010657c481580e1021306947488001079e40642c8917481c3005c01480830d6a1a04360902b2be21d9435f8589011729dca9082410511020ea90801700521d9435f80831fc2022c397902c8117005c7f0802914f61afc53b87650026188413896ac8107005c14280290eca020c03280008107005c0148a7b0d7e29dc0418f9b0432170c79c814101161b5c02883f71c11014601780508107005c01485ed0b861afc79c814124f2434412182852b12085410f821d1fc200040418e0914ee29ec04586d700a6358c0598e7505363fd2045c731226e097c726810923e5020e1fb8029802e020c35f863d01165024014895f002e020c31e808b0052502435f82eb01c218da014c0290485022e7048201203209dc00b80831c12080480c863d245d020e926901904023824a04801703e6080470486bf1cea016c81592eb1fea0274b7885f5205a022c2c381a70002096c0ce8a2b0026020a13fc51914f5052615b824b049105060a481411c1105269258f6f026a04fc0a28efd2c1e3aca0a0c1491ede050477e9125028e3aca13bc0071b61004600b86c1000e09dc008814314dd09f65c28b8b0e522e1a13bc33f154500461cf8007067e2a8c5d28b7700ee2ed40088bb106722e4413b868b006613ec53a86430ee9) (q (ReplayFast.packedGroup 6 0x1924a9091eb1a520fc43e740758d1606c40d98075155d024e05f80cb01070224a9040498112399a020cec32d2d00de0c581e500c63862016c0770be9005628b863080230d9c1a48c3315b100360088a7b001a03f400a82b701050056003824b03aa2b62006c07714ee004401491e7001a010400a8007020e068401681b701265aba016c02923ce388c1008db12091005653d8083001a012400882972b01004600680290022037400a817d23ce29ec7118049006e53dc016401581ba003400a802881bb00a4006927d0022003406e80ed1b9903760088007001a00a40be80dd01ee5aec71280f91c4229ec07986b71bc2384c0ac957d13e503e600380e1008e01dc53b8f7d024e0bc46fe40f78052479c1fd40dd82fa001c6f880dd1bc204fc07e810703ee0c1c70980f302de3882079c4a30a922b62076c0072bf200a2070c0072489037601481590621013e03b9146802f013c00b40db83ce005a005c00b002d03661ab801681af18f400b40d58afe005a069ce43002d02de61c8016816b1d9400b40b1abe2005a04fd355002d0236857801681031abc00b406f8d46005a032c6a1002d01462ef8016808f179c00b40358bda005a017c6b5002d00560ad827a802300a4188801700220194023800d00520fec1c086bf0d5e0bac00a839f020e040c24d8208802b003453d8049002a05f401b4015802e019453d800d009200a40ac814f026a004400a86bf03fe309ca0a802d1fa63e2478c8d45208100b600b86bf14ee002c19d822d1551004600b801500ca0044023800d00523ec453d813b01fa053c0ac83fb1de63d944f5838111ee014c7ff86dd06ce1c7486f86af005a012419d820e805b001c081849b1b9e491200ac0650022003400a80171d42094c3508023044e1afc06e82ea802b011c00a80170d42584435f83fb070216b4ac69589044e094406e89cf1ccd00564158fff04e6295a008c0350022005453d802d016600bc6af86df0e8a1b64366834100dd005600b86c1002200d40068a7b002a00b401bc33b04b9005600b80b3005229ec0168311026a014c36f874502b2053c155800b0d7e29dc00a8243050a478200ac0b300520c4409a80530dba1c8436b91370dfe0aac01b8ee31ea623dc0de8fa3011a014424f811b013e00540b996751ec6188c7d4405186ee0972008c017006a02cc0068029092e001c028813b01fa014c0a781590dba1b0439080111dc63d4c04088f702e605bc7d14011816600d4006813b00a61b7c3a286d90d9a03f408383a314f65abc008823300dd014601491b9002e0e8c014800d04860a1411f821f042a00d415580b301fa014c0ac81070dae1b7c36087310e8a0b7495580511ebe0cec07c4035806a019402383fb001a126c1ca80070052491400b839f0d420c4408181070412548201ac01701660b4c0068029016200d401194b3021e04d40a781590d82014c36c86dd0dc61c7405a8225053e548205ac1931f263d6c8968c232b9639a47e18fd1035604740e54035802e003405880b50bce0fa412b80b300523e4c7e4802f1abe1b5c36c86ff0dc602dc09a814f02b23ba47ad84a5037a046c01a80d3087242847e740b5801a02c40598047005202d47c9802f1abe1b5c36c86dd0dfe1b8c38e80b7026a053c0ac83fb1dd23d6c53d8381037a00b4041958901a61f9419d84c30f0502de07e8111021a064c06d912d1dd239a409e81ad1eb502d612b8017001a011c35083fb070216b408540b1802e003401482d3008e02c48f38fd3034a02d435f800b14ee194c7ea80b721224b541fd40b78472548205ac23f048643441d6821f27ea043a058c017043a482c2c28e910d42563484840518666463a006c01700a20032037c0b30556478482c400d94f6005c360806f0106003426191c4801b29ec00b800d01fa01bc01680830d820cec26d8aa6801b005c058807714ee01bc006802914f600b449686a300160cec55490e715560d0c1e194f71db254844ed815d24224d641d640b194f602c40be91c4816301bc01680830052136c2a48519066a03f475181531d2605041a18e9b067646a40c089da80df005c003823b0d821eec762806f04fe2b62037c52314f5003600b8029001a01ba04cc5872cf9023e00b8381258636c42ef8007075500362e18099011e3ab484c800c813307cc75f408f811e170c9268db10b1616cc753800d093e00a402e805b026a055404d8e9323b2078c75d408f85a6170c33982751d9102161c0924d216e001c0ba4083822a00b2037c6b31d8d00b600b802d0116298c53484c3052e29ac00586bf14e229dc394833d14e629240ff92070786179ca7b876d2c22582c14f4065802e01463598028805b01bc024808b0a8a00a40168153134a074448e85c100ca3aec0a38e12805b020c0c9806f0092022c2a28029013202d402891b9013215140c980b500ca02140d8816b1ada1e543c2947700ca02140b58d6d0f261e9c2a781bf052e247401481550326023c71080b1005a013436e871d06e5023e00b829726be1afc005802902aa023c8b1835107f6179c13e40b580523aec7bc903f03be051448e81551c2602c401680b71e82064405a40b7a6be458c462849f206a4e7481e40b581ae03ec4c540998a2a146404280651ef5020e037808b005215146cf89d5023e020a047c017052e130c55184b10016) (ReplayFast.packedGroup 6 0x5bc0824015801a0014018822902fa00bc342801700ee00ac53d955303e248ac92496f114623df408b8089015a00b402b8d15047e04ac5fe84cf00bd00460068005006208a4014801700aa004410f823f09720e5c01a800d02fa00bc3418077000a00ac0ab8269003a19140da87bb015a04ac03880150c2d0046006817d00220ff401786810d0a01dc002802b14f618549ad8645015a04ac01a832f065205aca948180806b027c017403187ee005e00680312132005a018c005001a01dc0be8042800b003403b808d008e05f4002824f213200a46d88036800b05f40468047001a0012015c02b2c2200c401a80d700f500d601580312c223a4414f402394f6004c0114031857e013a015d611038a035c1f8807a8047295c80a402183a6077400fc23d02ce03f2007c07714ed003600680b522ea01dc53b9521050a003406980210162170c0be8a7b0c425acc015801f238a08c43da894300760dc4007401f805652a478a815f238a18843ec87fb06b24b1c1b88a9e801b01dc0be80b100de008ca04808f2106016c02e9727005200344d180df024a4284217801e804702c40be80070042026403b8a7700460214014842d054a5482011c0b1088a079401b8023079600c2010c17d00ee001c010824f0052426402480d713ee5a5c1d7803500ee0bac6c2817d00ee001c3f98168806b01dc0be8021049e00a484c80070092035c1d782eb181224e4020402180420b4c05885c300ee05f453d8a770057188432d87d720d246a4a5491c501a25042010c0b522e9005e0be8004802b01dc01a8ff68023004401e8005016a01dc00a8017008a4f4456093cf204601d4052934916b2029c06480cd1cee01b470580210056013436b809706da4042022c00500ee02d40088015002e00a405d8433008a018c00082ab00e601d47be8051029a00842a0872d03be3c0a03ac64b206101ce0028077016a018c000803d024e40c481186452b8a497c2fd8fe32022086c3998f3b26be3bfc3e184a51505018e0318127059a40c2031c0b504b10116014800500ee02d40088015002e00d632a8a7680433dc47b68127118a05bc2a08f1f1ed2077c7688259094a427c00040179fee3df49e8814d00a205bc2a080291ec23fec7f881df05761cb477740158022001405a8077094204ac00a801700522b0432595131ff63d842a48d7f0c42360a00ac005016a0044250812b00ee2b7c00a8029002f151c56c4015816a01dc560864b15ba0fcc0564011800a3fcc008802900ee02d4560864b203e0fcc80e8afb04cd00467f9800500ee02ec00886570caa407480f804700ea5bc40288001203600ec15584350a8e2b14a808017202e107c00a8e731ed601f484b81c1008a064c702871721d1005e32285fb2b8a497c7ef900b039a1baa00ac3fd083e39cc03e81a901c60052008c0110a9a151c7b5945d2035005680b841f1ce625bc0d4823b03121a0c1c2802f006a0eb2008ca6f00ee0aba002c017281201dc0088473005207e4031800500b60174b93808f1efa00340108e73203615345628247083e01e46bf901722ae00547a2818517e9004600b908300b6017401480c5001a36c40108d370a9a004456c401780ee005c021c0730052010c08c4073879a11cc213842d010e00440a480790256088404985f50b0201cc30784f70c36407c1008e0e8127409473c901d038e3832043c3a5015217d480e82011c1901e60088d61052e35fa00bca771b62023406b8017006e00a4507854114f6021421682a5010e080470580791bf1021e7f98079203502160f784730051005e93c83a90486005cb3e408383360f3203ccadf0a36540a03ac2cd0c95017e77f8f71203612944864057868e036c0c7832904b602b2028c1270c95010e0318057008501260f28063249a381201fc0b101b60ee42618a52805b0d9c0164023805207946fc402180c63daa006c00d14620a4a008c0ab02860922006c00d017a031c024400d80ee004401085f50046004401f800d004e161c0509520808303f415b8a24807f01dc00682eb1462169201bc1e500c63812008c02100ee00449db8007007e0462008c02300220034aab911f0042027403b864b165e433401390df169900460109697000e020c08c400d80ee0084006809d0c96004488480272172026c011813304b205f42a0802d94ae045a008c00700be5a5a006c09b013a0d9401380212172024c011817d00a200b4099854100820584008803701de00342a58084805b00b4003805f81824eda028c02d02fa01dc060847280830c44103823d010d00b6010802c807f05f42394021808201440138021216e001cb4b402180ea010402880770126026cb4b8079000e1ea40198161186a00840be805f0346076c06780c3011200fc7fb408583ca025203ac0270046370c032868d21be4a0c01380231b86019434690df27ae42ec733809b013a34a415140418046370c0328041220642ec04285bc80830194065800700ea02340118dc3012601042de84ad021e0082020c0cb000e0102065c06500ee01d40118dc3013a009c85b87970eda58448a5877480eb1a2c03280231b8601dc049809b013a009c03a80cb216e1e5c2db96112532273c46540cb812601940118dc300ea05ec0658083819e030c04140cb8136008c0c68077019609e407a81fc8197019404d809d0046))) (q (ReplayFast.packedGroup 6 0x5dca90400da352001c1218271002e423c0cb925f06510026006818102d61464a2a8d6c800b00148d440038116000ca544005800e004405b83810009000e000800714f6000c59c906b1cce28b492e8039068e0022001d1a914f6047c52f80010a8a001c53d80110d3a000c006800914d10036871800a800729dc0038a7b0022009493c839b1e1e000c6c0866d00ce098c395400bab12443408081af015e28c43d9400982d60422001c001016e0e041d3800312b9001e53b800114f652a4a9091a9000e002c19d8aa9264208140be8aad153e0024553400b800229c4990820502fa29d45338a6f001353240c080ea800f54841428a7b000e29fc4178009052a2aaa004c0010022001c2bb952102fa2a9c00581b70012018412e400b8002001c5318aa1235252a4a908a7b00162a7c18184510fb21ae40f48aac8017001ca9094a914f617dc58b8aac800f15dc8d4952114f60cec08f8a5f000e05f4537800b0019001e007800714e5003634e833b2a4252a4395818708a20b4c5c98a6680170004008833b14d215dca9081b70b8a29cc0048061098629aa003c6190c3a2ca2002c19912ba0364001c56300ca5634001800b03920584091814a800354840088001001a000403b84b9004e0e8c0048015073e004c0be8007000a0c5461393c912b61ea42a083fb1c3a0b0c2dd802c800b000403b84b90746002400a839f002605f40038089138201f423c90f5140a56941fd935f173e19140168293068e29ec53b8005051100560709521002200041e08003073e0e8c009801500ee001c25c83eb0ada00242dc801900360274051807d0f523c2a00dc00109720e7c00a80770c922814137889525323c9c019401980020e7c00a8077000e022461387a916f2058424d88948003004c00a8077000e0044a908001003215b400e800923b5000600d80072a42004c08c8001213250240b1401d80ee0044a908013002a00642b680090b79006e03b80112a4205f412784731a6e10b404440198026001c1d19465073a036200bce4b04e256cc18a8814801f1884007400d801a1274a908489072a562400b826d2351005e00b801b001a127403b80112a420064345823b073e0e8c003800307e60f9c292817d00122b044e7807e802f004400b8003000e004c3e5401b801a1274244839500ee5484ac4868704760e7c0018f27229a1912006c395000e000c1e791d5001900060d080008033054c000401782ba000200ac08100010036006839f072a0e8c009940f073e01dc0be95128027479c000400d8002001c00180590026000400a805909360564066842700d22bbc0e7818923ce003200ac0150aae474a006c12d0402003200ac001000e01640018013a3ce0462001c00123ce01dc0be952100061fcc84e80150032192400980168033391413888b520c9005e032817d2a4201dc0048015000642743f98649121e16e40bc856f017e0a948688f5480270194009401580064a0a009d5570ac6379a001c0012a42019403b801102b2054c0099093000615bc2b18929035208fc0fa4013aa4200540d480132c2203a400b4013800200440ac806502a600540d4892903f6535c00985b901ce019403b89290836005e19691a8802b000400881fb00ca054c0ac94d72a4201dc15096110026106c2b188032a41004e032856b0fc500461888000801b411482684f91e8d0026b08807b057e44148a5400180025482002c63b22e9000600a800d00224d7c0048077000a29ec000961b025e04c4afb80e501460cac32580fd1d6a295c58e4001802a004403b802b00020014142800d0026006400b8c27211e04cc01283cf14ae008c7ee95bb0bf61f4a00bc019002604d400a8009002e00ac0008005050a01dc52b8e031fe23f7415580b30436014c36b873104c217ec32280228033004c00a80110012005c03b8005005600343978019004a0b9c09183cf0046295c13590650171006609a8077000200ec00681330372309c0e8807714f629dc52b8e03202a3fc47b48627012202cc36d805280270054006801126be005c03b800514f60cac19682fd04e21cbc0be84b90026095412e835120290056006801126be00245188c8b288e0d9c00d832e8023002403b801114620c54010801f002a41bc0b280191c5206b41504019840652a200ac021003e05f41084011801201dc002801102fa005461d801e802b0034002801100ee05f402886450106423c004802b000205940b3801513c639140d6909c802b059c0b2813525be295c7018ef71fe23cd48059011055602cc48f4011802200340029244802305f40158005002a56cc0008011001201dc006801928ba007a00cc00d14f6004c1268120802b000452b8011801a3bdcadd822f2015002600480c7002e01dc6139081282a3874002908f0056003400880152c3e4d7c099832d004a0f3c1fb800d14f602b409587fd260a006200ac0770012309c70e8011018e4204a0a8005211e00ac00692eb045200bc770802c802300340be81268013005c1fb8009002e01dc002800d14f600bc0be868114ee0a94607922b017a0a24008839f01aa01f2008c25504ba0d4419d863b14e500268418031005e1a04342868302fa005c03b802b00020014006801500220e7c1d0823f043e02249fa842b0c2a19140048367007e404c7f88afb2029002610f83290012) (q (ReplayFast.packedGroup 2 0xceca90800524f2003c30c861d2b7a2ab2004d5770005000600091a902fa000c53d80070022003411595212952002c93c800f150a2a1c54086990011003e000869d06762a840048aa6801700040088007000605f400694a9235254843228e912aae081400580251b0203c4035926f00961182006d1a9001a) (ReplayFast.packedGroup 0 0x1dc00994a9000246a40be800314f629dc00380110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42467 : (runProg 6 (evenMask 217) (s42467,get4 s42467 0) p42467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h103 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s42467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,Z7713,(R u1 Z3 1)⟩,⟨Z795,(R Z4946 u90 90),Z795,Z795⟩,⟨Z1885,(R Z5398 u90 90),Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6837,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4374,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1074 u69 69),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2095 57),(R Z5531 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z7019,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z467,(R Z4727 u127 127),Z467,Z467⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5187 u20 20) u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5646 u96 96) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3424,(R Z7255 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z4834 u96 96),Z635,Z635⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5319 u90 90) u91 91),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2589 98),Z5800,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3696,Z7469,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4086,(R Z7754 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4979 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5424 u91 91),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2830,Z6875,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),(R Z4442 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2194 44),(R Z5592 u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3046 121),Z7075,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R (R (R Z4755 u20 20) u84 84) u96 96),Z519,Z519⟩,⟨Z1484,(R Z5206 u90 90),Z1484,Z1484⟩,⟨Z2412,(R Z5671 u127 127),Z2412,Z2412⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩,⟨⟨(R u30 Z664 30),Z4857,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 Z1750 98),(R Z5338 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2646,(R Z5871 u127 127),Z2646,Z2646⟩,⟨Z3754,Z7532,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4177 u20 20) u84 84),Z7789,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z915 u66 66) u90 90),Z5016,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u7 Z1996 7),(R (R (R Z5442 u91 91) u96 96) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z6898,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4543,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5135 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,(R Z5611 u96 96),Z2241,Z2241⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7155,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4783 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5242 u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5696,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3547,Z7365,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z4882 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1794,(R Z5356 u90 90),Z1794,Z1794⟩,⟨Z2665,Z6746,Z2665,Z2665⟩,⟨Z3801,Z7598,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨Z2068,(R (R Z5493 u91 91) u127 127),Z2068,Z2068⟩,⟨Z2910,Z6937,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z422 65),(R Z4619 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1206,Z1206⟩,⟨(R u44 Z2258 44),(R Z5630 u96 96),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3359,Z7208,Z3359,Z3359⟩⟩,⟨⟨(R Z594 u108 108),(R Z4806 u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1577,Z5277,Z1577,Z1577⟩,⟨(R u57 Z2518 57),Z5758,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7434 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4914 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),(R Z5376 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2695,Z6788,Z2695,Z2695⟩,⟨Z3833,(R Z7647 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3997 u96 96),Z7725,(R u1 Z7 1)⟩,⟨(R Z805 u96 96),(R Z4950 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1897,(R Z5403 u90 90),Z1897,Z1897⟩,⟨Z2758,(R Z6843 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4407,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1078 30),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),(R Z5550 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4738 u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R Z1362 u28 28),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R Z5650 u96 96),Z2336,Z2336⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨Z644,Z4838,Z644,Z644⟩,⟨(R u65 Z1698 65),(R (R Z5323 u90 90) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5814,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3727,Z7481,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7760 u28 28),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z853 65),(R Z4983 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,(R Z5429 u91 91),Z1954,Z1954⟩,⟨Z2834,Z6884,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2226,(R Z5596 u96 96),Z2226,Z2226⟩,⟨Z3071,Z7116,Z3071,Z3071⟩⟩,⟨⟨Z532,(R (R Z4761 u20 20) u84 84),Z532,Z532⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5210 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2422,Z5677,Z2422,Z2422⟩,⟨Z3501,Z7313,Z3501,Z3501⟩⟩,⟨⟨Z680,Z4865,Z680,Z680⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5343 u90 90) u96 96),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2651,Z6719,Z2651,Z2651⟩,⟨Z3763,Z7560,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4186 u20 20) u84 84) u127 127),Z7825,Z156⟩,⟨(R Z938 u20 20),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2036,(R Z5450 u91 91),Z2036,Z2036⟩,⟨(R (R Z2875 u103 103) u127 127),Z6903,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4567,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5145 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2246 44),(R Z5615 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3319,Z7166,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z564 44),(R Z4787 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1554,Z5248,Z1554,Z1554⟩,⟨(R u44 Z2461 44),Z5703,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z722 7),Z4887,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u103 103),(R Z5361 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2669,Z6755,Z2669,Z2669⟩,⟨Z3808,Z7613,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z247,(R Z4286 u90 90),Z247,Z247⟩,⟨Z1051,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨Z2072,(R (R Z5508 u91 91) u127 127),Z2072,Z2072⟩,⟨Z2914,Z6966,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),Z4639,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5175 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2262 44),(R Z5634 u96 96),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3380,Z7222,Z3380,Z3380⟩⟩,⟨⟨(R Z598 u108 108),Z4816,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5291 u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z5771,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R Z7444 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z770,(R Z4921 u90 90),Z770,Z770⟩,⟨(R u98 Z1847 98),(R Z5380 u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2703,(R Z6796 u28 28),Z2703,Z2703⟩,⟨Z3859,Z7671,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4022,(R Z7738 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R Z4954 u91 91),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1914,(R Z5409 u90 90),Z1914,Z1914⟩,⟨(R (R Z2767 u118 118) u125 125),Z6849,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4423 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z5105 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5571 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4744,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R Z5197 u90 90),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5656,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u69 69),Z4842,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1704 65),(R (R Z5327 u90 90) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z5852 u127 127),Z2623,Z2623⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4138 u20 20) u84 84) u96 96),(R Z7767 u28 28),(R u1 Z40 1)⟩,⟨Z864,(R Z4987 u96 96),Z864,Z864⟩,⟨(R u7 Z1981 7),(R (R Z5434 u91 91) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6888,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4467 u96 96) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2233,(R Z5602 u96 96),Z2233,Z2233⟩,⟨Z3106,(R Z7128 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4766 u20 20) u84 84),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1499 u125 125),(R Z5222 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2427,Z5687,Z2427,Z2427⟩,⟨Z3517,Z7346,Z3517,Z3517⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4869,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5347 u90 90) u96 96),Z1765,Z1765⟩,⟨Z2657,Z6726,Z2657,Z2657⟩,⟨Z3780,Z7583,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4218,Z7832,(R Z165 u20 20)⟩,⟨Z956,(R (R Z5064 u20 20) u84 84),Z956,Z956⟩,⟨Z2044,(R Z5454 u91 91),Z2044,Z2044⟩,⟨Z2884,Z6920,Z2884,Z2884⟩⟩,⟨⟨Z386,Z4594,Z386,Z386⟩,⟨Z1177,(R (R Z5152 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u44 Z2250 44),(R Z5620 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3328,(R Z7192 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z577,(R Z4793 u90 90),Z577,Z577⟩,⟨Z1560,Z5253,Z1560,Z1560⟩,⟨(R u128 Z2488 128),Z5714,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3606,Z7404,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z736 71),(R Z4903 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z5366 u90 90),Z1818,Z1818⟩,⟨Z2677,Z6764,Z2677,Z2677⟩,⟨Z3823,Z7624,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z271,(R Z4307 u90 90),Z271,Z271⟩,⟨Z1058,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1058,Z1058⟩,⟨Z2076,(R Z5514 u96 96),Z2076,Z2076⟩,⟨(R u128 Z2924 128),(R Z6992 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z452,Z4654,Z452,Z452⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5179 u20 20) u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2267 44),(R Z5638 u96 96),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3386,Z7241,Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4826 u96 96),Z620,Z620⟩,⟨(R u30 Z1608 30),(R Z5297 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2550 121),Z5781,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3672,(R Z7450 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z777,(R (R Z4937 u90 90) u91 91),Z777,Z777⟩,⟨Z1854,(R Z5385 u90 90),Z1854,Z1854⟩,⟨Z2713,Z6813,Z2713,Z2713⟩,⟨Z3866,(R Z7688 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4070 u96 96),(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z4965 u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u69 69),(R (R Z5416 u90 90) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,Z6866,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z4434 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5113 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5588 u96 96),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7061,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,Z4748,Z514,Z514⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5202 u90 90),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2404,Z5667,Z2404,Z2404⟩,⟨Z3470,Z7285,Z3470,Z3470⟩⟩,⟨⟨(R u30 Z655 30),(R Z4848 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u98 Z1743 98),(R Z5333 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2642,Z5864,Z2642,Z2642⟩,⟨Z3739,(R Z7522 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4154 u20 20) u84 84),Z7780,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4995,Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z5438 u91 91) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,Z6892,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),Z4486,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u108 108),(R (R Z5607 u96 96) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7136 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4775,Z548,Z548⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5237 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2440,Z5691,Z2440,Z2440⟩,⟨Z3524,(R Z7357 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨Z1789,(R (R (R Z5351 u90 90) u96 96) u127 127),Z1789,Z1789⟩,⟨Z2661,(R Z6738 u28 28),Z2661,Z2661⟩,⟨Z3793,(R Z7592 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4262 u90 90) u96 96),Z7852,(R Z189 u66 66)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5069 u20 20) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2054,(R Z5474 u91 91),Z2054,Z2054⟩,⟨(R (R Z2899 u54 54) u64 64),Z6926,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5158 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u44 Z2254 44),(R (R Z5624 u96 96) u127 127),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨Z584,(R Z4799 u91 91),Z584,Z584⟩,⟨Z1569,Z5265,Z1569,Z1569⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5752 u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3613,Z7416,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4907 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1826 44),(R (R Z5372 u90 90) u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2689 u20 20),(R Z6783 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3827,Z7631,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z293,(R Z4343 u91 91),Z293,Z293⟩,⟨Z1067,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1067,Z1067⟩,⟨(R Z2080 u103 103),(R Z5519 u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2941 57),(R Z6999 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R u57 Z1242 57),(R (R Z5183 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R (R Z5642 u96 96) u127 127),Z2310,Z2310⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z628,(R Z4830 u96 96),Z628,Z628⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5315 u90 90) u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z5796,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3690,Z7456,Z3690,Z3690⟩⟩,⟨⟨Z783,(R Z4941 u90 90),Z783,Z783⟩,⟨Z1863,(R Z5390 u90 90),Z1863,Z1863⟩,⟨(R Z2718 u84 84),(R Z6829 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3881,(R Z7695 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3903 u20 20) u84 84),Z7715,(R u1 Z4 1)⟩,⟨Z797,(R Z4947 u90 90),Z797,Z797⟩,⟨Z1893,(R Z5400 u90 90),Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4379,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1075 u69 69),(R (R (R Z5093 u20 20) u84 84) u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2112 121),Z5532,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z7020,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z470,(R (R Z4733 u20 20) u84 84),Z470,Z470⟩,⟨(R u30 Z1305 30),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2321 u61 61),(R Z5647 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,(R Z7256 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z637,(R Z4835 u96 96),Z637,Z637⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5320 u90 90) u91 91),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2590,(R Z5801 u127 127),Z2590,Z2590⟩,⟨Z3708,Z7471,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4094,(R Z7756 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4980 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5425 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2831,Z6876,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R Z4443 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5118 u20 20) u84 84) u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2196 44),(R Z5593 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3047 121),Z7077,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z520,(R (R Z4756 u20 20) u84 84),Z520,Z520⟩,⟨Z1485,(R (R Z5207 u90 90) u127 127),Z1485,Z1485⟩,⟨Z2413,Z5673,Z2413,Z2413⟩,⟨Z3491,Z7300,Z3491,Z3491⟩⟩,⟨⟨(R u30 Z666 30),Z4859,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 Z1752 98),(R (R Z5340 u90 90) u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2647,(R Z5872 u127 127),Z2647,Z2647⟩,⟨Z3756,Z7534,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4178 u20 20) u84 84),Z7796,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z5022,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5447 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6899,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z364 71),(R Z4551 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2243 44),(R Z5612 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7156,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z557,(R (R Z4784 u90 90) u91 91),Z557,Z557⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5244 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z5697 u127 127),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3548,Z7367,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z4883,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,(R Z5357 u90 90),Z1799,Z1799⟩,⟨Z2666,Z6747,Z2666,Z2666⟩,⟨Z3803,Z7600,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4278 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,(R (R (R (R Z5075 u20 20) u84 84) u90 90) u96 96),Z1047,Z1047⟩,⟨Z2069,(R (R Z5498 u91 91) u127 127),Z2069,Z2069⟩,⟨Z2911,Z6939,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z424 65),Z4623,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R (R Z5166 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2259 44),(R (R Z5631 u96 96) u127 127),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3373,Z7210,Z3373,Z3373⟩⟩,⟨⟨(R Z595 u108 108),(R Z4811 u91 91),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1579,Z5278,Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z5759,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7437,Z3647,Z3647⟩⟩,⟨⟨Z754,(R (R Z4915 u20 20) u84 84),Z754,Z754⟩,⟨Z1837,(R Z5377 u90 90),Z1837,Z1837⟩,⟨Z2697,Z6790,Z2697,Z2697⟩,⟨Z3835,(R Z7649 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R Z7734 u28 28),(R u1 Z9 1)⟩,⟨Z806,(R (R Z4951 u90 90) u127 127),Z806,Z806⟩,⟨Z1902,(R Z5405 u90 90),Z1902,Z1902⟩,⟨Z2761,(R Z6845 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),Z4411,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5552,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),Z7028,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u66 66),Z4740,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1363 u28 28),(R (R Z5193 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R (R Z5651 u96 96) u127 127),Z2339,Z2339⟩,⟨Z3441,Z7263,Z3441,Z3441⟩⟩,⟨⟨(R Z646 u69 69),Z4839,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1700 65),(R (R Z5324 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z5815 u127 127),Z2613,Z2613⟩,⟨Z3729,Z7482,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7761 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4984 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1957 98),(R (R Z5431 u91 91) u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2836,Z6885,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),(R Z4458 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2228,(R (R Z5597 u96 96) u127 127),Z2228,Z2228⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7118 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4762 u20 20) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5215 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2423,Z5678,Z2423,Z2423⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z683,Z4866,Z683,Z683⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5344 u90 90) u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2652,Z6720,Z2652,Z2652⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4191 u90 90),Z7826,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5059 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2038,(R Z5451 u91 91),Z2038,Z2038⟩,⟨(R (R Z2876 u103 103) u127 127),Z6905,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5148 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2247 44),(R (R Z5616 u96 96) u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3322,Z7173,Z3322,Z3322⟩⟩,⟨⟨Z573,(R Z4789 u90 90),Z573,Z573⟩,⟨Z1556,Z5249,Z1556,Z1556⟩,⟨Z2463,Z5705,Z2463,Z2463⟩,⟨Z3568,Z7389,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4888 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,(R (R Z5362 u90 90) u127 127),Z1815,Z1815⟩,⟨Z2671,Z6757,Z2671,Z2671⟩,⟨Z3818,Z7615,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z268,(R Z4291 u90 90),Z268,Z268⟩,⟨Z1053,(R (R (R Z5079 u20 20) u84 84) u90 90),Z1053,Z1053⟩,⟨Z2073,(R Z5509 u96 96),Z2073,Z2073⟩,⟨(R u128 Z2921 128),(R Z6972 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4647 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5176 u20 20) u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u44 Z2263 44),(R Z5635 u96 96),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4819,Z599,Z599⟩,⟨(R (R Z1603 u96 96) u127 127),Z5293,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),Z5772,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,(R Z7446 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z771,Z4923,Z771,Z771⟩,⟨(R u98 Z1848 98),(R (R Z5381 u90 90) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2704,Z6799,Z2704,Z2704⟩,⟨Z3860,Z7675,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R Z7739 u28 28),(R u1 Z14 1)⟩,⟨(R Z810 u96 96),(R Z4956 u91 91),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5410 u90 90),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6851,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4427 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1090 30),(R (R Z5106 u20 20) u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z5576 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4745,Z493,Z493⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5198 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5663,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,Z7276,Z3447,Z3447⟩⟩,⟨⟨Z652,Z4845,Z652,Z652⟩,⟨(R u98 Z1739 98),(R Z5328 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2632,Z5854,Z2632,Z2632⟩,⟨Z3735,Z7496,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4142 u20 20) u84 84),(R Z7768 u28 28),(R u1 Z41 1)⟩,⟨Z882,(R Z4988 u96 96),Z882,Z882⟩,⟨(R u7 Z1984 7),(R (R Z5435 u91 91) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),Z4474,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2234,(R Z5603 u96 96),Z2234,Z2234⟩,⟨(R u128 Z3115 128),(R Z7132 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4771 u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5228,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2428,Z5688,Z2428,Z2428⟩,⟨Z3519,Z7348,Z3519,Z3519⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4870,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1773,(R (R Z5348 u90 90) u96 96),Z1773,Z1773⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4231,Z7846,(R Z166 u20 20)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5065 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2047,(R Z5466 u91 91),Z2047,Z2047⟩,⟨Z2885,(R Z6922 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z387,Z4595,Z387,Z387⟩,⟨Z1182,(R (R Z5154 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z2251 44),(R Z5621 u96 96),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨Z578,(R Z4794 u90 90),Z578,Z578⟩,⟨Z1563,Z5256,Z1563,Z1563⟩,⟨Z2489,(R Z5716 u127 127),Z2489,Z2489⟩,⟨Z3609,Z7406,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4904 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1823 44),(R Z5367 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2678,Z6772,Z2678,Z2678⟩,⟨Z3824,Z7625,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4311 u90 90) u127 127),Z287,Z287⟩,⟨Z1060,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1060,Z1060⟩,⟨(R Z2077 u103 103),(R Z5515 u96 96),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2927 u118 118),(R Z6994 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z453,Z4659,Z453,Z453⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5180 u20 20) u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u44 Z2268 44),(R Z5639 u96 96),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3388,Z7243,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4827 u96 96),Z621,Z621⟩,⟨(R u30 Z1609 30),(R Z5312 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2551 121),Z5784,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,(R Z7451 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z779,(R Z4938 u90 90),Z779,Z779⟩,⟨(R u98 Z1856 98),(R Z5387 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2714 u84 84),Z6818,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3868,(R Z7690 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4071 u96 96),(R Z7751 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4966 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5419 u91 91),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2826,Z6867,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),(R Z4435 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u98 Z2171 98),(R Z5589 u96 96),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3030 57),Z7063,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z515,(R (R Z4751 u20 20) u84 84),Z515,Z515⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5203 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2407,Z5668,Z2407,Z2407⟩,⟨Z3471,Z7292,Z3471,Z3471⟩⟩,⟨⟨Z657,Z4850,Z657,Z657⟩,⟨(R u98 Z1744 98),(R Z5334 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2643,Z5866,Z2643,Z2643⟩,⟨Z3750,(R Z7526 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4162 u20 20) u84 84),Z7781,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5005,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5439 u91 91) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z6894,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),(R Z4511 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2238 u108 108),(R Z5608 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7140,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),Z4776,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5238 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5692 u127 127),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3525,(R Z7359 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1790,(R Z5352 u90 90),Z1790,Z1790⟩,⟨Z2662,Z6741,Z2662,Z2662⟩,⟨Z3795,(R Z7594 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4263 u90 90) u96 96),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z969 u91 91),(R (R Z5071 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2055,(R (R Z5480 u91 91) u127 127),Z2055,Z2055⟩,⟨(R (R Z2900 u54 54) u64 64),Z6929,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4611,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R (R Z5159 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u44 Z2255 44),(R Z5625 u96 96),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3353,Z7200,Z3353,Z3353⟩⟩,⟨⟨Z586,(R (R Z4800 u91 91) u96 96),Z586,Z586⟩,⟨Z1571,Z5268,Z1571,Z1571⟩,⟨Z2507,Z5754,Z2507,Z2507⟩,⟨Z3615,Z7418,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1827 44),(R Z5373 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2692 u20 20),Z6784,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3828,Z7636,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4355 u91 91),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2081 u103 103),(R (R Z5520 u96 96) u127 127),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2945 57),Z7003,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,(R Z4671 u127 127),Z461,Z461⟩,⟨(R u57 Z1248 57),(R (R Z5184 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5643 u96 96),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z7251 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z629,(R Z4831 u96 96),Z629,Z629⟩,⟨Z1659,(R (R Z5316 u90 90) u91 91),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z5797,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,Z7458,Z3691,Z3691⟩⟩,⟨⟨Z785,(R Z4942 u90 90),Z785,Z785⟩,⟨(R Z1869 u108 108),(R Z5391 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2719,Z6832,Z2719,Z2719⟩,⟨Z3882,(R Z7696 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3923 u96 96),Z7716,(R u1 Z5 1)⟩,⟨Z799,(R Z4948 u90 90),Z799,Z799⟩,⟨Z1894,(R Z5401 u90 90),Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4391,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5544,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7021,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,(R Z4735 u90 90),Z473,Z473⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5190 u20 20) u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R Z5648 u96 96),Z2332,Z2332⟩,⟨Z3427,Z7258,Z3427,Z3427⟩⟩,⟨⟨Z638,(R Z4836 u96 96),Z638,Z638⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5321 u90 90) u91 91),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2596 98),Z5809,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3710,Z7472,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R Z7757 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4981 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5426 u91 91),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2832,Z6877,Z2832,Z2832⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4447 u96 96),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5119 u20 20) u84 84) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2198 44),(R Z5594 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z523,(R (R Z4758 u20 20) u84 84),Z523,Z523⟩,⟨Z1487,(R Z5208 u91 91),Z1487,Z1487⟩,⟨Z2415,Z5674,Z2415,Z2415⟩,⟨Z3498,Z7302,Z3498,Z3498⟩⟩,⟨⟨(R u30 Z669 30),Z4861,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 Z1755 98),(R (R Z5341 u90 90) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2648,Z6713,Z2648,Z2648⟩,⟨Z3757,Z7547,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4179 u20 20) u84 84),Z7821,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨Z2030,(R Z5448 u91 91),Z2030,Z2030⟩,⟨(R (R Z2872 u103 103) u127 127),Z6900,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4554,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2244 44),(R Z5613 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7164,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4785 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5245 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,Z5699,Z2454,Z2454⟩,⟨Z3550,Z7378,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z4884,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,(R Z5358 u90 90),Z1805,Z1805⟩,⟨Z2667,Z6749,Z2667,Z2667⟩,⟨Z3805,Z7603,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4279 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1049,Z1049⟩,⟨Z2070,(R (R Z5502 u91 91) u127 127),Z2070,Z2070⟩,⟨(R u128 Z2912 128),(R Z6961 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4627,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5172 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u44 Z2260 44),(R Z5632 u96 96),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3375,(R Z7217 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4812 u91 91) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5283,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 Z2538 121),Z5769,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7439,Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R Z4916 u20 20) u84 84),Z758,Z758⟩,⟨(R u44 Z1838 44),(R Z5378 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2698,Z6794,Z2698,Z2698⟩,⟨Z3854,(R Z7650 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R Z7735 u28 28),(R u1 Z11 1)⟩,⟨(R Z807 u96 96),(R Z4952 u91 91),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1903,(R Z5406 u90 90),Z1903,Z1903⟩,⟨Z2764,(R Z6846 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z309 7),(R Z4421 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z5558 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7038,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4742,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5195 u90 90) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5652 u96 96) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3443,Z7272,Z3443,Z3443⟩⟩,⟨⟨(R Z647 u69 69),Z4840,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1701 65),(R (R Z5325 u90 90) u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z5846 u127 127),Z2619,Z2619⟩,⟨Z3730,Z7486,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7762 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4985 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1963 98),(R (R Z5432 u91 91) u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2838,Z6886,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),(R Z4459 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2230,(R Z5598 u96 96),Z2230,Z2230⟩,⟨(R u128 Z3102 128),Z7123,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z541,(R (R Z4763 u20 20) u84 84),Z541,Z541⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5220 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2425,(R Z5679 u127 127),Z2425,Z2425⟩,⟨Z3505,Z7338,Z3505,Z3505⟩⟩,⟨⟨Z689,(R Z4867 u127 127),Z689,Z689⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5345 u90 90) u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2655,(R Z6721 u28 28),Z2655,Z2655⟩,⟨Z3776,(R Z7578 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4203 u96 96),Z7830,Z163⟩,⟨(R Z942 u20 20),(R (R (R Z5060 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2041,(R Z5452 u91 91),Z2041,Z2041⟩,⟨(R (R Z2877 u103 103) u127 127),Z6906,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4587 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2248 44),(R Z5618 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩,⟨⟨Z574,(R Z4790 u90 90),Z574,Z574⟩,⟨Z1557,Z5250,Z1557,Z1557⟩,⟨(R u44 Z2472 44),(R Z5707 u127 127),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3574,Z7390,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),Z4896,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u103 103),(R Z5363 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2672,Z6759,Z2672,Z2672⟩,⟨Z3821,Z7616,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z269,(R Z4295 u90 90),Z269,Z269⟩,⟨Z1054,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1054,Z1054⟩,⟨Z2074,(R Z5511 u96 96),Z2074,Z2074⟩,⟨(R u128 Z2922 128),Z6976,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z436,Z4650,Z436,Z436⟩,⟨(R Z1231 u84 84),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2264 44),(R Z5636 u96 96),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3384,Z7236,Z3384,Z3384⟩⟩,⟨⟨Z609,Z4824,Z609,Z609⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5295,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z5773 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7447 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z774,(R Z4924 u96 96),Z774,Z774⟩,⟨Z1850,(R Z5383 u90 90),Z1850,Z1850⟩,⟨Z2706,(R Z6808 u28 28),Z2706,Z2706⟩,⟨Z3861,Z7679,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4058 u90 90),(R Z7740 u28 28),(R u1 Z15 1)⟩,⟨Z811,(R Z4957 u91 91),Z811,Z811⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R Z5411 u90 90) u127 127),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6863,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4430 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5109 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2131,(R Z5580 u127 127),Z2131,Z2131⟩,⟨(R u57 Z3021 57),(R Z7058 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z499,Z4746,Z499,Z499⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5199 u90 90),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2401,Z5665,Z2401,Z2401⟩,⟨Z3449,Z7281,Z3449,Z3449⟩⟩,⟨⟨Z653,Z4846,Z653,Z653⟩,⟨(R u98 Z1740 98),(R Z5330 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2635,Z5855,Z2635,Z2635⟩,⟨Z3737,Z7505,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4146 u20 20) u84 84),Z7777,Z88⟩,⟨(R Z885 u20 20),(R Z4989 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5436 u91 91) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,Z6890,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),Z4478,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2235,(R Z5605 u96 96),Z2235,Z2235⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7134 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z546,Z4772,Z546,Z546⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5234 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2431,Z5689,Z2431,Z2431⟩,⟨Z3521,(R Z7353 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4871,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1787,(R (R Z5349 u90 90) u96 96),Z1787,Z1787⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3784,(R Z7590 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z185,(R Z4259 u90 90),Z7847,Z185⟩,⟨(R Z966 u84 84),(R (R Z5066 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2052,(R Z5471 u91 91),Z2052,Z2052⟩,⟨Z2888,Z6923,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),Z4599,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R (R Z5155 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u44 Z2252 44),(R Z5622 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3335,Z7195,Z3335,Z3335⟩⟩,⟨⟨Z580,(R Z4796 u90 90),Z580,Z580⟩,⟨Z1564,(R Z5257 u127 127),Z1564,Z1564⟩,⟨(R u128 Z2490 128),Z5748,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3610,Z7408,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,(R Z5370 u90 90),Z1824,Z1824⟩,⟨Z2680,Z6774,Z2680,Z2680⟩,⟨Z3825,Z7626,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4319 u91 91) u96 96),Z288,Z288⟩,⟨Z1062,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1062,Z1062⟩,⟨(R Z2078 u103 103),(R Z5516 u96 96),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,Z4663,Z456,Z456⟩,⟨Z1235,(R (R Z5181 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2295,(R Z5640 u96 96),Z2295,Z2295⟩,⟨Z3390,Z7246,Z3390,Z3390⟩⟩,⟨⟨Z625,(R Z4828 u96 96),Z625,Z625⟩,⟨Z1614,(R (R Z5313 u90 90) u91 91),Z1614,Z1614⟩,⟨Z2556,Z5786,Z2556,Z2556⟩,⟨Z3677,(R Z7452 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z780,(R (R Z4939 u90 90) u96 96),Z780,Z780⟩,⟨(R u98 Z1857 98),(R Z5388 u90 90),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2715 u84 84),(R Z6819 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3875,(R Z7692 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R Z7752 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5421 u91 91),Z1924,Z1924⟩,⟨Z2827,Z6869,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z321 71),(R Z4439 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5115 u20 20) u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5590 u96 96),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3031 57),(R Z7072 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z517,(R (R (R Z4752 u20 20) u84 84) u90 90),Z517,Z517⟩,⟨Z1447,(R Z5204 u90 90),Z1447,Z1447⟩,⟨Z2409,Z5669,Z2409,Z2409⟩,⟨Z3472,Z7295,Z3472,Z3472⟩⟩,⟨⟨(R u30 Z660 30),Z4853,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u98 Z1746 98),(R Z5335 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2644,(R Z5868 u127 127),Z2644,Z2644⟩,⟨Z3752,(R Z7528 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4167 u20 20) u84 84),Z7782,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z913 u66 66) u84 84),Z5009,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5440 u91 91) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z6895,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),Z4523,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2239 u108 108),(R Z5609 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7143,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4777,Z551,Z551⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5240 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2449 u103 103),Z5693,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3545,(R Z7360 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R Z5353 u90 90),Z1791,Z1791⟩,⟨Z2663,Z6743,Z2663,Z2663⟩,⟨Z3799,(R Z7595 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4266 u90 90),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1023,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1023,Z1023⟩,⟨Z2056,(R Z5489 u91 91),Z2056,Z2056⟩,⟨(R (R Z2904 u54 54) u64 64),Z6931,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R (R Z5160 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2256 44),(R Z5626 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3355,Z7203,Z3355,Z3355⟩⟩,⟨⟨Z589,(R Z4803 u91 91),Z589,Z589⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u57 Z2509 57),Z5756,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7427,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4909 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,(R Z5374 u90 90),Z1828,Z1828⟩,⟨Z2693,Z6786,Z2693,Z2693⟩,⟨Z3829,(R Z7643 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4359 u91 91),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1072 u69 69),(R (R (R Z5088 u20 20) u84 84) u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z7016,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R Z4691 u127 127),Z462,Z462⟩,⟨(R u121 Z1279 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5644 u96 96),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3420,(R Z7252 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z631,(R Z4832 u96 96),Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5317 u90 90) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z5798,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3692,Z7459,Z3692,Z3692⟩⟩,⟨⟨Z788,(R Z4943 u90 90),Z788,Z788⟩,⟨Z1871,(R (R Z5396 u90 90) u127 127),Z1871,Z1871⟩,⟨Z2735,Z6834,Z2735,Z2735⟩,⟨Z3883,Z7698,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,Z7724,(R u1 Z6 1)⟩,⟨Z802,(R Z4949 u90 90),Z802,Z802⟩,⟨Z1895,(R (R Z5402 u90 90) u127 127),Z1895,Z1895⟩,⟨Z2757,(R Z6842 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4399,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z7024,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z479,Z4737,Z479,Z479⟩,⟨Z1358,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1358,Z1358⟩,⟨Z2334,(R (R Z5649 u96 96) u127 127),Z2334,Z2334⟩,⟨Z3428,Z7260,Z3428,Z3428⟩⟩,⟨⟨Z641,(R (R Z4837 u96 96) u127 127),Z641,Z641⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5322 u90 90) u91 91),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2602 98),Z5812,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3725,Z7480,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4123 u20 20) u84 84),(R Z7758 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4982 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1951 98),(R Z5427 u91 91),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2833,Z6881,Z2833,Z2833⟩⟩,⟨⟨Z334,(R Z4451 u96 96),Z334,Z334⟩,⟨Z1129,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1129,Z1129⟩,⟨Z2207,(R Z5595 u96 96),Z2207,Z2207⟩,⟨(R (R Z3069 u91 91) u127 127),Z7102,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z526,(R (R Z4759 u20 20) u84 84),Z526,Z526⟩,⟨Z1490,(R (R Z5209 u91 91) u96 96),Z1490,Z1490⟩,⟨Z2418,Z5676,Z2418,Z2418⟩,⟨Z3500,Z7304,Z3500,Z3500⟩⟩,⟨⟨Z679,Z4863,Z679,Z679⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5342 u90 90) u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2649,Z6717,Z2649,Z2649⟩,⟨Z3759,Z7558,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4182 u20 20) u84 84),Z7824,Z141⟩,⟨Z935,Z5039,Z935,Z935⟩,⟨Z2032,(R Z5449 u91 91),Z2032,Z2032⟩,⟨(R Z2874 u103 103),Z6901,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2245 44),(R Z5614 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4786 u90 90) u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1553,(R (R Z5246 u96 96) u127 127),Z1553,Z1553⟩,⟨(R u44 Z2459 44),Z5700,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3551,Z7381,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z720 7),Z4886,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u103 103),(R Z5360 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3806,Z7604,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1050,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1050,Z1050⟩,⟨Z2071,(R (R Z5507 u91 91) u127 127),Z2071,Z2071⟩,⟨(R u128 Z2913 128),Z6964,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4635,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R Z5173 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u44 Z2261 44),(R Z5633 u96 96),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3376,Z7220,Z3376,Z3376⟩⟩,⟨⟨(R Z597 u108 108),(R Z4813 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5284 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z5770,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7443,Z3651,Z3651⟩⟩,⟨⟨Z761,(R (R Z4918 u20 20) u84 84),Z761,Z761⟩,⟨(R u98 Z1845 98),(R Z5379 u90 90),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2700,Z6795,Z2700,Z2700⟩,⟨Z3858,Z7668,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4014,(R Z7736 u28 28),(R u1 Z12 1)⟩,⟨(R Z808 u96 96),(R (R Z4953 u91 91) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1905,(R (R Z5407 u90 90) u127 127),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6847 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4422 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1084 30),(R (R Z5104 u20 20) u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4743,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R Z1366 u28 28),(R Z5196 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5654,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩,⟨⟨(R Z649 u69 69),Z4841,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1703 65),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z5848,Z2620,Z2620⟩,⟨Z3732,(R Z7491 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4137 u20 20) u84 84) u96 96),(R Z7766 u28 28),(R u1 Z38 1)⟩,⟨Z859,(R Z4986 u96 96),Z859,Z859⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5433 u91 91) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2839,Z6887,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z338 7),(R Z4463 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,(R Z5600 u96 96),Z2232,Z2232⟩,⟨(R u128 Z3104 128),Z7126,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4765 u20 20) u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5221 u91 91) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2426,Z5680,Z2426,Z2426⟩,⟨Z3506,Z7340,Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),Z4868,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5346 u90 90) u96 96),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2656,Z6724,Z2656,Z2656⟩,⟨Z3778,Z7581,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4206,Z7831,(R Z164 u20 20)⟩,⟨Z943,(R (R Z5061 u20 20) u84 84),Z943,Z943⟩,⟨Z2042,(R (R Z5453 u91 91) u127 127),Z2042,Z2042⟩,⟨Z2878,Z6910,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),Z4590,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2249 44),(R Z5619 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3326,Z7185,Z3326,Z3326⟩⟩,⟨⟨Z575,(R Z4792 u90 90),Z575,Z575⟩,⟨Z1558,Z5251,Z1558,Z1558⟩,⟨(R (R Z2478 u46 46) u64 64),Z5712,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,Z7391,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),Z4901,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u103 103),(R Z5364 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2674,Z6761,Z2674,Z2674⟩,⟨Z3822,Z7618,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z270,(R Z4306 u90 90),Z270,Z270⟩,⟨Z1056,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1056,Z1056⟩,⟨Z2075,(R Z5512 u96 96),Z2075,Z2075⟩,⟨Z2923,Z6985,Z2923,Z2923⟩⟩,⟨⟨Z440,Z4651,Z440,Z440⟩,⟨(R Z1232 u96 96),(R (R Z5178 u20 20) u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2266 44),(R (R Z5637 u96 96) u127 127),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3385,(R Z7238 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z4825 u127 127),Z615,Z615⟩,⟨(R (R Z1605 u91 91) u127 127),Z5296,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z5776,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,(R Z7448 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z775,Z4930,Z775,Z775⟩,⟨Z1851,(R Z5384 u90 90),Z1851,Z1851⟩,⟨Z2709,Z6811,Z2709,Z2709⟩,⟨Z3862,Z7680,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4059 u90 90),(R Z7748 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4960 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5415 u90 90),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R Z2771 u125 125),Z6864,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4431 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5110 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2136,(R Z5586 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4747,Z503,Z503⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5201 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2402,Z5666,Z2402,Z2402⟩,⟨Z3469,Z7284,Z3469,Z3469⟩⟩,⟨⟨Z654,Z4847,Z654,Z654⟩,⟨(R u98 Z1741 98),(R Z5331 u90 90),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2640,Z5860,Z2640,Z2640⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4150 u20 20) u84 84),Z7779,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z4990 u96 96) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5437 u91 91) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2849,(R Z6891 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z342 7),Z4485,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R Z5129 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2236 u108 108),(R Z5606 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3231,(R Z7135 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z547,Z4774,Z547,Z547⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5235 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2434,Z5690,Z2434,Z2434⟩,⟨Z3522,(R Z7355 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4873,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1788,(R (R Z5350 u90 90) u96 96),Z1788,Z1788⟩,⟨Z2660,Z6735,Z2660,Z2660⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4261 u90 90) u96 96),Z7848,(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5068 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2053,(R (R Z5472 u91 91) u127 127),Z2053,Z2053⟩,⟨Z2897,Z6925,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4607,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1191,Z1191⟩,⟨(R u44 Z2253 44),(R Z5623 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3351,Z7197,Z3351,Z3351⟩⟩,⟨⟨Z583,(R (R Z4798 u90 90) u127 127),Z583,Z583⟩,⟨Z1566,Z5261,Z1566,Z1566⟩,⟨(R u128 Z2500 128),Z5750,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3611,(R Z7413 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5371 u90 90),Z1825,Z1825⟩,⟨Z2683,Z6777,Z2683,Z2683⟩,⟨Z3826,Z7630,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z289,(R Z4327 u91 91),Z289,Z289⟩,⟨Z1064,(R (R (R Z5085 u20 20) u84 84) u90 90),Z1064,Z1064⟩,⟨(R Z2079 u103 103),(R Z5518 u96 96),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2940 57),(R Z6998 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z458,Z4666,Z458,Z458⟩,⟨(R u57 Z1239 57),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,(R Z5641 u96 96),Z2306,Z2306⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z626,(R Z4829 u96 96),Z626,Z626⟩,⟨(R u30 Z1620 30),(R (R (R Z5314 u90 90) u91 91) u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2560,(R Z5788 u127 127),Z2560,Z2560⟩,⟨Z3689,Z7454,Z3689,Z3689⟩⟩,⟨⟨Z782,(R Z4940 u90 90),Z782,Z782⟩,⟨(R u98 Z1860 98),(R (R Z5389 u90 90) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2717 u84 84),Z6822,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3880,(R Z7694 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R Z7753 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4978 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z5422 u91 91),Z1928,Z1928⟩,⟨Z2828,Z6872,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R Z4441 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5116 u20 20) u84 84) u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2189,(R Z5591 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z7073,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,(R (R Z4754 u20 20) u84 84),Z518,Z518⟩,⟨Z1461,(R Z5205 u90 90),Z1461,Z1461⟩,⟨Z2411,Z5670,Z2411,Z2411⟩,⟨Z3475,(R Z7297 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z663,Z4854,Z663,Z663⟩,⟨(R u98 Z1749 98),(R Z5337 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2645,Z5869,Z2645,Z2645⟩,⟨Z3753,(R Z7529 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4170 u20 20) u84 84),Z7788,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5014,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5441 u91 91) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,Z6896,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z362 71),Z4539,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5134 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2240 u108 108),(R Z5610 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7153,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u44 Z553 44),Z4782,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5241 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2451 u103 103) u127 127),Z5695,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3546,(R Z7361 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z4881,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1793,(R Z5354 u90 90),Z1793,Z1793⟩,⟨Z2664,Z6745,Z2664,Z2664⟩,⟨Z3800,(R Z7596 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4271 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1044,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1044,Z1044⟩,⟨Z2067,(R Z5492 u91 91),Z2067,Z2067⟩,⟨(R u128 Z2909 128),(R Z6936 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4618 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R Z5162 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2257 44),(R Z5629 u96 96),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩,⟨⟨Z593,(R Z4804 u91 91),Z593,Z593⟩,⟨Z1574,Z5275,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z5757,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7429,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4911 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1835 44),(R Z5375 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2694,Z6787,Z2694,Z2694⟩,⟨Z3830,(R Z7645 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4371 u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1073 u69 69),(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2089 57),Z5525,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7017,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z463,(R Z4719 u127 127),Z463,Z463⟩,⟨(R u121 Z1280 121),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5645 u96 96),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R Z7254 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z4833 u96 96),Z632,Z632⟩,⟨(R u1 Z1675 1),(R (R Z5318 u90 90) u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z5799,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3694,Z7468,Z3694,Z3694⟩⟩,⟨⟨Z791,(R Z4945 u90 90),Z791,Z791⟩,⟨Z1879,(R Z5397 u90 90),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6836,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3884,Z7700,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42467 ok42467)
