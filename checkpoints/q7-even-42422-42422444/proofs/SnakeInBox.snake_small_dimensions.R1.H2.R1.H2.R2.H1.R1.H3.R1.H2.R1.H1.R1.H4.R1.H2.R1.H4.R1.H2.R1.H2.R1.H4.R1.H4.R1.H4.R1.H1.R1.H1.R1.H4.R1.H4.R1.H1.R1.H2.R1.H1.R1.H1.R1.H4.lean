import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s22998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026932871938015243) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 954875279644983372) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 118754235842608) (lf 114362498449544) (lf 114362498449544)) (lf 1693419988264484952)) (node (node (lf 221195) (lf 9150422813661565763608) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1103464381204840456) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3244321)) (node (node (lf 1220629) (lf 8265096202707324796972) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 134701314867238) (lf 101717107957927) (lf 101717107957927)) (lf 53332690018385) (lf 3342687)) (node (node (lf 7969822190145161576584) (lf 9150611980239078457396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140750240546976) (lf 6124985642184786214924) (lf 140750240546976) (lf 140750240546976)) (lf 1630361895557480490) (lf 918828887084204043))) (node (node (node (lf 1335429) (lf 14362165259) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1008923978503028820) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495239061920104516) (lf 8781623070961850581072) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1720444884563509310)) (node (node (lf 385035) (lf 1026938372986011672) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1103490769752735756) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 3506477)) (node (node (lf 30238247673875) (lf 1035922479409578028) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 134704133701680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181475939) (lf 3441003)) (node (node (lf 87971266199692) (lf 918834387998048310) (lf 87971266199692) (lf 87971266199692)) (node (lf 15235375299) (lf 765688909446594572) (lf 15235375299) (lf 15235375299)) (lf 131407076245678) (lf 117659824873524))) (node (node (node (lf 4630618117) (lf 125352782102539) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 9150621005030519259220) (lf 11745419427) (lf 11745419427)) (lf 5436465223) (lf 3383707)) (node (node (lf 1187857) (lf 1116976278525526040) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 134700107284500) (lf 16040583343) (lf 16040583343)) (lf 1108003719927611542) (lf 3178821)) (node (node (lf 7896026205551422750854) (lf 8486340042399976734772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341803) (lf 1103492972668338246) (lf 4228341803) (lf 4228341803)) (lf 1099008066820260036) (lf 3449251)) (node (node (lf 10805829787) (lf 963882482926190650) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 828753601639006240) (lf 14295801989) (lf 14295801989)) (lf 679987) (lf 98965107228724))) (node (node (node (lf 581639) (lf 6862999526919656341528) (lf 581639) (lf 581639)) (node (lf 12349390984) (lf 14362329194) (lf 12349390984) (lf 12349390984)) (lf 5436465229) (lf 3293455)) (node (node (lf 14027071633) (lf 8264961094718503436332) (lf 14027071633) (lf 14027071633)) (node (lf 3557187621) (lf 1103490771094913056) (lf 3557187621) (lf 3557187621)) (lf 15101272277) (lf 3457357)) (node (node (lf 101715094462613) (lf 954862084163272756) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672815) (lf 1103512765085892696) (lf 69823216672815) (lf 69823216672815)) (lf 135805726941351) (lf 837753097467133959)) (node (node (lf 15100813471) (lf 1117010367815286842) (lf 15100813471) (lf 15100813471)) (node (lf 14430101703) (lf 936849888703545382) (lf 14430101703) (lf 14430101703)) (lf 2007221) (lf 1008908577555300359)))) (node (node (node (node (lf 548869) (lf 112158642372619) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 117661435248716) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1071965575314260038) (lf 1663051) (lf 1663051)) (lf 1153058410315284696)) (node (node (lf 9887652990688889487364) (lf 8265060162915189489688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 134699301601288) (lf 24741897609229) (lf 24741897609229)) (lf 1728707) (lf 3162407)) (node (node (lf 10268876947) (lf 1026938374328188972) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 1103500667102363686) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457315920) (lf 3514795)) (node (node (lf 1270031589404983306) (lf 1035926878798266420) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 130307430383788) (lf 1008900880973791243))) (node (node (node (lf 1597575) (lf 1026943869403299936) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1117010369560117332) (lf 15369347237) (lf 15369347237)) (lf 114912724082885) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 117657945751576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1103512759985618956) (lf 7449485359) (lf 7449485359)) (lf 1098995421161226388) (lf 3309873)) (node (node (lf 10256632915856673923078) (lf 1116987274044571692) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1515703) (lf 134706147213360) (lf 1515703) (lf 1515703)) (lf 15369789635) (lf 3375473)) (node (node (lf 10738630796) (lf 1008923976489762870) (lf 10738630796) (lf 10738630796)) (node (lf 55531042086981) (lf 101164465848332) (lf 55531042086981) (lf 55531042086981)) (lf 7449944145) (lf 1008905279020367883))) (node (node (node (lf 10000343173) (lf 126452293746699) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 1026943874704900192) (lf 15503581351) (lf 15503581351)) (lf 6375989323) (lf 3260681)) (node (node (lf 5435957261) (lf 6862999537914772619308) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1103473178237517846) (lf 3959873587) (lf 3959873587)) (lf 66526426865689) (lf 3162439)) (node (node (lf 48929945346069) (lf 7822338320538517733428) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 134703462809670) (lf 105015911211163) (lf 105015911211163)) (lf 1099008066820014244) (lf 3187075)) (node (node (lf 12819095707) (lf 918836585679126586) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8781532972581023940640) (lf 125907840311429) (lf 125907840311429)) (lf 2007251) (lf 117659959091254))) (node (node (node (lf 1630343) (lf 8264952076524132401176) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 9150621011627589025888) (lf 58827831894059) (lf 58827831894059)) (lf 12396644407632502292496) (lf 3227925)) (node (node (lf 1812111379) (lf 7822257251347178405932) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 134700912590880) (lf 101716973625493) (lf 101716973625493)) (lf 15101272217) (lf 3342673)) (node (node (lf 119307817394327) (lf 1026938374865059892) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325111) (lf 828743704423596040) (lf 12819325111) (lf 12819325111)) (lf 1071983720075411622) (lf 117657945825304)) (node (node (lf 1319065) (lf 1008908579568877626) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 1071957877524906022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147447) (lf 1035930175722176523)))) (node (node (node (node (lf 286731) (lf 1008922871206674443) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1008918475173527628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 118759604600920) (lf 13758980291) (lf 13758980291)) (lf 1153058410180837560)) (node (node (lf 13758505101) (lf 963886878691065880) (lf 13758505101) (lf 13758505101)) (node (lf 11068262641749675245580) (lf 1103496267042521096) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 46734814781461) (lf 3309863)) (node (node (lf 12147957909) (lf 117659287928876) (lf 12147957909) (lf 12147957909)) (node (lf 105015642841239) (lf 1103496269324222506) (lf 105015642841239) (lf 105015642841239)) (lf 141302345375905) (lf 3457381)) (node (node (lf 12550627475) (lf 7527109351664846848054) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 7674512144379207122956) (lf 13356277955) (lf 13356277955)) (lf 7449960527) (lf 1116987274648551468))) (node (node (node (lf 873787397950718084) (lf 123152416636939) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 1008922871877861460) (lf 125905692565637) (lf 125905692565637)) (lf 130306155323533) (lf 3252619)) (node (node (lf 1695889) (lf 1008889887871205400) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1103473178103300116) (lf 4228243495) (lf 4228243495)) (lf 135804250415255) (lf 3359031)) (node (node (lf 100615985504407) (lf 8412535051706494795828) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515701) (lf 16443179102) (lf 1515701) (lf 1515701)) (lf 1035953273856082082) (lf 3482023)) (node (node (lf 4228128799) (lf 117659959017526) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 972878684514615316) (lf 13758931139) (lf 13758931139)) (lf 202317522337872) (lf 1035926877187244039))) (node (node (node (lf 11074183301) (lf 6715389545532692463640) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 123159664640096) (lf 12416508069) (lf 12416508069)) (lf 14027448523) (lf 3195149)) (node (node (lf 3288604689) (lf 8264952087519248678956) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1103496267982045206) (lf 12148170899) (lf 12148170899)) (lf 1549304248486494232) (lf 3293511)) (node (node (lf 18143619751945) (lf 8486421107193269551156) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 134703731245130) (lf 102816283967642) (lf 102816283967642)) (lf 57731273252903) (lf 3383707)) (node (node (lf 53328528793625) (lf 8265096210403906191418) (lf 53328528793625) (lf 53328528793625)) (node (lf 1468216364241534982) (lf 90166933192740) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2023603) (lf 1116992772206690358))) (node (node (node (lf 1188959098322862084) (lf 810731504266543128) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 1035953267077333092) (lf 102815948431523) (lf 102815948431523)) (lf 14027432081) (lf 3293463)) (node (node (lf 12013707411) (lf 8486340038001930223660) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 1103489671851704356) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1654938) (lf 3490133)) (node (node (lf 101715631349909) (lf 117659824799796) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819292319) (lf 828753600028393480) (lf 12819292319) (lf 12819292319)) (lf 66527500755045) (lf 1035911484024225803)) (node (node (lf 1843361) (lf 1035930175990972474) (lf 1843361) (lf 1843361)) (node (lf 14564335815) (lf 1071957877793341482) (lf 14564335815) (lf 14564335815)) (lf 16712130791) (lf 1116994971229945914)))) (node (node (node (node (lf 548899) (lf 116556688949255) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1035940071595622476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 891817186803892286) (lf 44535388921925) (lf 44535388921925)) (lf 17181868268)) (node (node (lf 918828891648401540) (lf 954846691000483864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119165653132) (lf 1103463281961631756) (lf 95119165653132) (lf 95119165653132)) (lf 1531270608053633044) (lf 3244331)) (node (node (lf 14295408773) (lf 1008900882987483180) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 134702925594672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140752589553824) (lf 3457383)) (node (node (lf 10805797013) (lf 837769593363054646) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 8781316788803793485836) (lf 13624729795) (lf 13624729795)) (lf 8523735087) (lf 837768495797583924))) (node (node (node (lf 2483101701) (lf 1035953265466703883) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1026937270387376212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1062962225558880396) (lf 3350935)) (node (node (lf 1433759) (lf 1026904286380720152) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1103489670777962516) (lf 12819226795) (lf 12819226795)) (lf 972895731106496662) (lf 3277119)) (node (node (lf 6715326495144419672198) (lf 7822257255745224917044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515673) (lf 134702925938750) (lf 1515673) (lf 1515673)) (lf 1603338648727339044) (lf 3252619)) (node (node (lf 6375596059) (lf 1026920779055136822) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 972859989864153110) (lf 14295867589) (lf 14295867589)) (lf 974931) (lf 98963160465419))) (node (node (node (lf 1105927) (lf 8264916047727113371672) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 126458199359590) (lf 101166211170440) (lf 101166211170440)) (lf 16040714443) (lf 3162383)) (node (node (lf 10805715085) (lf 9150395803058917769260) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 134700510019610) (lf 12550824099) (lf 12550824099)) (lf 119311441764505) (lf 3260747)) (node (node (lf 10330573015638421454856) (lf 963886880570114100) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 134704133898320) (lf 1564735) (lf 1564735)) (lf 108203214755541699262988326) (lf 774702707851493400)) (node (node (lf 1297089471455674384) (lf 954865384040333370) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12027736546106338197510) (lf 855785095410728998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1108019663920054450) (lf 918836583665713159))) (node (node (node (lf 10268844169) (lf 963872585039691800) (lf 10268844169) (lf 10268844169)) (node (lf 102266259734699) (lf 1117019159881777254) (lf 102266259734699) (lf 102266259734699)) (lf 5704933395) (lf 3162395)) (node (node (lf 14161207443) (lf 8265060173910305767468) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1103500666968145956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1576329145255452750) (lf 3162463)) (node (node (lf 119309428072601) (lf 9150593965840568942644) (lf 119309428072601) (lf 119309428072601)) (node (lf 17248542881) (lf 5534689831825006821388) (lf 17248542881) (lf 17248542881)) (lf 61030076604459) (lf 810742494416699403)) (node (node (lf 2617548835) (lf 102263037968442) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 12348801072) (lf 14027366537) (lf 14027366537)) (lf 16577781943) (lf 102263037575179))))) (node (node (node (node (node (lf 90117) (lf 112157300195339) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1008923977966157900) (lf 12013838499) (lf 12013838499)) (node (lf 118760544960648) (lf 1071975465952673840) (lf 118760544960648) (lf 118760544960648)) (lf 206716307161192)) (node (node (lf 352267) (lf 837753102030815256) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 1103469878763061256) (lf 3288703019) (lf 3288703019)) (lf 1761491) (lf 3277089)) (node (node (lf 46730922074131) (lf 9150539918246993887276) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957911) (lf 134702523793446) (lf 101717107957911) (lf 101717107957911)) (lf 53332690018337) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 1026919679543509044) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17181425824) (lf 6272559594774731063308) (lf 17181425824) (lf 17181425824)) (lf 15906676941) (lf 954857688062918700))) (node (node (node (lf 1597573) (lf 136353804247160) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1026938377012543572) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 1071975465952804952) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105593)) (node (node (lf 385055) (lf 1035945572240769048) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1103492968776024076) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109380) (lf 3178801)) (node (node (lf 30238650343447) (lf 9150620983040286703660) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 134704670638128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181492323) (lf 3457387)) (node (node (lf 10738679956) (lf 8265096208204882935862) (lf 10738679956) (lf 10738679956)) (node (lf 8338874188302428700867) (lf 76972793659404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040706222) (lf 117659824193547))) (node (node (node (lf 4630683653) (lf 126450951569419) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 1035944470984310868) (lf 12282290339) (lf 12282290339)) (lf 6376005711) (lf 3178761)) (node (node (lf 1140957193) (lf 83571340296216) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664260774) (lf 134700107366420) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1777753) (lf 3195205)) (node (node (lf 1253401) (lf 837768493851426868) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 1103496271203270726) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820260004) (lf 3473785)) (node (node (lf 10805829783) (lf 8265060181606887161914) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 101165807566880) (lf 15369543813) (lf 15369543813)) (lf 1666396739890462770) (lf 98964502642699))) (node (node (node (lf 1122439) (lf 7527082313574408159256) (lf 1122439) (lf 1122439)) (node (lf 12349374600) (lf 136353804173432) (lf 12349374600) (lf 12349374600)) (lf 6510223437) (lf 3326223)) (node (node (lf 936836693155217544) (lf 8412535047308448284716) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3557072917) (lf 1103492970118201376) (lf 3557072917) (lf 3557072917)) (lf 16711885013) (lf 3490125)) (node (node (lf 119307280507029) (lf 9150539922645040398388) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216672799) (lf 16442523742) (lf 69823216672799) (lf 69823216672799)) (lf 131407143297191) (lf 837753102634795032)) (node (node (lf 10805829785) (lf 8412724206189379584058) (lf 10805829785) (lf 10805829785)) (node (lf 15503843527) (lf 972878685722574886) (lf 15503843527) (lf 15503843527)) (lf 2023543) (lf 1008908577555300363)))) (node (node (node (node (lf 155655) (lf 117661972357204) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 117661435412556) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 111063023288394) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1153058410315284664)) (node (node (lf 9887797105876965343236) (lf 8412634115505134338072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288703013) (lf 1103489669972656136) (lf 3288703013) (lf 3288703013)) (lf 1728659) (lf 3211559)) (node (node (lf 12147925139) (lf 1035945573582946348) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 134701315325990) (lf 135802102669479) (lf 135802102669479)) (lf 1585320401054597152) (lf 3375461)) (node (node (lf 10404224882845061103626) (lf 1116991671688314932) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (lf 1957999) (lf 1026915279751708683))) (node (node (node (lf 1335443) (lf 1026943867054456843) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 117661972283476) (lf 12148056197) (lf 12148056197)) (lf 114912724082829) (lf 3195139)) (node (node (lf 1187975) (lf 8412724187497681911832) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1103464382010146836) (lf 3154468903) (lf 3154468903)) (lf 1098997070629994644) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 6863008549512073887796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639129) (lf 134703329247300) (lf 12416639129) (lf 12416639129)) (lf 15369789603) (lf 3408241)) (node (node (lf 1302559) (lf 1026938374999277622) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 1071957875780075532) (lf 55531042021381) (lf 55531042021381)) (lf 7449944113) (lf 1026919677798285319))) (node (node (node (lf 10000375941) (lf 136347495776267) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 1035951073959657568) (lf 15503646887) (lf 15503646887)) (lf 6375989319) (lf 3293449)) (node (node (lf 2214731785) (lf 7527082324569524437036) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 134700241125398) (lf 12282405043) (lf 12282405043)) (lf 66526963769369) (lf 3211591)) (node (node (lf 18143619768329) (lf 963882482523537460) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454634) (lf 1103512763877933126) (lf 104466155454634) (lf 104466155454634)) (lf 1892455) (lf 3219847)) (node (node (lf 12819095703) (lf 9150503897146556252218) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 972865487422292000) (lf 125908377182341) (lf 125908377182341)) (lf 2007219) (lf 1008906381149601846))) (node (node (node (lf 1122313) (lf 8412526029114077249560) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1035951068054077536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14027448525) (lf 3162391)) (node (node (lf 1812127763) (lf 963872586381869100) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 134700912672800) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9150593986187843240088) (lf 3391829)) (node (node (lf 101715094462601) (lf 1035945574119817268) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 828744803935240200) (lf 12819325103) (lf 12819325103)) (lf 1108012517094375590) (lf 1008889888475185176)) (node (node (lf 15100813465) (lf 8486529196882861523002) (lf 15100813465) (lf 15100813465)) (node (lf 14027382981) (lf 93465468076074) (lf 14027382981) (lf 14027382981)) (lf 8523800679) (lf 102263641948218)))) (node (node (node (node (lf 548875) (lf 1035944469373550603) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 8486529206778466173004) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 118759604682840) (lf 13893198019) (lf 13893198019)) (lf 2105589)) (node (node (lf 11610988677) (lf 8265096191712208519192) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 1103500665089097736) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 3326247)) (node (node (lf 14295441557) (lf 8486511174787770613804) (lf 14295441557) (lf 14295441557)) (node (lf 105015642742935) (lf 134701583761450) (lf 105015642742935) (lf 105015642742935)) (lf 140752589619408) (lf 3506533)) (node (node (lf 1269907) (lf 7822257256844736544822) (lf 1269907) (lf 1269907)) (node (lf 13624713411) (lf 7969660049559096819724) (lf 13624713411) (lf 13624713411)) (lf 7449960495) (lf 1116987273641295883))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 9150593983432754987092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1062963875027697860) (lf 3285391)) (node (node (lf 1302663) (lf 8486529178191163850776) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 134700106907668) (lf 7449468967) (lf 7449468967)) (lf 118211661586583) (lf 3522871)) (node (node (lf 118208171548823) (lf 819754095341912116) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 16443179112) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 3359091)) (node (node (lf 6375612447) (lf 8412724203990356328502) (lf 6375612447) (lf 6375612447)) (node (lf 14295802051) (lf 720658410730946582) (lf 14295802051) (lf 14295802051)) (lf 202317522337840) (lf 1035926879402246196))) (node (node (node (lf 13221666949) (lf 6862963498122637312024) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 1035953272982913124) (lf 11208532105) (lf 11208532105)) (lf 14027448519) (lf 3244301)) (node (node (lf 5436088337) (lf 8412526040109193527340) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1103500666028621846) (lf 12550856883) (lf 12550856883)) (lf 123709622509781) (lf 3342663)) (node (node (lf 48930482233365) (lf 918833287144243252) (lf 48930482233365) (lf 48930482233365)) (node (lf 483381) (lf 1103512764146368586) (lf 483381) (lf 483381)) (lf 61029808136231) (lf 3408255)) (node (node (lf 53328528744465) (lf 8486457139288823463994) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 1071946878650482724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859795) (lf 1116992771199516683))) (node (node (node (lf 1188963496369373188) (lf 8412535036313332006936) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102816082649251) (lf 1117018059967381604) (lf 102816082649251) (lf 102816082649251)) (lf 15101206673) (lf 3326231)) (node (node (lf 14161191059) (lf 837764095804915756) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1103490771363348516) (lf 1499191) (lf 1499191)) (lf 14094516378) (lf 3178841)) (node (node (lf 101715094446217) (lf 8412724202890844700724) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 972878683709308936) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121032807) (lf 1116976279532273688)) (node (node (lf 10805780625) (lf 9150620990736868098106) (lf 10805780625) (lf 10805780625)) (node (lf 14027382921) (lf 1071950177185366058) (lf 14027382921) (lf 14027382921)) (lf 16712130775) (lf 1116994970222805003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556688949259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 9150621000632472748108) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 8781587035567761784900) (lf 44535388921869) (lf 44535388921869)) (lf 69826438225983)) (node (node (lf 139271) (lf 9150539907251877609496) (lf 139271) (lf 139271)) (node (lf 129753983303844) (lf 1103472078054785036) (lf 129753983303844) (lf 129753983303844)) (lf 1531272257522401300) (lf 3309867)) (node (node (lf 14295670933) (lf 8486529189186280128556) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 134703328297008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1153045214162190496) (lf 3309929)) (node (node (lf 10805797005) (lf 837769594705231926) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 8781343810401557757964) (lf 14161600707) (lf 14161600707)) (lf 69826438324327) (lf 918833285130780679))) (node (node (node (lf 4630585349) (lf 125351439925259) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 9150611997831264501844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1062963875027648652) (lf 3482023)) (node (node (lf 1695903) (lf 1035911484293300248) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1103490770289606676) (lf 16040452267) (lf 16040452267)) (lf 1108004270019068054) (lf 3309887)) (node (node (lf 7895918115861830975622) (lf 963872586918740020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2039993) (lf 1103500669115629636) (lf 2039993) (lf 2039993)) (lf 1603336999258325028) (lf 3375481)) (node (node (lf 4228112407) (lf 9150620988537844842550) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 828753601236353050) (lf 15369609413) (lf 15369609413)) (lf 974899) (lf 1116991672695062580))) (node (node (node (lf 73735) (lf 8486276976612030644248) (lf 73735) (lf 73735)) (node (lf 12349391012) (lf 1117019165787357286) (lf 12349391012) (lf 12349391012)) (lf 16040714439) (lf 3211535)) (node (node (lf 14026940557) (lf 810742499382820908) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1103472079396962336) (lf 12550824083) (lf 12550824083)) (lf 15101272279) (lf 3375437)) (node (node (lf 10330573015638421438472) (lf 8265096207105371308084) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216705591) (lf 1103512764549021776) (lf 69823216705591) (lf 69823216705591)) (lf 131407143526599) (lf 810731499300257799)) (node (node (lf 10625756950164884619280) (lf 1008923976758198330) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893165251) (lf 882806693175001126) (lf 13893165251) (lf 13893165251)) (lf 2040053) (lf 918836583665713163))) (node (node (node (lf 1187977) (lf 8412553050711841521688) (lf 1187977) (lf 1187977)) (node (lf 102266125508770) (lf 136347898544234) (lf 102266125508770) (lf 102266125508770)) (lf 14430150867) (lf 3195163)) (node (node (lf 12013756563) (lf 8486421102795223040044) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 134701181026340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1576312652513787934) (lf 3211615)) (node (node (lf 119309428007049) (lf 1008905281033994292) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248493729) (lf 5682263784414951669772) (lf 17248493729) (lf 17248493729)) (lf 1630363545429098570) (lf 819749699241558060)) (node (node (lf 2885984291) (lf 1116994970625966138) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 12348882992) (lf 14564237449) (lf 14564237449)) (lf 16577650871) (lf 117661435002891))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602443) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1026938376475672652) (lf 15235063971) (lf 15235063971)) (node (lf 118761216065672) (lf 972881985465417790) (lf 118761216065672) (lf 118761216065672)) (lf 206716307161176)) (node (node (lf 614411) (lf 7822338305145354944536) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1103472077786349576) (lf 26941055131661) (lf 26941055131661)) (lf 14430134467) (lf 3326241)) (node (node (lf 46732801155093) (lf 954857687458938924) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1103490771497566246) (lf 105015777091751) (lf 105015777091751)) (lf 53332689952801) (lf 3440993)) (node (node (lf 1269787) (lf 1035926877456089140) (lf 1269787) (lf 1269787)) (node (lf 17181376672) (lf 666609713886167052) (lf 17181376672) (lf 17181376672)) (lf 15906676909) (lf 117659287257099))) (node (node (node (lf 1204359) (lf 14362402942) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 1035945576267300948) (lf 12148121765) (lf 12148121765)) (lf 1495237412451287052) (lf 2105569)) (node (node (lf 647199) (lf 117657945587736) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1103496267310956556) (lf 3288719399) (lf 3288719399)) (lf 1098997070630109332) (lf 3211569)) (node (node (lf 84022336846697872777953286) (lf 1035922480751755308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 16442441776) (lf 12416639157) (lf 12416639157)) (lf 7181459491) (lf 3506539)) (node (node (lf 10738679948) (lf 8412670160794827784246) (lf 10738679948) (lf 10738679948)) (node (lf 1613893) (lf 909828289194442764) (lf 1613893) (lf 1613893)) (lf 131407076245678) (lf 1008905279020367879))) (node (node (node (lf 4630814725) (lf 1117019160485757030) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 1117009263874359380) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 3211529)) (node (node (lf 2214731789) (lf 1116976278928293912) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842879504) (lf 1103512760522489876) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 66526963769429) (lf 3227973)) (node (node (lf 18143619768341) (lf 9150422829054728552500) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 1103500669249847366) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1099004218327990436) (lf 3506553)) (node (node (lf 12819112095) (lf 8412634134196832010298) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 972878685319921696) (lf 125908377247941) (lf 125908377247941)) (lf 2023669) (lf 918834388602028086))) (node (node (node (lf 1237127) (lf 7822230218754297856024) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 9150612004428334268512) (lf 1400875) (lf 1400875)) (lf 5436448785) (lf 3178773)) (node (node (lf 1204243) (lf 819749698637578284) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1103496268653133856) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14564368537) (lf 3211601)) (node (node (lf 88520954929289) (lf 954862085505450036) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732412989545260630046) (lf 134706147213416) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1108016365720846534) (lf 918817891967762439)) (node (node (lf 123705863954585) (lf 1008908578226700346) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909063) (lf 101166210596902) (lf 15503909063) (lf 15503909063)) (lf 8523817079) (lf 1026922976333217799)))) (node (node (node (node (lf 548871) (lf 1008922871206674439) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 1008918473831350348) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 114361558171728) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9445854497302812229816)) (node (node (lf 81000834017446539126980612) (lf 9150503878454858579992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (lf 1744981) (lf 3227943)) (node (node (lf 14295408787) (lf 117659287765036) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 1103512761730449446) (lf 135802102669463) (lf 135802102669463)) (lf 141302345441489) (lf 3391845)) (node (node (lf 12550660251) (lf 98964503085108) (lf 12550660251) (lf 12550660251)) (node (lf 6644342851) (lf 7305577262904345001996) (lf 6644342851) (lf 6644342851)) (lf 7449960551) (lf 1035922479140667403))) (node (node (node (lf 1597587) (lf 1035951068658057312) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 8412724220483030745172) (lf 15369412773) (lf 15369412773)) (lf 112713566560397) (lf 3219847)) (node (node (lf 1302673) (lf 8486511163792654336024) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1103469879568367636) (lf 4228243499) (lf 4228243499)) (lf 119311441748119) (lf 3473717)) (node (node (lf 100615582834835) (lf 7527091336166825705524) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 134704134553680) (lf 16711622839) (lf 16711622839)) (lf 15504007363) (lf 3441009)) (node (node (lf 2214846491) (lf 1035945574254034998) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 828744804740546580) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7449747505) (lf 1026919680147488820))) (node (node (node (lf 11074117765) (lf 136347898544139) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 123159664476256) (lf 127005875298467) (lf 127005875298467)) (lf 7449731143) (lf 3326217)) (node (node (lf 3288473609) (lf 7822230229749414133804) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 134702523662358) (lf 12550840499) (lf 12550840499)) (lf 1549304248956297300) (lf 3227975)) (node (node (lf 48930482233367) (lf 8265060178308352278580) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 1103496271471706186) (lf 104466155454618) (lf 104466155454618)) (lf 61029942616135) (lf 3416479)) (node (node (lf 855771900802187414) (lf 918836587021303866) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8412670172895966150788) (lf 828753601907441700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023651) (lf 1026920779659116598))) (node (node (node (lf 9739988966106397196292) (lf 8486313005409049673752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 123153758896224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101206735) (lf 3227927)) (node (node (lf 10134659219) (lf 8264979109117012951084) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1103475378200330276) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1720522) (lf 3424597)) (node (node (lf 119307280507017) (lf 117659824635956) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 675614717875765256) (lf 12819325087) (lf 12819325087)) (lf 1108016365720617126) (lf 1026904284635267079)) (node (node (lf 1319057) (lf 1026922976736215098) (lf 1319057) (lf 1319057)) (node (lf 14564253893) (lf 972878685991010346) (lf 14564253893) (lf 14564253893)) (lf 8523800631) (lf 102261695397899)))) (node (node (node (node (lf 286739) (lf 116555346771975) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 9150611993433217990732) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 1071975470918910040) (lf 113263389532354) (lf 113263389532354)) (lf 2105581)) (node (node (lf 112711552835717) (lf 8412670144302153367576) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 134699302060040) (lf 130303739125901) (lf 130303739125901)) (lf 1531272257522516036) (lf 3162411)) (node (node (lf 99516071190661) (lf 1008900881645305900) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322663) (lf 1103512761998884906) (lf 135802505322663) (lf 135802505322663)) (lf 123709555343520) (lf 3539301)) (node (node (lf 1532059) (lf 8264979114614571089974) (lf 1532059) (lf 1532059)) (node (lf 14161584323) (lf 666609716973174796) (lf 14161584323) (lf 14161584323)) (lf 8523735143) (lf 94566456066059))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1008922873220038740) (lf 1368103) (lf 1368103)) (lf 936861435992506508) (lf 3318163)) (node (node (lf 1433735) (lf 1026904285038542872) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 134702523645972) (lf 7449600047) (lf 7449600047)) (lf 135804116066455) (lf 3391803)) (node (node (lf 118209782161559) (lf 819754096684089396) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 134706147819630) (lf 16711622837) (lf 16711622837)) (lf 57731139018789) (lf 3391859)) (node (node (lf 2080595991) (lf 1008906380545622070) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 828753600967917590) (lf 15369543875) (lf 15369543875)) (lf 202317119488048) (lf 1035926877187244043))) (node (node (node (lf 13221798021) (lf 7822194189957278826520) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 125358687731812) (lf 12416508041) (lf 12416508041)) (lf 16040730831) (lf 3293453)) (node (node (lf 5436219409) (lf 8486313016404165951532) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 134700241584150) (lf 12282388643) (lf 12282388643)) (lf 14564384981) (lf 3162443)) (node (node (lf 48929945329673) (lf 9150503893848021368884) (lf 48929945329673) (lf 48929945329673)) (node (lf 483373) (lf 1103500669920936016) (lf 483373) (lf 483373)) (lf 108203214782563847118798918) (lf 3441023)) (node (node (lf 1297054836638023696) (lf 954865382698156090) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1468229558381068294) (lf 828755801064947750) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 1859763) (lf 100064014286855))) (node (node (node (lf 1188963496839159814) (lf 7527109335172172431384) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 837765199746654370) (lf 1117018060370149476) (lf 837765199746654370) (lf 837765199746654370)) (lf 1008921229322190992) (lf 3490073)) (node (node (lf 10403111059) (lf 9150422824656682041388) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1103492970386636836) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701903) (lf 3227993)) (node (node (lf 119309428007061) (lf 8486511179185817124916) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819308705) (lf 101164197412872) (lf 12819308705) (lf 12819308705)) (lf 8121032805) (lf 83571339624455)) (node (node (lf 15100813465) (lf 1035930177333149754) (lf 15100813465) (lf 15100813465)) (node (lf 14564253833) (lf 114361557975088) (lf 14564253833) (lf 14564253833)) (lf 16712130743) (lf 102263037575175)))) (node (node (node (node (lf 1106053) (lf 123159664713824) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 1117004865827848268) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1071964470836445252) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563640414)) (node (node (lf 385041) (lf 954846692342661144) (lf 385041) (lf 385041)) (node (lf 129753983303820) (lf 1103475376589717516) (lf 129753983303820) (lf 129753983303820)) (lf 119311307530389) (lf 3375405)) (node (node (lf 117110136283269) (lf 1026915280154820652) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 134703462531120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1859683) (lf 3359083)) (node (node (lf 10403094669) (lf 8265060179407863906358) (lf 10403094669) (lf 10403094669)) (node (lf 15235342531) (lf 738667311682322444) (lf 15235342531) (lf 15235342531)) (lf 16040902862) (lf 918833285130780683))) (node (node (node (lf 1409392645) (lf 1117018060974129252) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1026937271729553492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1695823) (lf 3514795)) (node (node (lf 1695919) (lf 9150620972045170425880) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1103496267847827476) (lf 12819226791) (lf 12819226791)) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 8264979113515059462196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 134703328591940) (lf 16711622809) (lf 16711622809)) (lf 1603338648727093284) (lf 3408249)) (node (node (lf 6375596055) (lf 1035927978309894198) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 909828290133966874) (lf 13758931077) (lf 13758931077)) (lf 811091) (lf 1116991671687872523))) (node (node (node (lf 188423) (lf 9150359763266782461976) (lf 188423) (lf 188423)) (node (lf 11141415048) (lf 126458199523430) (lf 11141415048) (lf 11141415048)) (lf 1071971074416656582) (lf 3244303)) (node (node (lf 10805715081) (lf 6863008545114027376684) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 134700912214048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16711885015) (lf 3391821)) (node (node (lf 88520954929301) (lf 8412670159695316156468) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705583) (lf 134704670687320) (lf 69823216705583) (lf 69823216705583)) (lf 131407143526567) (lf 810731499300257803)) (node (node (lf 10805829785) (lf 1026938375267713082) (lf 10805829785) (lf 10805829785)) (node (lf 14430036163) (lf 891813892429758502) (lf 14430036163) (lf 14430036163)) (lf 2007269) (lf 954865384644313146))) (node (node (node (lf 1253513) (lf 8486340027006813945880) (lf 1253513) (lf 1253513)) (node (lf 102266259726498) (lf 1103458883646619656) (lf 102266259726498) (lf 102266259726498)) (lf 1745107) (lf 3277083)) (node (node (lf 14161240211) (lf 918828890439909420) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 134701181108260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1576329145188204574) (lf 3277151)) (node (node (lf 6789122479188201341064) (lf 8486529193584326639668) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752191648) (lf 5903624713299868942348) (lf 12752191648) (lf 12752191648)) (lf 1630363545429098538) (lf 837764092583575559)) (node (node (lf 2886000675) (lf 8265096220299510841420) (lf 2886000675) (lf 2886000675)) (node (lf 14564335753) (lf 130854232637488) (lf 14564335753) (lf 14564335753)) (lf 1117028512710705334) (lf 1008918473160097799))))) (node (node (node (node (node (lf 286725) (lf 112158642372615) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1035945575730430028) (lf 11476983971) (lf 11476983971)) (node (lf 118761216049288) (lf 107764488405060) (lf 118761216049288) (lf 118761216049288)) (lf 206716307046488)) (node (node (lf 1155085) (lf 963882480644489240) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 1103473177297993736) (lf 3020251173) (lf 3020251173)) (lf 14430134419) (lf 3195173)) (node (node (lf 10182981044251920580612) (lf 1008923975818674220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 1103496269055787046) (lf 105015777091735) (lf 105015777091735)) (lf 53332287299617) (lf 3490145)) (node (node (lf 10404224882845061103626) (lf 9150620987438333214772) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 828743704692031500) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 1008900883591462956))) (node (node (node (lf 1335431) (lf 1026943867054456839) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 117661972119636) (lf 11611185285) (lf 11611185285)) (lf 1495239061920055308) (lf 3162371)) (node (node (lf 647215) (lf 1117010365533585432) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 134699570495500) (lf 4228259887) (lf 4228259887)) (lf 9002984002601856041108) (lf 3244337)) (node (node (lf 10256524826167014998022) (lf 94566456573996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107974297) (lf 16442523696) (lf 101717107974297) (lf 101717107974297)) (lf 15504023779) (lf 3285391)) (node (node (lf 10335977612) (lf 954863185017077814) (lf 10335977612) (lf 10335977612)) (node (lf 55531042021443) (lf 972878683977744396) (lf 55531042021443) (lf 55531042021443)) (lf 131407076245678) (lf 1008905281637974068))) (node (node (node (lf 9463472261) (lf 1117019159478976523) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 116556689129556) (lf 12282355879) (lf 12282355879)) (lf 5302214727) (lf 3227913)) (node (node (lf 3288473613) (lf 6715425585324827770924) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1103469879702585366) (lf 3691421747) (lf 3691421747)) (lf 53332287332377) (lf 3293509)) (node (node (lf 13745439023113) (lf 837768495193604148) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 134703462727750) (lf 105015911276715) (lf 105015911276715)) (lf 9003074083391570215076) (lf 3539321)) (node (node (lf 10671579287) (lf 8486421110491804434490) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 101165808025632) (lf 117111747289221) (lf 117111747289221)) (lf 2007267) (lf 954863185621057590))) (node (node (node (lf 1368199) (lf 963869286504759320) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 1026943868799320160) (lf 58827831877675) (lf 58827831877675)) (lf 6510223377) (lf 3195157)) (node (node (lf 1543675923) (lf 7527109346167288709164) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1103500666699710496) (lf 99517816152213) (lf 99517816152213)) (lf 16711950553) (lf 3244369)) (node (node (lf 101715631349911) (lf 1008923976355545140) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070832476190) (lf 5460866824533992112136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1108016365720846502) (lf 954846689523597323)) (node (node (lf 10805780625) (lf 9150593969139103825978) (lf 10805780625) (lf 10805780625)) (node (lf 127008023044291) (lf 101166210678822) (lf 127008023044291) (lf 127008023044291)) (lf 8121147495) (lf 1035930177937129530)))) (node (node (node (node (lf 155659) (lf 1008922873824018516) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 9150593979034708475980) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 1071971072872398928) (lf 13893214411) (lf 13893214411)) (lf 1121531563521802424)) (node (node (lf 11611021453) (lf 918817895323631640) (lf 11611021453) (lf 11611021453)) (node (lf 3288702989) (lf 1103492968507588616) (lf 3288702989) (lf 3288702989)) (lf 48933972369429) (lf 3260711)) (node (node (lf 117110136283283) (lf 1117010366875762732) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 134701583302698) (lf 105015642841255) (lf 105015642841255)) (lf 123709622460577) (lf 3424613)) (node (node (lf 1302683) (lf 1116991672091082804) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 8523735147) (lf 94565113888779))) (node (node (node (lf 1597603) (lf 1035951066443415563) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 8486511196778003169364) (lf 15369281669) (lf 15369281669)) (lf 114912724033677) (lf 3227907)) (node (node (lf 1433745) (lf 9150593950447406153752) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1103472078591655956) (lf 7449468971) (lf 7449468971)) (lf 119311441649815) (lf 3522869)) (node (node (lf 118207768879251) (lf 8264961099116549947444) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 134704671424600) (lf 12416639129) (lf 12416639129)) (lf 15504007331) (lf 3457393)) (node (node (lf 2214846487) (lf 1117010367546851382) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 828753600833699860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7047094321) (lf 1026919677798285323))) (node (node (node (lf 13221601413) (lf 6641602569237720039448) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1117015867252473952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449862223) (lf 3178765)) (node (node (lf 5435957257) (lf 963869287846936620) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 1103489670912180246) (lf 12148170915) (lf 12148170915)) (lf 1549291054346960920) (lf 3260743)) (node (node (lf 48929945346057) (lf 8412634130898297126964) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155389082) (lf 1103500669518282826) (lf 104466155389082) (lf 104466155389082)) (lf 61029942616103) (lf 3359103)) (node (node (lf 1318945) (lf 963886880972767290) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 765702103586127908) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 1035927978913873974))) (node (node (node (lf 9739988966106397196292) (lf 9150395792063801491480) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 9150621013826612281444) (lf 102816082665643) (lf 102816082665643)) (lf 15101206733) (lf 3277079)) (node (node (lf 10403094675) (lf 8412553061706957799468) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 134701180649508) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1720474) (lf 3473749)) (node (node (lf 119309428007063) (lf 1117010367412633652) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 720650714149552136) (lf 12819292335) (lf 12819292335)) (lf 7047274597) (lf 1035911486239457304)) (node (node (lf 15100813457) (lf 9150611983537613340730) (lf 15100813457) (lf 15100813457)) (node (lf 13356277897) (lf 101166479114282) (lf 13356277897) (lf 13356277897)) (lf 7986798647) (lf 1116994970222804999)))) (node (node (node (node (lf 548883) (lf 1117009264881107028) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 1026932873683042380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 130854232637544) (lf 1679437) (lf 1679437)) (lf 2007277)) (node (node (lf 13758734477) (lf 8486457120597125791768) (lf 13758734477) (lf 13758734477)) (node (lf 130303739076749) (lf 1103512759717183496) (lf 130303739076749) (lf 130303739076749)) (lf 1531272257522515988) (lf 3195179)) (node (node (lf 12147925125) (lf 9150593961442522431532) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 16443179056) (lf 135801968320663) (lf 135801968320663)) (lf 140752589619360) (lf 3359079)) (node (node (lf 12550627475) (lf 8412553067204515938358) (lf 12550627475) (lf 12550627475)) (node (lf 15235326147) (lf 666609717644263436) (lf 15235326147) (lf 15235326147)) (lf 8523735119) (lf 819754097288069172))) (node (node (node (lf 1409359877) (lf 123153758814219) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 8486529211176512684116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1062963875027697804) (lf 3326211)) (node (node (lf 1695879) (lf 9150611964845915668504) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1103486372243030036) (lf 11745452199) (lf 11745452199)) (lf 1108004270019068102) (lf 3162431)) (node (node (lf 118209782145171) (lf 7527109350565335220276) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 1103496270666399806) (lf 12416622745) (lf 12416622745)) (lf 1603338648727339076) (lf 3424627)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 972878684648833046) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 98965107064884))) (node (node (node (lf 7231862348606289805445) (lf 963864888458182680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 1117018066275729508) (lf 12416491657) (lf 12416491657)) (lf 13893198023) (lf 3326221)) (node (node (lf 9731940489) (lf 810742498040643628) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 134700509560858) (lf 12282388627) (lf 12282388627)) (lf 136903762043093) (lf 3195211)) (node (node (lf 48930482233353) (lf 918833288486420532) (lf 48930482233353) (lf 48930482233353)) (node (lf 434221) (lf 134704133816400) (lf 434221) (lf 434221)) (lf 108203214782563847118798886) (lf 3473791)) (node (node (lf 10625756950164884619280) (lf 9150539925943575281722) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1468229558850871302) (lf 101166210220070) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1728691) (lf 100064014286859))) (node (node (node (lf 1122437) (lf 7822257240352062128152) (lf 1122437) (lf 1122437)) (node (lf 95669055742114) (lf 1117019159479009382) (lf 95669055742114) (lf 95669055742114)) (lf 1728595) (lf 3522841)) (node (node (lf 12013723795) (lf 837764097147093036) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 1103496268921569316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 69825498701855) (lf 3277145)) (node (node (lf 101715631349897) (lf 1008905279691817012) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248542905) (lf 972852293282758664) (lf 17248542905) (lf 17248542905)) (lf 1621361843598311524) (lf 83571944439832)) (node (node (lf 1335331) (lf 1116994970223198266) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 118759604551728) (lf 14564335813) (lf 14564335813)) (lf 16577781975) (lf 102263642112058)))) (node (node (node (node (lf 1204357) (lf 126458199326731) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 112158642618444) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 972891875701358672) (lf 44535388872717) (lf 44535388872717)) (lf 1720444884563640382)) (node (node (lf 647185) (lf 1008923974476496920) (lf 647185) (lf 647185)) (node (lf 129753983254668) (lf 134699570036748) (lf 129753983254668) (lf 129753983254668)) (lf 117112149942421) (lf 3391789)) (node (node (lf 7822230218758660702340) (lf 9150611975841031946284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 134703730999344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6913040483) (lf 3391851)) (node (node (lf 10805747853) (lf 8412634131997808754742) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 16040902830) (lf 954862086109429812))) (node (node (node (lf 2483134469) (lf 125352782102535) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1035944469642133588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436465227) (lf 3547567)) (node (node (lf 927837191354318982) (lf 1035911485635477528) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 1103500665894404116) (lf 16040452263) (lf 16040452263)) (lf 1108004270018969750) (lf 3547567)) (node (node (lf 7896026205551489900678) (lf 8412553066105004310580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 1103512763743715396) (lf 1531963) (lf 1531963)) (lf 130307497681061) (lf 3424633)) (node (node (lf 6375858207) (lf 7822338323837052616762) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 972878684917268506) (lf 15369674949) (lf 15369674949)) (lf 811059) (lf 98964502642695))) (node (node (node (lf 319495) (lf 774702707247513624) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 136353804124266) (lf 101166211170440) (lf 101166211170440)) (lf 1712209) (lf 3260687)) (node (node (lf 14026940553) (lf 7822239236948668891180) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 1103489671583268896) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 3440973)) (node (node (lf 84122774184073) (lf 8486457135990288580660) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705567) (lf 134704670769240) (lf 69823216705567) (lf 69823216705567)) (lf 135805726941383) (lf 819738704125280280)) (node (node (lf 1319071) (lf 1035945574522470458) (lf 1319071) (lf 1319071)) (node (lf 15503777987) (lf 909828290939273254) (lf 15503777987) (lf 15503777987)) (lf 2007253) (lf 117660227526714))) (node (node (node (lf 106507) (lf 837753100688637976) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1103463281693196296) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3178785)) (node (node (lf 7748434236364146507923) (lf 963886880033243180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 1103512761596231716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1843297) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 1026919678201331764) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17181425848) (lf 6051198665889813790732) (lf 17181425848) (lf 17181425848)) (lf 1630363545428901930) (lf 837764092583575563)) (node (node (lf 11208532131) (lf 954875278302806092) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 972891874627551280) (lf 118761216065732) (lf 118761216065732)) (lf 2039929) (lf 1008918473160097803))))))
set_option maxRecDepth 524288 in
private def p22998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8a38bc7310e311b8639886e08e231cc438845c38ea2170a380c7510e391bfe3a887168d7b1af438046e98d7a1ba237ec6ff0e351bde39386fc8d871c9c37b46838e4e1a0a315c74b0c551a1e3a586c28c6f1d2c34345c38e66170a00dc637003518be317801a8c5718ac00d46278c4e006a036c0cb00b601b21a1c343036e0ab41b24cdb80be336a643c0eb00ba321a308c5db0c21150e2ee854285df17841774c3380ce30ca127c067049d12962ef84a48273019409c413f80ca04fa0a0c065028104f6032813c8277019409d45418bba15022a4c5dd0a9115162ee85448a8f17742a344ab8bbe12aa253c5df094d128e2ef84a28953177c25442ed8bc20bb2178c5e105e10bae2f082ea8c17176c305460f8bb6183a306c5db0c191b4e0b086d2987f178461f4c2580ce309268dc15703ad346603281c302ce04e2036cccd00d91a3e0e1806502ba1a3a61dc4311875345e03281c302ca04e2663c5870535182626e85f30c11324e15380d105891a5e649869698d306dc02f82f5198d01d6066807487d301a41f446bb8dfe1aea33cc7490cf1311e6348267188d345603f80c7051a00fc0444d13805a0f32688c06703860c2409c4d0f838602fa686c02f0799197e1f284bc8473017c11c40a98cbe02a2685c4e90a35342622980be9a0f1b243214d05865e0c6a646cc8d0151336e1558c688daf1d2c36b46cd81020ac432cc05b015219643a4864300e2001c635465d8152196432e87490e72190c3668cdb07a1340e189837298ff0afc63f4d01995e076a67ec1b7010233f2338c2f50ce133fe15d85a299fb03ac17a8c8e99f711c405f4cf9812e10ea67bc0cd088e18c267ac43f00b63272679c0cd089615443184cf1889618c2677c4550b4533b622c85a299d70b042d14ce9857609f2331c6630151337e02d8cde99cf016c0a5812699cb191c373463180b618c2671c63507ad330e0a58cc299c319640544cdf815219643a4864300e131ae635823899bb02ec05c85a299b7002403847358e9a1cd42e14cd984020a7a668c05b19a1335e32386a699ab032c669c05b00e9334601c806c992f052c06582a50ce131fe2b185a68d23016c01d806e8ce3016c33886ff0d2208dc00a800718fd19c602d864b0ce2325a646cc8d04791ae639386b88c67006c05486330c551a6e37f869a8d8b1ce43624ccf84020a72369c0ed19611a2635e86d28cfb1a24054465b8cb602a20c3c343015219f40c34ccd995e0752665c05b018602240378cc98c8e194a663c0eb024909ae1a1826a998b020c13546b58e9a1ad2661c05b019606bc0ea8125198319b434046578dd21af432b46558d361bfc32a4cbf840e0adc13e4cbd8bca180a39fc7410e7d198633080a88dd71d343754cbb86520c7265cc1f1070532de0e483728e9f15c461b46218ea21d3c31046678cce1d2c3224cb581c232ce22a80be996301940e5830702711a563a486948d1b1ce43464caf8d02191e39c8646995b052c0ea4c8f80ba02a4647812a990b02ec1b9462984da1a543148c848ca31d2c3284cab98561c2a63ac5390b8631d43854ca98e961a5a646cc8d0d19329e0f88384993f017c64f46898cb21d2432746398b1e249231ac6d3015218e433143d38d121a4431486350c861b441e94ca58cba02a2318c0a90cb2197431486310c861b341e9c3d300e1328e39c86cc99431a4437f86d0993f07f411c4c9d871e0f6264dc32904b5326615c827c992f01b40028124992b0224162865119271d2c3524c9188a202fa336c7390cd9323e3368c8d8e721972354c6350d510f4e00483d28cd71d243354c8b80da1cbe054872f0c85311e62382c4991309fc1624c7b98f61a22643c1b50249321635182c48db31d24344467b8e9619ea364c7490d9119f633d86338e96196a316c1890cf619f431686330cb61b64054800d0815320e06881d501521cbc33f4c8181521974318866d024d1a3e07681388cdf19bc393868e98ff04940368c7d8cd631ee3a4864298f31d2c3334c7787e612da63ac7510e6531ce0688c6698e318d43484c6f83e21462636c7530e3f1d3438f4c6b8d2202a431a866084f30ae413c4c6983fa08da633c2c501521a8c397c7490cb118ee31d872e985b179430f8c2d0c01319622f843298c708b450a4c318bca30c2630c5e518bf130c30246b38bbe0ee4251463f8c7e1aca104c20904161762320c23505f107ce320874e80f301e40f981808c4317943104c5d8e7a1aae3a686aa98b7178462d46418c821cec3024c5b85960bb262cc5e50c09315e10180308d631d4435844d98bbe11ec26c811309491cde2f984dd0c463152376c7370b8519d63a086ec81f703f407d85d88c7b18f433a4c558bb61822629c1ed01220692628c5c70c31313e15c8274989b0adc13b4c4b869a0d441008c49857209da50ac5e106620baa509ca130ade15d450d4a13942a15cc5094c478d121d2435146b78e921ada622c009000a000422083d1024e310e3678c418e4e19ba61fc2cd05d5081605b80308407080c10285d88c23188c30846f98e921be261ec4e70c2112fe2c38618897312fc2e784b89877144430c4c39857609e261bc6030a7230d639e870d8e9a1c32619c563184911b62368473017d30c63018c2f8c3e30b639d8c2b8ea21d3a614c5e90c09309e23f84810061309610382b7049d) (q (ReplayFast.packedGroup 6 0x12da708c58f1afb14846be857a9c1f1634291857a9c1b161c04b829c9c170ed41e180309a27007c689472d8e121cb2704c5f11c05381e11282989c0b08941784d539aa601c2306c4dd0c19380e311860a9c0307d41c24dff80fa06026fecc2b0c3d37ee37884949bf301f426f83e5080537de27084a29beb0d6c6184df38a4214e26f8c5d505dd35b62238d6c8c7f18fc3014def8bd237ba17dc63f05f537be17d8ded8c0a18fe31f87469bd7120c2794de983d20e02306c5f30c19049663e81249bcf083410785d89bcb020c15186609bc7021422486d486670ac40df8ca4822b0ccc08a82f09bc317ac30f4ddf838a02fa6eec20104e91886310873a9bb730d43014dd987ba00c217fc06505fd375e2418d989bab148429d4dd39af215f26e8c5b31b9f18ec3a14dcd9726053c5bc42ff80d212e206cc0e101b22e4217bc2f70b760bfa62ac5f318a9372e1408cc49b9300d420d808a9b8f154c1eb4dc580a2047a6e1c563049d34b60218d2c9b830ae405f4dbf819a01ba6dec64900dd36ee24984ce8ccf124c333806e9b73039c0758b7a8ccf199c0834db78862317a6dac03700dd320602e8c809b6701540184db18a5a17e42ec469785460b1434b8cc49b5f11342a683d8989f071c07a814086930d246274dad86b209941a54dab86d20b4c1a54da9812e06a2274c4e90a2d251e4a3835711ed369e28f85389b4b155c37f870a98eb147c63a4da38c460e126cac33b0c21212611282ea908f044419982ec9087120c27747e98b1e187a253c4a7108e176c3f48d948d6711f435947e9909218543f4871910861d5c2c78849094e211c19d837f0c160d642f1861e9b37312c61f4d958c46186219ec623067a18326c4c1f10a2d35f629b8c618e121c8262fc0db013120e623e84a4894f317c39e8849197a129c2ba883898bf129c41c871f1af920be375870d0a6e16f424a481f88fa12a2253c4a70e7a1c7c3f44813812e06540d3478d8bf61302253c8490bca317c25347719b3615fa253c771105e1e3442485e50c0a1314409881f077e11ec25347718f1a31846d088131b2a362426487709b430efc2554d898f1a07ac6c44c6198c221226cfc22d05e1364631285129b130ce46c3c07d03051fa642480850106367a3dac47b09491e363c68d891b2220bc3f483530f6a18942f086188f1b18546c48d91105e21242f280850106210c2c7857f0e421c7c39f872b09de36842ba88390b0a361c3c64da18b62180422f84c30a25367e421857f8b1e15fa6cec1f10701366e38086da8fd31fa46ccc19509dd36466c8881308fa13bc08d81950f6a0d4c3f44d9788fa128a6cacc591091364642484c50bca36446c9c73d0c093646080808501061bac38f84970b7a16044214d8f823212a26c6c52b0a5200c26c5c085010615fa6c4c483103d07be0f781e1017d361e1aa81950fd1361608984a49b07108c2d4857e9b0305d40d14d7f810a01fc6bb4d7d908635ee04280831ae935e639f87209aef118c2114d758a4216026b9c6250c3132de15c8349196d1b4602f86d1194631c46528011047135c606c80be9adf19443654d6d871e35ae1ec8d699a0e01c2399c05d0e66310c0954d678076359606680709ac7198435d83649ac300ec1ec8d0700dd357e2c384389abb06c40364d5b865e05026acc1bb05ea04926abc48309d90e760648041083e02321cdc39d073617626aac68907a1061e04182ad030d354e63d823898d30bd4634866f046d328663d82368477328411d4d5188861b526a7c065039602fa6a6c035083e352e0378d499992022a687c0651a1d351e061803500dd35161b680be9a87135423d86b29a830e241e84d3f80320f62650cca107ad34f601d806c9a77107c0454d398a0e075a69bc2970c31330628181d71982049a69ac2c10b4934ce30a83849a6300ac1194d2f821608740184d2d8926041a695c39107d1080e10182329a5301c463d8cda9a4f00e40384d2598e2192c6694d238396348607681389a3f147c61b4c518776160c62885409a3b19ac6434d118c86334a67ec64719a518a6041828103f618a21cbcc7d00dd0e561cb83950bb133de0dc86d498d703341518039050207ec1368c6b0d3133ce1bc861899cf0a94063803f051a30f2670c3210275332e0448c6b0ca5327663586a6992f050c66943218bf60c6a18cc3190ba20c8264ac23d191b32841ec4c6b8c8e01c203ac05b00e9311e02f8c468c5b02143164629854618a261ec07f19291d4602f8c6a8e9b017c646474b810a33da3a4c2a519e50f4e03083d284d7020c1354741819e11a239cc2b119f91cce2248c9c8e6301fc6654727835e339a391c1af192d1c762ed8c3c80e3016c038407380b601ca037c05b00dd08de02f8236811b01fc046426d810609b20c4c0810311062e040818a87ab01841ea408980fe02221e8c06107a10f6603083d887af01841eb423b80be08ea11fc05f047d08f602f823c82570174095412780ba049a094c05d0251049602e812488170214205408b80fe022a38dc46308411036042840c8c13176c304470f82ce3442376c7410dd91c263a0870e8dbb1d3436e469f8e9a1a7a317c7390c5d1bd639c86f48cd31ce433446d58e923382313c7490c4d1afe3a486d48d5f1afc35746778d7e19da383c7090e0d1bc638486f08dc71c2437147198e62) (ReplayFast.packedGroup 6 0x3bf61a989e49df718940f8846f0a31008e0168023023d3be616382e49def025c7594ef584260a7a779c5d30ac93bc624280309d4f04d47534eef8e021ca20eec1dd017d3bb612585689dd7079c08f4ee9831a0692773c0e103493b96312851308be16c2771c20f0402150a752c5e71d4a383a770c5731da22ade55b87549dbf121c0184e238ae6388a70ac3bb1c293b762ca8573185917062e084969db715d42d94ed98e7a180a3c9c5e50f261c8276bc73d0c0d3b5638f8ed38e5616c2768c5eb0b2a1872767c5f309ba12da5fcc595147d2f0e5fa8bc30a0a2fe2766c4870bb13b2e24381370f193b26082887e9d8f163452146218c421812762c3bb0a8d3b0e2c78c2c88e311c40714ec18afe163c30fc7190eae187a75fc2310a8d2ade39f8cbc8c372b0455b861b15891bb637687209d7b16546f04ebb838202fa75cc2290a91318663085389d6f179461b4eb58e7a1802759c229053d35e66bc857e9d630fc42b44eaf87de0972754c227053d2ba675485010a0e2ba2756c5e50bd224d2755c4c512dd3aa6573850516b93a1626284c710dd34be1158d2e998306cc6604187836e061a61ec0c7187936962b78da49c4b15c47124e638bd6398a199c05f0665346e0658d1a8e6706f43994c69856231a201ec0e90079023601f808c9cef017c73b4e2b8372062a710c5df1c4138660de812a9b8f11346e34d3b819234ea6a6c0c91a9909ae156826a9b8710fc7424d9f838638aa681c1cb1a05360e2b78da690570afc6e148218662367a193c111064d20063bf80990ff7008401187af84ee02f420a478b8aa60f4a3c4c19509e11e060ca84ef0bae0d423bfc0af016209dc01784148d3b118c28444258d3a109436f8dd710411b7e1a987ec8d430d4c1ab877e8ceb18541c146098c121e3a29dc6df0e1219d424d849505c614ea304c585107510963048615010a01fc1ab87890b0a1ebc39087250e7e1b8c6bf842508460e9422f878b07521e0441b88111b2e130c35088350f7315d470d47af810a020c6bd857f10811e2630a808500fe020c3ca857f0e4a1b8c6bf84230f121e8e22f8c6e8f271cfc301478b98de20aa3c2c1951d151e0630a8c6e8d43139c41583a909c62042304c6090b0a160c35046098c1220042c383570f151a861ab87808c1318541ab86a10b0e200c6bd87210e7e18244028575197a2022304c6090ff51a8630a878f1af61c8439f86a10f2615d465e87948ef30b4c18d46a18c121e1234ec69d0d421ebc3d1879d0b0e1de43dc8d7b0a421c8470c8ea88f471e8c35087af010a01fc21186db0e02360a3d1c6a10f5e3aac3ce84630f461ea2755c69d0b5e161c3bc87b91af614843908ea985161c2429c47a388be18543d146a18c2a021403f85830f721e7435087250dc635fc21187a908be1e8e28984db0f451a8604280830d411a3e709868e9b0735ec3dc471d89aa128a34ec08501061ee4350869d0f721c7c39585b30b1e1f0a34ec7b90c2a021403f80831c321ebc2c285830ef21e7434e82910426360c2538e0f0ae61c943de86e3067635fc38e87a89b07160c3ce808500fe020c2938545074a109436d87010d4315fc3e1469d810a01fc041869d0d421c043718d829c3315bc2ba84a70f7a17c62f88e189d4f137c25c4ea59af21812751c5d50ad53a862eb831e9d3f054401b8d5c9d3b0b341a64e9b87120f5274cc28119253a5e22c8e95857616821e9cd6b07a53a4e2ba857313d5302e6058c170af22fba748cda70a72148450c4e8f8bf2149c2b24a1b94820ea450d4731806a1cc2746c1f9056208da745c47d09dd3a2629780309d0f0d4c4f74e85871610642054e8386a20dca626c20718993a066f3827c996303d46584dbf806e36fa73fc5690aca0c5c2fb81408b3f07fc127459d8b3a02f42cf4da58a3e369c2ca8da49cfb328c1e84e258bce147c71286029c5f154c7174de58b92171426041f383e61872345c68b046d1a6e662869b1bc939ee28686189cf306f40934e77810607f4315403d807a041a73ac41d011539ce2e984a89ce3154415280d10da20f6400980191c6539be03480670bee15aa736cdcf0b6139ae680806e9cd3190c037408d851a0232733c7430c0d39960fc82369cc716542aa4e6180d201942e985cd0981397e2eb85d1098139766e78cbc993f0aac64f4e5b8c4232f272cc6a90589395e0d781da8fe30d4c3f84e558d9e328c6208ca5001e049a729c5270a8515b615886708ad315b42e685689ca3004c1ec4e4f8bca187267cc58719f139360fc8e329ad700640038d6a9c97147c29b4e498c86391e36483d09c8b35bc04545f58bea0cb47014e438b0a1862720c105093538fe0348063080935861c48d609c7b01a4032847b097919be11f866f025538ee19d8e3980ce018c13047dd803a009c2c1858704651d8e3ee8799020a1d8a71bc06900ce38d6293856a9c670a943a843d387a608e2718c27d05a60d32717c2b30471340e15e8d029c5b0e842ec4e2b82ba04ea714c5e1097d389e19483809c4b1cf438685369c47179c3004e2188f6387e2fd85d88b7f16fc1724c5d8a4214da193c32718b516ee2ba85bb0e2214e42db85bf0c061ab662e82e48b771ab43a182e50b76180a70ec1c51b81386e2f286008a7716f4248853a9c330cec7014e17834a068c02580989c2b149c2a04e138bf6))) (q (ReplayFast.packedGroup 6 0x31863868ed298970f24629862503e206546258c491ee206940108c5f070a146c0ba8a151f2d314e77d83c88dcb1b5c372480188de342a3dcc56f0b1a31821e4cdd7031a0f243dc82cd1f591ee66eb83c9031a3edc7d647af9e42288a0c6c8010f0a0632376c5f70bb209ce2968e88831b1bb40c68f370f5e130c139818d1ed206546eb834d1e3a3ec41b6814103d20ce46ff47af9b3211dc139818d032a3c741a882650a421bb46c987b913691a6629786988ddb1e140c686ed1f6e25da376c6ed031a1ebc4688e6718a51bb63d78c53031a1bb44238e671202132442c4fb19bfa2882376c7af0dda314a7acc3e50a5a15aa6f5c3a51eb1314e629818d1bd63ec44bd4fb99c4a25d27d8c4c31e6b046c41c4deb98a61ebc0c68a3512f6132442388b098a7063453685210f5e06344bd8a15042615d46f547af831a1ebc4bc818d0f5e09cc08d82ef10663da46294e678b1e3ec24b8c4d912e118862f28620831b375c0c64deb9cce14e2486c2a701aa319a0c6c7851bd606347db819506a23ee448683571bf524361ab890d04ca06543dccf350f713ee60ca82650f5e3ee475589589f7317944b686051e6b1cf438f8d75081213c26fdc4c511fd37ae3c282728f6b13543da4c53845608746298c27076612a2629c21d045600c2376c5e51bd5083e2fc824b0a5a0f7c2b5418d9f6e06340ca834d06a23124013820f1e6a36642e78477189a09941b681951e3a09cc26285211f7237ec7dd835712ae314c3768dc107c615aa7ddc8db1b2623927dcc57504e50636139818d1e8225920c6ca47108e063444e89a7099617a46f5c575186a084c50a427384e61ebc6eb890e84e709cc400c5d71b3109ce7dc87af04e51de62c7857c84e70d5c0ca8351189a312462582731f2e07a40d2896f100237aa139c19506a2083c1a6836d18a63bbc139418d859a211c7b48dab06d20c9462687790bf606327dcc2cd1f6f06546258a149f6b11dc6cc46578cae11a27d9c0d50d2d3ec62ba8c609f5f01f420146bf8d7e193a733c7111ccd3186630872b0e1a1c7c6f982871f4d1a6e151869a9e8f0d5c4ad4d938bd2364a61ac601186a37ca6fec4c9113d1ca66fe87288ef30b4c7a387789e7b3cf44b34f6980563da2306c6230c193eb64b48fab86ae24227a6cf4d12d934c60288d309f5332ac6f94d9b83d20e123d7c1951b32366c2eb847d06a20d3462480270f5e0db40ca8c531b823bbe20787888ddb3cd42908eef06ae249447285ef0b1a0b1c3768fa69ddf236c4c4856f0b1a31847778fa698c314842d98283051631847d3461f8c3e3e9e290857c8f5f06543d784f09f4b0ee47af4cfb88d633ea7d1c39b07d137ee1d48dfa9f2f00840158f969b370b3419a8d9a9ef7068c74ec1a50eff012c08f43c987923dec166819518963a741a8877f187d3dee0ca82cd18963dec7624c2f985e18123bfc19506ea385c3bf87889d8b160c7624fa181f204f2632c40918c93e7e6e78e1a9f3b12142ec4f9b8b1e3d5a7cccc790d953e5e08f8f6e9f2b013c0d34f9384a215aa6c0c3c30a8905e60bc8d8087931e141e44f918b1e17b430e43c9832a0f242784e239ea6373c7114f8d8e861c5c2ab4f898a4e3e32662c5f71f111a66122856a8c5f07ec317869919893e3e29385449f1b0f947854f8b8bf23e261f2856a9edf068c7b781a69f0f118c7c2c58f0b613e0e11785489ba7374c3014f81946a132c44e4f7f8b1e30c27bec2c70bd20be27bdc5d50a5631227bcc2d9069509ce013821104e602fa4dec5e50bd2179c4de418d9e3a0da40c6813b06313dde291858d0af93dd62b585650492168a7b9c9670996219a7b8cc490346069c0108f6f83da02627b6c1c503453dae16c834c9ed3064462442d985b20b6c0184f67845e15127b2c3a300613d8e1c984149cdb39b470d4f6189c6365238ec47b0e393d7e08984e509553d762fc824b0a4e159a7adc58f1c9d1ab635686049eb311dc2514f579ba232f27aac47b09ae128a7a9c5950ae616c270ac5831c293d462c183c50a813d3e129856887931e043d7858307913c966d583691e493d361ab890c9e9704e42604f498e8e30a27a3cc4d069531261a88c4906991fee1698e208f271e4c3fd4f458a56087c2a14f4388fa01546f0c051095131b62cd87fb18da37827a0c3571209237e1ab88de9e7f3bcc25b4ddb9bb631726fdcc5d0e2737ec3894f3d86ae241a79dc2c713393ce608284969e6f0d5c48a4f35931a0d5c4934d93858e1cd46c94f33875220ba78dc24b1e353cc626289b29e5f130c2024f138b8a171c2b2449b89361c4a775c6ff0e751d3e28f85e70e9d0f26789840f032a1e0427785d30bae312c1a68547057210b41e48277034a3bac0138e1c9e5b17e418f4f2b8906384a794c5271e4f17e478b4eeb8122069477581a69e4b31343bc4f2387ca12da787c5e71e1d38b61cf8e2c9e43131452447fb8a46166c2bd47af8f5e1fec4008195034a069c0f4811e9e3f116405f4f1d85a60da41a64f1b8bf21de278cc477092d1ebe015802d0f5d3c5e125856a89371bc424d43a1874214c278ace0b0a813c4e245819709dd3c4622884149e1f15c43014f0d87523892785c5f70ac93c261cc845708293c1e2eb834c9e0b08a414d4f03808230f2347c68f0971363e0868030878f0f1c6c74f0186520c6277fc1e91b51) (q (ReplayFast.packedGroup 6 0x132426185dd20a601f482885dd209e1324829857503d63c82829c575114141460d1818302fe0cbc627504f8bba177c2ba8a22a09b1324450504b8bb6178445e8105130d1e8602187a0a09317e41914fa99f521fa26e9c5230b1a15cc6e9504786760dfa822c5df0c31410e0788030a083177c18d831f03963f3c710813aa07f20bc75a4d8f8096363a81ec2290a8716142a14ecd9d9a00c281dc03519bd076628281d899af335c66840d7808e035a81cc04d18bd40de02984a2a06b40647d350338b061522818c0ef01e613ba817c2bb196940b6158823c874710441d14c958aa20ac464a502b889a1e2a814c0c300e1409e194824b04b5323622681f907123232812c0eb024d408e340902199461f7a80fc28505460b1210bc353042d335e66b82c4a03b0e3c22383d8a03711447b1501983f60a0434b4629970a2dfc3148b82a02f00bc01682dd072934e60698d38a02b070c0d14fe581ea3f92809c049023d1d4622b839907d11b4636883d90026187600c87508a13113c222850885fb017402f82fc8ab315c42ac45978b2e13d430e501181da04f2807c1350301347e2f38d1ea01b0d4c473500388f6135425b4f6980aa08ca42cc07d200521567b48859098a215248bc903122e131c42e4f6989961324480490f9ed2243a7f6c5e11fd9402e27d81890cf61bea803c5950ae637d2396c5b10e5a14da802c58f1bb637fc20c85b09ac706fc2218d629fef309c251490d888606fc4864fe786e20df27edc22d14291c662c787189e3315cc65e4ebd890e12f2655cebd1956360a783c56308053b562f8833b0bea39be612825a9a9707a41be4c5b864a316a666c0d50886319a38cc5210e221c6480285389833163c7f3838290673b542bd482d80aa3f7a414c70d0dd614f41718498904b09bc1e4481d83820384648401b8d12006a407c1bd1fb51fde2258d408fbf111c3e5c38f07a11f0620e8d4a8f4f140c0d98d1a8ccf00dc33347a187121da624983ac867b01a4033856881670cf405984c30f421da4080882518b20d4c39e86eb0fbe1e143e58f1910151da6059833d0f4217fc3b484eb08fa1f023b4c1e9034606543d3433d90460164701833b104502ce0598825101e316439e86eb067a1e8441c880b0fee1da40828353092e11dc3e547f780ca018c3fb480f81661ab419e806500c6132c3b487f783d205fa19ec33d10491fc66cc87eb832a3c1a19ec025003a1fac08f86ad020201643d0880b0fe20cf441147f1898a1794302873d0f821bac78c47eb88fa1f043d04179832a05e23f3c21304b91f2e6cc87de8ef70d5c3bd428b999a334a02cc28b00b21e9c2e78d988f8336643d3c3530fbd1e6619c8e38851701643d040b58516319a059ce3b1045016617f85f300b21eec6eb87f080b3130c2fb85fb0bc601643d98dd70c0a1cec35887c10f2e02d4059806906e61e64164835b185e0be42a78553183101662fb805906a6375c3f3405986a60d5c02c8dd70fed01662b985e30986181439d8c2b0e8618ec38b873d0e3e016476e8ed1037e3fdc6eb87ea8f0f120c26046ad8d5a1f2c03380630ed70ca413046ad80d2019c0318e390d5a100c12e83a506621e9c737882d200e20cc1ab8e250f0e08a441446ad9c72401c4198e6f105a179c40e806700c6130c26f84d50ed6203c12e821306621e9c08282c70d5939be40e8e611cdd40262ea85cd063d28561658a14a00f207426e82fea00b3e9c1098265053539ce2c28e730a8d3fde2ca85e71c1e148c2be8f531eae11242ab81fd01aa1a6a718c2bb1bce38c26d2c5eb1b4905160a290049abf025c6af4c6f8c4a31ba046c0c70119367e2c28ff6988f03b46cf426984d2311a72ac05d1ca932362a98c8d1c5d40160d78fdaa0070f9426f8404a003138428b4fff93320d4c4994f678a823d147054e3785ae0b542fc8e370a4e083c7058f671f813ff65d88b73028e2eda766cfc11d993fee2e785d101fd035e06b80988ac315842ec4ff983e206a27fbc52b0446150a771cee304f93fd60d481a501de37127f9c053023d3fc67eb80309ed700c40c88f6a9fdf12141d14f9d8bf63e727f6c2cb1b613fae26589fc9fd30edc23f84a89c3f3f0470f4fb183263ec270fc4831c3d3f9e1ac8c309fcb071c09d4d3b808234ea7f1c2cd05d93f860e380f502713f7e1c9803091db0d5c1a988ec9fbb0d541a988da9fb7039c0934fd9863e0c6c0e5813a99c3338418c4fd7891613b42778415032608127eac18f09dd0bee2f282fb18b13f4e2fc8fc10bb13f4623e84ec9f9f0c7c7e6c0f90bb13b362fd8ecc9f97042c0184fc9859e0b440184fc185aa3f027e3c3030bb13f1625884ad0bb13f0e05780b10b4d3f0616b8030985f179461741f38bca07ca7dfcc27006204342524fbd812e10da0f3c135063103c607880f30bb107760f381dc9f7703bc0d24fb7811e06927d8c48b09dd3eb63018cbd1c9f179c52e4ab7956e393a6a2c36b1a893e5e00e802900c601a41e6840298a7314c3f44f71944e13244524f6991fe132442b45898b120f2427083c91e6f18946c44ed3989e068a744c3b908de12ac28986150876067c28a458184ca1602713c19509e51606204858084b3084c12c4dff8a4215ea6d6c9bd0c01342e1e4862503e20da47134c539b5a3e9a625c58f1ba2386a2c4cc4b0b960f2462985891ae5) (ReplayFast.packedGroup 6 0x4342678cb9107e22e342258cde993b09dc0a58b79170e0c241288b7f0072071c5bd8081170a072c5c482a7172a423c5cc80cb0356327474c8b83184a30cc2a58cf1171909de13b8b84a1b7034406690cf96fa431c5b3427781722e1c12a825116ce2dfc86d864b0d5243845c490cf16f2070c5be8e9919262e0c13f8276a19f2e1c12a90e1172a437433590cf16fa07046dc8e78a1c3437433590df8356072c0e48b791b72049a86ec64321a2436e03a8b84990f070c0e08b79190e2dea86cc44319bd435e339868907ad3a6e74d8b8a816b2e4c86a8b670356431c5be814d16f22e1c0e3825504ae2dec5c08b8516fe020402f82b101a202d286acb931b9a055c0e18b7c888b11342228b8d21a70fc45c850d19e462d9a867c0b9170a335e5b38b89054e032c8498b7f19ae09fc1408b8304ef081c13b50cb85522e12724c0a7013a0a841c790cb0a96167c5bf80391c9201c2866c1cb0281432e04e8d6d007242e2864c2bf08b61682863c0dd1e4709545c34d0f87ea2e3206ed0c517022e5c06e8063218e2e2c8518b9108aa43245c6838921962e0c70e82bb1712343c5ca8b7908963c8a865cb81172e43245c68551218e2e2c64f86930d123a6a864d0a307e62e42851d0a3172d431e5cb83f921462e42862cb99211f423c5cb466f87ea2e4a11fc1bb00ba0bd43378ca5191e1a3400a823e8cdf003c008866e9c67020c0fe8e32a18706bc0d88b7906262e227e6c0f71f9943060a1814b02722de285fc2a30502335a85ec6c91cd230cc6128b8d0a960f5a85dc445172142e65c3825116fd42de84d8b7ea16b2e54364812d028603041e8801300122e1c0378309060e191c5c08333171142ce0d882a70da905fe04182ad194904b60bf902d025a42460b38b86a05b05bc5c34c7b98f608f2692c2a5170905fe6d98b9107e604c68538b8c825b060c1848b8116ce04d40a182f3013e10f454c8183061a0c0c1838b89025a2e442208b8d19a63e8c321854b205904b609a812d0262349406f817e9a4b04d4098806502860bcc04f843d153242445b3818306120c341818b811a4a2e347d1854b07d62e2c3488643205b1b648164d25813e029c21e844d173202fc15d8b8303fa349411b4db388862e521cac3951b6542c60338a9919a201bc5bf803303fe00ec0188395171542be5c3830916f142b62a88b96a157037406c8b67215300e485250a788962e52852c0cf00e1428e2d78b84a1430c245c3509f889a0f5a734c305170d1d3611e874d0db2000c734502b856640aa84ecb8b203710a480d50818a9e354c840509b84ae2e1a84cc1bf1729354e00180111aa5425e6698b668ce32de46e68670a12709445c341b7a1262df468c80f516f606dc84ac3751711424e0d68b7b06723f82848c16b170d423e2d58b84a11b023c0d4508b8992132c51645599e1e3bac2ac50898b3e098a614cc291371156628f8558923324a448c84c5120932b60658cac922f215448b50878bf612ea842c3891b5d420e5b28b490aa62c2a82ac0550799343602785dd0bbe0e4c82a40218bba177c0108d0ca1030acc32c4b0d968a123c55d4b05960a153c2a88b4a960b2c342a68b0494ff123c53f507f88563c2283ecc811caa356e00b83d082ff060c6ad817ea0f7092c130507988c6142a83bc3bf0e393ace2c28eb29e530f94794507581aa4062839c0351a0e40a2838c5d10baa1592829c5d50a893de612a856a9d4717447514f2385ea3252708c48909d910de21d8437074a10247084cd9812e161c0c9803119b23832790cf6b04e23de275fc58507963afa78bc2250535361e26f8d869db30ea462e48bd917a258a68fc5c70b8a0f9478b495f8bba1784462c5750ae625f245ec3a912a922b606780cd1641225e36486f28dff065478e448f9e42130c2ee85c50c26172482988970926257c08286ff098a123c45088ab096e3914289448f912e3c84829849312be041437f84c5091e22a426185c50c26172425b8f231c8a144c68f88ac891f225c79090530926123c4af81050dfe17944148ed88dff130c2ed88a71e4622f42ed85dd116e147c29b870b0dfe130c2e285c9096e0f3c73188c4a0df01cc836cd070fbd41ae04b888ca0d30d5c833c0d50589257e26185dd0b8a176c2f085c912be25bc4c08f23130e263c28f85eb0b2a14dc38586ff20d215524afc5e109861774264886720ce21aa44bcf21098617742ed85df0bc2225c4ac896312ba3c8c4b2906b12bd225e8298f21098617742ed85df20da224444a889b1e46347c44b506d9e4205545998f21152a095c1718afca0d7147c8358cbc9a3f0b8c68f506b8e861c5c2e285c91cc641a61e784b6a0cf17842ed886f1e463894436506585660a94594506383f20a9411c50619a0e01ca5abc4c315d22b94281850716ad415621683cc9c8b0fac59e441b81921f7c20d8e44a097033c34841e583ca145a790c4c31e4217742ed85e120a63c8c82d905f20aa412a82fc5dd0bb6177c520505d8b8a17240e184baa0b7177482784c90aea15cc4595059945e132c44b5055a0aa15bc4c05057898a13244564a41947615bc52050558bba176c82581050ade22da829c07d0202130c828c33903d2060a827c5dd0bbe15cc2ba8a369e4717142e48f229e43130c08085db0bbe1784790896f14520414453807d03d24142790c101209e)))) (q (q (ReplayFast.packedGroup 6 0x2e042a9861d16f206d4040805d047a19843318c710d1219ba07dc23f025618745bc81b5010203745c6823d01f62e645c38255172e2d9c2a6863081f7020430e8b79036a08f402e80fb025602a462080e500560afc12782f3072d04ae06e813081f7061430e80dd01f6428c5c8812b057a08fc30e8b7901ca009400a8455196a02fc5be831701be190c5b3866b02960f5a11fd0db170908ee30e8b79010206d411e805d0cc21aec1a1412b830a03745c6861d16f2009400a80fb057e04ac21e8441017e2e4406c80df16fa2e145b3814b19ad04ae30e80dd030a03ec15f85a70a9618745bc81b5010203745c6823d170e09543188b6681f73fec83885650ba603fa06ec12b01ba2e042b190c481bb037430e8b7905ea03ec5c48b87035e09da07dcb8501f62d9c11d812b0a9608f486d8d530cb103ee06e861d16f211141f48015025608ec30e8b79218e2df40d7823f06262e442d2854b15322e1c12b8b8516fe2e5c72685ab01022e645bd855f0ab603ea11fc54b04920ae45c28b811706436c719423b84762d9c06e861d16f208fc222cb8905ea0fa67918b80847f08ec5b3843d004a005403d80bf05822e641f990ba84770374179861d16f200ac11d8dcd029611145c38b7d173220ac366423b8476027c669423b81ca029430e8b790c8619ac093412b82562e441f98b6707d62e2c01d83f10c3a37345bc80e5172a06f40938c41047504ae5ca85a508be00b409583e9090e18745bc823d01ca06f422186bd16ce431c1fa823f16fa2e5c5c984bb0a2a320428185f3094e15cc41a46bd8c3a2de411e80e50e4e049c35e8c808e4f0374179861d16f237340a583ed170e2df45c5803b05661b365c082f521290ace11e8c251706020c66f412b81ba0bcc30e8b79047a039401580bd087a115c229845b049e2e545c78b9117322e040de80850b4a32045bc823f05662d9a06ec61d0256310432480dd16ce2e143668dcd07da359c5c546cda1b6334a06ec12b0ce6431c1f983f516fa2e4406e8b92800f35940038236825718745bc812b037a2e52095c61d16f20394095423fa18e0fd411f8b7c8d7b31040018dbc8cf716ac5cb466f9a7e38ba159c2b3172d187607a80f981f213ba2d3c025002a03042d280bf08aa2e422b0c61d07b115762a78b968a0f00e466f43d79cf22e521cbce1917290c5e5c880d901be2df45b3814b19a50c4e01280df1a1108f611e90cb173108f664382a101ca00ac1eb845b08b22e345ca8b8f072e093c179823d16f2386462187de847b00ac64382a1072e093c54c80f501f20c5c1898b891c6208f21cbc3d708b62e3422c8b8f071e2e5464380a701ca00b400f80251532152c1ec86cb0cf6141c19f82d91c560e5c07e8b7a8a0f0f5c2a58459171e2e5422d8b8d190e0a84072802b002a09f45c182ad17120dcc68182f30e662de21ebc2a100560f5c13e8b8305462e121ebc2a1004a321c016801f15320b6424585a7072f15742b0427786ea2df20dbc1bf036e0c1c5c4406d8b5e2e5a002c14b035e0014036423d855a2e0a06ec6bd01b907062208d4081bb141c5ca8443036613ea05ac0cb02ae01ba050ce5507a1005600a8b911b6600545c885a501ba2df40e08b6701422e240e581c916f236e45ca80b5047a33045c9423d83822d9c11e8d0e816b08f45c6814d0cdd028600a8b910b4a0f5c0e08b67014203745be823d171a09dc5c0805f03560ac40548683172a14140ed83f5016908fe0a68b92814300545c885a504ee2e0404080a116f6071c0e48b79047e2e220e0c0dd16fa00545c885a504ee2e040e080810006003c5bd81c703922de45c4814b072e35620e0c015172216941eb8277170206ac393865881bb00545c885a507ae09dc5c081ab01ba07040e28b6716f61b345c445a5819e034c86743d78a9609dc5c080bb01722e5c2a785a4847b00545c88441047a2de40e38b7b010206ac13b8b8100be070c5be80d303962e241588ca5194602ec05c83d71b8e152c2d2c5a5173108f600a8b91047a2df4069844104ee2e0402f81ab0e722e240e48b7b010231a46718277190f34945c04c6984ee42b45c04739802a2e4411e8b7d0882034c13b8b81056242b411f423d802a2e442208277170203740e081c516ce2dec5c480cf0e7100565c28b97002a2d9c8638b7d04ee2e040d582a501a20fcc5c68551214e1b420c5c2f51d1900565cb82771702062c0658b7d038607040e28b7916f62e2417a8015190e31a4620800704771924039401584ee2e0400a818b01962df40e18b79038a2e2411d823d171908ee17a8551192a006411d418b802a09dc5c081ab03162e342a886d10e4f0ac45c4872721be31f46694727838a072c5be814b16f1062e13b8b81002a0fc41f58b8b0076349486a82771702017c0d58c8b01022dec0e381c903150ace1599080802b027c5ca844b171a00543218cd3047b0fc486a418b8ce22e2200ac6d90cf219ac0538277170232742a58c9f047208f45c181f7002a062c5bc82f5171207143938b7c831706ac05c81c716f609f419f818a993b19ac6788b89193a2e52678c1c5039607245be8b791b721c9a64ec09f014e09dc5c081ab08922e3c3a883f10ce2071c4214277835609dc64e8b7d218e070c0e081c516ce37345bd8b95171202045c38251170a2dfc06682a7007243646784c9d993a) (q (ReplayFast.packedGroup 6 0x19ac1cb40b182d62d9c11f8166803300245bc81bb02ce03040b58b6700b61b54321867f016200641f48b8a816300245bc81bb02ce05ac5b380d9195a2df200cc00916f206ec0b58b6702ce030405580dd15322e1c180830b0032141c5bf401983fe0e52008c00916f22e240dd8167018205ac5b3856d05e600245bc8b890376059c060816b16ce37340a58b7d01b22e1400c8b8b07da2e341eb8003002232846b2401980760fa466f864300221b6411b4009816200245c684af02d62d9c5c28129170208f4340801900da2e4200cc0b100122e345ca84af172605ac5b38167018203845be8157036604c2004cb8502522e0415280090c861b2436c90ad047200641ea400982d62d9c0b380c101ba00540048c97027100265c2812917020bcc5ca82a502d62d9c0b3844b025a06cc5be80d9214a001c0048d550d2504b60b380c1215a1b42094c0dd002a04a4850813882532e140588a99026a04a45c684b3096a082441583128253050c0b380c102d62d9c6888143170a059c060816b16ce03743648b870e1e094407187df16fe2e3c6688197025102c60588b8d01ba00540a0813b0286059c060816b16ce334c85a86428163037400a813b205a037400a8141027604b40a182f302ce0304058816b16ce2a640db80d916fa060c5c28309060e0c341818b8117123e8c15281b10a961d320dbc16b08be037400a813b02ce4244071416782ce06dc5ca4167888a2e0c0b383d3171a01a45c2834317020a940b58b6721b6016c00a823b194a02145c78457017e0aec5cc84870a96354a243c34317021574253444582ce2e141a18b81054a05ac5b390db00b6020c652823b82d62d9c5c28343170208ec5c8864707d22e2c1e98b8d07da08f21f4c03b214908ee0b383d3171a01a45c2834317020a940b58b6721b6016c00a8453218a02fc15d8b83010608ec652864707d108ee86283d3171a01a42298015017e0b0484c8b8882cf2e545c2834317020a9486d816b16ce059c222823b17120f4c5c68069002a110c227844917222e645c782c1192111161e98b8d172a110c869416787a62e34034816b16ce2e141a18b8101ba00540b3813905e62e54221844f08922e445cc8b8f19220aec5c18cdb0db2190c1f4cd6707d62e2a0b3c0a507a62e340b58b67170a0d0c5c090db01ba00540a1812d028212bc5c98b95047a1a045c3816702622df21e9c3d3014a0fa21e9c343170242b45c282a502d62d9c86d83d282d305a409d43e9970a0d0c5c082a502d62d9c86d83e90a96429c1e943e9970a0d0c5c0816b16ce2e5c2a884a70e922e521ebc05b0cb90d0e1a182bf21890d0e033801521462e446488b8f07ae0d0c5c643d7a1462e4403380151a110d0e5ca90a31722019c5cb8b8502d62d9c00a80bf08aa2e642a682a90e9606de5c381b7037a2de218bd0c116f905ae5c2816b062719ec5cc416b80c601b45c880df002a0c4c22980bf21b6037415f82bb05822e045c18b8921362dfc12d8629203209a417982f516f205ac09c431380da2e4406f90c716fa018c00a8b8d062619ec5cc8455017e0afc15d82c117022e0c5c48c9f0d1a1a9c74c90b68627037c5cb8063002a15442a68b8117320afc65942b3996e0df20c2c18521860bcc5c290db01ba2e1c184830b06022de48588005024906160a590ae825309445bf864b0d5203741598b8902522de4184870f030a06c45be41298c860acc5c4825116fe192c354866b037606141798128830b03040578185184a36cc5c180d91d322df2159c25116fe03041828c25055b42fc5c1423f818201c211ec2a521b6037400a86470d1a334c00381431b9a0bcc09c423b96f206ec33841db82de04ec09c84ad09623f1a0cbc54b20363a6a0c2c05b184a167c5c18b7f01060ab401c8c8a82570fac5c58b6700b601a406e8015170234940958b8f211e2e645c282611ace190c36c8197171206145be902f1706336c17982f51a322de20c2d0db00b606120cbc01500d22e1486d82c1196a2df40c2cb950366378a095cb81218a01a400a812b19f63c22095cb6707d62e2c5c28d670c8e436c16082bb17122e0c0418b9506662d9c04f83eb171600ec03886490d06190c36c80a5014e0fc45c980dd002a113c5cc812b21262e04130818505820aec5c48b830ce2336c1798d1902722df40a18130830b0054034844f1732027c1f58b8b007601c43248683014a0fc45c98cb516fa055c098c50303b504ae2298c7f04b903ee34086470169037606e8b8d214e2e5407d80dd171a039430e8b791c3219cc34481bd047a2e141e890db0026323a07dc0fb170218745bc81bd01ba2e3411e82f3170a2e1c86d825504a22d9c5bf803900e219341598cdf0d12152c72840fb970a18745bc81bd01ba2e3407d8b67218e2df47388b9681f7436c30e8b79037a03745c680fb16f608f401586d10aa62e64095808317060aec0cb827c825718745bc823d037a2e1c0728c81191e052c17a909516f903ee06e8b8d0c3a2de402e823d010206d407d8b81170a04ac86d854b172a112c33186890ac104ae0988b990c3a2de40da808101ba2e3402e823d170a436c09586630d12061422c87cb171d061600a813117322e140c280251f8602fa0c2d0db02622e6407d8b810c3a2de406e8b8d05820aec5c48b8305ea429c11d4131847e03745c6844d01f6) (ReplayFast.packedGroup 6 0x19be015866e8b1314cc2c446e589c23a22368c5871ded08e62fb82388d9b158c8644169838605a235ed04f20bd1aee01a90288d6b17dc7ac469388b233fa33dc149101d19c616b8fce8cdf007c7eb4667819a35b2331c5e51c9d197e844826080a3014462b465d836a409232cc449083214146e186e50e8119360e48dc08c83173c75046358232043413946318b0611bc1dd84328c530ea4262903e8c43044c2728da08abf162c7ae40e381c625b2213c62318a9038e213855f01c6120c6ab841109de1edc2c380971d523362071c0e312a516fe1008ce881c7105c6ab8f091bae250c2418fd51f62109c4bb84630abe3b3c4c580e30b7e26142f386211e562634499835b0b2a133a310cecf1316130c711898c8b7f3b3c4c5842712ee17dc25b84c10986137c26a813912c2263470d873d0e863ccc31d897f0602162c7474407880e34ac20245a7849a0842273c4e71b2915866e8860281c7038c2ba85608adb0f9479f44278c4a26342d3898b1b12130c3148e1b0e7a109c4bf8efb0b7e254a274c24b1e01109e3d1898d1b12130c2d3898b1c46261400c898d0b4e262c3d18d890986388c4c284271c2a254a213cd890ada105c4c685a713161e8c6c484c31c46261427488d70c52386c3a1863b0b6a1cf436e848d051e109c63781f1074a1882314c98d0b4e262c3d18d890986388c4c284e90aea13844bf80191c2a31bc0f883f70c433e3c30ed0391fe9178e7fa829e8b7f3ccc2b645a789ce36222d2c47b096d13a60fa84e88b3f1774721456d89c22582008c4550021158600c897e8abf235c1aa83c9128515762c28f048ab72fc45d5828517f9154e2c7859514ed151e53c858d14f5141e51584c9115113ee2c78c6118b9133e39485b08243165409044b597822ed40a58b7089670af412744b181ae05f2256c1111b0d125e1a988f482b3017402d815886170184185448784120b72226c11909423d92222c1531a59102e1dd9032826f421c70981371bb10f9e1748dc487af163c7d343d5865637a2052c4cf0de61bd4364868107a2029404f81d687a7112c28183d1112e133a07dc0fb0f4d0e5e0748666872311242054345834a012c0d1404d80a201340d343439ad21f7a18ec0f31de1079e197824706de079a18bc4df0cbd0c4e03e8262861b15d4618430ba10a113431a43039b1a1512180c4630b610bee38686ab0b7e14e217cc4df1f5d0bd61b48f1d01ea32ea164cf671e8a36347058f82855b414c63142ab9be2151213bc3a90a6d09b62938d80847f28540288c5a847b0da4096423b87ca3bb211cc52d07ce159211bc5b9092d07fe1f28e3483fb089450a41b78b0e0a7a0c2c1850992132c51041b180ce0afc78f41a1a0ae4162004c00917462e741408ba0832f18541bf4185830a293a0c6c46f087506162638a2882cf059c453416b9ffa05ac5d6815516d505ae0a7814916d1059e0b38dfd1125059e26288908283221444484c5111904c62e785d7063904b63128d9c824315bc28f872c81c715cc4c240dd8b0a151a053c5cf1b32038c06e80a70bee276c164835b025a046c090412d8bc6173c25284a909860fb462c8c2f0e76162c35886410ad104a60c8835105260682071c0e30bee29242e88c6300323cf2090c35312cd038e2f180e30e7a15d430140e3825217dc0718a210d6a174409685f701ba029c1ad82c90bc637f444f8c5905f61884617873b0246048422784fb18561ac480586fb05f20d1465481fd05561fa4136412d86a6211c4b3412b874a10246af41298bee173c6cc89da81c709fc2fb8355031a276a06ec5f90bee26a206cc35512790306769817c81630d4c4f440a78bee2942036c5871f7900ce2ea85cd063500662c282291ca5005622181bf0da900461608dde801300245f5828917a100261468285179d001e0698d50800700641798015170200245bc816b16ce00445be814b0006029c0b380c1170a038c151800717062e346128e490a962e3c6b0909c803300545c0800916f205ac5b3801116fa052c001816701822e1415182a717062e241038cd30032190c68e8b7a803342341a440159a4a000a008c003170a0a9c5c482a317060aa45cc82a51702029c00890bd0c8500460b38b8500060a945c090ab2171001e00182a717120a8c5c182a917320a945c08e691865000e0b38003000e36cc06c4007800605ac0b380e316fa429c5c6812b217200245bc816b16ce052c5c2816701820ab45c280070006429c5c68c330625001e00182f3000e2e046d9800916f2059c0b58b6701b22df43918b84800f059c0b58b671b6603640c28b7c8007000c0b58b6700122de40038b87029609da003c00300122de40b58b67000e1924008868316fa06bc656401186ea2e1a003c167018205ac84b4003970a059c060816b16ce016c0048b79171206ec0018ca50d1a1b54321801117020bd40034011802200245bc8b89037605ac5b3805b02ce030400186d50c8600545c58019006600e45bf81ff02ce02bc055816b16ce0374127854b00623f7c1c88b8f0e962e3200cc00916f22e240dd816b16ce016c0b380c100061b5432180b0802b05ac5b3803b02ce03040b58b6701ba00541f4806f01b20c5a001c1671712000c5be806d01b1000e0b58b67000600245bc814b1ab900465c4801117020064007800305e600245bc80b10c86))) (q (ReplayFast.packedGroup 6 0xc1e011866f031e3a7208ec31f05960c1c09d80ed05d9043e08e810e87c3174c31a84a4840740dc25241e792b2132443341e394a2132c454413588fa080a03cc329026a137c03e81e700f2403c0f180bf07c23a9a4a9c4091c4d07f62ba81fc9047136c79b410f821e00c235ac5d30acd07f60fe852f86521dda1cac37104bf11b463740ff832603fa11dc07d0226139482841fd847615cc62d81fd142a1254107891b06aa0f24749423b8dfe15cc411832912a6092c35a85f91a3e20b41f2823b0baa14bc0198ceb08aa3b2c102807704be0e5420049538dfe0c5a101c5df1e86080a469c93f06aa234a422c36906523c6a41ec6711fb120b61258f8a904725f41a98e92903b121437648178b620a9c06a8d628fbb0ce43ee480b859a0cc442447eb8c4a32e23f3c3311c091f763128e008fa3099c7d347cf838604fa3e6c14b035e34f20e8c2a903a21f260e98c668f8f072c26047c58236316a3ddc1c91ed9007600e89768f67007475d47ad803a254a245c01d09151e7e00e896c85eb007417a4051803a0142399c01d0e651d2600e87488e73007439c4635803a18d2008c01d0021193600e864c889b00742264303803a0c0a18ec01d063909ce00e82728ddb00743764137803a04da3ccc01d19210e5600e83948f2f00744164791803a3c823c3c01d1fa51e0e00e8d8c8ef700746c74773803a3fda3b7c01d205d1dae00e881c859300741644763803a3fc23afc01d1ed5077600e81dc8e4700747ef4715803a387a389c01d1a891c1600e8fbe8e0700747e446ad803a3f0232ac01d19f50b6600e82d88c53007470545bb803a38722dcc01d1ae107be00e81ee892b007469740bf803a02fa236c01d08d900c600e803085ff007461340ab8aea02aa14bc5bd04ed09ae1d486290b6e16e43898536816f3ccc75a40b3899202ae7998ed68133117c63740698fd6389a033c33906f9019600e87811b3209c4245403f807e0a240fd80890caa09aa031c01d022e3f2a02cc0ed027500a67e6813a803b38ec00e402787120eb2012c62503ea0e0200ec79900ce018c1308b7d003a009401388170e46009479b402796fa1eec24682ff16d21c52012cb7d00d2019401280590f0e02ca012c4db10450076194806300ce09745be8029092a29ec01384db101600a4237801d16fa009453d811f01563fe404c82971cf6171426184db0f92181439e86ab0e1a00a4287846f0c4a2df4109806900ce0e0c73d83590b8e17742b58703016e1eb43d9895f1b4d02de77c81050edd009e1fb8a7b09860ca422f80b701561ab405984750fba0074012811f004e16ec28581cf1cc215046d482328e071f143e68f0d0f9d16ee38187050dd61cfc30285b90bd21e5c3af8f390f8d125679b82fe867b0cc43bb402996fa0cf40348063005238e419487970bd21dcc39e86eb1c7e0ce42618a7b0f3e31bc02c84eb092a0e94200449580d2019424a8477098100a619e80290b751d6631d8ccd0b6116ee03380630ed61d6403380631c7e29ec3e3826100ce018c19c875f020a097410982290b761f323acce3906521dea014c06900c600a420242ff85fe02ca014c33d0bd21dcc39e86ab00d2019c0318029004a00740138a7b0eb2100412e8261079a084c119833907ce025c1a98ef9034e06543b1475994f60cf42f487730e7a1aac033806304ba0984109822906723be41ab8783020a1d623b9c06900c63cbc302433d80ce018c3b9883d0fce0cf23b9cb7d0f76019c031825d04521c561ab8790867b2df471c83290fa20ce4034806700c600a400e80270a661c5419e84050802097453d8f69079a01b43498e0c8e2b21142f787bb058e1dcc5b58d8318ea1c5423b86af1df20404082881714f612925bec06700c60cc413047778c4a329a3b7c7730eee3b743b74123824606fc6f74b7b88820f425bcc57316f11c8e39180b296f3179c2c6856096d715d42b78844836f025c0db4b6980d2019c031840504ba11bc1148f9696cf31f432e4a998366075a53dc4d509c202ca53ac11b0952175c1764a4f8a3e3e32524c58d0b6128a60f68fb69443014c7ca47c98bd21f2215cc2b90e1d12c662784b081fb03f47b748f591ea16c24d4cdfb120d26362d485af1805262e65f829a930b184c289497f8c4a145a050c35311d1004e83e80130141049e86b812692ef309c254496d9f3a3b320b3c18502cd258624983d292a71764245c48b12a50bd617a84851dbd254e2448030873f0e7c7f6418d8b0e06324a1c1af1a7108de37582369267180c39e871f0ac20a042be49298bce374a07fc48b01fd0e760e08d6f0739247e0408cf691eb10642bd48d787521c6a44fc0630092410a44bc91f125232ac4914893984216ac5ff488994f215bc53a482b924615bc48f47cb806e032c0a8806e8f6f020c1518ca48a8f154c2a347a39a8200ec83047498b0a1d246cf8e0a89370ea424d82768e9b17442ea85668e97118c2da47498a82363411885488e73367c78a47338436089c01845598bce1562396cc1d1792141460d4729937e13144e1472789923faa391c0591c791c3e2e885cb0bae3a0207bc0f721991bee2ea85d10bae379c65f8ce90acd0c5e4b4835313b903862f485e513610046070801085eb17dc18b42d785ae0bd2156c22d055901e619c807881f700ec07d46f588223842379c0c7203d) (q (ReplayFast.packedGroup 6 0x45c0f4807d00f215cc42d8e15100204bc08a81091a660b2200fc02f03fa18942cf81110bfe00bc08b81fd104601e424085fd03e2007c1648f7b0d320654133821f05ba08e2133c62518a215142e9852918de3c4427642398bba087c117853f0f59007e3128c51003e08e20fec573022200bc08b807910b608a42e0855d077e30940fe825d07f60fe42ce8203931a224a088c02f0406044440080191c2a045c11c811f04ce3fe211cc23904cf317c637423983e23eec7fc4111840600bc40080191c2a045c2ee80790bfe0f240888f8f043e08e401882dd07be2074275840307fe2dfc0578cee847300b411c802e81fb176407880fc822300bc00c83c91002149c1da8267006214ac122811104223abc7514267805e0ed411cce150cdd028605088cd06aa24e2050c3570141080e01788010032045c03c83bf0902250423f8f8f0792130c109821f0a9200742f481010c0a1cf439d86ab18563be446380e30fd20d6c49d411198723abc2b4402f805e0444099c1f10c4a1fac1b5836d08da1462088c575022200bc411831682230cf4017c02f00f215d4088893106a6265c03c85751bae26aa088c02f00f215d42b989b70bc20cc4133899706aa04cc47140f780fa04440f484ad018100be01780f700fa01e40f483390cbe098415e837c81ef03dc2ba802f0bd201f411c8339047607a41be826106b20dac11a820309be216467783bc847300bc03e80f70aea08e42f48339047607a41be831304c20d64113821b046a340c17a82038f5e12c44b440f7805e01e407b41ff89aa1ed438e8203021a0ecc16c8733006209c41a8819d053100be0ff85750ae6294c0ff802f1bae3a4a017c5730aea01e41aa835312362314198822505de096c0178c250966065c78b41ff8aea0be445081ff0aea0ab417c85e912ee181418b89690e7a1bac51183379f6a3ce217cc5f707ca01e44fa42ad83fe15d43c28941062d08e61e488d283ff01e42ff8b7d03fe13ac1338b850aea08e2133c80b079108e603c81ff0662178411c813382661f9c42486150df60e140cf8e0684730bbc017827b17da2954484826713b907fe19882ef07be00b42fb8239090a077666e8f4a81830ce40f480c082fb14b41ef83b109120e8a056c0ad115104be03e8e1509be21640ff83e51f1202bc22a824505f207740c18628822b07a40be8c4f1edd03de423833705a2044403e81e9022a0df407b817c822f208463182ad022e04ba34ccc6f07ee3cda099c3310bc2089440588490df60a6a097c3b50e05045642c812f015e17dc1f28699022a0bd4139813319de39fa08ac22b02292006117826c83eb18940fa880097130afc677456d898a259a097c5f7025d0ef62fb856c825f0f9417c869907620ef4018812f05e92e1e2c78a708307060c0768180970b15d43d74b83877210ea5c0c1910061289e2628a26945728ac2628a5096ff0fcc7a748ef8bce23ba5bec331128d29d60d0857112ed29ae784901b080522fe53584cb117d290e52184c514d525de845897691d70d5c1a988ea928f046c53a82ed07820ecc38148c79fba251a2a4c54906aa0d4c46349418bee0f9480142ef85de08ac10e894093eb0e042418fb11e951ad62b48f090d6912b619b84ac93a7175c25b492b936a13144d342ef85d60bc408b8702847317dc1f28699125615a4128823920e2018c177494180c61c0c176492b847241c403182ec8d6b13b42e786b491a713a446948f186720c4a0ffc5f703fd23be2f489ac86f306443af8379034523761a9835711e1216e38a82d689b3091417f41138672044a258cded1ef9044e26c811303d206a425881a28de333741b9454992560d5c46e44e986a60d5c47743e383e20f220fec5730341043e131830504b901e60fe807909d20efc2e0810f20ee0f8c2b986f089030efc240410f845a043a274c07903fa15cc27483bf0b820f8c23f84e10e2911fe155847f094512062708df7055611fe23f84810a5513a603c907703f901e60fe8fdb0ae613a403c854912d51bc616b88d506aa0ca411e89408a9301e41f181fc89d315242b9807903fa13a4512814312fa198c302873d0dd60d5c72083a5121617062c28eb889d313a42a4c07906a60d5c2b981fd07c615242e087dd0e2917061148b6a87c73d742fc824b1c6a116c6758e371a0a0f8a274c14300f207f42ee85f90a4e092c7ae8e3519ba116c0148ceb09d1152642d822916f915062618f3680f3208c0fe8f2900f208b411485410ae60b5a2a0c1fd00f208a479485730e2901e60fe8f290b8215cc03c8a15081614a416b85850cde0b2216bc8d506aa0f244a0407983fa3ca42b98079034217ec1a987150b0a152416483a516fa150472086f10e8a316416b89f48a8316142a483c30a82274a5bec5850a920f0c2a0887c8e2b0d5c1a983c911e117060fe85dd0a8a0f0c1da87148a5708bc10f803085cb181439e86eb0d56170417243e38a4e17e42ee8e350ace0f8c5be40f381e63fca155c5450ba6128a087c545055614a4295810e8e73161439c45418b0a367c2a185410b9a0b5a057c0af017a11d25bec5f919ba33ac014904896d701f419782629407131450145418c521e0c2a04b6986ae262253dd04d144525f651284c9114525de45584c5112925b61d9870492bf311c18c48a983be063c70b438189063f5218fc1df0701) (ReplayFast.packedGroup 6 0xf2e132892882f30e5c0bc806307870f242a441798c4a0e5c031859f02f215221dbc3c3076a1d7a138d04501ba0edc1e5837904e20a6a1bcc705006212841bc439788760d1601683450a850b5e16b835306ae23b438a88f3072e239a21dc01f00c617a421d86030e8618ec24442d781c603641ee839705ad12261e488c709120d4c1ab88ed11e63e1c806448981c603647c383dc887715041d0843a880b0d5c202443b855607c4312801f0bd2180439d86b118561d0c31d806302f210ec16382fd06a60d5c35088c7089a23ca21dc0e3081f306446340dd81ba12747394407898a28421a2c5850f06024c14f4179879207c401681951ef606941a28c5f0eee05e46c8440586a623ca1ffd0770c423dca1eec8cb06aa24da06cc0d911a10ef675689350c02373c7c343a18b0a17746b9439b889a038a155c3bf09c20aaa056c4c501590e0626488c286a3132405b433d8752242219ac0291fca02ec20a84f0811f023c77343318caa10ea193c435081e02fa026c04d1edd0c764d989a3016e2672178c7670a522212176c01f077a2752175c9af0bde296a168c9070996215a161c5f707ca27d213dc48b082213b2116c3bf055508ae51d84c714c908961e0881e843b00c418e80ed097508163c3834c840729246328ea483bb273c26289da836317a405b418f8a1213d40f9417da0ea16ca09cc88f113a09ac458411d873608147d14117891613ba085c10b0b1e2fe2085cec7148d02f605e888881ef3134130406380c60c9c07b8062817b15cc2ba8a70815f063c44b4063867a0cc403182ed0ba2380c0d88c5b04561c0c2eb8fe3043a042c057862f017a12cc69a894709d6059c130807b022e0fcc101411789da0e4c208847507fd02f631785d50ba20f7c7ba40af8662018c08582ed0ba2380c0d8822504561c0c2eb8fe3043a251c275811d015e0e6427640af89d60df40ef81ed04f6167408b80bd0586094c2038403076202ba08bc117017d04762ea85d107be41c47518f7508aa094c202410b8662018c17682d10362316c115870307ba042c08e85d10bae1f1a085c33103620874115806318b60bb438182d106a217441ee85d50bae04e4085824f07ba0df40be81df03da1c8c7f741398172047609c8e5e82170f740ee8f0a80c7046c03185f5021613ac0b3822d00f20cc408e82cf8bea0e8a116c0630236042c2fa84eb02ce08b211cc4eb047108b61988c12826f257c1be410b80c606c4115821d02160c7409b410b83620874115806302160b3c1b782eb0bf60b9c11682f1066a174c2608530866b17843cf42f18bc23f141d08d5685d70f94416824b0ad214b410285a2859f0cc41be8199108502b626488b080c70b3c0d8821d00c602b4173822b0bc2122c2778199066a17f471684ec859f06c411283c90362087403183dd021602b41c0813905d612e41c0822b044a087418e811b00c608b4109833109ba13b42a3859d098604042088393059e210c0cc837d06b20dcc44b80af0e5a0bc43e087b914350bc63fd8a1c85d7042c1c081390362087403183dd015a12e41158225043a0c7408d8063045a084c19884ed0986007c6d687430c761cf44de8411108606641be835905d60bc4244858d170d12264f6835512390bc62d88c2d142e118c53342eb8e1a007c61a8e911e66170a167ca33141e299424d8a6882fb0fec13040ad836208941e481b1092a08941988489015a05f4277819906fa0b041b982bd0d69063e2a3855a815b12240c7849f01590ae61c087231aad06c619882f105d630fc0d8825b1316185415c41b18bc20cc417882eb0ba217541678a150fce227c03d85d704b606c4259837d1003066427741b18bae0f7c838817d015a06c427647fb948a29dc24d8a728fcf0cc413144c187ba13023e0c35513dd00461c2801106fd1e5e78e83690f0f3f9418c4723882602fa08ec24b02390ae60cb8385033e0ae414c46fb8df6153c2a88c088df72f742a68be8866b0cd46d146f197962ddc0a58bb886372f345cf828917a9047616585f906360dc416585f902390b0616086f08ddb00dc01a80028cdf0984259837e899f163c26742038406308c60085ad183d18be05e8c848b8728fc6558a468747151c1d1449b8ade147c24d45b59dd6180a139cdb104e61e1a1f0c3e10ff516060db8e0d19f201b41008fb10f2d15b61a980e28a8b264c4ca899704d6264229fcf3113490a5e14b88288a53118c18090790d3a16d428482a90366320a133c5211bb6099c6f942af9af637fc6ba82af0c5d13ce2b689588963148429b8deb0b850d6e1ad8ec2895b21942628868893f1044279449d823204343c1448599f21c8c036447f803208a42c28e6f053511362c78c4b1d863d6c48685b0877b27b405b89c88747167460a43978b1a0c021a8c5d113a60f74381426784260e941334347827e313c808901485df030c177426b898a09aa0ecc0d303b103ce24f80f285f3188c823402d805a19ba15cc34705710bd624e844c85df01043e042db8372402a094c2db02510b760aa839685b3034485940078366001a156c97d14b507660d981d884cf331c2c08d5e8473059c60941cd839a11b20fec053079904be65e87190e85045e20984ec822b120c37641098986146c0b3402f9ef2100200fc02f003e01f419c81110fba0422088c22904c5042600f8339005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1940558001099608ec006888710c607fc1a98874801b08ec65e87430c76118c7c38f5305ad000607e8cbd0e7a02ac03287450e0e1cec61587430c761b742f2827f0b2e0004006809b016e07fc504409b86a6026a05bc00d01fa09fc65e873d0dba1d0c31d87450e0e02ac39d8c2b0bca165c00080650d6202dc163835305fa1f6c0a089c7128227020a0ccbd0e7630ac2f285971dc216547118edd037e1584233836118cd02de1a98990801b03f413f8cbd0e7a1b743a1863b0e8a1c1c055873b185617942cb80010f361e741cd40018d3a41e43a58d7f1f0e0c0427b80d105520b1463386a50002003436b8c3d081a35da055c065197a1cf4386873b0bca03f409980b7098605040c084b101563cea0c0c181047607fc13641819dfa050611d824c816f04cc65e873b18561d0c31d80fd04fe02dc3ff87fd046902de09980fd00ca02dc0a080ab03fe29320a0c0ab1df902de0998cbd0e7630ac3a1863b01fa09fc3d287a90735019665e87430c761cf42ff81330302019426180b70996131408981411f0e2262089c07d20a20404478821305f502de65e873d0bfe02dc393814113fa0ce40f483131406084c6c3810105f502de65e873d022a28c4055ccbd0e8618ec39e871f0bca4012032c113030203f409980ab11e2089c03240ab867e09fc05b80ab0136375c504409b997a1cec61587430c761cf438f85e51f3630d46bd83d7042a113404d8696815732f439d8c2b0bca165c3a287070e8618ec39e86dd1e663e1c40a80aa816f32f439d86b10bca09fc299831d058e0bf465e873b18561d0c31d85e5036202dc3ff8235889a28320d8c811089a28c2089c18101fa04cc089833903d20e141be861506b2396c11a81b10a062f1a11accbd0e86179429983530e320bb20c7c7450e0e1d0c31d873d0dba35fc2944113822606c426584c506a621da089c27f036232f43a287070e761ac461587430c761cf436e85e50a66063c1a98545058e0bf405587db089a0bb2055c0ab0e9635fc180869d20f2044c17841b1852e0aaa0c0c0fd04fe0d0465e874301fa0ce40f483850c2a0e02089c2a909ee1f2207ec13306a204cc07e8113036103f607e8133046a0ce40f483c9028632f439e828f06ae0cd426189a900fa361c0c081011a06096417d433586ae32f43a287070e8618ec2f2833506a61a84473877d0a510cd648080b711f10a3e19a8355093a0a3a11ac23507920a3c1ab835310a6239c05988e8851f0cd41ee8355015624e207ec0fd022604cc14783518792231a147c0fd026606c61e481b0849b130c7b9847b094625041d28fb8836306c406c84cb049a0f5406c424d86ae0d4c42941b1997a1d1438387430c7603640d8835706a61a840c788e70efa1d2c34e830120f2034427b859918cd06c665e854907ba06c446488cf200e250446a41b18e8618ec39e86dd0e960a3c0d88fd081fb04cc1e480fc846b17942ff891706ae093207ec0fd0672352a07ec13301fa101424c8235093503f607e835704d508d61a98334826718940f890010fd6130409987dd03e21fac3bb83ff06b218942998c6f0d323cdc1fe84c309b6181c070873b18561ac427884f504ba08d428487e906a20d4c7be843a8a13038c1a982ec89eb34dc7fa44f195d62cf454a87cd15a90ffe3698cb1034504ce09983fe89830db41b5825e87ff07c431290010fd61f740f88f3718de11cc1fe83ff03920dcc15e861d04b90c8e1918a1e893f24ac6a189b0893b24f42628938893732f439e870d1be614843a1863b0e3e23242c78f9b0ef208547d985b0893332f439e870d06ae038c2908df30bca163c49944958c8a01ca244c3a909310b4616883571ee5101e39e87430e3e18ec47a43d58996018c1dec84f076f399c07143b5855231ca1d0c407140109ae4bd896504d6255a126c4ad0e4e132c12643818e32038a1a0c0e30a42018c75683510c0630dc2c78f9b0e7a1d0c186871f0c761de42d8834103f63eca1a8c87112ca02cc4ab40d991da03620ffc47b03fd0bd608682f4866b2344465826b11990c8e536826b148d0b5e13684cb128222ea155c35313850a5e65e873d022a0d4c4e841158e1a0452136ca4d09962292126c95b06a221a2116c58f11e906c62048d7682f309ac05b85e9136904561d4829681fb217c47288fd120a13240d840dd875214f2019c1790066149c7c7826d1ca617e42a180dd0792045413c83bd076a177435680fd0c51045630a83b50bf2149c2ee83d50d5a03f43148115066a093419140dd8d323e3a019c033077e03740198063003e0aac11684c305ad0a1e23e8801103d06862e9849d095100ce0bc8329034216142e0855d1b3e0e841db8032834312240bc8063003e17fc24a836f06d20dc413c859d04be0b5c0d0891707022fcc1438bd2892b05e41948197005a0b22244cb6b02f10e0608585950b1a0e0213eccbf0e1e09f40158ce0880b101407142d787920b5a1ffc1f11c2d0b5e4638f9f05ad081616983691b56313410243bd85aa169a019ccbf0a86367c64c803287430dbc1b48ee2872f1d0c31d82d787920b5a1a2c369193109c60ef8fe682f3018c00f839702f20d141d082711ffe0ef41a98991132a266c1e1ce5d1f0d0ef61ff83bc84e316141384345872e018c1a283c28877266460c899a868b0aac0bcc34502f10ef649683bd125d) (q (ReplayFast.packedGroup 6 0x2c600283bf103d001600280b106de0e52058c329025a0012057c18d04bd019e818901280b303bc277400580b2001403b8067065217d40b384eb165e17e4107824b01621ab40d887ac80f70ca40b384eb0745019e19485f500b213ac0b38c1300f20e8a02cc00500ee0ca402c820f04961ab407e812480b30ca4002807b024a043405b825b026e0dc402c900906de02fc03b806701661ccc05683db08260bd2033c0b7065200142fa825b0426049409b837100b20dbc1ac87971bba3a2c0338141033a046405740b78652001403d81250bbe01dc121824701fe0dc41878315017e04340568031023a0ff471680b6823301e408c40ff865203fc1be41258bbe01dc092824300ae078a092c2ff003a0fec2524005865241ec194800504c1046633180f9872e180a02bc5cf02f1001607c836906e20dbc2fa832905e6090c681805702ce13ac5fb8b73176e04640928005178904960668199033e07b45df8ba7017e02040da8035087a337c15482a3182a33a45f6411997ee2edc09281bd1821015e07c8315061e090c2ef8057023204340188e2d1fa103fe0cc8e8a80af03e42ef8315061e090c07f805705fe00742ec83b30a6103fe194813504c503e6194826106520df42fa824701f203fc0b384eb180a2fdc5b98bb7019a0a9c0dd812503da06645df8271017e067c040843d20762e9a092cbb716e60bcc0b58bb11b7e039c09240ff865209c410a8329048e065c1be80ff0332067c78e827d053903fe10a832901f204c4131822709520ecc39986ad01fd085619480f90262090c10a826281f30ca47f2837d038603e409d426d97ba112c5f2426b80f230c212cc4c31e6e059a002c005198509362e98ebf05fd08f63998298846b06dc01942338bba08ca100c5f5040108ce2fc8e370496149c41e4205840a04ca112c5f91c6e092c2939040842b08cc7b48de081fb17e407e412b89f604ac41942118ade369c2ca8cab1b4a1c2c38682b118561cac76885b10b6613dc6664201847a04ca0ffcf250bf608120f1c4a507f612a20e8c29d053e08041a241c989aa02b408c83c1095106c62e990091fca13ba0a0cceb08b213b47d8813b0c81019e1dc847d0282090c18c836f06e219542778287033a019c193419186ba0d7c666418d86e20c7a0c0c119044905e62e985d71079050640f847d078e043413d8030827315bc4c34133826623641aa894482670d5c24b412380fa41ea089c9791d56258a07ecf2d01da3f6205bc59d08b902ce121821b04b5024e1f28ea680af024c11380770782046402b40b180560b541218fd8815b25b43b940ab9b5206940778ff30319029e66486ba8003018c0004091944e2932032c6251c51009e0568f808003007c00080650dca000403283b9004e0a1c0324027800201941dc8001004e03f439e8d5f081236a4080871f1c1a06dc13282131aea0bec07140278b12009c00081f103d201946a182d1016e3d32013c06500021b9400080651a86162400080fd004e101446380010b1e02c2013c5890002019401383b9103d009e16080e101220b4413c802700ca043408c8635080a30d410980ab0ba2029c1b982bd042200c41ef8568814f038404882d10c021cf420280650002009c61a80ab014e0b0439d8c2b0e3e09e41ac81c9034a02cc1bb8c0b081210ac6ba8bc305021fa448840b3881e1012055c6350232043416085df0ace136424385d8804f162400080910156019424684171c4a038416886010e7a1c34013409180ca3e94000406780f60242013cda7008a147c47787430c761c5c39e84050b1a2de44948a4900ce155415180d5004e0b1435486c6815723744b540678e3e0d5c1408fa701c50196000806500ce02ac0f481df0b0e025c14f8e0d0426089c10d80fd0e7a1c346f980e305f604040d380b30322209432a848481fb32f430386030bd2127a059c70d1be6038c17d83531d922752055c00100ce025c0d280ab0002019c04b8587053e0df419c8ff4815732dc706406780ce01941e481e9016602ac05bc8c70932126c1ad854881670f24202406780ca0f24202806706b23dfc463406780ca02cc03380aa816701941e484050002181c058858f118d02c639e870d18ba0e943a1863b0e3e37fc2d8840908be19d42194091812211c2055c5ff122e0d5c04dc4ad0992132c4ad40659df60002006c3391b3500060998001001a0194055809b074102ae11d81e312821c741d28e25117d026e261892b0bd2180c39e81130272132c0598a3480cb09ac4bd8971099621c2006c00101fa0034032895706a627340ff8a0a80cb003409986070e8a1c1c39d86b10e8618ec39e86dd000203f413f8065067e026c34e90790e9635fc180844f03660aa406882c518ce1a8c02e805f0faa1adc1b382f6813726d42f48a6d1bb60e9438e8a5080cb04cc07e8001001a019430387450e0e1d0c31d873d0dba09fc04d869d20f21d2c6bf830106a6113c0d982a901a21fd4633409b826603f4000800d0162019630387450e0e1d0c31d827f0f861efc4bd89710d3a41e43a5830110e2113c0e8400d8266181c39e871f000203f413f826b001a201c50089a1105e17a41d383ab06a627341918521186a364c23b847912a60aba006c6070e8a1c1c3a1863b02f2206440d8a35134e1a7483c874b060214a4163844f02460ed2000c0fd0266) (ReplayFast.packedGroup 6 0x12c5ed8233002e0ff41f88b7117ba111c3d1406d976a2f7c0258bdb0466005c03683f317ba1f7c36586cf0ca2310432e8bbb033206745e08b9f0082031473a406d976a2f7c0368b7081732dc400b807280db012c5ed803b002e0bbc5cf819f033a2f045dd8b670169012e119801707f20fac5b88bdd00da2ed480d8bdf00961f7c5cf86cf18820674026406d8466406c02b823300da2f041f58bdd17be0fe45b883f717c62f9481187a680db03b4029815d00d902b6076804902be01b2055cb71002e33f2033c56f0ae622da02bc23300ae2f8c00b8be709c61354272801f114d015e02b84c31b2d015e80d83f916e20fac5ee84a117c612345ef8be5071e005c1e9804b1782067c5cf404d8cba2eea025d06d1a8d006e02c8be4802f09841128be107fa2f8c1128be107f22f6c00b8baf0926006c5f284ff07e62f9c5ee87f70d9e1b0c00f84cc802f08945f0814307f201241f9806317ba005c033401b844a2f840a183f9009a2ebc02483f300c62f7400b901301da2f8c25c86110309005e00b8bc103322eec5ed838900c2012c5cf804100fe02b438e81f7188e2f945da87f701d6006a026c22517c2050c0808be302922ed402581a71fc23f9424183f31c25012e1128be1002e2f040cf8baf009a105c215842f17be2f6c1c5804b16e20ff41f98be317ba111c3d08e470d81012e1128be1009a10ac5ef8431082e005c5e0819b1776067c5d780e91606012c6798be517b22f5c22482a7019a18b2026c04d044a2f8406f8be717ae11d422a85ab17d1013600b8bc1033e066c1128be11606144461d804d04b5014622c8bde809706e45f2402987de0fec62380f30d1d005e0148bb5002e2dc40a68be3007f0ff4119402997ce005c5b8802900960ff45f04029828600fc7f08fe50bf603d400b8b7116062f8c0a98baf0092018c08f80290b49012e2d78bd6807f005c5b8803f175e054c5f183fb17b62f941fe83f517c22f740e081d90d9d00fe0a1801716e2018c0768e8b202500a61fa83ef09461c7402b8fa0802f073c0a1806b02a2055c25a8baf17c603b45f28017005212bc08c813b01fa02ec695875117b62f7c1f8865917c100a603581cf02ae2f8c1368bdd02a22ebc25a80ed0196050c03181bb17b600ec6b48d40802f01ac0e7815717c62f940d98151175e12d407680cb00b6050c06f8b030bae17442ea8017173e01fc01a804b06220b4c16a82cb17b206ec5ed803f17ba09b405c80291776071c7f28d5705721e64055805117c20c6c1ce4029819600a205cc2a1194a328c6a040ab80fe09d4674827f17d2022415a867c807f03b458184af1fca2eec0f18bdf07321d440288567179a33a401f8bd48097005c5cf806b039e055c5f18151175e12d407680cb028602ac6918fe1023202e45ee826d009501b6031811e80972eec014cbd900522f6c02984a1023e0b9c1668bcd007e1c3c5ea4029871241cc1e8401780d6073c0ab8be317ca06cc0a88baf096a03b4065805b028600a40e581c7177601b408c826d17ba02045ec804b002e0834018838707a2328c65282a717ad005e5ee8bd5030e05fc00b8e7c80db071c02582d5022d00a602585d50ba212d40a18b03015600a418882d305aa01b42578bd9033a0e1c5ee826d177602041e88ca302fe32945ea82b519d22fa212cc05b0366110c3db864719a9076634181d8848f107c32b8d3a84870fd45ee4239a042194a11acd011a8d037e06f823397c208965eb85af17cd08563fb8be481bf037c13041f583662f92055cbc116e212d40a88d21175d019603280aa816f2b0c30c40ab83e2025c2c381f5016e02aa095c521012e10dc22f812a841f018c4ae4205845200ca100c1b70b7e3832036c6ad064100b601682010fe227ca016c20113e6083c10289bb06b20dac1b68a790bda08545378a770fd21d4c38f822504ca3b043bc851d081201b40168738844b1574107406d8caa01b210aca79040a26ec2f6835900c6261c1638a770aa614843f487530e3e1cd46ff84770812080471389f282fb1fa43ab863b0c3e3ea40be84ce84030d4c100420f92460d5c100420584021bfc1a989f28403018c4c341ed80c6038a0f1c38b083a0e4435f808a837712847f94139827226020d8c5e7149e3c3a0c8c0cb0515063600f8c3082f308a411a416b8ae23b842ca85b1061a06447ab41418a4e3b14019413d803e3ada09bc01f1f3504c6376806e825b01840428447194904961528e64823b06a40d280ef20250466257813c822301e400040ff829a053c5b740f78c4a314205bc46f170502ce00f8602816317cc307407b887e10643a040598cd61b242258d5b1cf1013669b804c803b0ca400285dd003a015c3bb805880ef102c019405980b20ca42fa823900f213ac0b382330745016619483bf044a17042ce80b300f2305c1308bfb0b5a128c1fe8c0c803b0014194824300f6094c03b840b006600743bb80b0803b0efc17f801d00b20c0a03dc0050bea0ca403d8111016e03dc03c8777047103de1948201016317d412c84eb016102de1948111048614cc24683bf01ee02cc03c8b7517de301c01d8bfb019a01c4322864b0d0e1aa41d786f3070e1dec5d440b38bea0ca410240b18652092c16740af80660f14819407b8496091c00285f506520444058807b00f208e431280ae80f70ca410085f500f5))) (q (ReplayFast.packedGroup 6 0x4e0318f46801f28bc2b785950bd6018c17c895b06b20d4c0be8a308017179c00f80f8800f001c5ed801b07d608ca003c013175e00a45b88037002e12540098baf007a2f8c249801700522dc40038bdf071600dc0078bc10d0e31e41d6841d173e066c0058d2c807b006c1f88232805304ec00dc00f1782001c5ef8013175e005c5ee8447003608cc014816507f22f6c1fe8be30956124c6a088910d962f9c0588c79113634b403c80e51a2d00a65b88013175e00dc0038bdf17ba005c837401b976a001c5ef8bdd0fbe004c5d780e7002e03ac367400f97ca003c5f0850501a6001c5ef844900262ebc00b802917ba006c5ed804307161064028846916e21b9c1fa86c50ed22f8a00dc02917ba003c5f28be10a0a06cc0098baf07da0fbc5f1801b16e100a60078be517c206cc0038bdf002e0e3c01e8bdb00522f8c5bd86cf0d0634e201ec00717be0e3c5f2800f17c214140698449083211a43738ca316f500a60078be517c2141406981b3002e0fec055868103ad003e5f281b3000e2f7c0098baf002e00a45ed8043007a003c1fe83f116e22f74065806f0c8e04b2007cbe3000e2f7c042802917b62f9422481b3007a003c5b88013175e124c1c5801707e60f4c5ee403d813a00f45b88013175e00a45ed8043000e2f7c5f28449002e01bc32186490d921b0c6a08bdd07e22f8c2818dba807b001c5ef802917b60e2c5f28013175e005c1f983fd17ba25845f14029809a2f940d98013175e140c014801b806e02d46578d1a801f016c065872f0035002e0748bba800f003c5e0803d17c2034c00b8be5036614140eb800b17b6001c00b86810c8e412c5b8824300162f6c08b8680807b003c5e0806d000d003e00380df001e2e7c11984510856027a007c007007e003c043800b17b6001c00b8b71018600f45f280fd18821924348403d96e2002c5ed8013002e2f74098807b0c85003e009800700162ebc007823307fa2dc45ed8043002e044c20b80c6801f002c5ed800700262ebc00b800f176a039c5f2804b00ae2f74136803c80af0fc4003404b800e003c5da8be5037a004c5d780e700ba01fc0058bdb0086005c06f8be10192012c2218bdd08ae1ecc1fa82a10e5e02e2025c441007b39e433986891a81002e0058232801f03d40b4400b87ee001e005800f000e0fbc5ed4007800e2eec5f281b900262ebc0748be3002e34b433286790311003e5f28be317ba09b40058013175e001c5dd80e9002e015c5ed83f917c2140416d400b97ca10245b88119019a2f5a003cbe5014a2f8401e8b9f17c610240098baf002e14040cd8bc10366012c06981d70d0219fc336867b176a071c0038bdb085a047c20a400781a6140400b81b303ae1a04334867f0812004c5d780df088a002c007811f0176001a052c03d173e2f94215845117c6066c5e084150097140c0098baf002e0e1c1c9839917b62f7424980a4807b00f45e0804b17c900f6204803d024e2f9201ec03d02770fcc119403d97ba2f8c0098baf002e08cc1fc8bdb17ce124c09d8bb502ca2f943fb86cb0d9e31e4361803d09a22eec03c8fe082772f740098baf17ca19ec062cc430fed012e204812717c6005c06281b30a0608cc0eb83f90d022f6c65187f70095049e5b880c3023304645ef411f8df21b24221850117be115c22c8bdd17d2427c2ca84f8823308cc0098baf16e200dc00b811f00de190c364901b0231047e0098baf006e005c20b842b02262e7a08ccbdb0fee3c245ee41179946070207ec013175e005c257880f176903ae6208e7917c9031e0098baf17762dc4061801701be2f6c6a682dd17c22f8c228809f8a1e11d2036c06d07fa2dc2036c09f0c921a0c00b81f500d9027e00987cb175d01ee364826d1a8101b65eb80d103a9015e3fb8f991a5901468258ce500f5012e1f98bdc803700ec05a40138466012c5ed8013173e067c5e0819d177606b400d84ff002e01445b8803b019639aa028c3f317ba012c5ed8013173e067c5e0819d177606b400d84ff002e2f5c06881d70d02328c10a402987f22dc2009c01b09fe004c5b880291782030c00b8d470c922f943418a98809b0fdc5f1402983e2006a009c04d17b6006c00b805700da2f8404f8bc103d606645dd83ef17ce2f742208029176a06d40758013188a049c150841b0df601440f7402980c600a204fc06d003601345ed83fb039e1452036c04d07f22f6a02bc0c907f22f82026c04d018e2f5a026c01b09fe01345f18057176a01b41fe83f517c22f74220824680db13fc00b8b711a9a2f842878bc100da395a02bc04d17c6006c27f801717ca015c5b88d4d17c2143c5e081b3046901b634086471a8d015e27080ac809b150400dc01700ae08cc0258bdb00da03f420b842b173e01040898b7107e602b45ee8bb5009a022c00d864e809b08cc00b80fd082e01b42158b9f00962f6c020811316e20fcc5ee8057015a2ed404f80c51a822f04367819918820132089cd470186352207ec23300da114406f847481f713cc08940f380fa059a036c04b17b6015c03680ad16e200ec5ef801701e62e7c6a380c3083a3522079c06d01e62f8c076816300ae018c3bf40f381f603cc5cf40fb80ae01b4056804b16e22f6c5ef801705dd03ce0258bdb00ae01b40568b71033e2f0407d8be481770a8405f406d97be02ec0368be28177) (q (ReplayFast.packedGroup 6 0xa442d6835708461e72040c0f10f1d012e39e871f009635ec04080f186ae07b2040c73d0e3e012c6bd878f0dfe1cf4386804b01021c7c6bd817c800b03ac002408180d201e4040808500fe08fc1928a1518b608841098da70a72129c28e80f1177a06745d240f18bf21784078839f0061012e031873d01fa05fc071873d01fa177436f83570c121e3c0258d731061012e36e808500fe35dc025880282ff1c7c03480831252362c2af84a681fb20ec4208069010a020c6bc80fc82fb15b43f6406980d2139c42580630f7a05f41ac808501060d4c3f98369109a1f4c2f68ec082fb1fac034c0690c46176c0be406980c61ef40bf884b106a21341e486ff0fa617b40ca884d0102021403f80830b1e0614760880506b2025c034834f0d262e6a0c2c08500fe020c3b88d7682ff0d4c3f9417d80c6109430c416b80c625220b4c06302d20d5c1db416984fe0f2413f88c682cb2af455985ad1589058e1aa893a81f303e4074415f89aa11ec252810d0e3a0f041d98d4301d63a2c3b1819d0332057430a8383196e08f20aecccf053d03ae0ae821b01d505760ae8e2101d6082c64d415d85aa03aa09ec3ef07f63af207fc6f101fe04f20a9cab50c310526389834c827b2db40ab8bb2827709dc2de848881f7018c4b540918a8204ec03185ff01f602443d7813d00660d5c11489a8827b1b441ab89a88123000409d80910a42018c2ff80fb14560d5c09e83531352084c06f81dc827708ec0a485070276007c65e87430c7617fc0b384c30b1e3b920a4c4c31b2e0efc0a48e8b1e6a065418b41498986365c1d988391d1603bc1d2805308fa177c09d801f0002317435682730e221d0c7d6413b89863dc46cb83bf14aa298441c8d971d1603bc1d983a500a611f42ef801f000232f435682730e7a1c3479a819501c60d4c72589f082730d4c4b440ab80ce04040318013020a007c01680ab0f6a04c62b78a56815702ac52080010ae628da033c067116604b62ba802c82470cac091411581c6007c6f9409f854607ec6e5409990f2220400f8d571102027c39d8c2b0e8618ec39e871f013221d44418761081221fc2f2858f1eb61fa42bd857f0b6216cc0df852505061194230869a813f220c65e88808133026443d8883110221fc00f807b01a63854318887d08121e4a04cc0631102007c441806d197a1cf4386873b0bca04b443a811510ee21fc04f809905c2034c26984b0825b220400f888300da0d5c4298cbd0e7a1c7c38685e504ce21fa095c0790c05026603d888100da13fc7c3872b0e1a0264311859f10f221ec2908537022a0e947aa887680f7007c27f812b00c601b465e87430c76163c7c385b106a6117c04c807b0b02222a03dc063003e32f43a1863b0e7630ac2c78f5b0b621404036835309fe026400087190b0e01ea095c06300da007c65e87430c7613fc7c3835301321b4443a8dd7110d044e01a8112819303246e441278aea16c208fc8ef05d50466845822a822f2e0462440fd80f232f207cc35301a503a607180fd01d225e4196860d12cd03a608b897301fa03e42ff801f01d2161c097897a822f03e400c897501fa03e42ae85f504ca24a44bc40fd81f203f44b9811712f200642ae83cb12e9045e07c80fd12e615741148ed481fb259c000873712f103e61e480d881d325e44a6897b0bca038c03c80e90b1e25ea075c47b039103a62908603080e00fa06fcf1d06d20ca40cb837d03360a7a069c0d313c6031c03180d908fe05e419d89e681a7034c4f38d9509ba276a069c001018f031c2fa89e6818f01e417987e10fc627944f48137197a163c3a18ab7186218ec40b40bb8b2a15cc7ab40b180f2004c05580b1005902e642e88d9020a240a058c10500cd02ae03c8a40814b0f24099409b8136217204ac3530129027e6f9835310fd026e1ab8094813301b41ab83c910a50256031806c80f701e4303873b18561d0c31d873d0e3e1c342908c5d1be635ec1098a1500da0d5c04a822d00f622c204ac765089a223a03dc7430c761cf438f822d0eea063a036c06d013e21bc04d809510d501b603684c31e6e130c43288691b2a3a12036c09f10de007c438886f0bca01b4431875b0c021d0c31d807b031e16c404c886880db027c20b886f013601b4435409f8e6e219a04ec4d7084d026e2ff8001013621b4071852110e204f41099026813721c44378f0f0e8618ec39e871f01c61484000875d0eb6026c2cd827f0afa09946d5816b10c1026e1de886e812b41dc433407b90e201be2c780e280db218c0368e1510da179c03786010e8618ec1dd85830406038a037c06f1ee612040f3406f9c2a21b42f3806d0c061cf438f8d43013618c42048e0f01c501b62b9857510da3854435405d86da0e0a02bc58f0b0e04aa028cf51078a0682026c26f06d60d3a025c36900961bd43c8404b8b0608c404a829e807f038c00f8dda807b163c736402983d2025c0d283390566383200dc5e70b6a155a009c8c50271003e00d85f10676188c00989010c16003c2e6903d1459006e519801700360004516401b9466004c480820500261b444804017946628c403c82f3101a204451a8cbd026e163c3a18ab704d618ec0df82a70b62110c06a80a90d720d941a9806312b5003e5178a35101a20442ca856f0026003c519800104d63b8478c8f57036206fc3a182a50eb1) (ReplayFast.packedGroup 6 0x2d940668039054e06fc22781a4814f029c046409b819a030c54f408f842e027a02ac1d915160114542403b83ba00ec12885c50b8e0fac2b585db00aa00b42ce8059960a420a02ac1dd007609442e285c700aa0fac2b581f5003e16745a48b51152a2c9c5858b6520ca111c066878a8077081c0ee80590076026c04740b38aa200b2047c2130bba176c2ef85e10652081412880ab0026039c016810707ce0254077808f0165041e55d85511561039e35e85e10bba176c00980ab137a0b92059c5cb0bb600b45828455029217742ed856f1d0d00ee04d805903ba17742ef83f115262c8c59d80cd1ace192c354803b157e094404a8b0904fe0a94162403b9646359c3228c790076016c2ee85db0bc202ac2a583e502622b4c0a380e7003201b4083807902221244059887282632c8c128834716120bcc0f3409b80b2077426184030416026c5458a7f151217742ef825107ce025454380ed04fe0a94540814d1506067c7818a7c8137082c2ee85df029e026c12883e7012a03b413f8acb15920a940e2409b8416055c0aa814f0bba176c55c8aab155a00ec128837503862ac409f809b0f9e04c4101409b838604fc2ee85cb0bb6177c2f083e50106004c35e802d08de153c5098ac506a60ea404d834b13dd04fe03c905b07ca04fa105c5dd0bb6177c033801907ca044453d41c5838a1a9c32380751ace053c56741c5819a0b1202cc1dd0bba184c2ef861700b2391454a8b27007603340e280b704a22c2c1528d650c961aa419c8c890129081e19c81dc838b01641f8816f891e2d7a02cc1dd0c26185c54a8403164e2cf45a4803b0712081c05b805915aa05bc12881c50c8a35920e2cb27019a2d242e385c50bbe17842b58b0b20562d941058b131a5239dc17980e51a320712105c4551d29081e59380cd0bba177c1288175012a2c2c1f3827f1aca03943228e770ca22c4c0448293154d01665a48147164e03346da864300b22d8a102c5c70b8a3e4a101cab305e60c240f38ab083eb17742ef839308520f320f6c45503d70afc2d041e7854a31ec6b241e38bb6151a0eec01103b72c5c59a85ab16650046309801083b300ec01c8af083ab1ebc52b41cb93f6163c4fb41c98b3a2cd20e3c59d0a8e2cd20b4c5dd0bbe25dc0b48854838b3f847bd41978b0e025c20883b10871061e06a826882fb163c390875518a504be1ac87ea82570004469412980c6234a07dc13913d6383c4f640b39b260e3401d80730c86061c29288b4815f018c057896b067601041ab890a815f00b40598a53000202bc2978a4a816700b4031896b06ae05e448540af805a04ac5298129025e26b408f80fb015e1abc3a380b2815f0d5c4858585015e084c111823106a63be412689df020241142548fe906f104be094812b14a600b4097890b06ae1f144b5412981f600b451284c50256294c1ab890b02fa047c368803304260d4c17289df0202041445181e902521d220bec357121604be04980790e8618ec3688a0714b23e1c52e412b805a03ec27f81691216000403c832914ba0d4c4ef836914b2065c097412581aa110c0be40bb8b2a15bc28f82f30126006c77080bb0e9e09ac3a181250e2e18ec3468e631ea6110406a819881fb3e1c4a540eb865203f2049c07901260244303409380f204ac2f38cbd012603ac0e2892500c62da20e2c09300f2181c2618cbd00c603ac1f088c68127071c0e280790c0e04ac2f38cbd0126290a0e3c1c500f2181c65e8026838b01e42a08606838317fc4ec84c9013106ee0c4868a8097012c10841b9809611320dac04b061506c602582d8802b012c00a41ad809618ca0d2c04b19bd06860258ccc8333012c1994189809618aa0c3c04b0c4d02a602580a8830b012c32d417f80961b520bec04b0cc104660258c6681fb149c79385f90a4e17747ae85630ce20f7c07e83ef20f503f62958f8e81eb143473d8d371b6d03c60788289051a2c3a078caed050a2bba04dc1c30edd02561f382e91a61021e07a81c702de076c7f284af1639020e0338a75023215bc016400580c60012020c0831b2a010470483fd0b3a02160428bfd0b5e303a042c5a90b562fd2020c0831b46380c2e885f51b2a382431183fb180e0dfc0438ba900820212043c1c50bb6186469b819b052a096c15e8e82810b2fec13f8ba9010a12cc10382530531021600382a51879020e2fa8e090c46197c337824104c1020602585510882393203fca7b14ad01a61b5846c80330064031806d06ae01a442e40198032102404a878901310066460808104ca026c03f889b115e018c03680190e421c9438486e306a60264041826f1d6622dc04288d7111902162c381b71fea084c0ef8dd5074a0cc2041c07f115e021c6bb906a803323046ba8f77003222da040c06300da0d4c3c0809880ff07c445384db12fd01a60af88a680330064016404b80d2012c05980690bca01fc03187c280ff01a42f285e90fae0d4c03485e7094e211403485e50ff1012e025873d0102020c0348001107601a4000808104fe1cf404186090bba35cc39e86dd010a01fc4188d770da2200a041c06900021c7c36e808500fe020c2bf88410b3e189441b8d770da22022040c06900021cf438f8085010602042bf88410e3e020c7bb84a71c2a01a4019821300c61c7c04180850afe1e5438f8d8b0dba1a7c042807f0106)))) (q (q (ReplayFast.packedGroup 6 0x22c58d841703f9013e0a185df0bc21dfc0cf80ed15ba052c565403b8bba177c2f083e91636349c35d807119a62bbc54f803702862acc58b80950046025c0fe40098012004c01d8b2100a6013c02a8281011a2c4202ac013007222b400485dd0bb600ec5ac8053009e349c32586a904a22c842ef86170bc201cc14f829b184a043c19780b1166e2af4649819f15c9014e0098b2d007700e4004803b00a6015403a808d8652309203ac131011217842ee85db0bbe16bc046832f061202c403a8066811b16bc2d48b29057e093c01583390bba176c2ef85e101561dfc5594089964e2bf41408b1280ab014c01d8013007222b400486170652309414d8073164e2bf402a8b1280eb2acc565819f02962b72039c5dd0bb6007c41540559a4e0a8c32586a920cd014e0048b170b5a072201dc00904a22ccc00f85db038d00e654a803b151100260298a950026002402a80530a96185c5ac85ad16ca158c5a4840116660944039400980aa014c00980090ac62d642d68b648013004c03a88ad048a0154029854b0bba17845ac8b491e261004220858b074a3da46b58afd0072359432186450d9218dc80e8b511a1a3134589800918d635f410c407580a62a52039c29f15fa343401c8d6516a2341c67a4055964e014e0298a8900262c84067854b0c2e16a45948563163a100402a825115de42a401c86451ada194458f8d0d153e0a7c62681310111015658b80538a96004c01d85ab0b5e2d6c2b1801316861004456804f0072349c6b68645169a194422c8d0d154a023420b8f62809f2bdc1288b2c8077004c2d78a90802700ec02980c3009e004c544825d00aa3c1c2d58a9680ab00ec0298013151209742d581ed152d004e0618053009e100c01d805500262c8c5778b1b0a6a01cc32586fd04ba01d42ed801f005a177405e86cd0b2a2ca203ac4030bba184c2ed85df0a960f94124857703aa11b40f28a7a802700ec12e803b009e0154066805300e2192c37e80c30026152c78385ab15fe2cfc29a801f0aed004e02985ab00a600ec2ed8075002607b457f40758ade04b2009c0530bb617742f0801306a6014c01d85db0bba098c03a804f00aa033403886430d2a030c20184530b96177c04f808f056e309403c830516d60c244f7808304160d34239814f02ae1ecc563408f83da2c5203ac04f00a6030c20180b50b561b345b0404f8186013c80d8b4f0186013c5498b2300762be401c8d650c861b241f58b45016a014c1c786671b5e152c0f68b60809f0fac077804f00ea023c06580e715b901d601d809b07d6030c2ee85df014e344c02780ef019a01d401c8d65068619243418b0d033e2b843d38b4680eb03341f585df0bc22bcc1a18037155e3fcc0cf814315b601d432486830f4e2bea04dc04f01de00ec1f5809b011e036c04d80391aca191432883431a2a2a82047c03b011d029e02780ef0076014c1f580b501fe105c235842f0136029c047cb1d011e2bba053c09b014e036e5798a9b006a0d0a053c0391aca1914328808d1542199c2a5854d0b422aa2027c0ef0076013c20b8429085e2bd458f80a71545013e077803b00a60fac05a80ff0bba177c09f80db1a1a013c5a08af5163e0f3401c8d65070e190c32486c90d0636bc5a9845508ea02fc27f81ef0356346c571413f81de00ec02983eb016a03fc04d813f15ea2c7c5518d271992345209fc5dd0bbe0e4c09f40ef8076014c1f580b501fe17742ef80ef151e0e4c6868429027f07d40fe8a210ed606a207fc5c70b8a0afc2b280fe81df04fc06180ef0c26051c06d847503de145a0a3c3eb151a00ec5428a8914fa08e468a413f87d62a341c780ef00762a1454480b500a6105c2178a7d011a194c6518daf203a2a5c2a581ea818702d45c480c2826303c454f8a9b05022a72061c3f1016a014c01d85dd0b8e17142ed85df0c2e17842e48565017a098c07f80c3053e0a6c6128b6b021e02c4184861b0f1a0674275819f0399030e01d805307e202d42e285c70aca17742ed801f189a030a07fc5db0bba185c15b829b003e030e41581e316522bfc1408b14816b00ec12e405380a62a5401d83f700aa2c9c6b286430d920fc45a483f7167a0e245b1844b07a1014e2e480c300a5023e01c834280a72d7c54a803b00a6023c5938afd08062d24066803900e2190c364901d20362d42047c053152a02d401d83eb164e2bf402a80cd00e2190c322866b0db219448318b0b01fe2c4c63586cd011e2d942bc8b5081ff0af457e8b2701fe036c68a8aa681ff353c2dd864d15aa03fc32e8ad8811f2c9c535907f082e023455340538076014c1f58055152a2c9c06680710c8a18dc32186950a9602d457e8b27021e097461284b3162607dc140808e80a72a5401d86130c2e2c9c57e84031692033401c848f068602dc5a8805303e903be2e480c388a213b205aca95016a030c2a580ef07e20fdc5a48b3d164e0e240668d270c861b241ec844b16c503be01d8afc816b00ec57e8a9502622d2401c8b27167203341538b63037e03ba039c071016a01cc04d8add02aa067c5594131818600ec54a8b5f1c8a0f9457e8039164e033403886450ca2184c30b848f016e04c40cf838282632bf459385dd0bbe185c14f8aa7051a023419e88fe81df112c0d240e7819a026c0cf848f1565030e2ce803b152a2c9c57e8b3916c6) (q (ReplayFast.packedGroup 6 0x445b24013800600241fa8f1307fa05b42ee85db0bbe02ac0568164802300245a48b3d15fa09546468b0a801f1534016400d801200341fe8009001a17142e484bb07e62d7c0018b61168a3c4c007400d801a0054001800907ea2d2458e85ab1695003600183cf1bca3c4c0068b6116be003e2a680ae801b00241fd800d079e000c7898de50012095402c80ae801b000c59a8acd16622cb45998b2b162e0aa40de80d50369000e004801104ae0024006861707fa0fec1fa801102f6000c00785dd0b8e17142ed85df0bc200bc0558b2715fa004c05c80891d2e0a3421980d7154d004e004800d0c2e0ff400185dd0bb600440bd85c707f617141fa802f01562c9c12a8b0b054a2d2459e838900862d6422080d515fa0a6c67c8e97009e10645a8400d8006123c5af800f00220024006802104aa004a010c48f00050036001800907e6123c0108b228007003c0088009000609540068b2316be004c1f980218b5e2d52009cb0916be171c2e285db168a15ac059400d8022000c006800907ea004c2ef80ad0bb600846f284ea804300241fe81f10c261462009c0090022095400785c70b8a184c2ed8617016e2afc1fe83f507f600bc083802c801b00240bd80208007130c00485db0bbe185c2f0800d00260a7c001811d0046059c48781e102621dbc4c24023801217842ef90130056008c02484c30b8a0872001c61700260a7c006800f002200242ee85c70c26176c2ef80b70006243c12a8cc51055004e2ed800f001a006400880090bba171c2ef82550026009c01a8037155e14d403f8cc50b3900de00480470986171430985db0bbe1784011819f202600ac10e851702cd00d600486130bbe185c05b819f015a2bac0a68ad4802700242e286130bb6177c30b85e107f2004c05b819f202602b409e8108804f00242ef8ab9033e02b456f814d159d004e004801104aa130c00785dd0b8e171430985db0bbe0fe41f7856b010600b428d819f020d000e5578ab3051a000a007c0110012003c0e78177006a009c2ef800900d617742f080790222004c51e88b9130626e4082815b0cee3d22013c0090022003c0bb803516c600e4013803706ea2ce2013c5df0c26130c28980268073177c00485c50b920ff41f98b5f096e141a01ac011001e162c01a81f3185e007c01bc1bf0012095c12a8b5f164e2bf458583fb07fa0fd4153805f03f22cf45ac8b49008a03542218125071206146388189031639940728ad505e6345a01ac0110012003c0bb858b002632f43a1863b006a130c0088009001e095c0bb85c50bb6177c30b85c902ce05a482e84b7053e0a6c22d82bb0b7100d626180090bba17142ef85c9130a117c1f984b7024e29ea009c4c3001217742e285df0b9204444bb8a7b18ee3642007c0110012184c2ed85df0c2e004c007803507fa0fd40bd84eb1bca095c12a80ad155e2ac45598aad15822af455d80b701a206cc04040358bbe00242f085c9001a047401a819d09dd00860b98abe801f004c2ef80110012184c2ed800f07ea05ec2758de507fe0e0a007c1010346004c2ef858b0bba178401c8021006e2c8c5738b5d16aa03540d9844315d2003c074810503ae19fc34286e908d20ea44138a67036230ba01cc101001217742e285df0b920fcc1fc84b702de01e40008c4f0f5e2b4c5868ae716ba2cec0628144806f177c2498b57001d00d655f85dd0c26177c30b8977022202da010c0150042123c55c40218bbe00242e285db0b920fbc25b80f2802b2c8c5aa85af16bd004e00486130a320ff428b401196662c5c00885af16590026004833900a500260098039115a00840048015006a00dc038864b0d52178401d85af15d62c2c0a882a520d201b201dc5dd0b8e184c2ed85df15ca2d640a885ab0156006466280790002042474f8c2f117100d600a8053002600e445680210bbe178401d803515ca2af46e280ed15a206bc0a58190806b177430985df0c2e17842d78aeb016e371404a8ff501da0a4c56a8b13029609645b1401580a600e40108009002600545838055157a00d40cf8af719ce2a9202ac055002600542ee85db01562d6202ac013001200542e385db0bbe33140f884eb02ce2d5201ac8ad0bba177c04a819f04fe00d45524015804216bc0298013007222b400486130c2e2c2c00a86430d7601c45538037033e02da00ac2a500b62d8c2218015123e05fc59c8ad9037a32c456a405380120982006c613001900d601a8cca809f07e402f85dd0bb6177c2f082e31292253c03688bd12a2124c08181bb035a255c1b18edc8077002412e402180262c8454488ad0076192434180091602013c0108101162e014c12e85df0bb600642f0806d0bba171c1098b2700ce044403c8cc5112a038453d82e480a705d40b0817116462b2c4a18adc8043004c5908a8900122c04456804f00a62a7c01d86450ca2191c2ee85df034e1cc46a68113019209fc58d8417163e0e4c0109055164a03c4221819906922c62029c01316422a240048b01115a014c19c8b1680a7013c559803b0c8619ac323805b00a62b2c32e814515ae066c56e4053962e2acc02a8053091e2c8a02acb1700aa068a027c03b0c8a1944321805b162e013c559815115ba01561ba8b190562005459240538b8e32c40438b1908820664592404f828617742ef85e10046013c54f80351a76) (ReplayFast.packedGroup 6 0x141a9800300c6001c1ab8017002a1cec61587430c7603e43be8012802f000c0318350802b000c00d400d800a237c00680770426000c002835711ca23840228cbd098a1cf401582e510a2040400b4003804e005400680050bca01dc109822f1e6e130c63782e50202000c7fc4027800a009c01983571a162392019c00d003e005400285e900ee180c109873d0d560d5c77c81050fba217a013c063118d00560028f41001a00540a0822f043e018c3f58359031a162c3bb82510e9a15a41ef8117014100560858014801b0014006882300023eaa012c0630002234a00bc07d20a2137c060400d800a00041e484e8800b005c031800502f2003446383e301ee00cc3ee8ff5207231ba00bc063001a00140bc8350801b00140bc800d002e006e03183c90141003600b800502f2018c07484c518b21d0c31d8fb1003e038c1e482c91f0e160c1ee400580c60004107800d0f56006c07484c5000a24fc62c873b18561d0c31d8063003e038c1aa81b8800b018c07483c90dfe0014071401b8002003400bc06301c6163c00ac12f0319001e0718357079223ca002c01f197a1d0c31d8f85002a000401e803a8003001c00080170a6608ec00240178002005c049873d0dd61c3403c801b02760ea413b80dd020216dc1718c5b007d006e012801b000e009c049873b18561d0c31d807904fe00bc06f872913921f640dc89cc804f006c03c80930e7a1c3401282131be61bfc4e440258036005c01280930e7a1c3403c80271be63b641098a1506a6255a013c0930e7a1c3403c8027143e084c06e40258036005c049873d0e1a01e4012802704260d4c08a80dd000e088411f82cb00f2024c39e870d042614e428e80bb143217e401c4027942a15b2012c33f002e024c39d8c2b0e8618ec39e870d00f2001c13f8df30426285401780f906a6409c26280250371005e00b801b004e26fc1a9816a804f28042f280930e7e0b4c0be89fe802f1bfc03180930e8618ec03c80070bfe00bc00b802712ca3e1c071402781261d0c31d80790bfe001c017801706a627647c389d48037009c0038eff000e006c00080930e7a025c03c858702023bd417d402780360004049873d00f2001c0138813020200d417d4027800e007400d800101261cf41a9871f0e1a01e42ff8099004e1794133804705f604144ea4047800e00d610981b6804f006c00080930e7a001c1a985ff0132007438f870d00f227640e08105046e099c4fc402580be01842ac87b08037018c00080930e7a1c3400381b704260452003c047000214cc0038035004e21144794007808e000403c80930e8618ec00d80250b62001c2c78639108a012200dc0470002024c39e870d00f214cc2a58da7003600d2012c00706a60092013c353000d00960008329008e024c39e871f0e1a01e4013802511ee23cc6f983d720ea04da012c369004a07fa013c0470002009c06988451225009e03180470002118c027801d004e2114473404f80c6024c39d8c2b0e8618ec03c885b06a221143be88f3002623a2024c35311ed001e000832900c6011c46d80bb11aa092c42280071192038c00080930e8618ec39e871f00f20bcc7c283d7030e04da023c00106ae011c03180e30b1e16344c48845118d011e031800101261d0c31d8edb024e035439e83570e3e1c3407181150fa240d2022c5e50bd22392017c1f10c4a400431281f10fba018c022802f00ca1fac637825d057a11b418387ba808b3cdc1fe8c6e8087018c4c08e871bae295a01ec01f007a26e441f8a170bd2010c30087430e8a18ec38383010e961a7483c85910b2606cc06880a90dee13f2021c4c3098a132c51e8045117100f601e80431bae2712022c47b1b09010e00f83c2807b00f41a9800c807b010c1aa803c8087163c00f8df4807b007c27f899f11c6057c231853f007900ee00f8091140a118c01e402f805e3fd2004c69d06021d2c22782a90011000e00180f48073000c3d640378006405a018c003097d00be0018d36803b3d8401786b309c20f241dc881f023600c470a801d006d00c635984e1003a018c0288031012e0f2401bc12b014900c60288d43003a17f43598063023e0ee427084c3005e0f2409a8031086a1024052860500021cf438f80fa8063000c1dc881f021a0604359847d07fa3f4412e8411041200c2017c0970b0e0ee440f8197030204340ae8030803b0ee47af8d4300c6007200dc52301261d0c31d82f3125216345248b7903f6006c06a802e806b248448e80bb124d00be13486968057041411b82e4804f23ec1ab89508047316461440098d3a41e400481b3023100863b6888b031e22aa00ac45f0b01004e26281b8802332f439d8c2b0e8618ec2f287e9026e3e147c8836306c20682007c1df1dd100360318982801303540e9850a8007172430b85df0bb6184c2e2800900060034261807d00220fcc789800f0012004400183f31e2601f400685db0bbe0ab402c825503b5004600684c30b8a177c0048011015a172425d800d0986177c004807d0bb626140b34011801a000c2478164801f12f424780ad158a2aec05b905b001d00360068003001217742e385c50bb6177c0088b5f00fa02b45978abf04aa159c05540118012004c12b80108027000c00483f51e2605b42ee86130bb6177c30b8b33015602b40a9401180120fd41fd80030026))) (q (ReplayFast.packedGroup 5 0xd4c0048011005e034c16f8001000a002c01683a90242007c0038019067207a400b85f70046130c03e812311e237e40c1802a8047008c2048d5680470ea429d871a800f000400a800d06a60024002800b075200bc01680d3098e390437786e1084210246ab8016800b000400a800d06a6001c0048011005e034c13f82df0062025c0db8e0d042600a400c8ff5098e00140118201197e0dec0258057182a007c75880848053161c04b833903d200a40e8837c802b0b7c00a402d81a6118c005401b8036005a013c0630005006e031809d02be005600e800f80260f24006c00f0f121fc41ac8195009a001400684091e1233b4636801f09de173c779400d832a210c006400f812e003c0ca804d14523bbc05f40138fd631bc3128015002601a200ac4e7005e018c00e401383be0172001c0030026161c04b829f032e057411387330916064c2774003800600bc0748417004a0004013801b002a355c204871b0db61c046ff8004805700dc399402782be0052012c5851f620b22000c0010085008e00081ca8043000405240198002006200fc0010059007600081328037000445e40178002278200ac00112dd004e0008954802300044fd400d8002298a005c0011395002600089d6800f00043f74005800200146eb8a5e800b00044fb80630ad9000e000806f131d000600187850002001c0028128800f001c004800501d6000c031885b003a002a004c0090005001e0018007001300142408024800f001c004907700050026003800300ee08bc10f82ff000a0384001801f012218043a1863b0e7a1aac03b8213077e00740318351095203642a481011df203f40714007804a0016001817902be001403180010271001600089dc8007000c0bc8007000609fc0028063000200344bb80090b0e025c0db85e30426073c00f86070e7a1d0c39d87450c7630ac31e80110056056451e81b914710046003800d000222e4455807b116900260008007001a25dc009807901260084009800d002200040038977000609fc37f80930e8a1c1c3a1863b00f2000406389c50fca0022009c0130002001c006897700461cf400b80151bae228200bc0130002375c51140158dd60cdc0024013801a00040038977004600443a287070e8618ec001827f00c603e443d89c50fca00244ee82c31d2500461a98004801b00bc001400780060ce40f4801f028609fc03e8b7517f62f1c66a8191019a192c0518e58800700540028357001a17a400282c7003e18fc17e8007098a000c2ff891900222452003c00d000a0b1c2f4800300c60d5c1a986050e761ac417e801f06a20044003400d803e003400183c90126) (q (ReplayFast.packedGroup 1 0x166d1800080070004001806309ce0cec02088cf0792058a001c7370003004c0318021001a018c00183530036003c031801d004e00540128015001a) (ReplayFast.packedGroup 0 0x106760004020800307c60012001c0011c0617cc001804111d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22998 : (runProg 6 (evenMask 217) (s22998,get4 s22998 0) p22998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h69 h78 h84 h88 h96 h100 h109 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z5716 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z7728 u88 88) u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4824,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5962,Z1077,Z1077⟩,(R u121 Z2119 121),Z3471⟩,⟨⟨Z440,Z5270,Z440,Z440⟩,⟨Z1369,(R Z6406 u88 88),Z1369,Z1369⟩,Z2459,Z3757⟩,⟨⟨Z597,Z5406,Z597,Z597⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6888,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R (R Z2744 u54 54) u61 61),Z4211⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4607 u43 43) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z5754 u43 43),Z895,Z895⟩,⟨(R (R Z1945 u46 46) u54 54),Z7845,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z4870 u43 43),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z6074,Z1129,Z1129⟩,Z2177,Z3533⟩,⟨⟨Z496,(R Z5303 u117 117),Z496,Z496⟩,⟨Z1392,(R Z6514 u88 88),Z1392,Z1392⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5463 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1704 65),(R Z6980 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2874 u117 117) u120 120),(R Z4278 u43 43)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4691 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z944 84),Z5781,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u7 Z1984 7),Z3341⟩,⟨⟨Z334,(R Z4899 u117 117),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z6158 u111 111),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2241 u111 111),Z3632⟩,⟨⟨Z545,Z5335,Z545,Z545⟩,⟨(R u30 Z1449 30),Z6630,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R Z2607 u116 116),Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5533 u43 43),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),(R Z7413 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2947 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4785,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R Z5813 u43 43) u117 117) u127 127),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,(R u56 Z2033 56),Z3388⟩,⟨⟨(R u71 Z369 71),Z5215,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1293 30),Z6322,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u100 Z2279 100),Z3675⟩,⟨⟨Z575,(R Z5378 u117 117),Z575,Z575⟩,⟨Z1571,Z6698,Z1571,Z1571⟩,Z2657,Z3993⟩,⟨⟨(R u78 Z788 78),(R Z5557 u43 43),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1796 100),(R Z7592 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u126 (R u121 Z2998 121) 126),Z4393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4551 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5721 u43 43) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z7753 u28 28),Z1871,Z1871⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z268 u14 14),Z4852,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1082,(R Z5986 u88 88),Z1082,Z1082⟩,(R u121 (R u109 Z2126 109) 121),Z3498⟩,⟨⟨(R u78 Z467 78),(R Z5279 u43 43),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1375,Z6434,Z1375,Z1375⟩,(R (R Z2475 u46 46) u64 64),Z3763⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5411 u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2821 u117 117) u120 120),Z4227⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4650,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z5759 u43 43),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1951,Z3318⟩,⟨⟨(R u7 Z317 7),(R (R Z4875 u43 43) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6098,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2187 u110 110),Z3550⟩,⟨⟨(R Z518 u43 43),(R Z5312 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z6530 u88 88),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u121 Z2541 121),Z3826⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5474 u43 43),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1729,(R (R Z6999 u28 28) u116 116),Z1729,Z1729⟩,(R u56 Z2884 56),Z4287⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4707 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z5796 u43 43),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1992 7),Z3355⟩,⟨⟨(R u7 Z338 7),Z5194,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z6182,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2258,Z3642⟩,⟨⟨Z550,Z5363,Z550,Z550⟩,⟨Z1487,(R Z6646 u116 116),Z1487,Z1487⟩,(R Z2612 u116 116),Z3866⟩,⟨⟨(R u71 Z745 71),(R Z5538 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z7467,Z1757,Z1757⟩,(R u121 Z2952 121),(R Z4334 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,Z5845,Z1038,Z1038⟩,(R Z2052 u36 36),Z3415⟩,⟨⟨(R u1 Z392 1),Z5225,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,(R Z6338 u111 111),Z1328,Z1328⟩,(R u100 Z2286 100),Z3696⟩,⟨⟨Z579,(R Z5384 u43 43),Z579,Z579⟩,⟨(R u96 Z1580 96),(R Z6738 u28 28),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2662 u116 116),(R Z4014 u43 43)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5571 u127 127),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1817,(R Z7596 u28 28),Z1817,Z1817⟩,(R u57 Z3022 57),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5737 u127 127),Z859,Z859⟩,⟨(R u109 Z1902 109),(R (R Z7763 u28 28) u111 111),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u78 Z288 78),(R Z4859 u43 43),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1099 u54 54),Z6010,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2145,Z3505⟩,⟨⟨(R u78 Z478 78),(R (R Z5284 u43 43) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1379,Z6474,Z1379,Z1379⟩,Z2500,Z3780⟩,⟨⟨(R u78 Z631 78),Z5420,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),Z6896,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u56 Z2828 56),Z4246⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4659 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,(R Z5770 u117 117),Z909,Z909⟩,Z1966,Z3322⟩,⟨⟨(R u71 Z322 71),(R Z4888 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6118,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2225,Z3572⟩,⟨⟨Z525,Z5321,Z525,Z525⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z6558 u28 28) u111 111),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R Z2556 u117 117),Z3830⟩,⟨⟨(R u7 Z713 7),(R (R Z5480 u43 43) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1739 100),(R Z7133 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4293⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z5801 u43 43) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2007 71),Z3373⟩,⟨⟨(R u7 Z342 7),Z5201,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6214,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2266 u36 36) u43 43),Z3649⟩,⟨⟨Z557,Z5368,Z557,Z557⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6666 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2623,Z3881⟩,⟨⟨Z765,Z5544,Z765,Z765⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z7520 u88 88) u116 116),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z2957 121),Z4362⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4798 u127 127),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1054,(R Z5856 u127 127),Z1054,Z1054⟩,(R u100 Z2069 100),Z3428⟩,⟨⟨(R u65 Z421 65),Z5230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z6370,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z3713⟩,⟨⟨Z584,(R (R Z5389 u43 43) u127 127),Z584,Z584⟩,⟨(R u96 Z1585 96),(R Z6808 u28 28),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2668,Z4031⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5577 u117 117),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1849 100),(R Z7651 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u121 Z3046 121),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4585 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z5743 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R Z7780 u116 116),Z1925,Z1925⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R Z296 u69 69),(R Z4864 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6030,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R (R Z2161 u46 46) u58 58),Z3521⟩,⟨⟨(R u78 Z484 78),(R Z5297 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1388,(R Z6498 u88 88),Z1388,Z1388⟩,(R (R Z2504 u110 110) u111 111),Z3789⟩,⟨⟨(R u78 Z679 78),(R Z5427 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),Z6900,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2834 56),Z4258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5775 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1975 u110 110),Z3328⟩,⟨⟨(R u71 Z330 71),(R Z4893 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6138,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2237 u111 111),Z3610⟩,⟨⟨Z540,Z5330,Z540,Z540⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6594 u116 116),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R (R Z2582 u54 54) u58 58),Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5498 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R Z7288 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2940 57),(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z88,Z4777,Z88,Z88⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5807 u43 43) u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,(R u71 Z2019 71),Z3382⟩,⟨⟨(R u71 Z362 71),Z5206,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z6286 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2272,Z3666⟩,⟨⟨(R Z571 u28 28),(R Z5373 u43 43),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R Z6682 u116 116),Z1553,Z1553⟩,Z2637,Z3982⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5550 u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1791 u43 43),(R Z7588 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u121 Z2964 121) u125 125),Z4377⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4817 u43 43),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5868 u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u57 Z2093 57),Z3441⟩,⟨⟨(R u65 Z428 65),Z5261,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z6386,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2422 u43 43) u45 45),Z3750⟩,⟨⟨Z591,Z5401,Z591,Z591⟩,⟨(R u96 Z1642 96),Z6884,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2735,Z4191⟩,⟨⟨(R u1 Z814 1),(R (R Z5583 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),(R (R (R Z7694 u28 28) u88 88) u111 111),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z3059 121),(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4539 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5718 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7729 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4825 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),Z5970,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u121 (R u109 Z2121 109) 121),Z3472⟩,⟨⟨Z444,Z5275,Z444,Z444⟩,⟨Z1370,(R Z6410 u28 28),Z1370,Z1370⟩,Z2461,Z3759⟩,⟨⟨Z598,(R Z5407 u127 127),Z598,Z598⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z6889,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R u126 Z2815 126),Z4214⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4614 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5755 u43 43),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7851 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z314 7),(R Z4871 u43 43),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z6078,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u110 110),Z3545⟩,⟨⟨Z499,Z5305,Z499,Z499⟩,⟨Z1393,(R Z6518 u88 88),Z1393,Z1393⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5466,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1706,(R (R Z6990 u88 88) u116 116),Z1706,Z1706⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4279 u43 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4695 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z5782 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1986 7),Z3351⟩,⟨⟨(R u7 Z335 7),(R (R Z4900 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1177 u88 88),(R Z6162 u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2242,Z3633⟩,⟨⟨Z546,(R Z5336 u117 117),Z546,Z546⟩,⟨Z1461,Z6634,Z1461,Z1461⟩,(R Z2608 u116 116),Z3862⟩,⟨⟨(R u71 Z736 71),Z5535,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),(R (R Z7434 u28 28) u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4788,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5816 u43 43) u127 127),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,(R u56 Z2044 56),Z3390⟩,⟨⟨(R Z386 u88 88),Z5216,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u30 Z1305 30),Z6326,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u100 Z2282 100),Z3677⟩,⟨⟨Z576,Z5380,Z576,Z576⟩,⟨Z1572,(R (R Z6702 u111 111) u116 116),Z1572,Z1572⟩,Z2658,Z3994⟩,⟨⟨(R u96 Z790 96),Z5566,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1797 100),(R Z7593 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3018,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4554 u43 43),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z853 65),(R (R Z5724 u43 43) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u45 45),(R (R Z7757 u28 28) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z269 u14 14),Z4853,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1087 30),Z5998,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u121 (R u109 Z2128 109) 121),Z3500⟩,⟨⟨(R u78 Z472 78),(R Z5280 u43 43),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,(R Z6442 u116 116),Z1376,Z1376⟩,(R (R Z2480 u46 46) u64 64),Z3775⟩,⟨⟨(R Z625 u45 45),(R Z5413 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2825,Z4231⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R (R Z5760 u43 43) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1954,Z3319⟩,⟨⟨(R u71 Z319 71),Z4883,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6102,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2188 u110 110),Z3564⟩,⟨⟨(R Z519 u43 43),Z5313,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1426 96),(R Z6538 u28 28),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u121 Z2542 121),Z3827⟩,⟨⟨Z705,(R Z5475 u43 43),Z705,Z705⟩,⟨Z1732,(R Z7000 u28 28),Z1732,Z1732⟩,(R u56 Z2885 56),Z4289⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4715 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z5797 u43 43),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1995 7),Z3357⟩,⟨⟨(R u7 Z339 7),Z5197,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R Z6190 u88 88),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2261,Z3644⟩,⟨⟨Z551,(R Z5364 u43 43),Z551,Z551⟩,⟨(R (R Z1495 u94 94) u125 125),Z6650,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2613,Z3868⟩,⟨⟨(R u71 Z748 71),Z5540,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z7484 u116 116),Z1758,Z1758⟩,(R u121 Z2953 121),Z4342⟩⟩,⟨⟨⟨Z141,Z4793,Z141,Z141⟩,⟨Z1044,(R Z5846 u127 127),Z1044,Z1044⟩,(R u100 Z2057 100),Z3422⟩,⟨⟨(R u1 Z398 1),(R Z5226 u43 43),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R Z6342 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2291,Z3708⟩,⟨⟨Z580,(R Z5385 u43 43),Z580,Z580⟩,⟨(R u96 Z1581 96),(R Z6754 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2663 u116 116),Z4022⟩,⟨⟨(R u78 Z797 78),Z5572,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1845 100),(R (R Z7641 u88 88) u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3029 57),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4571,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5738,Z864,Z864⟩,⟨(R u109 Z1908 109),(R (R Z7764 u28 28) u116 116),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z290 78),Z4861,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1108,Z6014,Z1108,Z1108⟩,Z2151,Z3506⟩,⟨⟨(R u78 Z479 78),Z5293,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1384,(R Z6486 u116 116),Z1384,Z1384⟩,(R (R Z2501 u110 110) u111 111),Z3782⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z5421,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u65 Z1692 65),Z6897,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2829 56),Z4247⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨Z915,Z5772,Z915,Z915⟩,(R Z1971 u110 110),Z3324⟩,⟨⟨(R u71 Z327 71),Z4889,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z6126 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2230,Z3579⟩,⟨⟨Z526,(R Z5323 u117 117),Z526,Z526⟩,⟨(R u96 Z1432 96),(R (R Z6562 u28 28) u116 116),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2560,Z3833⟩,⟨⟨(R u7 Z714 7),Z5488,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1740 100),(R Z7200 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),Z4294⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4770,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5802 u43 43),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2010 71),Z3375⟩,⟨⟨(R u7 Z343 7),Z5202,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z6218,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2269,Z3651⟩,⟨⟨Z559,(R Z5369 u117 117),Z559,Z559⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6670,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2632,Z3882⟩,⟨⟨Z776,Z5546,Z776,Z776⟩,⟨(R Z1788 u36 36),(R Z7566 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2961 121),Z4363⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4807,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1060,(R Z5858 u117 117),Z1060,Z1060⟩,(R u100 Z2074 100),Z3430⟩,⟨⟨(R u65 Z422 65),(R Z5231 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6374,Z1341,Z1341⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3725⟩,⟨⟨Z586,Z5397,Z586,Z586⟩,⟨(R Z1605 u127 127),(R Z6844 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u56 Z2671 56),Z4042⟩,⟨⟨(R u96 Z801 96),Z5579,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1851 100),(R Z7687 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z3047 121),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4587 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5745,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z7811,Z1928,Z1928⟩,Z3231⟩,⟨⟨(R u7 Z303 7),Z4866,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6046,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R (R Z2162 u46 46) u58 58),Z3524⟩,⟨⟨(R u78 Z485 78),Z5298,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1389,(R Z6502 u88 88),Z1389,Z1389⟩,(R Z2506 u110 110),Z3799⟩,⟨⟨(R u78 Z680 78),(R Z5430 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),Z6931,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2836,Z4269⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4679 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5777,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z1976 u110 110),Z3335⟩,⟨⟨(R u71 Z331 71),(R Z4894 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6142,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2238 u111 111),Z3611⟩,⟨⟨Z541,(R Z5331 u43 43),Z541,Z541⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6614,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R (R Z2585 u54 54) u58 58),Z3858⟩,⟨⟨(R u7 Z722 7),Z5501,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),(R Z7322 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2941 57),Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4779,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5809 u43 43),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,(R u71 Z2022 71),Z3384⟩,⟨⟨(R u71 Z364 71),(R Z5207 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z6294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2273 100),Z3671⟩,⟨⟨(R Z572 u28 28),Z5375,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1566,Z6686,Z1566,Z1566⟩,Z2651,Z3985⟩,⟨⟨(R Z783 u32 32),(R Z5552 u43 43),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1792 100),(R Z7589 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4379⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4820,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5871 u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 Z2112 121),Z3443⟩,⟨⟨(R u65 Z430 65),Z5263,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z6390 u111 111),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2423 u43 43) u45 45),Z3752⟩,⟨⟨Z592,(R Z5402 u127 127),Z592,Z592⟩,⟨(R u96 Z1651 96),Z6885,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2740 u54 54) u61 61),Z4194⟩,⟨⟨(R u1 Z817 1),(R Z5586 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),(R (R (R Z7695 u28 28) u88 88) u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z3060 121),(R Z4519 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5719 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7737 u28 28),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4849,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5974,Z1079,Z1079⟩,(R u121 Z2123 121),Z3475⟩,⟨⟨Z456,(R Z5276 u127 127),Z456,Z456⟩,⟨Z1372,Z6422,Z1372,Z1372⟩,Z2463,Z3760⟩,⟨⟨Z599,(R Z5408 u117 117),Z599,Z599⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z6890 u88 88),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,(R u126 Z2816 126),(R Z4219 u43 43)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4618 u43 43) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z5756 u43 43),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z4872 u43 43) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6082,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2185 u110 110),Z3546⟩,⟨⟨Z514,(R Z5306 u127 127),Z514,Z514⟩,⟨(R u96 Z1421 96),(R (R Z6522 u88 88) u111 111),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u57 Z2525 57),Z3808⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5467,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1712,(R Z6995 u28 28),Z1712,Z1712⟩,(R (R Z2876 u120 120) u127 127),Z4285⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4702,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5784 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1987 7),Z3352⟩,⟨⟨(R u7 Z336 7),(R Z4903 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6166,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2254,Z3635⟩,⟨⟨Z547,Z5338,Z547,Z547⟩,⟨(R Z1473 u61 61),Z6638,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2610 u116 116),Z3863⟩,⟨⟨(R u71 Z739 71),Z5536,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,(R Z7449 u28 28),Z1755,Z1755⟩,(R u121 Z2949 121),Z4326⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z5841,Z1023,Z1023⟩,(R u56 Z2046 56),Z3412⟩,⟨⟨Z387,(R Z5221 u127 127),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z6330,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u100 Z2283 100),Z3690⟩,⟨⟨Z577,(R Z5381 u127 127),Z577,Z577⟩,⟨(R Z1574 u32 32),(R Z6710 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2660 u116 116),Z4005⟩,⟨⟨Z791,(R Z5568 u117 117),Z791,Z791⟩,⟨(R u100 Z1799 100),(R (R Z7594 u28 28) u111 111),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z3019 57),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4561,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z5734 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u45 45),(R (R Z7761 u28 28) u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3120⟩,⟨⟨Z270,Z4857,Z270,Z270⟩,⟨Z1088,Z6002,Z1088,Z1088⟩,Z2136,Z3501⟩,⟨⟨(R u78 Z473 78),(R (R Z5281 u43 43) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1377,Z6446,Z1377,Z1377⟩,Z2497,Z3776⟩,⟨⟨(R u78 Z628 78),(R (R Z5414 u117 117) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u1 Z1669 1),Z6894,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 Z2826 56),Z4235⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z5768,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1957,Z3320⟩,⟨⟨(R u71 Z320 71),Z4884,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z6110,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2219,Z3568⟩,⟨⟨Z522,Z5316,Z522,Z522⟩,⟨(R u96 Z1427 96),(R Z6550 u28 28),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u121 Z2547 121),Z3828⟩,⟨⟨(R u7 Z707 7),(R Z5476 u43 43),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),(R Z7043 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u56 Z2888 56),Z4290⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4731 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5798 u43 43) u117 117),Z958,Z958⟩,(R u7 Z1996 7),Z3359⟩,⟨⟨(R u7 Z340 7),Z5198,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),(R Z6194 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2263 u36 36) u43 43),Z3645⟩,⟨⟨Z553,Z5366,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),Z6654,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2619,Z3875⟩,⟨⟨(R Z754 u111 111),(R Z5541 u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1763,(R Z7491 u28 28),Z1763,Z1763⟩,(R u121 Z2955 121),Z4346⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4794,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z5849 u117 117) u127 127),Z1046,Z1046⟩,(R u100 Z2061 100),Z3425⟩,⟨⟨(R u65 Z415 65),Z5228,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),Z6354,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),Z3710⟩,⟨⟨Z581,(R (R Z5386 u43 43) u117 117),Z581,Z581⟩,⟨(R u96 Z1582 96),(R Z6762 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R Z2664 u116 116),Z4025⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5573 u117 117),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u100 Z1846 100),(R Z7648 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3031 57),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4573 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z5741,Z873,Z873⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7765 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u126 Z3201 126)⟩,⟨⟨Z292,Z4862,Z292,Z292⟩,⟨Z1112,(R Z6022 u116 116),Z1112,Z1112⟩,(R (R Z2157 u46 46) u58 58),Z3517⟩,⟨⟨Z480,(R Z5294 u117 117),Z480,Z480⟩,⟨Z1385,Z6490,Z1385,Z1385⟩,(R (R Z2502 u110 110) u111 111),Z3783⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z5424,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u65 Z1694 65),(R Z6898 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2830 56),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5773 u127 127),Z917,Z917⟩,(R Z1972 u110 110),Z3326⟩,⟨⟨(R u71 Z328 71),(R Z4890 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z6130 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2235,Z3591⟩,⟨⟨Z529,(R Z5326 u127 127),Z529,Z529⟩,⟨(R u96 Z1433 96),(R Z6566 u28 28),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2576,Z3835⟩,⟨⟨(R u7 Z716 7),(R Z5493 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),(R Z7217 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),Z4295⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R Z5803 u43 43) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2013 71),Z3378⟩,⟨⟨(R u7 Z344 7),Z5203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z6226 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 Z2270 100),Z3661⟩,⟨⟨Z561,Z5371,Z561,Z561⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6674,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2634,Z3883⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5547 u117 117),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z7568 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u121 Z2962 121),(R Z4365 u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4815,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1070 u69 69),(R Z5862 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2080 u120 120),Z3437⟩,⟨⟨(R u65 Z424 65),Z5233,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6378,Z1358,Z1358⟩,Z2409,Z3727⟩,⟨⟨Z588,Z5398,Z588,Z588⟩,⟨(R u96 Z1638 96),(R (R Z6846 u28 28) u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u56 Z2677 56),(R Z4045 u127 127)⟩,⟨⟨(R u96 Z803 96),(R Z5580 u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1853 100),(R (R Z7692 u28 28) u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u121 Z3048 121),(R Z4417 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4594 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R Z5748 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,(R Z7816 u111 111),Z1931,Z1931⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4867 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6054,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2166,Z3527⟩,⟨⟨Z486,(R Z5299 u117 117),Z486,Z486⟩,⟨Z1390,(R Z6506 u88 88),Z1390,Z1390⟩,Z2507,Z3801⟩,⟨⟨(R u78 Z683 78),Z5457,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1701 65),(R Z6957 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4271⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5778 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1977,Z3337⟩,⟨⟨(R u71 Z332 71),Z4896,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6150,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2239,Z3613⟩,⟨⟨Z543,Z5333,Z543,Z543⟩,⟨(R u96 Z1439 96),(R Z6622 u116 116),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R (R Z2586 u54 54) u58 58),Z3859⟩,⟨⟨(R u7 Z723 7),(R Z5502 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),(R Z7356 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2945 57),Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5810 u43 43) u127 127),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,(R Z2024 u111 111),Z3385⟩,⟨⟨(R u71 Z365 71),Z5208,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,(R Z6306 u88 88),Z1282,Z1282⟩,(R u100 Z2276 100),Z3672⟩,⟨⟨Z573,Z5376,Z573,Z573⟩,⟨Z1568,(R Z6690 u111 111),Z1568,Z1568⟩,Z2652,Z3987⟩,⟨⟨(R u78 Z785 78),(R Z5553 u43 43),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1793 100),(R Z7590 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 (R u121 Z2996 121) 126),Z4382⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4821,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5954,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u121 (R u109 Z2115 109) 121),Z3446⟩,⟨⟨(R u65 Z431 65),(R Z5267 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z6394 u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2427 u43 43) u45 45),Z3754⟩,⟨⟨Z593,Z5403,Z593,Z593⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z6886,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,(R (R Z2741 u54 54) u61 61),Z4197⟩,⟨⟨(R u1 Z823 1),Z5710,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1862 100),(R (R Z7696 u28 28) u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z3069 u127 127),Z4525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4549 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5720 u43 43),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z7746 u28 28) u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z247,(R Z4850 u43 43),Z247,Z247⟩,⟨(R u30 Z1081 30),Z5978,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u121 Z2125 121),Z3489⟩,⟨⟨(R Z462 u14 14),(R Z5278 u43 43),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,Z6430,Z1373,Z1373⟩,Z2472,Z3762⟩,⟨⟨(R Z620 u14 14),Z5410,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1659,(R Z6891 u28 28),Z1659,Z1659⟩,(R u126 Z2818 126),Z4226⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R (R Z5757 u43 43) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1950 u46 46) u54 54),Z3317⟩,⟨⟨(R u7 Z316 7),(R Z4874 u43 43),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z6094 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2186,Z3547⟩,⟨⟨(R Z515 u43 43),(R (R Z5309 u117 117) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1423,(R (R Z6526 u88 88) u116 116),Z1423,Z1423⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5472 u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1720,(R Z6997 u28 28),Z1720,Z1720⟩,(R (R Z2877 u117 117) u127 127),Z4286⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z5785 u117 117) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1990 7),Z3353⟩,⟨⟨(R u7 Z337 7),Z5193,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z6174,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2255,Z3639⟩,⟨⟨Z548,(R Z5339 u127 127),Z548,Z548⟩,⟨Z1484,(R Z6642 u111 111),Z1484,Z1484⟩,Z2611,Z3864⟩,⟨⟨(R u71 Z742 71),Z5537,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z7451 u28 28) u116 116),Z1756,Z1756⟩,(R u121 Z2951 121),Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4790 u43 43),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z5842 u127 127),Z1032,Z1032⟩,(R u56 Z2050 56),Z3413⟩,⟨⟨(R u1 Z389 1),Z5224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z6334,Z1322,Z1322⟩,(R u100 Z2285 100),Z3691⟩,⟨⟨Z578,(R Z5383 u43 43),Z578,Z578⟩,⟨(R Z1577 u32 32),Z6713,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R Z2661 u116 116),Z4011⟩,⟨⟨(R u78 Z795 78),Z5570,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1805,(R (R Z7595 u28 28) u116 116),Z1805,Z1805⟩,(R u57 Z3020 57),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4562,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5736,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1899 109),(R Z7762 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u78 Z287 78),(R Z4858 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u30 Z1090 30),Z6006,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2140,Z3503⟩,⟨⟨Z476,(R Z5283 u43 43),Z476,Z476⟩,⟨Z1378,(R Z6450 u88 88),Z1378,Z1378⟩,Z2498,Z3778⟩,⟨⟨(R u109 (R u78 Z629 78) 109),(R Z5417 u127 127),(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2827 56),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4655,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5769,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1963,Z3321⟩,⟨⟨(R u71 Z321 71),Z4887,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z6114,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2224,Z3570⟩,⟨⟨Z523,Z5320,Z523,Z523⟩,⟨(R u84 Z1428 84),(R Z6554 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5479 u43 43),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),(R Z7097 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u56 Z2897 56),Z4291⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4768,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5800 u43 43),Z969,Z969⟩,(R u7 Z1997 7),Z3372⟩,⟨⟨(R u7 Z341 7),(R Z5199 u43 43),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z6202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2264 u36 36) u43 43),Z3647⟩,⟨⟨Z555,Z5367,Z555,Z555⟩,⟨(R (R Z1497 u94 94) u125 125),Z6658,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2620,Z3880⟩,⟨⟨Z758,(R Z5542 u43 43),Z758,Z758⟩,⟨Z1765,(R Z7510 u116 116),Z1765,Z1765⟩,(R u121 Z2956 121),Z4350⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4797,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1051,Z5855,Z1051,Z1051⟩,(R u100 Z2067 100),Z3427⟩,⟨⟨(R u65 Z418 65),Z5229,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R Z6358 u88 88),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z3712⟩,⟨⟨Z582,(R Z5388 u43 43),Z582,Z582⟩,⟨(R u96 Z1584 96),(R Z6791 u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u56 Z2667 56),Z4030⟩,⟨⟨(R u78 Z799 78),Z5575,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1848 100),(R (R Z7650 u28 28) u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3033 57),Z4413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5742 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R (R Z7768 u28 28) u116 116),Z1924,Z1924⟩,(R u126 Z3204 126)⟩,⟨⟨(R u78 Z293 78),Z4863,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1121,Z6026,Z1121,Z1121⟩,(R (R Z2159 u46 46) u58 58),Z3519⟩,⟨⟨(R u78 Z483 78),Z5296,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1387,(R (R Z6494 u28 28) u88 88),Z1387,Z1387⟩,(R (R Z2503 u110 110) u111 111),Z3784⟩,⟨⟨(R u109 Z644 109),Z5425,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1695 65),(R Z6899 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2833 56),Z4254⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4671 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z5774,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z1974 u110 110),Z3327⟩,⟨⟨(R u71 Z329 71),Z4892,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z6134,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2236 u111 111),Z3606⟩,⟨⟨Z535,Z5329,Z535,Z535⟩,⟨(R u84 Z1434 84),Z6582,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2581 u54 54) u58 58),Z3837⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z7253 u28 28),Z1746,Z1746⟩,(R u57 Z2939 57),(R Z4298 u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4775 u43 43),Z87,Z87⟩,⟨(R u84 Z1010 84),(R Z5805 u43 43),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2016 71),Z3380⟩,⟨⟨(R u71 Z361 71),(R Z5204 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z6250 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2271,Z3663⟩,⟨⟨Z564,(R Z5372 u127 127),Z564,Z564⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6678 u111 111),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2635,Z3884⟩,⟨⟨(R Z780 u14 14),Z5549,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z7578 u28 28) u88 88),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u121 Z2963 121),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4816,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5864 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2083,Z3439⟩,⟨⟨(R u65 Z427 65),(R Z5234 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),Z6382,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2411,Z3729⟩,⟨⟨Z589,(R Z5399 u117 117),Z589,Z589⟩,⟨(R u96 Z1639 96),(R Z6879 u116 116),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R (R Z2690 u20 20) u36 36),(R Z4046 u127 127)⟩,⟨⟨Z811,(R Z5582 u117 117),Z811,Z811⟩,⟨(R u100 Z1855 100),(R (R Z7693 u28 28) u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z3058 121),(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4603 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z5749 u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,(R Z7844 u116 116),Z1937,Z1937⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4869 u43 43),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6058 u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2171,Z3528⟩,⟨⟨Z490,Z5301,Z490,Z490⟩,⟨Z1391,(R Z6510 u88 88),Z1391,Z1391⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨(R u78 Z689 78),Z5458,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4274⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4689 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5779 u117 117),Z943,Z943⟩,(R u7 Z1981 7),Z3339⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4897 u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),Z6154,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2240 u111 111),Z3620⟩,⟨⟨Z544,Z5334,Z544,Z544⟩,⟨Z1447,Z6626,Z1447,Z1447⟩,Z2593,Z3860⟩,⟨⟨(R u7 Z725 7),Z5532,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R Z7358 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2946 57),(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4783 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5812 u43 43) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2030,Z3386⟩,⟨⟨(R u71 Z367 71),Z5212,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,Z6318,Z1288,Z1288⟩,(R u100 Z2277 100),Z3674⟩,⟨⟨Z574,Z5377,Z574,Z574⟩,⟨Z1569,(R Z6694 u116 116),Z1569,Z1569⟩,Z2656,Z3990⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5554 u43 43),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 Z1794 100),(R Z7591 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4386 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5958,Z1076,Z1076⟩,(R u121 Z2117 121),Z3469⟩,⟨⟨Z436,(R Z5268 u43 43),Z436,Z436⟩,⟨(R Z1366 u28 28),Z6398,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2454,Z3756⟩,⟨⟨Z594,(R Z5404 u117 117),Z594,Z594⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z6887,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,(R (R Z2743 u54 54) u61 61),Z4199⟩,⟨⟨(R u65 Z840 65),(R Z5713 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7723 u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z3071,Z4527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22998 ok22998)
