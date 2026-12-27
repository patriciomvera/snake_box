import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s18775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837755298235498524) (lf 155653) (lf 155653)) (node (lf 11544076420) (lf 6272523563778688778248) (lf 11544076420) (lf 11544076420)) (lf 112713566560397) (lf 3162395)) (node (node (lf 1663115) (lf 8053882920) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 6493992581253686394892) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275482) (lf 3490133)) (node (node (lf 1220629) (lf 837769592691966006) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 101165405372442) (lf 12953526455) (lf 12953526455)) (lf 7047028777) (lf 981870490002604060)) (node (node (lf 8117288054694580748428) (lf 112156897706060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 7453376415266868084784) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 958565) (lf 102262634921995))) (node (node (node (lf 1597579) (lf 85768618541084) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 6125057697579801018376) (lf 22542605918217) (lf 22542605918217)) (lf 7449731147) (lf 3260711)) (node (node (lf 7527046280383705464964) (lf 94566053642284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 6272586620770541846548) (lf 16040583343) (lf 16040583343)) (lf 6510338127) (lf 3506533)) (node (node (lf 12282224791) (lf 100063612010550) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 7305793446681575456800) (lf 12685107373) (lf 12685107373)) (lf 7315693645) (lf 9328951336)) (node (node (lf 12819112095) (lf 126450683117664) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 114361558171728) (lf 46734143692867) (lf 46734143692867)) (lf 25502318700) (lf 981896874993221643))) (node (node (node (lf 13221568645) (lf 100059182432296) (lf 13221568645) (lf 13221568645)) (node (lf 11745452195) (lf 7305676339897124077576) (lf 11745452195) (lf 11745452195)) (lf 5436448841) (lf 3391797)) (node (node (lf 7600842271574581133446) (lf 981886979388424244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 6051225692985136201750) (lf 1466419) (lf 1466419)) (lf 57731139018789) (lf 3473785)) (node (node (lf 1319049) (lf 102262635233338) (lf 1319049) (lf 1319049)) (node (lf 106115691405495) (lf 828755800930730020) (lf 106115691405495) (lf 106115691405495)) (lf 7449976881) (lf 94564442800139)) (node (node (lf 12953329823) (lf 1103490770692259866) (lf 12953329823) (lf 12953329823)) (lf 1035941177349128326) (lf 2105536) (lf 9060515936))) (node (node (node (lf 1630343) (lf 5637734440) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 5534689831825006821388) (lf 97318390292645) (lf 97318390292645)) (lf 14698569923) (lf 3440961)) (node (node (lf 10805715081) (lf 112158239719476) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 936831192845123606) (lf 1499191) (lf 1499191)) (lf 1108012517094375590) (lf 3473791)) (node (node (lf 6862900449933387776138) (lf 112156897542216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 999900283486847014) (lf 175926222913568) (lf 175926222913568)) (lf 811091) (lf 9329115188)) (node (node (lf 12013854883) (lf 1103496269726875696) (lf 12013854883) (lf 12013854883)) (lf 120410282221763) (lf 3178765) (lf 774704901304713244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136358968959959068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 7674512142180183867400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 130305886822541) (lf 3391773)) (node (node (lf 81000833945388945089052676) (lf 94563637559340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8191120057635816423436) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3440987)) (node (node (lf 10182981046450943836164) (lf 864791192066850870) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814629418) (lf 6125057710773940551712) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16040878283) (lf 85771236081692)) (node (node (lf 8117414157133615890572) (lf 119853210615892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294659) (lf 1071953475720249392) (lf 4765294659) (lf 4765294659)) (lf 991351) (lf 105559827677195))) (node (node (node (lf 7158066364012550996100) (lf 981870488727535644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 7674584199774221926408) (lf 57727112241161) (lf 57727112241161)) (lf 14027448519) (lf 3195179)) (node (node (lf 1302673) (lf 94566053740588) (lf 1302673) (lf 1302673)) (node (lf 3288703017) (lf 7010483405318030360596) (lf 3288703017) (lf 3288703017)) (lf 53332689952801) (lf 3408241)) (node (node (lf 10805764245) (lf 864793391090106426) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 891800694129475616) (lf 12684992669) (lf 12684992669)) (lf 1941677) (lf 94561490010123)) (node (node (lf 14966579355) (lf 1103473177297993736) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 7453376422963449479230) (lf 55531042086981) (lf 55531042086981)) (lf 2007277) (lf 112159514984524))) (node (node (node (lf 11074183301) (lf 6711312424) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 882806691161735176) (lf 1417261) (lf 1417261)) (lf 114912791199888) (lf 3522869)) (node (node (lf 3288473613) (lf 918839882200645684) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 8781370837496880168982) (lf 3557187603) (lf 3557187603)) (lf 107598678058756990325784612) (lf 3219847)) (node (node (lf 1269787) (lf 918839882737614912) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 7305703376888051138596) (lf 106115691372703) (lf 106115691372703)) (lf 7315726417) (lf 94567329103916)) (node (node (lf 12953329809) (lf 1103473179177041956) (lf 12953329809) (lf 12953329809)) (lf 57729796874311) (lf 3252619) (lf 9329115232))) (node (node (node (lf 79791760605864921497911300) (lf 981896874993221672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 5903633720499123699724) (lf 97318390243469) (lf 97318390243469)) (lf 12544308434414017740820) (lf 3227973)) (node (node (lf 14027071633) (lf 8053751860) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 828750302701420570) (lf 101717107957927) (lf 101717107957927)) (lf 57731273498665) (lf 112159246352395)) (node (node (lf 8043618172539877081226) (lf 8053751880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 891803992664358950) (lf 106115691389105) (lf 106115691389105)) (lf 2023669) (lf 981884783653765174)) (node (node (lf 29139809902627) (lf 16443179112) (lf 29139809902627) (lf 29139809902627)) (lf 14698504387) (lf 3293453) (lf 837755296490618908)))) (node (node (node (node (lf 1335429) (lf 864776898415689756) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 675614717875765256) (lf 100617059360931) (lf 100617059360931)) (lf 8707854109071898083468) (lf 3178785)) (node (node (lf 112710479126669) (lf 819749696892747820) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 855785093665898508) (lf 11879702695) (lf 11879702695)) (lf 999920078253801626) (lf 3408225)) (node (node (lf 1237015) (lf 918834386253217846) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 7305658338692754096160) (lf 105015911276715) (lf 105015911276715)) (lf 130857723248810) (lf 102263909990440)) (node (node (lf 4228128799) (lf 126450683084884) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 891820490707484740) (lf 14161584323) (lf 14161584323)) (lf 974903) (lf 9060384840))) (node (node (node (lf 2483101701) (lf 85769960849436) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (lf 14966972619) (lf 3391789)) (node (node (lf 1433739) (lf 1035922479141126188) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 855785094202769428) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 193520556703776) (lf 3359091)) (node (node (lf 1319063) (lf 918836585276473402) (lf 1319063) (lf 1319063)) (node (lf 35738356244527) (lf 6272640672762163413028) (lf 35738356244527) (lf 35738356244527)) (lf 7449927759) (lf 837764098019508268)) (node (node (lf 1318945) (lf 1103490769484300296) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 891820485338775620) (lf 112163408068740) (lf 112163408068740)) (lf 1941693) (lf 9060515924))) (node (node (node (lf 1105927) (lf 102260219002920) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 7305793433487435923464) (lf 26941055082509) (lf 26941055082509)) (lf 14027423888) (lf 3522871)) (node (node (lf 5435957257) (lf 105559827677236) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 7674593214670058078230) (lf 12282388627) (lf 12282388627)) (lf 57731273252903) (lf 3441021)) (node (node (lf 87421711769747) (lf 105559559405632) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299327646) (lf 7674737337554715590692) (lf 864796144299327646) (lf 864796144299327646)) (lf 1657385143260479568) (lf 112155286732811)) (node (node (lf 2885984291) (lf 134701181108260) (lf 2885984291) (lf 2885984291)) (lf 44535120437257) (lf 3482023) (lf 126451891093515))) (node (node (node (lf 1138699) (lf 6443139112) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 6493947545257412608012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827015) (lf 3162443)) (node (node (lf 5570207763) (lf 119854821228596) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 6272631660065350516762) (lf 101717107859607) (lf 101717107859607)) (lf 8121032805) (lf 774704907143184412)) (node (node (lf 15944730714125) (lf 8053850184) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744817) (lf 7305703380186586021930) (lf 141300197744817) (lf 141300197744817)) (lf 2023651) (lf 100064887242806)) (node (node (lf 55528357437477) (lf 134703328591940) (lf 55528357437477) (lf 55528357437477)) (lf 42336231399437) (lf 3260687) (lf 85768618278940)))) (node (node (node (node (lf 1335431) (lf 918820092602056732) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 6272613635771236352008) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6376005711) (lf 3227941)) (node (node (lf 112711552835717) (lf 864785692898099244) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 936825695286984716) (lf 12819226795) (lf 12819226795)) (lf 14832853149) (lf 3375461)) (node (node (lf 1252030385236402182) (lf 981884781036519478) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 855787295844221082) (lf 855785095008075808) (lf 855787295844221082) (lf 855787295844221082)) (lf 1941613) (lf 119856096297000)) (node (node (lf 4228112407) (lf 119853479100506) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1071964475802632260) (lf 14161633475) (lf 14161633475)) (lf 2023607) (lf 126452897726536))) (node (node (node (lf 4630618117) (lf 94564442800168) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 8191102041038283653128) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1712209) (lf 3522861)) (node (node (lf 1695879) (lf 100062269456436) (lf 1695879) (lf 1695879)) (node (lf 105564995961004) (lf 882786897804951572) (lf 105564995961004) (lf 105564995961004)) (lf 15504007363) (lf 3375481)) (node (node (lf 12416360585) (lf 102262635135034) (lf 12416360585) (lf 12416360585)) (node (lf 4228341815) (lf 7674593222366639472676) (lf 4228341815) (lf 4228341815)) (lf 16040911023) (lf 94563637493771)) (node (node (lf 10625612834976808796176) (lf 1103478675124649996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027628456416746422278) (lf 999913473465630800) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 210014640652382) (lf 119853479051275))) (node (node (node (lf 581639) (lf 105558753935400) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 891787499989942280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 5704933395) (lf 3522875)) (node (node (lf 9731940489) (lf 6711476276) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 101165136936982) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 127008828350631) (lf 3359103)) (node (node (lf 120407060603027) (lf 981890279936835648) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 6494019617145101828134) (lf 1581121) (lf 1581121)) (lf 1657384043480219696) (lf 9060483124)) (node (node (lf 11476967587) (lf 134701315325990) (lf 11476967587) (lf 11476967587)) (lf 99739700883462732043010058) (lf 3211529) (lf 864776894657396764))) (node (node (node (lf 614411) (lf 119854821228584) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 6272613637970259607564) (lf 1433647) (lf 1433647)) (lf 2023575) (lf 3457357)) (node (node (lf 10403111059) (lf 126450683117620) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 7305703371390492999706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500738601) (lf 85770967253020)) (node (node (lf 1279038238836817932) (lf 112156897607756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695665) (lf 7674737340853250474026) (lf 141300197695665) (lf 141300197695665)) (lf 1859763) (lf 981886982677020730)) (node (node (lf 88255274378863047984037892) (lf 134704133898320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12249124497688531386380) (lf 3211543) (lf 819740900531290140))))) (node (node (node (node (node (lf 286725) (lf 837755299040804892) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7305541231908302716936) (lf 1368103) (lf 1368103)) (lf 114912724033677) (lf 3244315)) (node (node (lf 1155085) (lf 126451891093544) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 828752500785184780) (lf 3154468903) (lf 3154468903)) (lf 1558297154224209946) (lf 3539285)) (node (node (lf 46732801122323) (lf 837769592960401462) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417590) (lf 7305793443383040573466) (lf 12886417590) (lf 12886417590)) (lf 66527500509225) (lf 85768618082315)) (node (node (lf 8117414157133615939732) (lf 112158239883340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595480224) (lf 7674737344151785357360) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 958549) (lf 102263910498362))) (node (node (node (lf 1335443) (lf 85769960718364) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 6272631650169745866760) (lf 57727112241189) (lf 57727112241189)) (lf 6375989319) (lf 3309863)) (node (node (lf 81605370723245044590002182) (lf 918828888695078956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 828747003763834900) (lf 1450033) (lf 1450033)) (lf 14967070927) (lf 3359079)) (node (node (lf 1302679) (lf 864793388674187322) (lf 1302679) (lf 1302679)) (node (lf 12685107357) (lf 7674728328156437577760) (lf 12685107357) (lf 12685107357)) (lf 7315693613) (lf 126450682626059)) (node (node (lf 14966595743) (lf 8053882976) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 122058139566174) (lf 46734412161093) (lf 46734412161093)) (lf 2105589) (lf 981896878281670732))) (node (node (node (lf 10000375941) (lf 105557411659816) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 828759097586614280) (lf 12550791339) (lf 12550791339)) (lf 6510223437) (lf 3424565)) (node (node (lf 1187857) (lf 102261024309300) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 7305604289999667413014) (lf 3691421747) (lf 3691421747)) (lf 59930162274341) (lf 3506553)) (node (node (lf 1515681) (lf 1035930175722520634) (lf 1515681) (lf 1515681)) (node (lf 106115691405487) (lf 7010528450110397169700) (lf 106115691405487) (lf 106115691405487)) (lf 7449944145) (lf 94564711235595)) (node (node (lf 10805813393) (lf 134700510019610) (lf 10805813393) (lf 10805813393)) (lf 44535120453701) (lf 3162371) (lf 6711672843))) (node (node (node (lf 1122313) (lf 6711476264) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 6272559594774731063308) (lf 97318390292621) (lf 97318390292621)) (lf 14698569875) (lf 3506497)) (node (node (lf 11879456905) (lf 119852807913524) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 8781587010278994346006) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 8043492070650799079562) (lf 112158239719496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 101166210678822) (lf 106115691421881) (lf 106115691421881)) (lf 811059) (lf 837769595577647158)) (node (node (lf 15235080355) (lf 134701986414640) (lf 15235080355) (lf 15235080355)) (lf 13758980291) (lf 3195149) (lf 774704904257503260)))) (node (node (node (node (lf 1106053) (lf 8043645193033766928412) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 666607518621007880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854109071898132676) (lf 3440925)) (node (node (lf 81000834017446539126980612) (lf 94564442865708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 828759097855049740) (lf 7449468967) (lf 7449468967)) (lf 120410684874907) (lf 3490139)) (node (node (lf 10537312403) (lf 100061195862070) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629402) (lf 6272631663363885400096) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16040878251) (lf 94567328481320)) (node (node (lf 1302559) (lf 119853479051348) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 882809992917844030) (lf 5033746499) (lf 5033746499)) (lf 8121147495) (lf 1035933476472012864))) (node (node (node (lf 1089541) (lf 85768618639388) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 8191093033839028895752) (lf 26940786647049) (lf 26940786647049)) (lf 14966989007) (lf 3244331)) (node (node (lf 1433745) (lf 981879283478380588) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 7674584206371291693076) (lf 4362477613) (lf 4362477613)) (lf 193520556818512) (lf 3441009)) (node (node (lf 12416376981) (lf 918836583665827898) (lf 12416376981) (lf 12416376981)) (node (lf 864795044787617948) (lf 8781541979780278698016) (lf 864795044787617948) (lf 864795044787617948)) (lf 15906480301) (lf 94567328546860)) (node (node (lf 12819095703) (lf 1103478674856214536) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 7674737351848366751806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2007261) (lf 112158239719435))) (node (node (node (lf 13221666949) (lf 8053489704) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 891813890416492552) (lf 26941055131685) (lf 26941055131685)) (lf 114912791199888) (lf 3359031)) (node (node (lf 5435957261) (lf 105558753935412) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 6272631657866327261206) (lf 3959873587) (lf 3959873587)) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 50031738724379) (lf 918839883542921280) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 792723701350400036) (lf 105015911309487) (lf 105015911309487)) (lf 7315726385) (lf 100064886702132)) (node (node (lf 864779649745649808) (lf 1103478676735262756) (lf 864779649745649808) (lf 864779649745649808)) (lf 44535120453641) (lf 3260675) (lf 126450683117579))) (node (node (node (lf 9740205152083120300038) (lf 112156629106728) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 6051225687487578062860) (lf 130304007577741) (lf 130304007577741)) (lf 1531287650685190164) (lf 3211591)) (node (node (lf 14027202705) (lf 119853210615860) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 7010483408616565243930) (lf 105015777091751) (lf 105015777091751)) (lf 8121032807) (lf 9060483083)) (node (node (lf 1286173) (lf 119853479051336) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 936839988938145830) (lf 106115691389089) (lf 106115691389089)) (lf 2007267) (lf 100062269456395)) (node (node (lf 55528088969251) (lf 134702925938750) (lf 55528088969251) (lf 55528088969251)) (lf 8043708269824413548682) (lf 3162383) (lf 864776894657495068)))) (node (node (node (node (lf 1597573) (lf 85768350007324) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 7305604282303086018568) (lf 127005875364007) (lf 127005875364007)) (lf 1695823) (lf 3211553)) (node (node (lf 112711552868493) (lf 819749698234925100) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 101164465848332) (lf 12819243183) (lf 12819243183)) (lf 990912328639266970) (lf 3440993)) (node (node (lf 10256632915856606773254) (lf 100062001266742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 747685506053357600) (lf 105015911211163) (lf 105015911211163)) (lf 130857723052202) (lf 9060286504)) (node (node (lf 6375612447) (lf 8053850196) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 936856486981271620) (lf 15235326147) (lf 15235326147)) (lf 7986798647) (lf 119855827861576))) (node (node (node (lf 4630585349) (lf 819749693805658152) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 828753600028393480) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 16040714443) (lf 3440941)) (node (node (lf 1695883) (lf 94566053871660) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 101165002719252) (lf 106114751783085) (lf 106114751783085)) (lf 1859683) (lf 3391859)) (node (node (lf 1237129) (lf 918836586618650682) (lf 1237129) (lf 1237129)) (node (lf 4362592315) (lf 6494001601647080685604) (lf 4362592315) (lf 4362592315)) (lf 7449927759) (lf 94567060275244)) (node (node (lf 53330676293663) (lf 1103496267042521096) (lf 53330676293663) (lf 53330676293663)) (node (lf 13222035588) (lf 936856481612562500) (lf 13222035588) (lf 13222035588)) (lf 1810621) (lf 6711574539))) (node (node (node (lf 73735) (lf 102261024309288) (lf 73735) (lf 73735)) (node (lf 59926672416805) (lf 7674728314962298044424) (lf 59926672416805) (lf 59926672416805)) (lf 1728595) (lf 3359035)) (node (node (lf 3288604689) (lf 105561169854516) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 792716004769005590) (lf 12550824099) (lf 12550824099)) (lf 61029808136231) (lf 3473789)) (node (node (lf 102815008792731) (lf 105559827841088) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 891802893152731172) (lf 864796144299262110) (lf 864796144299262110)) (lf 1657385143260479536) (lf 112159514787892)) (node (node (lf 2886000675) (lf 1103478676869480486) (lf 2886000675) (lf 2886000675)) (lf 57729259970569) (lf 3547567) (lf 126453166309478))) (node (node (node (lf 106507) (lf 6711574568) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 828747003226963980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1826967) (lf 3195211)) (node (node (lf 1812127763) (lf 6711672884) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 6493992588950267789338) (lf 105015642841255) (lf 105015642841255)) (lf 7047258185) (lf 85771235524636)) (node (node (lf 18143888187405) (lf 126450683117640) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 792726999885283370) (lf 141300197744801) (lf 141300197744801)) (lf 2023635) (lf 102263641669690)) (node (node (lf 55528894308389) (lf 1103496271203270726) (lf 55528894308389) (lf 55528894308389)) (lf 59928551710733) (lf 3293455) (lf 85769960456220)))) (node (node (node (node (lf 1597575) (lf 918820093944234012) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 7305631303900850290696) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7449747535) (lf 3162407)) (node (node (lf 112711552966797) (lf 864785693166534700) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 5682272796012252938260) (lf 16040452267) (lf 16040452267)) (lf 14832738461) (lf 3391845)) (node (node (lf 10256632915856606773254) (lf 100062269800502) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844155546) (lf 891813892027105312) (lf 855787295844155546) (lf 855787295844155546)) (lf 893029) (lf 9060483112)) (node (node (lf 6375596055) (lf 119854821277786) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 936857586492899398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1693419988264583272) (lf 9060679752))) (node (node (node (lf 9463472261) (lf 94564711235624) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 747672311913824264) (lf 11745468587) (lf 11745468587)) (lf 53331750412361) (lf 3178801)) (node (node (lf 1433759) (lf 100063611633716) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 7674737328758622568468) (lf 97318457409680) (lf 97318457409680)) (lf 15504007331) (lf 3408249)) (node (node (lf 1220745) (lf 981886980059775034) (lf 1220745) (lf 1220745)) (node (lf 4228309039) (lf 8191102056431446442020) (lf 4228309039) (lf 4228309039)) (lf 131407076245678) (lf 94567328809004)) (node (node (lf 10625756950164884652048) (lf 134699570495500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 13893165251) (lf 210014640652350) (lf 119856096378970))) (node (node (node (lf 1122439) (lf 105559827677224) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292748) (lf 936823496263729160) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1794259) (lf 3309887)) (node (node (lf 10805715085) (lf 8053653556) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703188) (lf 882787997316579350) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 131407143297191) (lf 3383707)) (node (node (lf 120409073885339) (lf 105559827939392) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 828759099599880230) (lf 35738356162593) (lf 35738356162593)) (lf 974947) (lf 6711312391)) (node (node (lf 12013838499) (lf 1103478677137915946) (lf 12013838499) (lf 12013838499)) (lf 12175202411205714526218) (lf 3227913) (lf 85768349745180))) (node (node (node (lf 1155211) (lf 6711672872) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 7010483400919983849484) (lf 3288719403) (lf 3288719403)) (lf 1108007568218308758) (lf 3490125)) (node (node (lf 12013756563) (lf 8053882932) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 855785094605422618) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731139051561) (lf 918820090991050763)) (node (node (lf 1279039888305586188) (lf 112158239785036) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197630113) (lf 101166881767472) (lf 141300197630113) (lf 141300197630113)) (lf 1728691) (lf 102261292744711)) (node (node (lf 94569074278532) (lf 1103512764549021776) (lf 94569074278532) (lf 94569074278532)) (lf 12249124496039062568972) (lf 3227927) (lf 819740900799725596))))) (node (node (node (node (node (lf 548869) (lf 837755299309240348) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 7231790284410349322248) (lf 30239321546787) (lf 30239321546787)) (lf 121510062301325) (lf 3277083)) (node (node (lf 42334217805837) (lf 819749693805723692) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 7010501415318493364236) (lf 4228243499) (lf 4228243499)) (lf 1558295504352788506) (lf 3359067)) (node (node (lf 46732801187861) (lf 837769594302578742) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7453376403172240179226) (lf 1531963) (lf 1531963)) (lf 16040960227) (lf 85769960259591)) (node (node (lf 8117414157133615939724) (lf 1035940071327170636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933327044768) (lf 891809490222497840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 958517) (lf 105562176553024))) (node (node (node (lf 1597587) (lf 981870487116922908) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 6493992579054663139336) (lf 26940786663433) (lf 26940786663433)) (lf 7449862223) (lf 3457321)) (node (node (lf 1187979) (lf 918828890037256236) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 7010456383720266088468) (lf 4362477615) (lf 4362477615)) (lf 14967070879) (lf 3457383)) (node (node (lf 1499287) (lf 864793389479493690) (lf 1499287) (lf 1499287)) (node (lf 12953559213) (lf 7453376406470775062560) (lf 12953559213) (lf 12953559213)) (lf 7315497005) (lf 8053391371)) (node (node (lf 10671579287) (lf 126451891093604) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 130854232637544) (lf 55530505183301) (lf 55530505183301)) (lf 2105565) (lf 112159246549068))) (node (node (node (lf 11074117765) (lf 119852807651368) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 7305703361494888349704) (lf 12550758563) (lf 12550758563)) (lf 6510223433) (lf 3473717)) (node (node (lf 1140957193) (lf 102261292744756) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 7305631311597431685142) (lf 3959857203) (lf 3959857203)) (lf 107598678076773038304280644) (lf 3539321)) (node (node (lf 1515657) (lf 102262635266106) (lf 1515657) (lf 1515657)) (node (lf 106115691405471) (lf 828759099465662500) (lf 106115691405471) (lf 106115691405471)) (lf 7449944113) (lf 94567328940076)) (node (node (lf 12953329821) (lf 1103490771094913056) (lf 12953329821) (lf 12953329821)) (lf 57729259987013) (lf 3195139) (lf 9060679776))) (node (node (node (lf 9740061023700435124228) (lf 8053653544) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 7010429357724455305228) (lf 95119232770189) (lf 95119232770189)) (lf 1531287650685304900) (lf 3522881)) (node (node (lf 14026940553) (lf 6443139124) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 6125039693076896153626) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7047274597) (lf 3539327)) (node (node (lf 8043618172539944263818) (lf 6443139144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421873) (lf 7305793449980110340134) (lf 106115691421873) (lf 106115691421873)) (lf 679987) (lf 100064618414134)) (node (node (lf 8338730055520019054755) (lf 134702926594110) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14698520779) (lf 3244301) (lf 774704904525938716)))) (node (node (node (node (lf 1138821) (lf 864776896805077020) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 6272568599774962565128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707854109071898132620) (lf 3490077)) (node (node (lf 95117487743109) (lf 94564711301164) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600047) (lf 7010555458514021908492) (lf 7449600047) (lf 7449600047)) (lf 999920078253867210) (lf 3539291)) (node (node (lf 10537312389) (lf 100062269603894) (lf 10537312389) (lf 10537312389)) (node (lf 1414162721943142426) (lf 7305649331493499338784) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040681643) (lf 3489988619)) (node (node (lf 2214846491) (lf 119854821228628) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 936853188446388286) (lf 13356277955) (lf 13356277955)) (lf 8121147447) (lf 105561169854475))) (node (node (node (lf 872488965) (lf 1035913683048071196) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 738665112659066888) (lf 57727649128485) (lf 57727649128485)) (lf 16040730831) (lf 3260715)) (node (node (lf 1695889) (lf 94564711661612) (lf 1695889) (lf 1695889)) (node (lf 4362477609) (lf 7674593213570546450452) (lf 4362477609) (lf 4362477609)) (lf 193520556818464) (lf 3457393)) (node (node (lf 1237141) (lf 102261292859450) (lf 1237141) (lf 1237141)) (node (lf 1564735) (lf 936836690403262496) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 819749699509993516)) (node (node (lf 14966841503) (lf 134702523547656) (lf 14966841503) (lf 14966841503)) (node (lf 13691822274) (lf 7674737355146901635140) (lf 13691822274) (lf 13691822274)) (lf 2007229) (lf 112159515148364))) (node (node (node (lf 13221798021) (lf 100062269456424) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 936849886690279432) (lf 26941055131661) (lf 26941055131661)) (lf 114912791199888) (lf 3408183)) (node (node (lf 2214731785) (lf 981890277923356724) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 828752501456273430) (lf 12550856883) (lf 12550856883)) (lf 107598678076773038304034852) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 918839883811356736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 855785095276511268) (lf 105015911309471) (lf 105015911309471)) (lf 7315529777) (lf 102263909990452)) (node (node (lf 1335331) (lf 134702523777060) (lf 1335331) (lf 1335331)) (lf 57729259986953) (lf 3318163) (lf 8053882891))) (node (node (node (lf 9731907717) (lf 112156897542184) (lf 9731907717) (lf 9731907717)) (node (lf 6936768500368374268044) (lf 6125012663782550487052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728711) (lf 3227975)) (node (node (lf 1543675923) (lf 119853479051316) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 7305631313796454940698) (lf 105015777091735) (lf 105015777091735)) (lf 7047274537) (lf 85771235426332)) (node (node (lf 18143888236565) (lf 119854821228616) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 999890383721447462) (lf 141300197744825) (lf 141300197744825)) (lf 2007251) (lf 100064887078966)) (node (node (lf 55528894275619) (lf 1103490773510832196) (lf 55528894275619) (lf 55528894275619)) (lf 1679437) (lf 3211535) (lf 981870486713958428)))) (node (node (node (node (lf 1138823) (lf 85768618442780) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 6051252706886319079432) (lf 819750800901554310) (lf 819750800901554310)) (lf 5436465227) (lf 3244321)) (node (node (lf 95118293049477) (lf 837764095402262572) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 7674737324360576057356) (lf 16040468655) (lf 16040468655)) (lf 999919527894007962) (lf 3490145)) (node (node (lf 1252017190627065862) (lf 100062269702198) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 102816351084699) (lf 7305676353091263610912) (lf 102816351084699) (lf 102816351084699)) (lf 129757540335786) (lf 112159246352424)) (node (node (lf 2080595991) (lf 126450683117652) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 999906881764573252) (lf 13624729795) (lf 13624729795)) (lf 2023655) (lf 9060515912))) (node (node (node (lf 1409392645) (lf 864785690750451752) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7305658325498614562824) (lf 1400875) (lf 1400875)) (lf 16040714439) (lf 3457325)) (node (node (lf 1302663) (lf 100060390408244) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 7305793440084505690132) (lf 106114751766673) (lf 106114751766673)) (lf 6913040483) (lf 3424627)) (node (node (lf 1515671) (lf 102261024522298) (lf 1515671) (lf 1515671)) (node (lf 4362592311) (lf 828753601907441700) (lf 4362592311) (lf 4362592311)) (lf 7449927727) (lf 918828887084204043)) (node (node (lf 53330676293661) (lf 134699302060040) (lf 53330676293661) (lf 53330676293661)) (node (lf 112163408068740) (lf 999906876395864132) (lf 112163408068740) (lf 112163408068740)) (lf 1153055660864929980) (lf 8053751819))) (node (node (node (lf 188423) (lf 102261292744744) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 882780300735184904) (lf 59926403915789) (lf 59926403915789)) (lf 6107603027) (lf 3391803)) (node (node (lf 5436088337) (lf 112155286896692) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 882806692101259286) (lf 12550824083) (lf 12550824083)) (lf 108203214782563847118798918) (lf 3506557)) (node (node (lf 120407194837147) (lf 105561170018368) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 936838889426518052) (lf 864796144030826654) (lf 864796144030826654)) (lf 1657385143260282928) (lf 9328820276)) (node (node (lf 3422871587) (lf 1103489671985922086) (lf 3422871587) (lf 3422871587)) (lf 57729796874249) (lf 3383707) (lf 774704900767809564))) (node (node (node (lf 221195) (lf 8053751848) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 7010456379322219577356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2023623) (lf 3375437)) (node (node (lf 10403094675) (lf 126450683084852) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 7305658335394219212826) (lf 135802505322647) (lf 135802505322647)) (lf 7047258153) (lf 819740903416971292)) (node (node (lf 1279039888305635348) (lf 8053882952) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557171377) (lf 101166479114282) (lf 106115557171377) (lf 106115557171377)) (lf 2023603) (lf 918836583665713163)) (node (node (lf 55528894341157) (lf 134703462809670) (lf 55528894341157) (lf 55528894341157)) (lf 44535388872717) (lf 3195157) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204363) (lf 981870486714220572) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 720650714149552136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5302214727) (lf 3211559)) (node (node (lf 6346382602072256233604) (lf 864785694508711980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 5903633724897170210836) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 3424613)) (node (node (lf 12282159251) (lf 100063611977782) (lf 12282159251) (lf 12282159251)) (node (lf 846779546229620890) (lf 101165808025632) (lf 846779546229620890) (lf 846779546229620890)) (lf 893005) (lf 9060515880)) (node (node (lf 6375858207) (lf 1035947767908565082) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 108864000032838) (lf 1613893) (lf 1613893)) (lf 1693419988264583272) (lf 112159246417996))) (node (node (node (lf 10000343173) (lf 1035922479140667432) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 6494019600652427411464) (lf 11611234467) (lf 11611234467)) (lf 5436465225) (lf 3244337)) (node (node (lf 1695903) (lf 864793387331960884) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 936830093333495828) (lf 105564995960976) (lf 105564995960976)) (lf 1859779) (lf 3424633)) (node (node (lf 1515669) (lf 981886981401952314) (lf 1515669) (lf 1515669)) (node (lf 4228309023) (lf 747687705076613156) (lf 4228309023) (lf 4228309023)) (lf 7449976937) (lf 981879282806915083)) (node (node (lf 10805829789) (lf 134700107366420) (lf 10805829789) (lf 10805829789)) (lf 15503777987) (lf 210014640521278) (lf 119854821228555))) (node (node (node (lf 1237127) (lf 105561169854504) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 8781587002582412951560) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1728707) (lf 3375425)) (node (node (lf 11879456909) (lf 112156629106740) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 7674737329858134196246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1108016365720846534) (lf 3408255)) (node (node (lf 120409073901723) (lf 105561170116672) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 7305703377987562766374) (lf 175926223028272) (lf 175926223028272)) (lf 974931) (lf 6711312395)) (node (node (lf 15235063971) (lf 134701583761450) (lf 15235063971) (lf 15235063971)) (lf 113813212455107) (lf 3260681) (lf 85768618180636))) (node (node (node (lf 1269899) (lf 8053850152) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 7305631306099873546252) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3391829)) (node (node (lf 14161240211) (lf 126451891093556) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 891813891624452122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121032777) (lf 918820095219302428)) (node (node (lf 103914654638235) (lf 981896875395989580) (lf 103914654638235) (lf 103914654638235)) (node (lf 7121298999747529801888) (lf 7305766433879904206896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1108019663920054450) (lf 102261292744715)) (node (node (lf 11544076450) (lf 134705073422430) (lf 11544076450) (lf 11544076450)) (lf 12249124497688531337228) (lf 3277079) (lf 819740902141902876))))) (node (node (node (node (node (lf 286739) (lf 837755300651417628) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 7305577260705321746440) (lf 56628540153895) (lf 56628540153895)) (lf 121509793800333) (lf 3375389)) (node (node (lf 80999653353768227677749252) (lf 864785690750517292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 828755799320117260) (lf 7449468971) (lf 7449468971)) (lf 121510733373595) (lf 3391835)) (node (node (lf 46732801122309) (lf 864791190724673590) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 7674737332057157451802) (lf 34638576050203) (lf 34638576050203)) (lf 15906463915) (lf 85769960259595)) (node (node (lf 8117414155484147122316) (lf 112158239916108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602263833815416992) (lf 936845486496284720) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023543) (lf 105559827677191))) (node (node (node (lf 1597603) (lf 981870487385358364) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 828752500516749320) (lf 57727649128487) (lf 57727649128487)) (lf 14027448523) (lf 3162411)) (node (node (lf 1187975) (lf 94564711563308) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 6272613642368306118676) (lf 35737416605737) (lf 35737416605737)) (lf 122610177917086) (lf 3285391)) (node (node (lf 12282224791) (lf 864793389747929146) (lf 12282224791) (lf 12282224791)) (node (lf 12953559197) (lf 7674737335355692335136) (lf 12953559197) (lf 12953559197)) (lf 1941709) (lf 9329115176)) (node (node (lf 12819095707) (lf 1103472077786349576) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 7305793463174249873470) (lf 55531042054213) (lf 55531042054213)) (lf 2105533) (lf 112156897542155))) (node (node (node (lf 13221601413) (lf 6442876968) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 792708308187611144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027440332) (lf 3506485)) (node (node (lf 2214731789) (lf 102262634922036) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 720658410730946582) (lf 3557187619) (lf 3557187619)) (lf 107598678076773038304280612) (lf 3187075)) (node (node (lf 828750302433935496) (lf 105559827742784) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691372719) (lf 7010555471708161441828) (lf 106115691372719) (lf 106115691372719)) (lf 7449747505) (lf 94566053412875)) (node (node (lf 106113677893777) (lf 134700912672800) (lf 106113677893777) (lf 106113677893777)) (lf 40136939708425) (lf 3227907) (lf 8053850123))) (node (node (node (lf 9740205138888510980100) (lf 112155823800360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 5682272791614206427148) (lf 103915460059277) (lf 103915460059277)) (lf 1531287650685304852) (lf 3547567)) (node (node (lf 11879587985) (lf 6711574580) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 6272613645666841002010) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66527500755045) (lf 9060286475)) (node (node (lf 8043618171440365453450) (lf 6711574600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421857) (lf 7674737338654227218470) (lf 106115691421857) (lf 106115691421857)) (lf 13651122103079349665842) (lf 100064886849590)) (node (node (lf 1351717) (lf 134704134553680) (lf 1351717) (lf 1351717)) (lf 14698537163) (lf 3260685) (lf 774704905868115996)))) (node (node (node (node (lf 1204357) (lf 864776897073512476) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 7305586267904576503816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8707854107422429315212) (lf 3522845)) (node (node (lf 95118293082253) (lf 94566053478444) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 792710507210866700) (lf 11879702699) (lf 11879702699)) (lf 999920078253867162) (lf 3318163)) (node (node (lf 85771907383428) (lf 100063611781174) (lf 85771907383428) (lf 85771907383428)) (node (lf 11584834533905444192282) (lf 738678306798600224) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 130857723248842) (lf 100064886702120)) (node (node (lf 2214846487) (lf 6711672916) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 104465953521726) (lf 13624713411) (lf 13624713411)) (lf 974951) (lf 112159246352456))) (node (node (node (lf 1409359877) (lf 85769960816668) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 6272640657369000624136) (lf 57727112224777) (lf 57727112224777)) (lf 13893198023) (lf 3309867)) (node (node (lf 1302667) (lf 94566053838892) (lf 1302667) (lf 1302667)) (node (lf 4362477585) (lf 792714905257377812) (lf 4362477585) (lf 4362477585)) (lf 1585320401457250336) (lf 3482023)) (node (node (lf 12416458903) (lf 102262635036730) (lf 12416458903) (lf 12416458903)) (node (lf 35738356244535) (lf 8781587015776552484896) (lf 35738356244535) (lf 35738356244535)) (lf 909415) (lf 837764092583575563)) (node (node (lf 8191210140627843104918) (lf 1103489669972656136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112163408068740) (lf 8191246189211708604484) (lf 112163408068740) (lf 112163408068740)) (lf 1941725) (lf 6443139083))) (node (node (node (lf 7231862348606289805445) (lf 100063611633704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 101164197412872) (lf 24741897609229) (lf 24741897609229)) (lf 14027440272) (lf 3424567)) (node (node (lf 3288473609) (lf 105559559241780) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 738672809240461334) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 918839885153534016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327662) (lf 101166076461092) (lf 864796144299327662) (lf 864796144299327662)) (lf 7047094321) (lf 9060286516)) (node (node (lf 2617548835) (lf 1103496268921569316) (lf 2617548835) (lf 2617548835)) (lf 57729796874309) (lf 3449251) (lf 9329115236))) (node (node (node (lf 79174032212100) (lf 112158239719464) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 6272586616372495335436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728663) (lf 3260743)) (node (node (lf 1812111379) (lf 1035947767908483124) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 6125057707475405668378) (lf 135802505339063) (lf 135802505339063)) (lf 66527500754985) (lf 774704900767711243)) (node (node (lf 18143888236557) (lf 6711672904) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 828759099868315690) (lf 106115691323553) (lf 106115691323553)) (lf 2007219) (lf 100063611633675)) (node (node (lf 29140078370853) (lf 1103496271069052996) (lf 29140078370853) (lf 29140078370853)) (lf 59928820162635) (lf 3244303) (lf 85768349843484)))) (node (node (node (node (lf 1204359) (lf 85769960620060) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 6125039683181291503624) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5436465223) (lf 3277089)) (node (node (lf 112710479093893) (lf 837764096744439852) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 891789699013197836) (lf 11745452199) (lf 11745452199)) (lf 14832853197) (lf 3514795)) (node (node (lf 1252030384766599174) (lf 100063611879478) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 855787295844221098) (lf 7305703374689027883040) (lf 855787295844221098) (lf 855787295844221098)) (lf 130857051963562) (lf 5637472267)) (node (node (lf 4228112411) (lf 8053882964) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 107764488405060) (lf 15235342531) (lf 15235342531)) (lf 16577781943) (lf 9328951368))) (node (node (node (lf 2483134469) (lf 94563637493800) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 7674593206973476683784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16040845519) (lf 3506477)) (node (node (lf 1433735) (lf 100062001020980) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 7674728321559367811092) (lf 864788446912544912) (lf 864788446912544912)) (lf 1892579) (lf 3252619)) (node (node (lf 1319061) (lf 102261292957754) (lf 1319061) (lf 1319061)) (node (lf 4362592287) (lf 7305658340891777351716) (lf 4362592287) (lf 4362592287)) (lf 16040911055) (lf 918828891312324652)) (node (node (lf 53330676293649) (lf 1103473177566429196) (lf 53330676293649) (lf 53330676293649)) (node (lf 13691822212) (lf 936857581124190278) (lf 13691822212) (lf 13691822212)) (lf 7449862207) (lf 9329115220))) (node (node (node (lf 319495) (lf 102262634922024) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 7674737322161552801800) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 5704933443) (lf 3440955)) (node (node (lf 5436219409) (lf 6443040820) (lf 5436219409) (lf 5436219409)) (node (lf 837769598262853778) (lf 891813891356016662) (lf 837769598262853778) (lf 837769598262853778)) (lf 108203214782563847118798886) (lf 3539325)) (node (node (lf 102814874558611) (lf 981890278594658368) (lf 102814874558611) (lf 102814874558611)) (node (lf 860289795624386718) (lf 999889284209819684) (lf 860289795624386718) (lf 860289795624386718)) (lf 1657385142991847472) (lf 119856096297012)) (node (node (lf 11208532131) (lf 1103496269055787046) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 3178761) (lf 85765396955164))) (node (node (node (lf 352267) (lf 119853479051304) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 7305604284502109274124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1630359) (lf 3391821)) (node (node (lf 14161191059) (lf 8053850164) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 6494019610548032061466) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500738633) (lf 837755301926486044)) (node (node (lf 1279039888305635340) (lf 126451891093576) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 7453376411968333201450) (lf 106115288670369) (lf 106115288670369)) (lf 1859795) (lf 102263910203450)) (node (node (lf 55528894275589) (lf 134703731245130) (lf 55528894275589) (lf 55528894275589)) (lf 12249124497688531386436) (lf 3162391) (lf 819740898920677404)))) (node (node (node (node (lf 1335435) (lf 85768350105628) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 8781370829800298774536) (lf 26940786663461) (lf 26940786663461)) (lf 6375989323) (lf 3227943)) (node (node (lf 7526974222789667537028) (lf 94564711465004) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 6125012668180596998164) (lf 16040452263) (lf 16040452263)) (lf 6510338139) (lf 3457381)) (node (node (lf 1237139) (lf 1035927976699265078) (lf 1237139) (lf 1237139)) (node (lf 12953559227) (lf 7305766425083811184672) (lf 12953559227) (lf 12953559227)) (lf 892973) (lf 6711214091)) (node (node (lf 10805829787) (lf 119854821310554) (lf 10805829787) (lf 10805829787)) (node (lf 42336097181763) (lf 111063023288394) (lf 42336097181763) (lf 42336097181763)) (lf 206716307161204) (lf 112159514853452))) (node (node (node (lf 11074084997) (lf 94566053412904) (lf 11074084997) (lf 11074084997)) (node (lf 12550774955) (lf 7010528434717234380808) (lf 12550774955) (lf 12550774955)) (lf 53331750395977) (lf 3375413)) (node (node (lf 1695919) (lf 102260219002932) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 5903651740395191353366) (lf 105564995944592) (lf 105564995944592)) (lf 1859747) (lf 3449251)) (node (node (lf 12416458889) (lf 102261293056058) (lf 12416458889) (lf 12416458889)) (node (lf 96111964126363120197550110) (lf 6494019616045590200356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7449976913) (lf 981879286095626284)) (node (node (lf 106113677910173) (lf 134700241584150) (lf 106113677910173) (lf 106113677910173)) (lf 15503843527) (lf 210014103650366) (lf 119856096542810))) (node (node (node (lf 1368199) (lf 112155286896680) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 999873891047030792) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1728659) (lf 3408193)) (node (node (lf 14026940557) (lf 112156897542196) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 891795196571336726) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1108016365720846502) (lf 3441023)) (node (node (lf 120409073868947) (lf 105561170149440) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 792724800862027814) (lf 175926223028256) (lf 175926223028256)) (lf 974899) (lf 8053489675)) (node (node (lf 11476983971) (lf 1103489672657010736) (lf 11476983971) (lf 11476983971)) (lf 13893214411) (lf 3293449) (lf 85769960357916))) (node (node (node (lf 1400971) (lf 126450683117608) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 6272631652368769122316) (lf 4228259887) (lf 4228259887)) (lf 1558297154224275530) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 837769591081353270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 936849887898239002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8121032745) (lf 981870486713761799)) (node (node (lf 6936696433977169445004) (lf 981896875664425036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545776) (lf 7305793455477668479024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 991349) (lf 102263910334522)) (node (node (lf 11074289796) (lf 134706147213416) (lf 11074289796) (lf 11074289796)) (lf 114912724082829) (lf 3293463) (lf 7084387479601361141788))))))
set_option maxRecDepth 524288 in
private def p18775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1641dc420d80ae0832105c0570415045e02a81168233015408c411380aa044a1ecc07907b1022603980888d4f110c5de42dd8b0a0b7216dc58505b50b7e2c282de88d7160c23544698b0611a2233c58308cd0b662c282d888cb160c23244cd8b021332262c5810989131e2c084c68d3b1afc35a464f8d7e193a34bc6bf0d3919de36786cc8ce31b3c33b46318d9e18c2304c6cf0c11171e35b85c68c331adc30c45c98d8e17222e1c6c70b85199e36386708ccb199c33246598cce1962324c6670c9118e633386388c1f199c30746958d2e1a52345c6970d151a0634b86808cf71a5c33d460d8d2e1832352c6af0d4919e635786788d3f1abc34f46a38db61a8a30bc6a70c2d171636485c48b431b5c2d046d38daa1682366c6cd0b411b4636985a08b971b442d040098b9600222e3c5c7001117162e280088b87170c0044c3f81e6015461f4c6780be319a62dc58518b52fae0748bea87d702041f540a180f6028210ac05f0429087602f821c8433017c10c421780be085a10dc05f0435091e03f8246878301841e0409f80f6027a04ec07b013901be02d806e978b01f45e2416380fa058a0b0c07d02c1059e03e8166977f017c5df4c9f897a00a25ebc5c10b6918d635786348303033c5eb417f830216cc0bf468f8a5609ba32dc4a70c5b116c24946058c5a18121c2c68f0cb50df61c285a706f918063638600993b03b40894c9b84ea326606e82bc992301f40d48c90992f0a4415d4c9583ae07fa649c11d01fd17c602d803f00dd028e2f880a2992303ac21580c0989331240454387838a0e1a107c20f014519ce3648672991f01fc14780c0800b014c033800507711ace05680bf0575000617180008c7b00b40454623815a0af22fac5db0c55045602981148bd702a405d82ba8bbf0cbc0dc45c98bd6028a100c2010415159e36786b30acd001e029822100620192001c5db0c79000602980010d1e188c1048007000617d2000c0530bbe17fc000420f8b92083a646c0a901760af2645c249056d32262fd8602987b00240518c3d0b8918be347862e8cd31adc3344c8783b209ca624cc49014532160228265190707640fd45ed8bda028a640cc6906c131fe4078333100931f62ed85e4986f017c61b4c7b85260d4a11bc077046d31862bf8c6098f30ccc1ae4c778abe16f263ac6dd0cab1b3c32a4c7380a603340c781b9022617ec30a462d8d4e18b2638c0e7057931be317868f0bd1194e16283330ca531b624f8650989701ec06e8269189531ae0e2818298d31af43304c67852208522cec59d18cb168435d86cf0d9918963578624986f0a4461b4c6388a212b2630c5890b39317e36e86878d9e1a1a35ec6bf0d7919f6367867c98bb161416282da983f0b14185465386160d7460f865298b70b1416c4c5989ce2f5262bc2cb06720c2a62ac57f058a0c2c32986db0d721672628c585058a3142313c6c70c4d187e35b861e8bb71adc2ed4bd780ae08945eb4c5380aa0452628c2d918260c2a627c6db0ca52f5e01780648bc71b242f146b18ace16845eb86b0989b2f342de46d98afe2f3461445d58baa1b642de4c4b808a0272314c6c90c5117262e4861e988f015c6234c498bd61b1c2f045ef8bde028a336c6b70cd9311e0e9820a800301940008112988b311405145fb8d6e17ea622c5fb0b931adc2f7411b814617bc2e485fb023517de36385f69887019461cc0a31872175a620c6a70c0930fe0ca81128c371b1c30d4c3d8d9217b2308c611037530ee06981b9014630e4308416580fa0592310c0a30bde17242fd81148bfb17f435386208beb044c03285f70d8e175a2f9c6c90be917362e686228403188c05185cd0be507f60fe8011040118ee15880a30c7630e636385ea986f075c10a46ad8aa617462e886ac986b16242dd8bc90b3530b62dd8bcd8db21754365c6cb0b4105a603e816886a316245e6434f86a202ec1a74c07817a0d4a328c44509fa301a2e9c5d30ca1304e609865283c707840f1857c98170c9c24d8c0a8b3f15fc616859e9867049417d4c3181221042617c14b02e930b6196849d18571ae42ea86d9185316242de4c278d76190636786408b9f1af42e7866106b93096151835c982f16842578c170d99308e2ae85bc8b3f16242cf4c2197e600a260fc5d50cb930762c885bc8c971b6c3254c1b8956306633e8c178d9e1a4260ac6d918271b6c31f4bf585b6190e2d08bf50c8530462bf859e8d6b1ad42b3467f8d7e19fa342c6db0d09303e2e7864f05cd303635f86429817071c04881849813149c24b83e50815301e2cd8c058956114635e86bf0d25111e22380ad08a1300e2c8833505c930060ed81d906392f961ca8be497ff0c8418e4bfd8d4e17f25fdc0b3017200a25fcc581099a2fde2d0869d17eb1afc3684bf383b607742be4bf1886e03025f7c49f095d2fb644e832112512fae215844e97d302ec0e54be7852a14ea5f2c081085e0faa5f1c061071a0f025f0c5a106ba1b34367865e97bf126c19485b497bb126c2da4bdb88fe2f662d0868517af1b6c3654bd58afe16742638bd38d761a6e367869a84af095c5e8c5a10c6a1abc3694bcf81ee03f40c14bcd8b3a2f2e2dd8bc98d722f1e36d86d8978b03f40b14bc38afe16342cf4bc185960cbc1844bbf83be0a5c10e4bbd8a3a0fda2cdc57f0b352eee22084451305) (ReplayFast.packedGroup 6 0x16bc24d87b70b061c9c3a4827306ee05fc539810117ea1d82536c07b00fa1de43a48a65093612643db87ad0f7e160c5368abf020207140bf4abf88aa358a536c5251a3529ae23382db0d0719243414a6780f601fc03e8a6b15e209345794a65864e01ec03e81c503091de6193807b00fe01f4136827506ee16bc0c24727849211ce006801f03f504a63b880b1001a007c09482150e4e1d840ff807d0f9e07cc57782e3158104be53682e315362afc0b98a6682531c9c3b08c5103e61f3a088c0b1015e1de4088847306ae04bc384807b00fa299457d8129163104be097870895cb0af41364a9f893a3072097c12f02561d2a536c07b00fa2b9454f817314d911ce0888ae708e52bae36885d10aa12ba60ff82748d5b1ab43684ae786721dc2558c6d10d3e1312550c07b00fe01f45378ae702e62a82088c1110b5e2aa603f80b3016202046594a7b84e602c405282bc94eb003400f81fe94e7147428d87a894cb01ec03e8ab08e9701ec03e8a6514e904463bc847302221d2c5398a7b0de929ce239812d026a2aa40988a728e970b2c162874a955318b423981110ed20b2c53dc33905cf16341734a6594ca2aa40b88a7a954b303c36f4a7594ea2baa551c649154929ce0a5807b00fa2ba4539817315450b9e1738c111adf174c3624d6d8a461db26b5c2c517e9007600e800d021d35a624f84808c5b020403e862c9acf00b40338c7d0c79359625985148d9f163416582db0d9e0b9a6b1c46907521f3a239c4730dee1de603d807d025a04c40bf44738ec6020403e87830b1a11bc23984950eee1de422a8c110d7619f42338d61820a1d32659ccb30a251a7634e86de9abf0a8c2aa4d5d849202c405282ba9ab717443684d5988aa33ce67985ca9aaf346c232459d8afe1672552c6c50b3529d6552817314e929960b6816f14c92ac657d8a9102e22ac258cca9102de2c626aac29703be085a433c047014121864398867074a218212ac5850c8219dc12a82de8b87015c0e785c29aa7039c1bb82b69aa30a240ce85ee9a9f069c18981609a9b163c2dd4d4b81ce35260d080c09a8f039c0d180c09a8b0a3c15d4d43851e09840ec82468fa3146c3e847a588aa12023c7cd430f1e0e9c3d24d4387520e8c3ca4d4185562f8269fc5530ba21b0269ec6950da50a6603f8299018134ee29385109a730a7410a4d3785260d52310c0550c4117d62fa82369a6b093436bc1d3046d180e0ca86d70c060532699c04d0051348e25c85970af9311615a83250a56024c13942bf885e348a08cc18f188a046215cc2bf01560ae2698cc0d0cc134be19c8bc3179216f2696c49b01360622695cd29109613d447d4d2989fe13c442447d1896a131a391c7230fa1349e28d86ca9a4b160c3684d23872a0f02690c5290b690ede2c286d0875b0eb400983b69a3f1b442e885589a3b0b0c32482d89a371a0436947cb893e12b2391c7cb0d761c8a3e5c7cb1a33146c68bc57f0ced345633e869b098a15842324d138a3a172a688c51d19b5343e0928d0d8b3211ea685c59905f11c8e2c487230b353426161833505cd341e32b8c0d18b934162cc812505f1340e11f8bfe9a0312742474cff89e2166a67ec49707ca123267cc49919f133ee30686d299f3056c24745438a8616e2241c49f090533de22a8cf58d1233ce33f846699e316246084cef8d763042349c6910d2619f435e84670aba30421fcc4430a3a0fe2676c15b19d7116c2474ce998d20d7a12dc2ab04b5339e08281788e4713fc3914ce5847e1442671c13d03050c3636582c5189e0c32670c23f062d337e162830c99b701e40398cda99bb31946084cdb88860fe20bbc07500e606d40bb4cd98d7a3042187c2cb06720c3a66bc4550909108603c84210b91335603d80db0181302e24d8c0b064e030403d818499a7125c24946138372184c0434cd1809207fa667c03500aa031c66586af199b17dc2f04ccb82e6021a664c4b70a1d331e251845b091906960d280f902c13316295840e9987066417181129983032c01c83f5011532fe0b0816501fa123264fc4bf193d1b6e0b786da997b0a4c1b48cb8997710a41e04cb981d60af21bac3750b6932de29385148c2317dc3084cb586a60d5419182cd06392fc614982bc8c330d1406041f9835a2fc20e8c1d1047218640fc4cb38a7632c625b8514995f14a413a4cad83760224309c5e30c25327621b8c9c97e30a845f846db849e1b6a655c2c5061132a61fa8088994f00b4032400998a62ff40044ca5885211221b6c36d0b69328e62786ca822b04542eb4ca18b92184264ec2a10a7532266298c89029d31be00c81fa97c710d45f14c558a5209ba138c19501e6314a136c2710b6209b2624c51b0ced132e5fb84ca822b17dc08a438d871a0eca5dec52904e51b6e01b81d1010e31bc11c46d78bf6314a1c9c5a10cca0d7a1c8c393072215f236ac2a106a91b3e325863e8c33186431546cd979a16e2364c6d30d2a12aa363c67b0da51afe22a83a308c90bf62cc82fe85ef0bdc2ba82fc8d6f01cc624420180ae0802107c057041d1ad62c68c548d5f063c64e4115831e045231ec0730c7901a6029806880cb014c032406780a6019a035c05300d513262c084c889971604265414d80ea0532104c0570411022e039808a847301dc11c414f80ea053a043c073010d0f6e03c83da8773)) (q (ReplayFast.packedGroup 6 0x2c1d98763145e29ac05c80a700b629b452483c314f129b609e876294d728a41e580b9014e0184227813d14dd28be3b18a2900c2016c09e8a4b145e29aa51dc6bb0c8211ca503c2e317551d8e3b180610eae2aec5148a068ec729b451d8757079629fc3b18aaa94ff017c55682210e3529b602d801b00161d5c50483b3140d28ee02d844514da28ec3ab8a0894a70f145294a79889e293251dca6d0172029c2278a788f6f1edc51d4a7980b6111409e8a4c94ef12242534a6d94da04f422280b9014e29dc1e6844f157929de22280b9014e01842278aba94e730146304a6f97360f1c5c94a6d888a006c0058a6b078e1d5c1d98b9294d702e4053806114d3113c5cd417194d22bb40b88a7c94d305cc0b68a7694cf16242dc4a6587ca143a531c52b01361042530c333185128fe35d8a3d8c820b623d1c3230f4528065008790940f018450383cb07a22ad2503c06100b6281c1e18a04945f0f2c1e88b909453006c00583b29447190432f8a19855a0d82506c06100be016c51a8b3704562d72500c6f9020a1d3a3e9c52f0b711f261ac877e8f7f0cd460e835d0f77199437247b7843e291a3d6c3291a591e8e24c815b03051e0e32082da8eff02dc05382bc8ef312642da46838d0631723b8cb39045228a23b6c22504422d123b3c22114b51d8e005801903fd1d5e05c80a7089d19be2d68ae8800b177433783cb0009080613e82008ea70b3419083188e9b12640c4474b97f60f0226ec537096e13723a4c1e304291d161918bdc8e7f029c052838f009600a20cac19501e605b464440d981b201ba39dc0f502d11cde2cc857c8e6304942cc872a8e5b15742af8a6a8e57116c24682bf08f50a660d082988e4f146c2798719874e3452388c1850306010c050470f87ca103a350c67b0d411c2629280850e031b4433c83fc8d8f127c23f46a78d8e1a9a37ec3290a56026c13946f58a4607c4153825e8ddb0cd41af46ab810201fc658444d8546154a1b5c5850df9044634b86aa803b00743c187630b1a04442bf873106d63192094cb75152609345bd401d82521d2437682cb0f6e160c00e844d0a3e020403f85270a2a12cc25b86b10b261f4a226c08100fa114c22a8cd30f7d007605980a5089a0072379c251150d007600e81290f921eb43db8021001a110c3e783b507522e4a378c4410aa11bb6094877089ef34f4256413f89361032094c1290afe04fc2c68c110d76147c33b41fb8a5a16ea09fc57f1ada1db433b86bb18c213dc3b3412f8cee1aec63041298e5a1cec165858d0afe020403f8c110d7619dc28c81fb0e6e04a46b285668253020403e845308aa334c39f401d825204fc00e812f0e5a1bb4165858d0e761bc4395810505b619243628c108ddb1cb42c683270e76304435d867d038a01ec03e818502fe126408087690e7d07ee2908744825f04bc387876d0a3616243cf412f8b1a15fc09785190f3e19dc39086bb19fd04be192807b001a01fc00f8ae882231d54388401d827e1cc400e811102521d8c0fd86f7064a1634058807b00fe007c03e82150e2213fc3aa86c10c4a1bb40f3852904e60a8c1b4837704661d2c09782e30e1205b40b88a688ddb0c9403d807f195d00760948763027e1cc40fd801c88e70b0c16d41fb8ef2079c0fd81010e9a0b0c16e86490d8a2f0a0fdc32500f601fc03e817f030e0ddc2d78272827f04a409f81fb0ec50dae291877e83f71c442c6874d03de0b0c53682d8827f04a4088875306d604fc3768143003a298209fc01f049200340fd813f0162007c10a824900fe01f45788b310de611cc59f46f380fa01fc57880b1003e08541b48d530e0104fe058801f042a0924052807f03de1c6409f86f3145e08ac15d8b588de702c403d807f04421d5c5068a0106d2354c51f8a1905c605bc37a413f827e04e453086f28e33092405880a500f601fc03e8a7914dd11ce1128a23027e1c621a8c57f06720d421b5c0b10492029415d836a825f01ec03e812f0e950dae23985b30b4a02c40578a63049201ec006801f06d61e8c183872703f629ca3d1c249001a007c53347578442087c51e4727849e092c54646fd8c86316a239c1290ea60924006801f03f61bf4239471980fe2cfc38c82a90dd91c0653287190de91bf612480b1014a0aec31686fd0b1a1c9c37a46fd810201fc05980b10e021bf42938cb28dfb1bf40a587a28e0314943ab87010f7529c635d864118b511ce124800d003e11cc6ae8a6794e207ec533447381620924052807b00fe01f4537847315e229e612882bb15ed29c603d807d049e092c5384a73950a09345a34a6d8c921b143aa479f8afe1e7a531c3570705298603f8aa114c205bc0b88aa694c32a8403d807f14c605b453c471980f601fc53f816f16151c0603d87570e021c6404282a903e22a023abc57f0eae1bb43cfcc650ea91d5e03d807f00fa052c0428a6714e2092c537475589fe166a3a9c327016602c4057801500f601f40e2817f030a302c08084990ea6317432386490d021d543cf87690f451d562bf8a608ea715fc3a987550eae14946ac4a6596862b2c1718b3094c314942d0476988aa119a393c14b0ed11c2654d8a6102de2a72094c1110f061dc409487270e12052c3df87b70ec20b2c040807d020a0b6c31f8bc708b6125419c8a9e8e4f1dc45368a65064e0b2c03d807f00fa) (ReplayFast.packedGroup 6 0x18f602a86ae81b3031431e403b80760362319c15b092118be0ad848f0af60c721fdc07500ee337a1dbc4430955096612c83fb0c5e146466d8679076d09760fa825c87f718bc28c807900e601dc29487410f8607d412e86370cf60fec1d487ae8c5f18bc29387a68c5f18cc294862e8c67146403b807303ea097431c85850b4118be293873484b30964294872905521c3212cc75f0e1a13fc28c807300ee162429487290eba07c412c86330d7a166a315c6bd18c1189e011800f03fd184e2bd82fa8bef10dc0d684a68a0313cc28045f58796005a2f4c0e30579176e46c8967020a20522e4c50112ea13fc43145018a0213f4440443d87520e9c42f443b897600a220cc35706aa0c7c18e4415886229da204c527097a0f8c2874407880e10243f081f30fc910260f781f10fe1101e3ea87dd03ea1f5a0d5c1ab06a9101611f826e8763148426243af85861ac21cfc49b031104560b98114870b089413e8c4286eb1154232433f8b722f246084283806a2a7a100c1cf04010006514800084d7173c63042699a7a12c211bc48902c506ee2b6856908f5063e0c781ba800300043ab8a52840b031c30940018eae28a400083cd0796074e1e38bb28377034c3104199831e05c60768c52800310ec03080010172029c5ce83d514d1046e6348c60822b094404341138336044a000c1430001006e1558360802f005c1e883d3176d005e5d683d51761001e1e989ec800310ec3b1806100be045458d8b1102362c5c0008a6d000e09a45868221014e018405c871508921c6c21f8b26800f29b41358061138a0dd42028407002d0006030805d158a03b402f8b11005e014400d800b14fa01cc062800102e21794043808904920fb45018b0d000e073c2ec81bb0b8905c6030805d158a03b402f8b110bf6330c58f8a29197a005e59083d1164d00060308a7d018a017456280ed00be2c4401780b7016a029c00b816b02e205841828205163e066414482e3198600042ff8221070a2c3419f8359056e092413081d31629081600b80b502c20c1405b80a700c20da46a78b151916074e02f80611622074c14180c500e6014400d800b046e18ac31785c70bd218f41f681bb873e0ec4590411b8ec6018402e8115158a03b402f8b11087602d400b818104fa175c31385f719862c7c08d816b037629f40b88d4f02c22c541828d3483771d8c21d811500c2046c0b580a70016027c59483d507a62c9c2018b208237018402e8ac501da017c58881810bae17642f985e3019e00bc028810902362c9c0dd8b2107460e840448aa714fa2c546428b0d0b8601e437483ff164906ee030801b00160ebc1f68403011229f208dc0610036002c21c83d1076628ba08ac43b00c201743ab811b040a04540c78add07aa2b7a08ac43b0ec6018402f805d03762d9c56e8b8301da04520ddc43b0ec60334030805f07a211140dd86150bb610240c08a2916c910260308a2916fd08165098205088a10ec1ea811b0ec603340288415031e10241b481bb0c2a17ec35782e1060510263b1843b023608141e883d50832105407687c908111066030805f16d11056030805d15bd10260308c7305c628a45d3420582361d5c21d876300c2017c02e8b9b16ce2b74076877f06b20da45038c7282371d5c21d8763019a02d4053806100be017400b800b02d605cc0b6811b16ce2b7454a8b07031e02740b08249060a0814625826316a22de400381cf050617d2102c017016a0584182805d00c22b7402f8b67170608140c082250002175c5d586271a9e1b5c5bc411b8876018402e83d515be10ec1ea806100be2da43b1816b08760f441ea840902e6018408d8a96822b04540c04265892e103208dc0b5002e058c3ab843b00b61d8c08080a700ba002c04f809d0a56046c0a384971452018454083748237099410280a70016027c05a801702c6058418283d100c210042448baf09521064375811a84cb081405a8017031e058418280cd00c2099421e811a84cb01dc03c8b7717020c4c112800117510816030801704fa0a241418b7d1a9e2dc208dc0a700160274124818f01da0334017806100a217242f6811b0bae18a40328181141a0814132823716e110260b6816b019a0184053805f00ba014400589c102e22bd457e8ac31606027c0c7840708021024582837500f2105457c818104fa30e2509c7630202283e02e805b028d283653c8061141a08845a44a03801631ba21dc05b00c2017450787631496050c50d818f01da314c2fd86150eae295c06a8445037605ac0b98a0301aa016c030805d141e063c0768c5317fa017c51a80a700a2002c04e8249087629041318445087a2914375827d014510ee06a805b00c20174507818f01da314c2fd86150bf218a402f8a35016a005c03b828303a6188411b843b060a06ec0b0816d14252a860b98aa084cb029c005826501392a9e03b81d30b892a860638088953f05cc6564a5380c2016c5298a5114ae0f3c52c4a5386f229541e18a5a86f30f24529408b84a2022a1bac77f06f20dd2104c1cf0411135629784d4953b14bc19a8d4c9537192416f4a8d8af615d423d4a878b362a1661382da950327cc1e889ec94ff0a0c6234a79854608945064a6f98563182100c21f040129b605b80a7057529ae0ad87b1859a0c623cec78f0f3a0e943d84a2f96420f2c59147638036))) (q (q (ReplayFast.packedGroup 6 0xb346194ca98b3232a2649c10b19252e661628cae972b0f04253847a96df08d46554a6d8b2a29b25a0c07d00fe0c722d3c5a70311013e086804e8de72dbc3798b4097172e2c5ca85b717310e3e040838e882b129c20a8d77835a0c62657c33306152cbe24e8cea9657112439b462b82b218aa39bc45b0e6d2b2614782950a21032e0548cae807300e40654a5d834e05a21c7c38f0051287e57184a9159100162fd8bfd0c2a29745978b2b000a287a52ec4a90372033452e4d7587320faa503c585140d35ce0928c331a1635c614e82169a1316446844d6b86660d7a6aec155091d2cd6000876d0e2528ce2cb84490af9289e6ae8d6a8edb28cc513876d166935b60f78c5a9a9f2554199893894970f241ea8a4a948716645364449859e112223cc05f016e353a237c47908de15f2519ca33148511261688028885710ac224429f853e085a5e5c58917950cfe2c4833e9ad724a419c8908946708ac10f8a32837b05540de81829ad3166422f82d10af906be0c48187037a05a2091c123035d30ce2cc8c329acb026c09f4d63824a0bda186c58506192d6e199830894872d6c3b68a429abb0cd419989049583070c560435383420d4a6acc49b1989355e24c848c873711741cd4901858a0b0c4804d5394e231826a8c333023110fe24f843e9a9f017405a835305ed353604781848c57118c24746198c56299a1a1c3430c31352e0a9831a9a7f0ca404782b504e534f62ca84de9a6b056c2494d2f815602a41aa4d2d89e6236a68ec33506b933fe1d48cfe99eb115467a84809a37322c3654d15866a2f3408c4cff874e258a2eac49d0ba912e62ca857d087712e421d4bb1865a2ec2677c565090129062c48a4099db0cb460e4ae988ba12e457442a797c20a9c44046678cce178259bc58d166d338e04b839e99bf1a5c3744cdd8292060a66dc55d0901006e33b865f0035305636b8c15162133661d38374822304442ac4a7d8e4e29f2665cd3105b5330e10384d6997b2c440f78862996311041fb4bcb97963042657c0bd089130e628f84eb0a5e30e23e4c57f0f9132b61548552995311742be4c9787ae335a645c685090110fe1d1843f1837306c1ba4c89808e061a640c14319c531ce33b86dd0b7d31be36086a509ad319621c849d0955318e1618bdc98b30c046824c05980a30425eccbd90f49314e0c1818701b6028217ec12505f9311e22a8d68988716442dd4c3985522eb2618c2c30b1a0b92615c2a706b9303e01d8146802b01f400a8c0e984f2fdc18b48d58886111446a455188861542609c4fd11ad04be2bf812e981f0c6418d807f17ed302e03e807f06352fde16982d500512fd603e807b030d2f762c28bf497ab037c22747d18fa212025d9c1c707052ec6240814906312ebe0f782d8975b34fc6304bab8a5e13ac2a84ba9829212123f0c1050fc12e9e0828a9a972307bc5884b838b1a2bda5c0c58918c22f5435d856314792dfe24f8c4c96fb06d42564b798b0a33ea41cc1f503e620e225dc597097615f25bbc1f503e620fa506c57f14192dc62bf8cdc96d315e418b4b6798c63042506caf70b96157c5064b6583de21ea5aec2cd06960c5a5acc1b50dd92c362c28b0c96a30cd45f04b498b0a19da2e7c5cf0b352c561518b14968f148c33b483583ea07cc41a4b43893630c259fc04d07652ce622a8b18966f0b0c2b38cee96630ea468a4b2983de21ca593c01118cd1a8e35186b8964b12d42c58c5896470cb46124b218b122bda58fc59705f52c6e245857c9633160c6ab4a3f947e2f0a58bc2df05b615942af84690982166a58ac1b106c1139e2c584e696230b0c16c462f89320c8c3174a9b95361682586cd1d0b412c2e18f82cd06820c62583c105152d2c16022809e95f70b0c57d4b03836a0e4a57ec2a304dd2a5e3968a9695f7079c16c44e789ce166a57cc7d108d12bde2c28cdc95eb04146794af3859a0d3418b4af18b12163c4d24aef862e069c0b14aed97ee131a51fc2c3147d2ba62ca857c95cf02f41aa46578cae162466c479b80021e6a3c2c0010f092b7e0a48cde946b146c51a4acb88ba00a2562cc8118212b0e2c883350b752b060de80c0957f03a40c24abb982632aa55ac5851ad52ab662e8c2718c12aae5ec8cd6954f13ac3e9862b8c561b7a550c473182a16ea54fc52f09d630d254bcc110fab1aec320867d0fa92a5651f8c60950b13c42a94a81820a0b7a53ec6a90aa11f4e2c787d294f30d3417c4a7788aa1b1a536c45f0af929a624f8a6e94c7004c0ff4a53856a09da228c45118c1291666f8c1318b529066158c1094770ccc4a24a3589e204ba517c04d082128a651d8bc294370b0c0828a851785284e6748bc2941b303416d4a078afe160c47441198a5e353202ac0550231280e18082f68e9f00043a749ed89e2205a4e2c28f0579270600086f890bf00043c847e1836a05d23ebc9c713fa12a44fc47d588ce1f462b282da8f93162466e47af8b2234ba08ac0d302290a0e06382828cdf16a433744d58b1e1352002c0d100091dfe02b8d508beb10e42fa44058a521012045c03701150de61e683788e1f125c38740cb819632a23b1c2931a95180e07986028eaf00d46654633893218ca20ac1a9082908de0d482368e8300d455047158936298a375c0e3192d1ba627287d08daf0cd460e46af835a1b5233dc49919d9) (ReplayFast.packedGroup 6 0x8be59d82291455088e30b822f044628e42548a368ecf1d9c5878b5709522d523b3c767143a088458984a916d9287650e84a914bd1d9e3b38b6a824304841668a789b7f0ea41d84b758652060a183cb8f16ea0c1c5804dbd8a3635ba5c4c8af088622922a4c53f0a9a15245c44dbb8a3a146c4bf429f853e14426dcc1050d0611aa321c643172118166c88c57047218140a7444d8a523664137852d0899361e294823f0a2935961f28cb697b3160c5ec4d498a563592150c2a11a91169e2d285a69a8b14ec219851484c703741318d449acf0f7c433c52719911006200886680d300cc1e880689abb077c61b82748577078c10b428f851e0aea699c52904ed17be20d828d0bdd1be611286f89a63033c6c342bb84c20aea1c8c05b01c60302068c3911a6501a60688068964f2c9c0374c3f9a0e307a615cc2b1a622eba51dca3b12bd2ffe4a98333126d2cce59989070672249a599c3350666240a584c47508da15f2421c321108528c64aa8811020a234a512c4991ab9288624d840a942f03146b34a15860627a21c6c0470719210e5ff81a7062d1ede58482291429185e1178223142d1806253862d0181177e07d8160829b1edc2ef8b33029a1edc2ef8b3314490bfe10b82fe8bcf210c41a885a8bbf1edc116822f044628c20a6c227144103ce07985e50bc2179c2fd86010c2e30fc2ef814c94ab0f2c1e18a549b6f01040374db5836a30ba6d9c443096136c60828bdc8ddb1bb436b4ab787aa0f4c55b4daf863e2d026d6c5290d552f7e2958bde9a83147c6a04ccb858a332a00bc3cd002d2cce1148231045e2cca6d5c2cd168136a603f807d1b4f0b345ff4da580fe01f4669c31f06350856012846119a608542464da38642098c149831d034e03026b7c4f91add1ab62bf84eb0d592f4e19987598eb235aa542c51b150919be4da866f13f12d96150851081b331f406c401f803e23a251ec3cb07a228f2551c49d19f91ba65e986e8947b368c4fa466f879627d200fc3a911c100762b785ad003e01fc006807b168219bc00e48ad947a158c26441d581a2033c4f0411781da045a0e7c1cf03aa0b62106c1cf04420832445c58d15462c4241cc84711e607c444546a190722d9445643fd8a420ff435084cc9703158c16c444b8a362e02213c3ff01be109c2254da393e201341c64965839e082e13e820a902725940828812956312d45584da1820a205a674c58d19d1367e27889669b3b14843804d9b8b220ce46164d998a52330e25b8510978307cc6a945938b26330a171cb6315b20b8c5c74afd865e2f041ae823515f9365e1eb8cc89adf07cc5c04449889200a2088c111099918ce1f28632816f0ce42c684ef016e35bc6304d77835235da05bc207016d25f624d849912f91ede6cb87b71459365e6cb822504422d2a6cbcb3d04562d7a13dc27b01453656013801f003200441918c2699a3075c66840039b0e08ac0014a67893e299a01ac173006a031c04385250e81364e2d785b304e5364619c82cb06112c6e58d831c9b1716343aa4cdb893e2f1c3428cdb0b711eee1d283b08ddb1eec3764d618b0619da3bbcd610eed21fe43f8d8b110213944414d8f9102212c0fa883e9b1b07bc0f888fa90ff13fc27884eb10fd221644288b903de2242442c1f303e222126c5c4f509da26926c3c0311b0d019e01880669b130c9c0c24cbf834e0c4c65f42b188fa058a001c0030561361e11580649b0b147c28d889e852f0b2c1854215835205820efc1df052e085267cc2950c462f9a666c425083612aa60bc3e519a52cde2c28b368d3b1a742de43518a5e13ac1a84af787d21232552c301038a0df22a1c6910dba150c2554a9f8b222a9460e470b8a4e1d120cfc19f02c109b603f807b04da1c2a53ec19b02e1287e03f82970181280e20e838b07710636077818d029d10ae3a08ccd0c790396072842a8f8b110c60b47598eb2197a3c5c4450a3629f237cc0cf00d10cc6198835c8d4f12dc67240a78a3a1a9a002c79b000a1e143c5871b0002029c3a786f9093200044e08b070f211be62c3871b0e9e304435d865500021e2c24e8573091e05243e281b514061be41978c1e940700042cc87648f8b1f143a746f98df233e43b947c58b0e1c6c60886c50cca0d8436186950962153457b478b8b0e304435c8bc7000a16543e287d30f151f162cc858718221ae45e380010dae1d923e0c32306311e4e1eb850e8eb3195460f42db80be0174501419d820a11ca05bc2cb05c9029e24f8792800b1e6c3a7859900021d942ca800500021e62002c2c310be1c6c2ca80b9016e14ec2c38c110d722f1c35d864100020d64053806100ba016c16d81050df2113c2978a9f0fa607140ce84a1143e00140b8471b8e361d643e081f30a361f1427f8b8099c30c846704d5999ca08fc5b44bad89fe0aa428f8bac99cb14a46724115806a045269ac09b1ab1101624c8d3481930c84202408b8192022a387c5270e1d1d5e06387568c57126431543af8b0a0eba5a3c581168d360e15a82b3018136061568be09aff041462e4ce999d2166a665cccb1ad535f624f8c1c94a7023c5294a4380f6020420744498892290a65ac57b1a15117e048840c802b0c8c03e807f015e02c465a8014823f2fdc014810b02ae117c08f4d578932355c2498cc7035203026bdc59709c1047e08f80fe9af3)) (q (ReplayFast.packedGroup 6 0x7ea24ac14b17a51206611848088d7046c1af4351846a36621a7c4f10b91043e0128013021d0be628d851d12610bde2c48a86831b234c0c6812f0a362342174c51b14390b8e29c8cc8850f084c6b142678a36251a111c95511a6256451881a4818b0314653417582ea182c3038c0d0d0a1f420d2c6830ed1063627888d081972de40cf40a7814e16642c3832506420ca440482490196281c0c685b30cee1b2c32f8c4f034a313424e8ceb02920d3a0c6ca07031a1fc458181a58f92289a0c6c7c911a5032e19080a70b2a166406588f711ea230c1a888b68197029c2cc83210652202448080cb100636c449a40cb814e16641908901065220242ca80cb1b6220bc41687f9016e1f6a065c0a70b3216544c98991122602dc43840a7814e06942d9845b091e0c94190832910121274124847d140e1b2c62782230196099c1998c73189a15742af8309050e06344c988f715ea20ba0c6c0750cee1a4427b8b7d199a06cc0db87051046028c6798c410319032e50385cb181a032a0d2c5b308b6029c247849d101215fc2c481a50cee150c09741a5834a0c94190832910122494467880d0afe25442e5812f020a303433f846b05f213044ad41a58afe16cc22d80a7091e12741928321101206941718bcd14c10b8e0d285b308b6029c247849d06420ca440482e306661b62171c57f0fd206d427b41a590122c82053c0a710121f22053c3210652029c24e8149064a202412481a484cf0ccc3658c4d189e157c657422392822fb440388c7036a24da0d2ca070cee172c36586d30dba3034627860d034a25045f68807118e1f8449c41a581960ccc63b8cae819728c462e88d2814f16cc1948321034a1cac22d847b02920c9440485ad096e2c241608a07014e079c17b87c914621b2c2d08c4f0c9232bc16c88c6814f0b8c19083290b5a116c0d2847b0b661cac25b8b090bbe069c67e80cb015202ec07d848d064a202405382e909b63664133822285ef1f2433b8bdd0cbe23dc3f988d31292231a111c3ad1716088c3e48a3b19fe353a111cb8d171e2d3424a8a90814f281c1eb82f7057a0514111814d070a029c51a887c814f1f24053886e8fe31f243f9474995b22b342608ad485c70ca41908325029220241248a0705c616cc3a487c908b625043fa89928e931b2c2d08c4f0cca0d3e3e4834f120a289c60f434f98ae2fb45ac880685c70ca41908c1101760c943f88321064a0ca41a781a51012116c2d683030e921f2417144fb865e0a5a171c8bb11b6212c27d82e29823116c2d9848d06520c840d2847b0b5a177c608857c8fe31fc44624ca389e234b2608c4b7057d2f562c28105146a201a3fac585058a36c43fa88058666328c60f47f5902220143fa494f8a5e15424a4c1b51ad524de2c284f6857715e415d48c9820a2ad2436c51b10d920264048c110946116c464480990123044194849d0a3a0c944c38983103625ec4a788e112c60e9c49b8b7c90133044251849d0a3a116c1948321064a2024464c3290b660c8410a83e502c2003c1d98c0917aa1c3a404c809161e146c2fe48099292232458388088caf195c5cc4c11865216cc28e8c108fe323ec47987f111a230660da8b128447306411188810fba2c1c43942238446268c4158b07131d306647982231091304622d848d07ca146c4c38b31903225e458388de96272c4c67848058b1a304435d86b90caa2f1c19c8c57100a30720cac32f0596065436b416d82da35aa587c333148129864618a61119d2a86407810512a524de60c8b0e900b052468045fd918a24dc4028b07128909c614b830904e217f453f4a5586722a820b0c16109250f862908b30854303a415043c98792295210ac3e104292ece1938bb2978313e45e04a53864e294a593c0e3164d06360b6818c943f017c50f40158042005220ac43108290976291825c802b003400a41bd893206f225dc2cf097530860fe81ff03b2364a309c04918410dc60e0837c86cb0d941b885b48ae715cc309421b853a086a677c4ab08fe10e41eb8a2099bb06d43764c699aaa0c5a2a8c51d0aa130f60a58d1a97f311543b4848116db040466e4b578a820d7259dc51f0b950a8621682a0962731a46b54b0f820a11aa0cfc10502e903ee16680fb033d29be0c9819114dd2b2e6ab83e7018228962528a24810b02145e8825e953f16042c1896694f31454287829b0a7529c602583b285f70ab432f8c7883cb09140f242f9858a0b7215dc2f905f60a7415d4a658b0633ca51cc341059a341251bc58d0b3928ae28d88b2943b07cc2634731892e1cc2430c45b19f9131e2c286d10b421a7c3248b81098d07ee259855b03f614423c5cd650aee305a0caca9f0dba1b9432086550cca31746b58195195d1c9e5388cf0892b0f3c39343819a0a0b34168845b0e62343c2d285b309320afc1c0819f09290c2e36e86550d0e33bc185416182c2059c0d4848c870b0e1421e886c849b020c12686f28e4f0fd42608960887b21841c283a310c50e1621e886080870614021818284d3014c1c241f7814a02bc0e540f781ee2b2a0f6c585088a0e9c28d84f30e4e1e2c5fc8b1904d2347c3488ccd03da07dc22b8459036e06cc1528c3c8f6f149c5324409804e091c14d84088ee312fc6b247678a5208fc19082748c2f1474097422f8b0a2f82111c76704461edc11784a90ee1) (ReplayFast.packedGroup 6 0x10dc32d40b98a4e0f946b28513096e327205accfd0c6615dc24b83e51aca32fc248406192d233fc4ba405f800217f457b802880bb15f4028c001193d00666d089688017039c4e240018f36000438e80058b120062000c79b0016018402f805d000200143b2830105b615cc2cf8d0e800b1c6c42f80010016018402e8bc30d76190433e80510e9e00145838b9113821ccc0e280b508f604f422987ad0eb2119205ac74f160e2704000849d0016071405c80b5094e1ebc09e87a30ee501465e186b90c961b0435286bb0cfa163442f80010dce018402e805108f2119c22985610aca116422b82c7093a30145b38a41067e106c06a833b067a17bc310866d07722b5a163c58d0002018402f805d08f616543cc820709de164c1638b6088f300040058101141e071450042e5843e26a2164c49f17f10b1e2db82e4836f14a4288419f855a2a12089c14909f5016e1918a6a806711f41f540198a3613c42ce400b80021c4c3a7800b03e61e52005c4790e9e1e6c000871305c21e3c3cc81b70d761a6c32082d9058e0b24000871309de1d3c373806100be017402d8051001600643ca81ff033e2d4c5168b3d159e00cc1c484d10b8a17e4089478f80c2017c25b8d7a829f0b0c0a747858652026c3c1c52b04ed11e6181847889a3134c268861888f311e450781010f361d3c54b885e88f311e40d8879b00021e143b2874f17861b143328a3f06c2079c151805f00b62cd23acc78f0f3a1e4223cc05f1af211e2395c4b518dd1b563db857719f917d60e38d4c8793091418e404b809632220d6c23f1a060c6c2bc82cd035a1b5467241d38792296c0e98bb6879317d41e48a588e0b1114221892a8de3147437846a18d4220e237fcb2d1532333c55e46d9869e27a2331c5290cc51726549817316390d3e1a785010b9213d443246939152222441b8dbd114d1a0e4cf849f13451a065d18b8f0b6e2e9233fc24b1505198e05382768caf0c8418b460b87523672224cca9089117f623184610051177e41f82ab10b90b8e1718a788b0f361c2198ce4850b01140ff4239850a08e22afc529097e08f4288454d864208fc5de454b8b0a2e9a2a1c46301fd067e25a81f3033d145e6048c6519f913f618f831689d32f0c5e48ac28993064c0cd8ac6895f363442b44a181660f9c248849303f215dc28b406582fe062424c8a5c805f00bc066806488d303ac227427b84f6261c29288b284f7148c29088a48447147436541ed87ca219a0cfc4e90991046e0a48758814f0ca408d81ed0236029c111827b0642067c4a0899308d2266a0cfc11b014e088c13d8321036a12840cf84af144621e20cfc19f0296088c0da811b0642215c511827b0642067c0a5811b10ae1284082832905be07cc2fe419f84f6128411181b50236029c190819f0c16181c6068685188e12be6bf893c8943088c0da811b014e09ec190898d092a24e2234c14b08d235fa111c11b014e0ca4192824904462fb21f9c581189109ee053832902360c84192827b0fe6234c47b81b507e61a44257844511b50fce46387f311e2052c34387a511d109ee08d80a711e2127c47b4267866636020f6c82f064a0ca408d88110fe61c1c3828817104607b4418414f8b1a2a1a08dc14f04f6046c55684fd029e046c13d826718ba191c30683f3014e0ca42a18db50941150e08d814f06522a5c13d82c517ba146c41044a1952e3174320865f12922072133c14f04f60b1408d832504ce2f72235c4430ab10fce0a7827b0236029c194832507e6256c415899902963174234c63f189e2e621f9c51b029e09ec08d8ab484f7053c190827b023624d41f9851b127d0fce2bf86770b961aec606867f162e24fa13dc11b029e0fcc1948321152e20040da827a87e70c840a7811b064a2a5c491427b84f60d84562865f0abe1e0a13dca0d0a9606d45068c610d861a542a1414f8236029c1908325029e09ec46188bd118222fc0da86930f9509ee2bf827b07e61b2c28d88f287e716cc053811b029e09ec23488eb11ca052c2bf868519ae0f5c23586bb0c1219dc0bc808307e6331446e446991d6239422a839d08d21a04361846b9826318213dc14f014e0c9413d8c19119909ee0a783250236052c13d81b5093e33d4465427b985e182c306867f0cc61da44a488ca829f0ca405387ed0fde0c843f483250941046e0a780a70652046c192846b0a9a09ec472446b919a11ac475454d829e0ca4192811b0a9a1fac2ef87ee8a9b053c2a688d7108e140c63086bb0cfa0dd41d388f28a9b046c0a5814f1a52318435d8687188d12862ef87ea88d730643f6427b91c6177c465414f829e046c194832504f604145508bc10fb109ee192814f12a6146c6b78858836f162c277859a83670ccc235414f82360b1405383290a9a161c082810306662c4c5878cf10942195c2ef81b3036e1aec3628075029e1bfc32a866518820c2413d8c788b0f153408d80a70652161c40e85df893e2c3a2c3c54d1832046a2a6c11b014e0ca42a685871312052c40f45878652204c053811b058a0414412858718c204bc35d867d06ea2a54261882a8b0f140c3ed454d8cae046a2a1c54d0961046e190811b0afe28d4462411b86420ca408d8bd50bf9046e1908329064a150c1908329100224d40da885109fe046c50c45438ffe22f4082892289ef10cc1f544c1846a)))) (q (q (q (ReplayFast.packedGroup 6 0x84414d46af888a0a0a25cc4b914a6126419487d10d5e17bc11d826e8e5b041439687d50b3511ae28e846a81b3345c35d40c581b2031241bcd5504221b9a0e9c08f012a13740e948358b121ebc2ce481f811e2afa2efc81f0bbd20b603f807b014a02c4572481f855a207a412c84302c5208628e8980903f0aa444e481d8a3a21b240bc85709ea2512409c51f0a3620ea406c5770a1d20264d18831036a257a401c9930752260a262c4f3098917d666f85ca888311042fa48018a5a30b2265c581099510262888513097a0faa16ec051081200a20e9c1d300fe014416e80288fff10dc53c47f98a36147c44a47f78a3e146c44d445f89360f9422f86ae8f1708d40a4878a8feb116c55143558b022ac20d3c31706aa0c5c0d3831c8fe3026401447ef8a3e28aa282c4bf00a2141403f81d28fdb056c24c846107d2124a3f5c0bf15cd1f6e25e840988121f62282c0510a16141405887da874f1fac1d38996848f149c65b82470a1d0e9e1d183a7130d1fae1d283a712f51e665dd87988fd3147428d89868fc3160457647db897a074c5fd853a8fb30f8c65b44318862144a3e8c3e7198d0dee2d2837b1b111ebe28f851d0a36228a355c6ab0f3904b6096847a8f2b1e54508479d896e0186536806100511e6e222844110d501962d3806507051e664b1844312e11e5e09788648f2b2b841e88ada8537351428842478536091a0e9c5110a2602040284017802e074a1e9c3d30ed31da41ea83cf14911da652783d1172d1d363a68a4f17420f2c5ce4561978e33b21e9cba1149a0f4c5c944c58b061b4434f83a7098a158458c46a38d46166a0b6cb9902da31722a8c07f00f629ea1dbc4430a3a15446d983b70ab233341408193187511663b483750202116213ac07f00f609d2336c07b023d002e3c2800b067d0e3e38a838f1a9107c641a85e703e2221a2fac445130114961e38a4e88cf14941d1846688bb15c422e4325864a17d2163c321058d085624b821484d3033c134438186020e020cbc07b0cd903ce0cb80f28d5f116c357443d87da10f2126c2a304991e461ea8a3c8007033c00145fd981617f23c7cb97173a0f0c5d04773855631e222cc39d08b11d963328afc8eb3316c58889028e9f05743a784910af635da3a7c15d092513e627c826e86f314b45334017802e0de452883cf14ad1d365258a4d079a2e6a367c5890b750db66aa836c8d6b011402481888d63173c0c44457823a042c22b45438afe172a1b6c217052209ba1b1c36306d90a7e6aa829e8a7b06c423244f9960a09ca275c0ad017a072a26cc2cd18d20bf2260c88d160e229a25cc45b14491196193874c869b0d2c1a680c0850b09bc142827288bb15dc26c847a8507162424f8c0484bf0a0c12f40858a4a021222bc1590a850d261a480c0889313fc43d43b989fe1f721a8c3211ab100661a7801880c3117425c401998c21aec68c834f121a00641a88c610d76190446c8061197a227a030c8d918c224341618589150e176c3cb8529047e34fc03089730d4e14dc29c83430182054c66940618d722f1c3e9849d0c5e01844b5435180321d641a884f106a2251c46c83350f1d0d463b98947066a318461a86c50a5a14bc33289731a3a1a9c155889e86170ce46be849f02960c2a16ec3e90a1d0b2e194809b09360612138c3511955018624f896e80332a7c1388975121e24bc46d851b0596018400c85a11b36192432c852d0a5e0b746c8897706a21122030c90f12ea146c54f806112da12642d086590ec9018619c82cb0b2225a454f845516721ac433b86cb00c21b746278d910a4e1302138c27112ce242c6cf877284e311941dc853d08ae0b2c19c86b5194613ac4f684f9020a11cc367863f0c96313c13846b5877211943b1853c88af22d422b87f68a7b162448688d90bb620541658a551b6214f4556427184e230c2232c46509e21d8c232c3b9121a236419c874f09321e3c48688d906722ab435a8465020205241938c6a8e9f24341dc88d906721d3c3c7cb830a7a2f2a1dcc92d11fe0ee43b9c51b146d1d9619c859118ae052428d8b2f18991d8e28d812e8e9f2a7c3ac858d0b3628d435d86870cfa259c4b584550ed20dd4097874f02020e7422c8d848eb32a7c51a890c88b3126c22c474f8d762a7c38e867689bb14dc29c80c0885f14dc26e842f19911cce0558be88e3b147428d89608e37054c2f747138f5a2c543c244498892236a19fc329067d11964968975128e243423288d88dcf326c13743b9877224ba224c1f51141000600084488c27000430944a180021282357c00115950a8600082a081ef000407b443b800210ea25cc0010971034600080d08cdb00046d1465b800228ca300c0010c0117f60008c268bdf00046c1411f8002047a2e7c00115810e3e000838e8b8b0004595434380020d0a2cfc00117ed0a6600082988b27000464745738002351a27dc0010ec513be0008cd483f300040fc44d180023242060c001018100a6000802885d313d4174447986ba08d415186fc88cf2c642ae8b7088cb0cbc2c682c5150e1ad42e78ce90202052415581b116ea227a22cc329013634d40c383d71751115e28d88c8877313c4496433f8a56026c13a433d855a218a19dc51b0b390c4e6278222835b0c840d642db8af20b343578510858f08fc5b48d86817302e41898c1681ab) (ReplayFast.packedGroup 6 0x1eec1d284b30de118be1a68870841b19f4343820c8c532c4c2ab45ff91ee001447945e78a362082120c2410bed173669f85af0649164e55e83d1157103ae3118c8d01d632e42c98b5c8aaf24fc46182e910a5152629786ac89af26d41e3c9f5078e27c2251c2e910f1122e24f86c882db05b42d044638eee1bda22cc72b11750ffe44b833311390f3e4428841106607d442643cb868613f219fc4a30cf50b7626e86a685730f3c502426b89162f12132c455053d090610386108347118c1f2852704ca35240d1809700a20b741208d6484730f5c6c3420d88aa11620f4c72719e2079c35d8655030f126c194809b030e0cfa09ac58b0d46135a066c09504e5019e4c987c90a36263a01ac5850c8500be01780050bbd00be2f385df069e07f415c8c610d8a199431781f104d60d8401a8b7b060604f409a814505c22abc5698a470c7a17e45fe86290bba04bc017851f029a22346aa81e904722dca01ac5e7069e0ae45bd84cf0bce177c1a78c610d8a199431781f106c21b042e882b906060b8409e8135028a2abc5698a470c7a03342fc85ff17fa178c2e685dd041a019c5af812f0f5e00d454783cb0aae2e1c29683ff10cd0f2e2a483cb09b62e12317c5e703fa22222efc1fd0bbe2374444462d90ba234c174895e8c2712745204611869e2d8a2bbc3ed1949142e12880c489a30fb41d6448d94ea184a216cc7d198105ce0b9861103310b8e2c08d2685af26f42da415587ca149c19c862f0a5a1b54289849d046a307463a8d9081a30f946a4832701aa18b4246842d01361c3c231852b0ef2142c6b28a79047a16540aa82d701a1055629583e505c6352404d878514a60dec26881548a1715e42b884bf0a16034419f448d81361c3c23183e50a561edc2af85130aee15e42b585710476305c24680d11a65061e0c3823515bd06b60ad823f03591e2e197811a88c705642318c1680bf14a4194827718aa025402f462f8b220ce42dd86dd0caa36443c58c56891b126c6a484d1091917de4d2888311f906b60d6862e882b17dc20a851288f3161428e82230726168462781b111d5046e08d810118ba18fc3208c4f0cbe11e4655411b8936026c19487ad030e06c408d48eb8c9217f2472c59106722dfa441c2e911051cae3fe8105122d13a627485411a39199e333808889cf162c39584e6838f071c06048e383fa274446ecd8f11ae36345bb888e91af22046c688b2919f147c65648c99576317245bc67d0c82182c6b048a183ce0a0a44dc32d10e1179e45b885b0552226a0b6c6650c9219640b641238382048a10fc85d0666215a104c27d043e08220f8c1f10bce23440f7889a8f53229c59488e68beb146c2fa425791421ea412b45639a0615e46c342558ac609540fd48bf8b0a2a6a130c26103f90a7e35d86b90d0e2f1c3c942119aaa084414f48bd92220cd44a64623817e188a29dc42d0a7522de15682ab107522d627782768dff1bfc5704161892e0f940b0414b820a33dc0a548a9873a33ba451c49f14e5228628f8d5b1959222615c834f16951f9e082887488bf22a408287e68347149c22f4127824e068c65a8d0c8fc3148c3f044c58a361312443c327038a0432438c2cd19c11f860fa87e090db149c67e83e507c521ae2968cc890cb137469d47ff8a56196a02fc23d00bd010601d806f00821042010cd990a2a14dc6ba400d801a00841d98a428217003c0ac810b18a51f6e24d8097145d1cfe3f687da880b15dc0288159182d0f8e3ff850e827f0f8c014400b81360ca4293849b00160cfc3c287ad030a08ec11e8cb901ea0af409f873f0821035619184050aee0352315c143027a1eb202fc4990c56017a3a7c1570216060a309c85f0c251c6e38d854c821b0434671463387be0d0a202c3e50809035624d83e50f6e18cc0ad874f01a9055629383e50f6e055426e8a7882ab126c1f281550921217e0138a62907334fc1a145fd98ba2db460f43b78d861a5436085d10d7619c468883b68297052c623407b864208fc0648767097201ec04c859f0bfa1fac0cb46178582079c30b481d81320eca3ecc49d0da91e4e53387930d8d02d61f28d87058e15dc05a47a98a5a08d469d41a7847e1a9c29c81a68cb7196c0028b308f3f13fc43b41e585a607923b1c3d7046a1452358c6bb0d8a190432a866502d9196e28e87c88657029c195461799c22c8c064460b820a0b7c2618af88a7f12dc32d4255846a2d6a0bdc25502f5079625f81e4897312f43ec42db97ea1ac205cc5830c1501f618882da80bf01f402f40b5817202d2250c0ad0941065e06e819685070d3c141433b903a1f22141c589067620d4294876318c21ae45e385890f3e185c3d4812f097225fc533853f05051e7e43d88210f3d206629480c90ece294c03d80950e360d0c2c3857900a2055c681476390721d8c40c48519b0e161c1f548198b12167428e8819160e25e2423c521169120e6695876310711c6e11f82c719a60d44219871a907334a430b88de906b0d3c41a4837906e318205bc891016e225241bcb470d751e3e4e889d9044226d200bc017028a1e3a03ec07d01021242027c095009d047641b836c81ff0c8c1668157021604745e780fe8de31bc465887938a5a1e4a3eac0bf180d0e1e1938301070d0aee2bb82ba88f70c0451c43bd86de358a030c061005215ec1de847a8423)) (q (ReplayFast.packedGroup 6 0x262c413810505ed00f627688ce8037147c0da801a80771bcc126824f168900e609d803900da038458e80e300762a4c559803d0eae17942fd813303322b6201ecb7b15260924128812919062d3a01cc07100762a4c03785f1007a2d3c5598039174602245ce842300b2179430a813302822b642648b1d0b9203b406381150eae06e43108b7b04920d6413c82b6811300e45d1806f007a2acc01d8a930266050456c84c9163a031c0cc81730bf212a42f18ba10aee1d0201cc0ef007636dc037800f007a03cc04489e900722e840a080e50b4e05fc24d8ce30e1606a42d881690912103a079cab302821722044c08901df11c45ce408980de36dc5cb802b001e00ec549838902822c740638089160206a40b1823708fa2e7c20e83f10cce0f62044c07100762a4c03780111b6e2e5c01e8ab300722e840a08b1d018e0e242f88b4f005603bc09980e515b20fb4215808905c2178407985c3171e34e430840598bf604cc53e8ad8807301c46db8b9707120164037803d156617c45a7802b00762a4c1fa8039078617941388669075604cc3a481eb01da171a116c7e71095088e1b58b4915d61aa4116855482ef08fc25b82dd0fc2352a06ccdb10c2e152a03cc101030d01de2c185a080eb0aa412b407182ee01c435d825880e70d64017407180e2088c3d94071852e01dc343817700ea01e466b807100e600143dc4073816a19540bb800501b101c603c80750d0e335c32a860900e20d6403987a10ea20fec6738775035a1bea03bc63100e201cc12d80770e721bd438b407784b618c4038807300ee0bec12e86f50e190bee39a872900f201d43438cd70e7a1954304807307f6339c39780d50ddd096e318807100e601dc12d42978c6201c4039807704460a5c12dc25b0e850a5e03c80750d0e1ecc66b83ed0caa01c41ac81770cb61ee40d680d880e305dc038825984b200143aa871e84b316240bb40d98eba0fec3be407184b20a5c35d80d902ee001435c8bc70ce21954038807900e61dac2c6830f0efa08fc18682fb065a1c6c04d87c307f21e9a17dc5bb02320bea187c07500ee0c3a186c7030d76182403a80730eba339c3d942fb8a5a366439140d982ee00143a1851f01b205da14bc2590d760fcc35d86550eba0fec23d877c84b31e24111c00502ef0c343c682230e0e01cc03b82590e8e096c31b860d02ed096612c830d0f1a0a5c18987bb0f021a2432a82fb0e490c4e67d830d0f1a088c0bb8706852f16143af425984461c1c186878d0f7a09640bbc1770f8d096603a80790c0e1a1466b87b484471f1c3af82230f7a207c346865904b20fec3c042598ebe1f1c11187bd0b0a0c4c3a3881f0d161b4c12c80a7052e1dbc0398077059a127c11f88710f9a10542908a8901361eaa111c30d06261d1c11181ad0f01088e186878d0ebe1614189874700ea01dc1fd8679148a1954627810103ce197c38982230f550c4e3af830d0f1a16143fd42978ebe1f1c31a8747052e1e04186878d035a120c3de4297861a1e342c280750f160cbc14b83130f5518d6186878d00e601dc3db86350c89120e19a807500f2120c62f8d7c903f01d403c8482902b0cf46c347fb80e601dc12d851f17a118d631a825a8fc3161c371c529047e20e2344c3fb0ebd0c3618687c70ebe1ef403a80790906127c344868d0d16303432c86e307f61e0423d876f0b2235f42dc832d0a5a0d443a387b797221c9233ccd0707f50c363af8585061a1d1c33c85a10c721eda33cc51f0e8d0c362c2830d0cea19e462786d107f61e043ddc0b50f5614843e6430d8f8e01e403983f90f5601d403b80b50f020c3428d87cc8f6f01cc03b825d0f9913c62788836812f126c2938a210822025c09f4349868e0d223d7c51f11191dde3bb85fe8f2f13dc0ff4783990e09da27bc0270a5212fc11e84f68d1f24844d1899f11ca25120edcb4103b600a2288cbb517720f4452f413f810204fa27bc51109ee145216cc2d90bfd047608e82fc83b7076c0ec882518010ece1a18318808f0eb41d980470f05027604e809f014e1a3a3bcc8b9020a1fea3bbcc5d0aad1d3e56884d315b9132e2d084cb0c922e02393cc5b0aad1c7617482708def12d43f046f186523482225c4f108951b260f7836a8d5b147c01a46a78b0a08bc1b585a10546079c32c8b6f04dd1a8e24f8c728c871a6c0f988ac855f19dc36e865f0b96193c19a8b5106be0abc35143cb9b5e0f2a066c3290199049e0d081268ae30c8c3a742bb8ae20aea2edc2d119251416194881e868314dc6b340618b2a01820e9c52903a501961938064857715ac15d425b8a3e096a19ec4b70a090956199825484e300641a7851b0f2d00664ba8019121a09c44a38301067a28e4496433d8b120d3c2cd86bb0caa236454f8d53155a19dc0f381010bb636140c3871c80330b8400c427184e2006600c897484e3236419e8d85068224b4199827112e90d06438834112e90cf64b78a9f0c860b34369833d0d161a9c0da881500b61f044b58149188e259a353ca9f0cee197c50c88628c8724b454f8642867b0cb446c833d045d1a8e1618ac30dae2c346018425032608021a0c34f0b12166c35c8bc70afe0cb41a08c350232251c29689731a821a9c44f42718b120d3c61a859b0a5a14bc35d89730caa09c2321c26710c518f63968066874b14742e886790d3e) (ReplayFast.packedGroup 6 0x153c4da4007801a000c00389d70a9e2762003c053001a015402b8031099e000c4b2861d0c36178c2eb86f90a0201044fc800700d20e344f840578006273c2a789d080ab015402b89a7044a272202bc22b05c9015600e89ab139608844e940538006007443f89e313f2151c17b89fe801b000c00e85ad0b52080c006887f1aaa26d44f189f900a601544e8826f0456237441e883b0a8e139a02ac01d0b5a16a40eb805680a709240fe801d13c6274412589dc8083000c337400d80a60104006800309b627e42a389fe80a70034001866f0031010600e89e3001b007400689ab000627841ea8018801b000c00685450a9e27ec26d89f3079a0062006c0030a9e26ca001c34f0005001e4e8801d13c616b42d482771376237441a83ed0115000e00c8003008200742d585a900aa26d402989e313a208ac067803100fe001c4f88385087a021c0068d31099e10a400e89e30bae176430d85e312ca022c4ec89bb053a136c06f842713fe03044fb828103161082043c429003a278c23883c1057e11dc4fe802713ee13246b8841f031e276203fc01d13c608ac1d6840307da142c4dd4055826201fa001c9b500aa27a400e89e313d609fc2d685a302860e0c4e3802f06b60924001407f81d22fac2278429037501564e8804180aa0102031c01d0452089c4d54057850a07f2020c01900821b6400e85ad0b5210a41a789b513c6014c06781fd10be09241e084cf08e211dc4fe89bf0336015c26d89d9044a018c20f89f7084e1434139406384fa04a408a82e106b20c0a02bc19b003a278c06780530b5615ac2b485ad0b4616a44ff84df0502109466880a305ae2ff40b84055809a00742d685a903fa217c0ff83b508061e0a003c063000e0f1a020c4d7000f010400389b080830f141e689ae806f0ddc1b78d0a803b007402a83010db1007602a80370ad6007402085eb0d66015c3758391052a34f202bc04103fa1acc02a846900320d3c02b866f13a20ddc23887d70d41010603f8055056a00dc00c834f13d20ddc043844f13f21e6405e8041136a11c43c887d713a221f42ff81f3134501062d585a9008102f600c856b0ad202f42704087806e15a42d4842e80ff015415a801d006e15a42d4800500fe0a0c1a78087085e17ba05ecb270cdd021e02a89e906ee006415a80bd089e0514315866f04ea11c43eb407f80aa001401b856b0ade079c1478c371a7a14b41a78c3500fe0cb445c84fd0672231203fc0050ade30d46a9832d09fa222c481405793d2279c1ea89ac80ab021c02a807f0c4616a42d68551191a0a4c1c88cb91932357402b408780aa0c0c4f2807f0ade33845138005166501fe646830303fa27340f883cf1a6e0cd44f240558ade0154149829105f9015663882e1006e32e415e8c990bd2030c02b8019069e271c4fc866f13d2136c17582f113fe27ac4df841b051a015202bc02f049200641a789f9137626d41e8879113e21e3c26880c4806f21fc10889e906ee271c1b489eb032204cc2fb856b0b52238c12482b300fe02f45f3829b14f227fc6aa826304c227644dd89d100ae134c01b80c713ea0e54298828d017a1adc1f683eb094a16dc4fe407f842204cc47182b3049227a41bb89c706d227ac0c8807f0b5615ac2b785ad0b5217bc209829b19c21f446aa826304c227644dd823713a2015c1448037018e059409d89c30bc605bc043421190fe285464681330bbe15ac2b785a919f208446728c7b05f904ce002813310fe0a8c2b585a90ada265463086c10ba22684132846b133a21b44c2413390fe15ac2d48ac9053604cc286852f13fd04ce2c5856b0b522b2415183e314f227dc28784130a5a14ec21a89f9037627d41c581330b3619ac36086730ba20f6c1f78552826727d450181330cdd01fe2b585a900fe020428a42f793f226d400c866f17c60f444f842af84762b245de417387ae21aa0abc583093e115434e40f18b02168432486770dba19342c784b5075e2b0c23983351a120e4c5a880f10a6a14cc0b9408f811e025443882cd069a340c2c3815700a109e646a85fe803309e40028018836706cc0d882ae856f115424f88a906e90abe19985fc85432a7409a427984f2236a14bc5851a2a01c213cc71d003109d62ff863d105509c603f8081196d09a616983c884bf17fc2f38b4884bb17fc655855684b7079c0bf425987e6147c45342578a361c62128c1450071017e15181e700bd093e28e87c4849b1d3c571403b8de600ec33f8a8a846f061439d818884471144256421d8d4205fa109ca750ffe09d2104c37f05420822023cb3f008d082601c874c840f097c45f417f8e4e17fa0b1c8bb040e212a09acac30dae109419a82c30cca19242e9835d06be2c4460180d3032605fa06bc52f09ca12d428d82e119e204d45538549164a2f2c36082090d4a174430f84d51756105c06b8162841f254c42c82e91195080628f86c883d72f742b28a6483c3146c3d741b98a3a2dc20d4c2cd0696084c17e407180e20aba004c071001106660388ca0831f01c4134417f80e208020b9c071031d058e038877e80ab01c402a40a380e2028a09dc0710bd904a6038820e822b01c431d40f38e0a155a077cb970a4a2e7205fc0bf0faa0efc17f40e58a3a1614221822281c708745df81e10831022666185f680df17ac1b8406d9062268c185894480b3))) (q (q (ReplayFast.packedGroup 6 0x1040ca849908b612742478149018a066c3298c5100be09ea0c5c921132e016c0b583050322307437686dd0dbe06c432086870c9e23ec68484730c0604043d287a30081016e196835914760cd449082cd0f82052402d80410322265c5ec87ef06b2062c51d40c591f605240cd8519023625142e080c4833f197c32e8687178e120208dc95f0ca6046c62882531165066e4d1895f11f6281c0a481990082056c40289448333127c5bf86cb0aba322a0c9c5850d95064624e867b0d05063e0ad8499047e06b466985cd09420d0a0c5c32d066a21c44904187823623ea0c0c32116ba1b9a0b8c171156e0ae450441718b26282a03ccc5b18ba079c03c400380061bc2068c00301a105be001848c82cb000c29f415380063482030c00300c1053e0018bd680bb000c02e414580061aaa09dc00308dd04e6001879c826b000c574413380060d8a000c003000104c6001870a8253000c1b2411580062c22089c0031635040e0018bde81e3000c6b440df800632a206bc0030e6d034e00185c4819f000c25d40c580061d12061c00303c502f60018d228147000c5f9408b800616d2044c0030af9021e2948da910e208fc31781f9086101fe0538da900730d3426c402d94b62e1c0c08b6a803b125c0204009800a001e016801900120074003400982d601fc1078787120e23441618cf114521aec35c8103020e190432a867d0c9600e45998927186229045e582e70516073c24e819b001100e667886b9178e1aec2bf80390fee19da004c52d010e0dd41d08008810f010430286d508ce253203fc16b00fe1d6c45c83351786284c5208bcb0d761b1424e8193084a19543328d1d01a60a040cc849f008219ec24c8ceb0226231203fc02f0a520ca403f8b3319e21aec35c86c50c8219545e386650eb20d740f382a304de08d465582a1120501fe67886bb0d721b145e380390542245201cc67d035a010411f852908aa1afc1068911117a07ec59b402d805a01fc00c808b007216343288086807300e43fa808881170014016800780fe24540038a968113006403f802d0b12021c6368040805b00b401c807f069e00142c480891122147c2ce4089800a318435d865509360714193888b029e04040c1814918ae1ea463086bb0d0e19f424d812f0d421fe416480d5008100e641a802d805a00e432d4087800a246c4158a1b00cd00e600c802d000a00e443d850304e900e62c486af00821fd4328402d99e21aec33e802d00060eb40e28283000a00641a7844704a20f4c00b813d08e211d4236851117e607fc02284650082127c4c086bf00cd00b60b5824906b2026c0e287ad00720d3c3158a4f15262c740168a6f040901fe00c8005117216342ff86af0ca2010424e845b19fa06e446f403982720d3c01c40698b0a01a2031c08f0ecd014e19986a68083014c002804110ee24640298d8b0d8a1ae45e3891900c6255c54e813511d90106031807f0082014c67886c50cca255c43b82ad06ba0cb44388333127501fe031802e8083018c017807f03ce018c020800b00a6035c0f3851b00820ca467886c10ba21aec1a780630afe021c0f988cd11de1134133823f1181021e422884710d101fe0298cf10d82174431286bb0d360d3c0318041005e14a403f8087119a23bc4228597096e0ab40cf851b0ab208cc29684cd0872080c28784e3073a1c545f240878896014a03fc0530dd233c2031c053000a018c49d807f08f62464455887700a616243aa86bb0c822e44476407f80c624ec23d891911da014c2c488770eaa1aec320804115f62062031c8ed10ee014c03188ab03de13fc6a9406390ee014c27f8053008231845568d530d7604040f38655030e36ec5a4405986460b341a683170f82090c0a980c080af14b4297808880ab13cc1d2404180a6018c020805519e2016435886bd0d7615fc3e4851b00ae01c444d893a80ab33c435d806300aa202c10788b712ad01c62bf86bb0d721b1433b8bc70cca2d5c367406b8642076a034c0f100e10166002882680af0fcc59d88aa80ab015423d806900ae33c435d834f07e624ec162805880d3015c031ccf10d760fcc4764057933e23c402b893d10520b1428d8db11319015e23d80558082014e4cf84a311e1010600289190f3e23b41618058806312fc011824505a609a46b28aee803b001400e880f0b1a083c46882c3020a2a1c27f885a803b001400e803100822d6422440418cc21af45e14031800a0ee200ec3350b1a15fc2cd8c350d761b14332835d0a8219da006c00317be09d2001c6d9028a000a003c7791229000e0068003003a014c267804100aa001c4d589db13a6075453f861b0bae01ac28089e2800f01540208053099e0034001801d0b5a16a400381fd050a073401881d500ae275c105861b0bae01ac28089f880af1e4400c4031800600c202ac00d00aa015c118822513b1015600e800d13a6018c4f140418006007402081fd03b2321412481ff009a01544f089ab137201fc4ef405580aa01040ec81ff009a07f41248c85001a000c034822513ae26dc4ea807f87ea0f4450b406980aa003402bc9a900c626d202ac041190a000c0ec81ff009a07f41248055006216a42d5841100ae0e144f740578a9e27c403485d90bc633044dd4055803a27844d589b913be10b40344041803a001c1a789e2800f000c00380319366) (ReplayFast.packedGroup 6 0xf043a58623018605343cd802c804f0eec1cb852914f1005621d80cf00c1004600880090b3200540a18027059a11ec09081351a0a13ac0fb81cb09f603840748019005e029c02383d2804f050c0088009004e00dc1a38286806f050401381c10392050c0088009024a00dc1968613007604d458f845d022a035c020836706de00641a781b1007e011c077403f99e21b0c34a86bb0c821f2c10e403b86de0bcc54683bf069213bc14c8a7500761db41364037803204dc0e081c900220024092834f002a06c462c8d63196a03ec01b849d1a1e0efc55980c1143e0c1c231403799e21aec1a7822300ce095c13a4027828600440048cf10d761904092834f002a06c4275873303ee0d4c6b18cb50656009c0938d0f09de12742b980cd0446096c699402788e2136c340401180120054062803709d6004403f80db01ce1532008c011002a00dc3998217006e005439983530012050c6b14011802a00dc39980c5001200440118027059e00fc0ee81d701ae0bf40358352807f00241678015006e1ccc27580d1018a029c32d852b023a068427d88b4806f03140048125002a0c040e4803f00220b3c61980371aaa325404e8662807f002418080c519e21b0c34a86bb0c8200540d880d31ae60b0407281e7007e013416c84b10ed20062072c301014e196c295809906da0ef413b40d380120c0406982d11ae5034e0e480090602034406280a7024a0d3c00a8029057607fc32d852b06da358c1a4837306de00641dd83dd0412143a068c0c5014e005410940c5801233c435d8609002a06c406280d1093a1cc402080e501a6127c2ff8067105604140bd40e5893e13c467886bb0cfa19041a785ff00ce03fc3f140d199e21b0c34a86bb0cfa19041a780150362039427880d1095a17fc03380ff8c1604ba072ccf10d861a5435d8641095a03562ff806710561a8454040d389821f92068c4ad0fc503361a782230bfe18f413a84f10fc5031600a865a80731f64020401580120344069801500ce33c435d867d067e010400c8cd9018900560e2803901a600540d485ce807303340e281c30072034e2ff855700ce033467886bb0cfa1954320834f038a06c406284f107c20354069837500f225f40d9894a81ab17fc320817f09862d2201cc0150071031606881b1038a33c43628665018a256c166835f065a050c68240d1819a06c40e28cf10d861a543e5804109321f2428c814e819b07140d885b30646029c0be80d109e20334069c629113103361a780cc81a30d3c06280cd84461274675849f00810316314895a80db0e8c00c405f886a343202dc05b1242017c062806d0082116c41889450672164400c88fb00be25144cb81051b72043424b83a680b7016c00c89a300be251447d80d108b620c44cb8d7f1b72191c1ce83a70d2a145a02dc9a311f6017c4a2804100b620c40a5899680b7016c4af8301024a00644d188fb00be251419381c5132e10fc0d289870202303c1cf40c580be251449083390b22268c47d82c50b0a016c4af80c500821a3c4cb81571afa146422a84b30dba19543438cab0ec61b1a02fc8fb01a6248402f80cc81a7016c23d895e80bf017c02d895f08f624840208683132e11544d188fb0586281c2c880d3047e14a402b85b90dba1a1c2b386c7096608e2069c8fb019b03fc45940cb86a208fc2948513188a18ca02fc0b50199016e47d8359005e017c0c5805b047e20c4065804106b2268c341880919ba05d449081491b4d017e02f805b928a032c020835900b620c4404849480b725141ac8a3b00b6035445940cd819603344af40cb81a6039419a8921065a03441ac8809106223ec4cb81870196152c0a4875311b9039606889a31062281c0c38b0281a7251447d835901a2062c4048cca81a31264062895f140e23ec06980e5128a28ec06840e5818a017c4af40d5858a30ac44040d388b623ec06280d304f6035460b89451476052408d40d3818a016c4af40a3814607fa068c2c517c20dac0c985a10726313c32481b1061217f412583291165031606880e51242031444387cf080a1cfc06940e5818a03540aa8944818b034419384990f9e03144a2815b0fda09a40e2810b008600a2068c0e5093205640e287ad020223ec4a281030f9e05dc19681a30fa203442348aa482b3056c0e282ca81cb23ec3e789870fd203940c7894481cb22040e289a3064e12643e780e5156a14b429781010bee2dd423281bd0abe05640e9418b906204144cb41878fde02d43f44177813630fc4648149046a0dec37e40cd91f60334418847b12420b0c3f48db1132d033644088fb063e1f3c23d8921030e2064294818f047e1e5c27b8d3f012a033463381770e360da41204187916609ec01a410d987e31740a4863f0baa123a07fc6ad1101031613d88fb11ae0daa02dc05f128a016c06288fb014e14a43f486a6818b017c4a2805b030d017e02f805b0f9e06440c5805b1166031413d8a07054d03160c8805b0a4e035402080c506be197c32e8687178e16fc2de852d0aba2bc46cb847e818b126c02f82cd0646166402d83590f9e06c407f810d018a01740c1826901ed062e166818f1a06023c02081490a9a067c612405f9242017c0c5894480bf164402d89a3140e23ec02f849f16fe35f43df8c150a321b7437281e704a6195445980a70ec9017e47d805b06b2)) (q (ReplayFast.packedGroup 6 0x14a466483d714ee02ea0a0c4dd0a6e17bc0b483250b4a0e1c29c84dd06ae0c942d28bb2827b14b429781ed021504e62c7810a826f146c000403f893a00fa09ac4c5003104be1548038824f0c84294823f00ae0fcc17186dd0d0a04641eb84850292340c18d82cd065a310c05e41199b0e0b1c25b832d0232042a092c03b093e049461e80be824b04940c6849f047e14a423d8057017a16442dc86dd07e60002092c03b036a127c503824f019e14ac11f80570002146c1f986a30dba04861968333158602fc43880bc80a7014c03140e1940e0cb4166831d0b422f840a4860f00d603840bc405b80ce083c58180148003000402d40578002015a08ec00102c5046e00084ae822f000422c4115800208b2089c00107fd043e000862c821b0004395410b800217da084c00111b9040e000821e81ff000422f401f8002007a07dc001102d03be000880281db00043cc40e980021fa2073c0010fdd03960008b8881c3000451840df8002353a06dc0010ec1035e000892881ab00044ae40d3800225ea068c0011149033e00088e0819b00044c140cb80021f7a062c0011035030e000882e817f000446340bd800222ea05dc00111d102de00089088157000448b40a3800221f204ec001115d0256000889c811f000448e4089800224ca03fc001112d01e6000893880e30004449406b80022042031c001100d01660008856809f0004437404b8002223a023c001107d00ee00087f280730004425403780022172013c001109d008e00087fc8043000443a40158002208a005c685178e2ec460e40098b961b2c6068c4f00f1001e1dd83dd073500161668088800300240038021000200e40058001006e13fc63086b9178e1af400480050afe005468989851aa22532005c3290936026c00580230c4e07fc0268049004e06ba01cc001006e13fc63086b9178e1b042e880210012001c002803b009600e44a180470aad012e00080050bfe23e4023c52f154e299c023403b800e008401b84ff00120004002804b009e00e401d404f8bfe253c47c404b804200240038005126200e446f40238a5212fc2af823d055e3512010c037004213fc28f812e804300840048001006e001405b88b0804320d42938009000a33c436186950d761a1c33e8641069e001c00080370afe00bc10e867703c21fe412c8d6d1162008c2978619056e0cb424e8381008100460ef821904363652004c00706460004004847b1b56004429481ad047e018c0478b5d0c4e153414d8cf90c4632e419e87db08110046004847b005d001e0028007069e0004008810f14e2006409e825107a632ec07740118042196c0088125069e012c002827500460cb44388251028e0c045ff872d18fd012e002800111f233c435c8bc70d7a15fc3e9849d1a26237c2ff803f893e00fa010c001006e0014010888d187223e2010c02f006e13fc63086bb0c8200140258407000e0014000803703de22c4297847b112a35fc010404b806e13fc00080051aa6222c0258c39112211ec44a404b923e11ec4a1403b8aae250c4a78930804300145d688a68003000400440158afe0be42e5400180020b3c1668cf10d76190435e84b70afe00542938021043a091c1f280410b96099412c4021802a0d04000801905a20b342bd834f000a00840b08275088a228c020402185a20b3c08185c1110e07fc1c784690f09005641a852900020b4416782cd0af633c435d86410b2e0d3c25b800504be196c0b5801506b20a0c0f3816f03fe01140108c5b12621dec1db40218d861a5400288e711be09946d9853d0081003604485871b0e35d41908d87047e044a000c0210076029c1a08527096e09c406b804101e2165c044845319e21aec3208001015218bc02c849b013606bc080829f0eed0006010803b009e029c1a08527096e09c406b804101e2165c044845319e20304006823f047a05a40008059093614140258b4280b31ae45e386bb0d0e1904002879300ce17fc41581050eed003602784b704e20d040608527008233c435c8bc70d761a1c1a78005188a17043c9800c809f12dc13880ab017608ec432403b80420d0425b827101ae165c0448453007633c435d8641000a08742ff86a101aa0c8c02c82df093602ac048810105b500ee29384b700820a7c6784021906a12dc06b80df0b2e02246d684f70002196c25b8529004221440788095002a0a0c6a18049038a019201ccc610d7619543208d5300f2228201bc33b19e21af42a18cf1000a1b14332803910b600dc002881309d200ec42640398d722f1c0028721006e00e440980b501960de40204037800a00dc42a8873160e2a5c3e487dd02020cec0f48812808f127401fc861008100ee678889b00e100e6002887a806f0014424402d817a0592013c0270e1e02640ff402b8a56103440e840a804f08f43b8402399e21ae45e3834f179630a4534852d0071005e1528330802b00541a78250802b196c1d68447003200440928599069e0b8401780a707a61e5400b813d08da05c408b80ed0bf217cc013882d009e0054011802505a2115c2ed811f02a202fc09c8b94804f00bc124816b088e006467886bb0cfa0d3c17080a300561ad404a810909321bfc0208cd9088100562238019024a0eb41a7879505c20f4c09e8171022e2ff42ee801708da11c40178599105a013c00a82bf004e) (q (ReplayFast.packedGroup 6 0x1140c04023847e14a455480010b020154019832d006a00e42c7810b016a366429c82d505a601f40d58061013203a4011805a807300d40198d2f00aa08fc2948aa900020c8401c80c909f2079c02284b90b3e02d4078810a807300d401987eb065a015411f80010b02065c625857900f606dc0748800806b00cc6978bf10a9900ce02a823f06420b1c1a886570636142416a8013006602a4158814d0b82054a019c54d0642048415e4013847e195c16982d506a20b1c2198321063614a45548035007205440098099027d004e04f8013006500e611f865705aa0d44163843306420c6c294811105622f9c0ab84f8806b08fc32b82d506420c6c16380a9011a0ac40a7859e804701542c186770cbe00ac011810518c6036405b401f800e007a00ec01d02ae102a00fc02f08f6007a011c023052e01aa00fc035003e002c28f88bf03ea000201ac047022a002a00fc00b01fe045c28f80350195006606981050189002e005803b026e012c50386d30d2a17fc00f80190955007e09b8a070da21744254849f0072058c00f8709019d00e609b812f0aa9007e0b1801e801701bc00585ff007204dc50386d30d2a12c401f8278807304dc503824f019e05bc23d85910179002e2ff8137140e1b2c3698695063e02ec0258455093e2fbc13c847b017a002c08480391a5615e403a406f940e05840c64019803217fa031c063020a01e201ec137000e00f401b818d01ae01a60b2836a807b04f45038069000e00f40818333022a02fa01ecc4d02721b2c5e38c4d0aba00f2034c13d093e019c2c1849b019a16bc00385570a3a1b2c62780d5066616cc2ff825d045e1a9c1b5824b0139010e1748058807b16bc5ed81730b7d00462c1848a800f01a419181c5000e050c09e809b04d23624021866c800f0154008807100de11ec0ef84b70052000429185810936149c65b8007007a0f5c0a48aaa80e3015400884b703fa0794037849b0a4e221c1388007023e051418a84b880df03b41a780728023015423d8011021604240fe8001005221fc59e86f7023901060198cb2805300a402a8019013900a602a809d0052010424f806f0d2601c4068849b000e05243d286870d2212aa038c00100aa0274014849f0d260ea460d40418052015404e849f00aa00a429380d101ca000434983a918360272014c05500520004349852701a20ea4037813d01ca14640a1847b00e20c8c093804102b212741eb850707ee0c6c2b0867480e7111c08481fd16a901be02a809500aa01ca02ec3a902cd00f602e803d0215017625b80bb0052019c24f80550d26147c19185850d962f1c02e83d70a1e14b42dc85bf19b6164419681490f6202aa02ec0550d26147c2c280290b421924033849f17b615945d78020807b019c014849f00aa1a4c29787d30dc2174401e80208053050c014400780aa0c8c1348aa900ba02b40e280430e220d040858571023e0144003887f073a0004073835480bb2c2c02a8119064609a40148aa902d603bc0c2804300ba109c03780a9012200cc25e839501020c6418e81330a1a0c140a2813b0216038c076824d0c062bfa040c32300aa2aa408c80ef030a010c02e842700de00a40488033072a0e64054815f030615d4096406f864609a420080a1024a0b5404b405d86460154014805d02be0d14640806e80bb04641918aa901de060c0218269010203dc08c8cb306220c8c0218aa90ae20174028859514f102061918aa9023203bc0c281830086020406e826906320df42bc82d50256018453c4081955204640608343024500a609e80290102029405780b1016618040ad4029864604f40458119005205540ad8159086e203208cc32304860c7418d857916c900a609e809b064609a408c80430ae200a208cc5c101df06fc0e3409b8282053c0ac4069805e015602a813d02860c8c11f856300060c6c04081550dc6170202ac0010a3601542c083230a5208fc6818aa90636015c2bc82cd065a1f8401586a300d1015604d80a300aa052404d81650056000427a851b01de019c32184cd0dba1a643428c970231026e015814900aa03a409483510a5a026a094c05501d205240008581065a066204dccdb0325015611f85290136126c09886fd0b8204a402a415b828604f40ad406981aa01a4047415d856205740548843079600ba0b7c1630d990456174800081970454065416981761a4c0f7802082cf16042654165800207cc0158108803f007c00041638a5a14bc085815710cd05862ff803b0056006c0254019888a00620afc47d094d057623e81668083123c020415b892201020acc4930081055e1f2804082ab0f9c020415182ba01020a7c3e90081053624380408297057c020414382b601020a0c461008104f624c8040824f116c02040e3853a038a063c0c70db5049618f83b2824314a415741119b5a0b72030c43b00c103c62c085f481b7146c08840b58642069a02acda50e3500ae09b8a070da2036c000852900aa006427983a5019e125c09e80b507ca085457584390055015609b8a0701b6015409e83e51a9210e46958aea80ab14a409b8a070da2000406780550031036e2ff8041140e000409b80db093e172c33b86cb0d2e1b7434287d3021612dc0a1852d0d461b3466d81210ab615742c88149031a049c09280bd01e205040df82cb019e007c69583b08287) (ReplayFast.packedGroup 5 0x3017604d40004003800a0034001847b000e161409b85a10c92002403380c3033a023a004c0070b0a04dc33b86a90006007c23d823f0a52002408680570b221b34616803f065a006400984431abe1532004c585026e1684324800308f60b7c6318165004d00160038585026e16843248305003a05940024007801600240808003000e0154193801100f207143d6808901e600040b280fb0752036c1fe82a3010601946998189001e3082008c00b026e01a2005c0090202001c0018585026e008405181c50f5a013c221800b002204f2005c1370006071401083270312020c03687008013001c02a813700122ad402c4009826e059445f4007803e045409b805902120daa002c0cb1569000e087802f0012000c09b80050a52001c0538052800f002409b8007020a07aa003c00b000e00140b4400b8016001c0048003002a161409b80050d261684117801b010a199431c8337040e0d82003c00700f1002e1568020801302ec0c680030056012c09b8d610cbe1dcc00580be800f083c0018015026e281c0b680ba8007043c0038029007a04dc5038003001201fc349804b02260b1403b8d25045e0e4c5ee867706d611e433286590d3e0a9408386dd0b622e6412a8cab002e031c6df854f017100260038029001200ac006c0430001002601e802b0652000c087833308f1000e0038009007a03442e08002800f092400f8007031a003406b4007800e008c09b8009055608bc19980df0112000408d805c8047001c05f80bb0ee6199409b8076802f025400b8b5b04ce0742004c02f140e008c09b80090055008e0008007008602fa005c0050015007662d806305bd00361008036800b015401182cd1a0600943b3800501ea01240184005804a153411f832100462d743b381e710e20b346818af30a52000402a800d05de188c659826b000a12dc43f802b0c4e05740ab80e9098d0036012854d047e0c840118b5d0bd200ac0068c71028d0036012876703ce153401182cd1a060c8411f8af310e214a4000805501f20bd41588031009a03ac00e80e9001a12dc43f84c6804b008c11f832110e214a402a8083004a026404680e909f20a8c070402580aa008c01282cd1a0608fc1908b5d0a522aa401880fd01f200b415d829a80630b34681823f06422d7457985291552014440a829b04d600b2012c023059a340c11f832116ba14a455480550062003c012814b0066027c0568040806714a4554802300620b3468180fd10e20bb411f8093069a021c1ef805f0a2500c611f8055064200cc01884b90fe100ce166823f10e20bbc294800d00a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18775 : (runProg 6 (evenMask 217) (s18775,get4 s18775 0) p18775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h90 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u116 := (R (R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120) u124 124)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4969 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6719,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z1957,Z3441⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z6948,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2318 u46 46) u61 61),Z3713⟩,⟨⟨Z440,(R Z5424 u112 112),Z440,Z440⟩,⟨(R u76 Z1426 76),(R (R Z7360 u28 28) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u56 Z2685 56),Z4092⟩,⟨⟨Z700,(R (R Z5732 u112 112) u114 114),Z700,Z700⟩,⟨Z1655,Z7712,Z1655,Z1655⟩,(R u62 (R u57 Z2970 57) 62),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5015 u106 106) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z6793,Z973,Z973⟩,(R u7 Z1993 7),Z3503⟩,⟨⟨Z296,(R (R Z5256 u100 100) u124 124),Z296,Z296⟩,⟨(R u71 Z1175 71),Z7056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2409 63),Z3782⟩,⟨⟨(R u76 Z525 76),(R (R Z5497 u114 114) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1535 126),Z7461,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 Z2789 62),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R u71 Z739 71),(R (R Z5838 u112 112) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,(R (R Z7761 u28 28) u116 116),Z1714,Z1714⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z4523⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5073 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1062 117),Z6822,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u56 Z2042 56),Z3564⟩,⟨⟨(R u71 Z333 71),(R Z5332 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z7174,Z1235,Z1235⟩,Z2576,Z3862⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5570 u112 112) u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1580,(R Z7502 u28 28),Z1580,Z1580⟩,(R u56 Z2882 56),(R Z4227 u112 112)⟩,⟨⟨(R u76 Z790 76),Z6266,(R u76 Z790 76),(R u76 Z790 76)⟩,(R Z1814 u100 100),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z4650 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z6884,Z1103,Z1103⟩,(R u121 Z2126 121),Z3616⟩,⟨⟨(R u71 Z365 71),(R (R Z5371 u90 90) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z7285 u116 116),Z1341,Z1341⟩,(R Z2663 u116 116),Z3884⟩,⟨⟨Z646,(R (R Z5657 u100 100) u114 114),Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7594 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2945 57),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u65 Z851 65),Z6514,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1902,Z3372,(R Z4921 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4980,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z6743,Z938,Z938⟩,Z1969,Z3452⟩,⟨⟨Z269,(R (R Z5198 u90 90) u106 106),Z269,Z269⟩,⟨(R u7 Z1146 7),Z6979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3737⟩,⟨⟨(R Z462 u12 12),(R Z5441 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7398,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2757 117),(R Z4116 u124 124)⟩,⟨⟨Z704,(R (R Z5761 u106 106) u112 112),Z704,Z704⟩,⟨(R u1 Z1663 1),(R Z7732 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5034 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z6801,Z980,Z980⟩,(R u71 Z2010 71),Z3519⟩,⟨⟨(R u71 Z320 71),(R (R Z5275 u106 106) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1195 56),Z7073,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z2463,Z3827⟩,⟨⟨(R u76 Z573 76),(R Z5519 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),(R Z7472 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z746 71),Z5978,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z7776,Z1729,Z1729⟩,(R u126 Z3204 126),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z6840 u28 28),Z1076,Z1076⟩,(R (R Z2078 u100 100) u112 112),Z3570⟩,⟨⟨(R u7 Z337 7),(R Z5341 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z7201,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2584,Z3868⟩,⟨⟨Z599,(R Z5598 u106 106),Z599,Z599⟩,⟨Z1585,Z7515,Z1585,Z1585⟩,(R u56 Z2890 56),(R Z4248 u124 124)⟩,⟨⟨(R u76 Z801 76),Z6350,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1824,Z3322,(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5140 u84 84),Z164,Z164⟩,⟨Z1114,Z6902,Z1114,Z1114⟩,(R Z2161 u46 46),Z3635⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z7297 u28 28),Z1369,Z1369⟩,Z2670,Z3931⟩,⟨⟨Z651,(R (R (R Z5670 u100 100) u106 106) u124 124),Z651,Z651⟩,⟨Z1637,(R Z7616 u116 116),Z1637,Z1637⟩,(R u121 Z2949 121),Z4340⟩,⟨⟨Z866,(R (R Z6562 u28 28) u116 116),Z866,Z866⟩,(R u117 Z1914 117),Z3378,(R Z4938 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4989 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z6762 u116 116),Z954,Z954⟩,Z1976,Z3469⟩,⟨⟨Z288,(R Z5216 u114 114),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z6992 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2345 u125 125),Z3759⟩,⟨⟨Z493,(R Z5458 u114 114),Z493,Z493⟩,⟨Z1484,Z7416,Z1484,Z1484⟩,(R (R u117 Z2767 117) u125 125),(R Z4136 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5769 u106 106) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z7741 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5045 u114 114) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z6807,Z989,Z989⟩,(R u71 Z2018 71),Z3528⟩,⟨⟨(R u71 Z325 71),(R Z5298 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R Z7128 u28 28),Z1203,Z1203⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3833⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5536 u114 114),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1555,Z7489,Z1555,Z1555⟩,(R u56 Z2831 56),Z4200⟩,⟨⟨Z758,Z6002,Z758,Z758⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7801 u116 116),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u126 Z3208 126),(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5105 u84 84) u106 106),Z88,Z88⟩,⟨Z1088,Z6856,Z1088,Z1088⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3579⟩,⟨⟨(R u7 Z341 7),(R (R Z5346 u90 90) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z7222,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2623,Z3876⟩,⟨⟨Z626,(R (R Z5610 u106 106) u112 112),Z626,Z626⟩,⟨(R Z1602 u127 127),Z7547,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R u56 Z2899 56) u64 64),(R Z4271 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z6394 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1831,Z3335,(R Z4703 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5150 u84 84) u106 106) u112 112),Z194,Z194⟩,⟨Z1125,Z6921,Z1125,Z1125⟩,(R u108 (R u107 Z2220 107) 108),Z3661⟩,⟨⟨(R u1 Z396 1),(R (R Z5395 u90 90) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,Z7308,Z1375,Z1375⟩,(R u56 Z2677 56),Z4056⟩,⟨⟨Z657,(R (R (R Z5691 u100 100) u112 112) u124 124),Z657,Z657⟩,⟨Z1641,Z7636,Z1641,Z1641⟩,(R u121 Z2955 121),(R Z4364 u124 124)⟩,⟨⟨Z877,(R Z6622 u116 116),Z877,Z877⟩,Z1931,Z3386,(R (R Z4946 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5006 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z6781,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u7 Z1986 7),Z3491⟩,⟨⟨Z292,(R Z5240 u112 112),Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z7029 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2384 126),Z3775⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5482 u114 114),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1496 u125 125),(R Z7444 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2772,(R Z4160 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5817 u112 112) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z7747 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5066 u84 84) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),Z6815,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2030,Z3534⟩,⟨⟨(R u71 Z329 71),(R (R Z5321 u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7150 u116 116),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2547 121),Z3858⟩,⟨⟨(R u76 Z586 76),(R (R Z5549 u106 106) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u63 Z1566 63),Z7496,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u117 Z2864 117),(R Z4215 u106 106)⟩,⟨⟨(R Z779 u12 12),Z6058,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1787 u43 43),(R Z7846 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5117 u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1099,(R Z6867 u116 116),Z1099,Z1099⟩,(R u57 Z2093 57),Z3596⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5357 u90 90) u100 100) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7255 u28 28) u116 116),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2655,Z3880⟩,⟨⟨Z632,(R Z5630 u124 124),Z632,Z632⟩,⟨Z1606,Z7567,Z1606,Z1606⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z6442 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1893,Z3352,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5170 u84 84) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z6934,Z1129,Z1129⟩,(R u108 (R u107 Z2225 107) 108),Z3675⟩,⟨⟨(R u65 Z424 65),(R (R Z5403 u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z7346,Z1390,Z1390⟩,Z2681,(R Z4074 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5711 u106 106) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1650,Z7668,Z1650,Z1650⟩,(R u121 Z2962 121),Z4392⟩,⟨⟨Z887,(R Z6682 u116 116),Z887,Z887⟩,(R Z1948 u46 46),Z3424,(R Z4959 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4972 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z6724,Z917,Z917⟩,Z1963,Z3445⟩,⟨⟨Z247,(R (R Z5185 u84 84) u124 124),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z6949 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2319 u46 46) u61 61),Z3715⟩,⟨⟨Z450,(R Z5425 u114 114),Z450,Z450⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z7370,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2686,(R Z4099 u114 114)⟩,⟨⟨Z701,(R (R Z5736 u112 112) u124 124),Z701,Z701⟩,⟨Z1656,Z7713,Z1656,Z1656⟩,(R u62 (R u57 Z2971 57) 62),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5019 u106 106) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,Z6794,Z974,Z974⟩,(R u7 Z1995 7),Z3505⟩,⟨⟨(R u7 Z317 7),(R Z5262 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z7058 u28 28),Z1182,Z1182⟩,(R u107 Z2438 107),Z3784⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5511 u106 106),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u126 Z1536 126),Z7463,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 Z2790 62),(R Z4171 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R (R Z7766 u28 28) u116 116),Z1723,Z1723⟩,(R u126 Z3200 126),Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5075 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R Z6829 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u56 Z2044 56),Z3566⟩,⟨⟨Z334,(R (R Z5333 u90 90) u112 112),Z334,Z334⟩,⟨(R u57 Z1239 57),Z7181,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2579,Z3863⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5572 u114 114),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1581,Z7503,Z1581,Z1581⟩,(R u56 Z2884 56),(R Z4231 u114 114)⟩,⟨⟨(R u76 Z795 76),(R Z6286 u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1819,Z3317,(R (R Z4651 u112 112) u114 114)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5132 u84 84) u100 100) u114 114),Z141,Z141⟩,⟨Z1105,Z6889,Z1105,Z1105⟩,(R u121 Z2128 121),Z3618⟩,⟨⟨(R u71 Z366 71),(R (R Z5374 u90 90) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z7286,Z1358,Z1358⟩,Z2665,Z3885⟩,⟨⟨Z647,(R (R Z5661 u100 100) u124 124),Z647,Z647⟩,⟨Z1633,(R (R Z7595 u28 28) u116 116),Z1633,Z1633⟩,(R u57 Z2946 57),Z4316⟩,⟨⟨(R u65 Z853 65),(R Z6526 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u117 Z1903 117),Z3373,(R Z4930 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4983,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z6746 u116 116),Z940,Z940⟩,Z1971,Z3454⟩,⟨⟨Z270,(R (R Z5201 u90 90) u112 112),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z6982 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2339,Z3739⟩,⟨⟨(R u76 Z467 76),(R (R Z5444 u100 100) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7399,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u117 Z2758 117),(R Z4124 u84 84)⟩,⟨⟨Z705,(R (R Z5762 u106 106) u114 114),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z7733 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3020 57),Z4450⟩⟩,⟨⟨⟨Z35,(R (R Z5036 u112 112) u114 114),Z35,Z35⟩,⟨Z982,Z6803,Z982,Z982⟩,(R u71 Z2012 71),Z3521⟩,⟨⟨(R u71 Z321 71),(R Z5286 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1197 56),Z7090,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3828⟩,⟨⟨(R u76 Z575 76),(R Z5521 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1547 u90 90),Z7473,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u126 Z2818 126),(R Z4192 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,Z7777,Z1735,Z1735⟩,(R u126 Z3205 126),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z6841 u28 28),Z1077,Z1077⟩,(R (R Z2079 u100 100) u120 120),Z3572⟩,⟨⟨(R u7 Z338 7),(R (R Z5342 u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z7203,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2585,Z3873⟩,⟨⟨Z609,(R Z5601 u112 112),Z609,Z609⟩,⟨Z1590,(R Z7520 u116 116),Z1590,Z1590⟩,(R u56 Z2891 56),(R Z4256 u90 90)⟩,⟨⟨(R Z808 u112 112),Z6358,(R Z808 u112 112),(R Z808 u112 112)⟩,Z1825,Z3323,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5141 u84 84) u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1118,Z6918,Z1118,Z1118⟩,(R (R Z2162 u44 44) u46 46),Z3644⟩,⟨⟨(R u71 Z370 71),(R (R Z5390 u90 90) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z7298,Z1372,Z1372⟩,(R u56 Z2671 56),(R Z3947 u112 112)⟩,⟨⟨Z652,(R (R Z5681 u100 100) u114 114),Z652,Z652⟩,⟨Z1638,(R Z7625 u116 116),Z1638,Z1638⟩,(R u121 Z2951 121),(R Z4347 u114 114)⟩,⟨⟨Z868,(R Z6594 u116 116),Z868,Z868⟩,Z1919,Z3382,(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4995 u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z6772,Z961,Z961⟩,Z1977,Z3470⟩,⟨⟨Z289,(R Z5220 u124 124),Z289,Z289⟩,⟨(R u71 Z1163 71),(R (R Z6999 u28 28) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2346 u125 125),Z3760⟩,⟨⟨(R Z514 u12 12),(R (R Z5466 u106 106) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,(R Z7421 u116 116),Z1487,Z1487⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z7743 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3033 57),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5058 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z992 u28 28),(R Z6808 u28 28),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u71 Z2019 71),Z3530⟩,⟨⟨(R u71 Z326 71),(R (R Z5301 u114 114) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z7135 u28 28) u116 116),Z1210,Z1210⟩,Z2507,Z3835⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5540 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u63 Z1557 63),Z7490,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 Z2842 63),(R Z4206 u100 100)⟩,⟨⟨Z768,Z6010,Z768,Z768⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z7810 u116 116),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u126 Z3209 126),(R (R Z4567 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5108 u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,Z6858,Z1089,Z1089⟩,Z2083,Z3589⟩,⟨⟨(R u7 Z342 7),(R (R Z5350 u90 90) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z7246 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2632,Z3877⟩,⟨⟨Z628,(R (R Z5611 u106 106) u114 114),Z628,Z628⟩,⟨(R Z1603 u127 127),(R Z7550 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R u56 Z2900 56) u64 64),(R Z4272 u90 90)⟩,⟨⟨(R u1 Z823 1),Z6406,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1834,Z3339,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5151 u84 84) u106 106) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R Z6922 u28 28),Z1126,Z1126⟩,(R u108 (R u107 Z2222 107) 108),Z3663⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5397 u90 90) u112 112) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z7309,Z1378,Z1378⟩,(R u56 Z2678 56),(R Z4060 u90 90)⟩,⟨⟨Z663,(R (R Z5693 u100 100) u114 114),Z663,Z663⟩,⟨Z1642,(R Z7641 u116 116),Z1642,Z1642⟩,(R u121 Z2956 121),(R Z4374 u100 100)⟩,⟨⟨Z879,Z6634,Z879,Z879⟩,Z1934,Z3388,(R (R Z4950 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5010 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z6786,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u7 Z1987 7),Z3498⟩,⟨⟨Z293,(R Z5241 u114 114),Z293,Z293⟩,⟨(R u71 Z1171 71),Z7037,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2394 126),Z3776⟩,⟨⟨(R Z519 u43 43),(R (R Z5488 u112 112) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1497 u125 125),(R Z7446 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5821 u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z7749 u28 28),Z1706,Z1706⟩,(R (R Z3092 u44 44) u64 64),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5067 u84 84) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R Z6816 u116 116),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2035,Z3545⟩,⟨⟨(R u71 Z330 71),(R (R Z5325 u90 90) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7153,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5560 u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u63 Z1571 63),Z7498,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2876 u120 120) u127 127),(R Z4216 u106 106)⟩,⟨⟨(R Z780 u12 12),(R Z6094 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u107 Z1802 107),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5121 u84 84) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R Z6876 u116 116),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u121 (R u107 Z2121 107) 121),Z3611⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7270 u116 116),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2658,Z3881⟩,⟨⟨Z635,(R (R Z5632 u112 112) u114 114),Z635,Z635⟩,⟨Z1614,(R Z7578 u28 28),Z1614,Z1614⟩,(R u57 Z2939 57),(R (R Z4289 u90 90) u114 114)⟩,⟨⟨(R u65 Z845 65),Z6450,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1894 u53 53),Z3353,(R (R Z4914 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5172 u84 84) u112 112) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6937,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2241 107),Z3677⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z7353 u28 28),Z1391,Z1391⟩,Z2682,Z4079⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5715 u106 106) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1652,(R (R Z7695 u28 28) u116 116),Z1652,Z1652⟩,(R u121 Z2963 121),(R Z4397 u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6686,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z1949 u46 46),Z3425,(R Z4960 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4973 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z6740,Z919,Z919⟩,Z1965,Z3446⟩,⟨⟨Z267,(R Z5193 u90 90),Z267,Z267⟩,⟨(R u7 Z1143 7),Z6950,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2320 u46 46) u61 61),Z3733⟩,⟨⟨Z459,(R Z5429 u124 124),Z459,Z459⟩,⟨Z1447,Z7377,Z1447,Z1447⟩,(R u117 Z2746 117),(R Z4113 u124 124)⟩,⟨⟨Z702,(R Z5738 u114 114),Z702,Z702⟩,⟨Z1657,(R Z7716 u116 116),Z1657,Z1657⟩,(R u62 (R u57 Z2972 57) 62),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5029 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z6795,Z976,Z976⟩,(R u7 Z1997 7),Z3512⟩,⟨⟨(R u71 Z318 71),(R Z5266 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),Z7059,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u107 Z2440 107),Z3789⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5514 u112 112),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u126 Z1541 126),Z7468,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2792 62),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z5855 u114 114) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R Z7768 u28 28) u116 116),Z1724,Z1724⟩,(R u126 Z3202 126),(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5080 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),Z6832,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u56 Z2047 56),Z3568⟩,⟨⟨(R u7 Z335 7),(R (R Z5334 u90 90) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z7195,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2581,Z3864⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5575 u114 114) u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1582,(R Z7512 u28 28),Z1582,Z1582⟩,(R u56 Z2885 56),(R Z4232 u114 114)⟩,⟨⟨(R u76 Z796 76),Z6322,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1821,Z3319,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5136 u84 84) u100 100) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,Z6892,Z1108,Z1108⟩,(R (R Z2157 u44 44) u46 46),Z3619⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z7294,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u56 Z2667 56),Z3886⟩,⟨⟨Z649,(R (R (R Z5665 u100 100) u106 106) u112 112),Z649,Z649⟩,⟨Z1634,Z7605,Z1634,Z1634⟩,(R u57 Z2947 57),(R Z4322 u100 100)⟩,⟨⟨Z859,(R Z6534 u28 28),Z859,Z859⟩,(R u117 Z1905 117),Z3375,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4984 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z6752,Z941,Z941⟩,Z1974,Z3456⟩,⟨⟨Z285,(R (R Z5202 u90 90) u114 114),Z285,Z285⟩,⟨(R u7 Z1149 7),Z6983,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2342 u125 125),Z3741⟩,⟨⟨(R u76 Z477 76),(R (R Z5448 u100 100) u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7404,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u117 Z2761 117),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5766 u106 106) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z7736 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3022 57),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5037 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z6804 u116 116),Z983,Z983⟩,(R u71 Z2013 71),Z3522⟩,⟨⟨(R u71 Z322 71),(R (R Z5292 u112 112) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1200 56),Z7102,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3829⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5526 u100 100) u114 114),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1553,(R Z7481 u116 116),Z1553,Z1553⟩,Z2825,Z4196⟩,⟨⟨(R u71 Z751 71),(R Z5990 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z7798,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R u126 Z3206 126),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5096 u84 84) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z6843 u28 28),Z1079,Z1079⟩,(R (R Z2080 u112 112) u120 120),Z3574⟩,⟨⟨(R u7 Z339 7),(R Z5344 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R Z7205 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2586,Z3874⟩,⟨⟨Z620,(R Z5602 u114 114),Z620,Z620⟩,⟨Z1591,(R Z7522 u28 28),Z1591,Z1591⟩,(R u56 Z2894 56),(R Z4260 u90 90)⟩,⟨⟨Z811,(R Z6362 u28 28),Z811,Z811⟩,Z1828,Z3326,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5142 u84 84) u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1123,Z6919,Z1123,Z1123⟩,(R u108 (R u107 Z2217 107) 108),Z3645⟩,⟨⟨(R u1 Z389 1),(R (R Z5391 u90 90) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z7300,Z1373,Z1373⟩,(R u56 Z2673 56),(R Z4052 u84 84)⟩,⟨⟨Z653,(R (R Z5685 u100 100) u124 124),Z653,Z653⟩,⟨Z1639,(R Z7630 u116 116),Z1639,Z1639⟩,(R u121 Z2952 121),(R Z4348 u114 114)⟩,⟨⟨Z873,Z6602,Z873,Z873⟩,Z1924,Z3384,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4996 u100 100) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z6779,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u7 Z1981 7),Z3471⟩,⟨⟨Z290,(R Z5229 u114 114),Z290,Z290⟩,⟨(R u71 Z1165 71),Z7017,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2347 u125 125),Z3762⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5467 u106 106) u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1490,Z7427,Z1490,Z1490⟩,(R (R u117 Z2770 117) u125 125),(R Z4146 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5774 u106 106) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z7745 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5060 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z6811,Z1023,Z1023⟩,(R u71 Z2022 71),Z3531⟩,⟨⟨(R u71 Z327 71),(R (R Z5315 u90 90) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z7145,Z1222,Z1222⟩,(R u57 Z2509 57),Z3837⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5544 u106 106) u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u63 Z1560 63),(R Z7491 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2843 63),Z4211⟩,⟨⟨Z774,(R Z6022 u116 116),Z774,Z774⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z7815 u116 116),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4583 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5109 u84 84) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R Z6861 u116 116),Z1095,Z1095⟩,(R u57 Z2089 57),Z3591⟩,⟨⟨(R u7 Z343 7),(R (R Z5352 u90 90) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z7249 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2634,Z3878⟩,⟨⟨Z629,(R (R Z5615 u106 106) u124 124),Z629,Z629⟩,⟨(R Z1604 u127 127),(R Z7559 u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u1 Z825 1),Z6418,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1837,Z3341,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,Z6923,Z1127,Z1127⟩,(R u108 (R u107 Z2223 107) 108),Z3671⟩,⟨⟨(R u65 Z418 65),(R (R Z5398 u90 90) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z7325,Z1386,Z1386⟩,(R u56 Z2679 56),Z4064⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1643,(R (R Z7650 u28 28) u116 116),Z1643,Z1643⟩,(R u121 Z2957 121),Z4379⟩,⟨⟨Z882,(R Z6646 u116 116),Z882,Z882⟩,Z1937,Z3413,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5013 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z6791 u116 116),Z969,Z969⟩,(R u7 Z1990 7),Z3500⟩,⟨⟨Z294,(R Z5245 u124 124),Z294,Z294⟩,⟨(R u71 Z1172 71),Z7038,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,Z3778⟩,⟨⟨(R u76 Z522 76),(R (R Z5492 u112 112) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1498 u125 125),(R (R Z7451 u28 28) u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u7 Z725 7),(R Z5823 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z7752 u28 28) u116 116),Z1712,Z1712⟩,(R (R Z3093 u28 28) u64 64),(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5068 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),Z6818,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u56 Z2036 56),Z3547⟩,⟨⟨(R u71 Z331 71),(R Z5327 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7165 u116 116),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 (R u117 Z2550 117) 121),Z3860⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5564 u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u63 Z1572 63),(R Z7499 u116 116),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u56 Z2879 56),Z4223⟩,⟨⟨(R u76 Z785 76),(R Z6162 u116 116),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u107 Z1805 107),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5125 u84 84) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),Z6877,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u121 (R u107 Z2123 107) 121),Z3614⟩,⟨⟨(R u71 Z363 71),(R (R Z5366 u90 90) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),Z7273,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R Z2660 u116 116),Z3882⟩,⟨⟨Z641,(R (R Z5636 u112 112) u124 124),Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7581,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2940 57),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z6486 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1898,Z3355,(R (R Z4915 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z6939,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3708⟩,⟨⟨(R u65 Z431 65),(R (R Z5410 u90 90) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z7355 u28 28),Z1392,Z1392⟩,(R u56 Z2683 56),Z4080⟩,⟨⟨Z681,(R Z5725 u112 112),Z681,Z681⟩,⟨Z1653,Z7698,Z1653,Z1653⟩,(R (R u121 Z2964 121) u125 125),(R Z4399 u114 114)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6702 u116 116),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R Z1950 u46 46),Z3427,(R Z4964 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4977 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z6741,Z926,Z926⟩,Z1968,Z3451⟩,⟨⟨Z268,(R Z5195 u90 90),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z6972 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2330,Z3735⟩,⟨⟨Z460,(R Z5437 u114 114),Z460,Z460⟩,⟨Z1461,Z7378,Z1461,Z1461⟩,(R u117 Z2755 117),(R Z4115 u124 124)⟩,⟨⟨Z703,(R (R Z5741 u114 114) u124 124),Z703,Z703⟩,⟨Z1658,(R Z7725 u116 116),Z1658,Z1658⟩,Z3018,(R Z4445 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5030 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,(R Z6796 u28 28),Z977,Z977⟩,(R u71 Z2007 71),Z3517⟩,⟨⟨(R u71 Z319 71),(R (R Z5271 u106 106) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z7070,Z1193,Z1193⟩,(R (R Z2451 u112 112) u127 127),Z3823⟩,⟨⟨(R u107 Z538 107),(R Z5515 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1542 126),Z7469,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u71 Z745 71),Z5974,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z7769,Z1726,Z1726⟩,(R u126 Z3203 126),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z6837 u116 116),Z1070,Z1070⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3569⟩,⟨⟨(R u7 Z336 7),(R (R Z5338 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z7200 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2582,Z3866⟩,⟨⟨(R u76 Z593 76),(R (R Z5592 u100 100) u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1584,Z7513,Z1584,Z1584⟩,(R u56 Z2888 56),(R Z4247 u124 124)⟩,⟨⟨Z798,(R Z6342 u116 116),Z798,Z798⟩,Z1822,Z3321,(R (R Z4667 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5138 u84 84) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1110,Z6901,Z1110,Z1110⟩,(R (R Z2159 u44 44) u46 46),Z3620⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z7295,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2668,(R Z3927 u100 100)⟩,⟨⟨Z650,(R (R (R Z5666 u100 100) u106 106) u114 114),Z650,Z650⟩,⟨Z1635,Z7613,Z1635,Z1635⟩,(R (R u57 Z2948 57) u61 61),(R Z4324 u100 100)⟩,⟨⟨Z864,(R Z6550 u28 28),Z864,Z864⟩,(R u117 Z1911 117),Z3376,(R Z4935 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4985 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z6757,Z942,Z942⟩,Z1975,Z3458⟩,⟨⟨Z287,(R (R Z5206 u90 90) u124 124),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z6990 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2344 u125 125),Z3756⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5452 u100 100) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1473 u61 61),(R Z7409 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R (R u117 Z2766 117) u125 125),(R Z4132 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z7739 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5040 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z6806,Z986,Z986⟩,(R u71 Z2016 71),Z3524⟩,⟨⟨(R u71 Z324 71),(R (R Z5296 u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1202 56),(R Z7126 u116 116),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R Z2478 u46 46) u64 64),Z3830⟩,⟨⟨(R u76 Z578 76),(R (R Z5530 u100 100) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1554,Z7482,Z1554,Z1554⟩,(R u63 (R u56 Z2830 56) 63),Z4199⟩,⟨⟨Z754,Z5998,Z754,Z754⟩,⟨(R (R Z1760 u100 100) u106 106),Z7800,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u126 Z3207 126),(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z5100 u84 84) u124 124),Z87,Z87⟩,⟨Z1082,(R (R Z6846 u28 28) u116 116),Z1082,Z1082⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3575⟩,⟨⟨(R u7 Z340 7),(R (R Z5345 u90 90) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z7213 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,Z3875⟩,⟨⟨Z621,(R Z5606 u124 124),Z621,Z621⟩,⟨(R Z1601 u127 127),(R (R Z7529 u28 28) u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u56 Z2897 56),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u1 Z814 1),Z6382,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1830,Z3333,(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5146 u84 84) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1124,Z6920,Z1124,Z1124⟩,(R u108 (R u107 Z2219 107) 108),Z3647⟩,⟨⟨(R u1 Z392 1),(R Z5392 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z7307,Z1374,Z1374⟩,Z2675,Z4055⟩,⟨⟨Z654,(R (R (R Z5687 u100 100) u112 112) u114 114),Z654,Z654⟩,⟨Z1640,(R Z7633 u28 28),Z1640,Z1640⟩,(R u121 Z2953 121),(R Z4363 u124 124)⟩,⟨⟨Z875,Z6610,Z875,Z875⟩,Z1927,Z3385,(R (R Z4945 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5000 u100 100) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z6780,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u7 Z1984 7),Z3472⟩,⟨⟨Z291,(R Z5233 u124 124),Z291,Z291⟩,⟨(R u71 Z1167 71),(R Z7020 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2382 126),Z3763⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5471 u106 106) u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1495 u125 125),Z7437,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R Z7746 u28 28) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3059 121),(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5063 u84 84) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z6813,Z1044,Z1044⟩,(R u71 Z2023 71),Z3533⟩,⟨⟨(R u71 Z328 71),(R (R Z5320 u90 90) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),Z7147,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5545 u106 106) u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u63 Z1563 63),Z7494,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u117 Z2863 117),Z4212⟩,⟨⟨Z778,Z6050,Z778,Z778⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z7825 u116 116),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,(R u63 Z3231 63),(R (R Z4584 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5113 u84 84) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),Z6864,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u57 Z2091 57),Z3593⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u90 90),(R Z7250 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2635,Z3879⟩,⟨⟨Z631,(R Z5626 u114 114),Z631,Z631⟩,⟨(R Z1605 u127 127),(R Z7564 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R u56 Z2903 56) u64 64),(R Z4284 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6430,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,Z3351,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5166 u84 84) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,Z6925,Z1128,Z1128⟩,(R u108 (R u107 Z2224 107) 108),Z3672⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z7332,Z1388,Z1388⟩,Z2680,Z4068⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5700 u100 100) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,Z7667,Z1649,Z1649⟩,(R u121 Z2961 121),(R Z4384 u106 106)⟩,⟨⟨Z884,(R Z6666 u116 116),Z884,Z884⟩,(R Z1945 u46 46),Z3422,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5014 u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z6792,Z971,Z971⟩,(R u7 Z1992 7),Z3501⟩,⟨⟨Z295,(R (R Z5252 u100 100) u114 114),Z295,Z295⟩,⟨(R u71 Z1174 71),Z7055,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 Z2404 63),Z3780⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5494 u114 114),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 Z1530 126),Z7454,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4167 u84 84) u114 114)⟩,⟨⟨(R u71 Z733 71),(R (R Z5826 u114 114) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1713,(R (R Z7757 u28 28) u116 116),Z1713,Z1713⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5071 u84 84) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1058 117),Z6820,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2041,Z3563⟩,⟨⟨(R u71 Z332 71),(R (R Z5330 u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7173,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u121 (R u117 Z2551 117) 121),Z3861⟩,⟨⟨(R u76 Z589 76),(R (R Z5566 u112 112) u114 114),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1574,Z7501,Z1574,Z1574⟩,(R u56 Z2881 56),Z4224⟩,⟨⟨Z787,(R Z6226 u116 116),Z787,Z787⟩,(R u107 Z1808 107),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5127 u84 84) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z6881 u116 116),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 (R u107 Z2125 107) 121),Z3615⟩,⟨⟨(R u71 Z364 71),(R (R Z5367 u90 90) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7276 u116 116),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2661 u116 116),Z3883⟩,⟨⟨Z644,(R (R Z5641 u114 114) u124 124),Z644,Z644⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7586 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2941 57),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6502,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1900 117),Z3357,(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5178 u84 84) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z6947,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2316 u46 46) u61 61),Z3710⟩,⟨⟨Z436,(R Z5419 u100 100),Z436,Z436⟩,⟨Z1393,(R Z7357 u28 28),Z1393,Z1393⟩,(R u56 Z2684 56),Z4089⟩,⟨⟨Z699,(R Z5726 u114 114),Z699,Z699⟩,⟨Z1654,Z7705,Z1654,Z1654⟩,(R u62 (R u57 Z2966 57) 62),(R Z4400 u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6710 u116 116),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z1954,Z3428,Z4966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18775 ok18775)
