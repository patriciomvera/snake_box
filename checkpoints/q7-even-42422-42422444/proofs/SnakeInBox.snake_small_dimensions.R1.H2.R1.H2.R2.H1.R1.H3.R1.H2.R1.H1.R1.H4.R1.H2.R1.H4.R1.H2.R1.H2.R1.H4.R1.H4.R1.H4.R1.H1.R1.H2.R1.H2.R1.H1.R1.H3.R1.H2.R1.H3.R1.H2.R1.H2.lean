import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s29336 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8633778871607937433624) (lf 286725) (lf 286725)) (node (lf 792726454291169416) (lf 1144031961552978006) (lf 792726454291169416) (lf 792726454291169416)) (lf 1695823) (lf 140203907735727)) (node (node (lf 10805715085) (lf 918820093944234012) (lf 10805715085) (lf 10805715085)) (node (lf 7583703085) (lf 6125039683181291503624) (lf 7583703085) (lf 7583703085)) (lf 972894631594852500) (lf 1144050110474928310)) (node (node (lf 119307817394313) (lf 9371981909726180720680) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 6125012668180596998164) (lf 34638576050203) (lf 34638576050203)) (lf 120410684874907) (lf 3457325)) (node (node (lf 2885984291) (lf 8634112153373526245428) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 7969885246033140170794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1605796) (lf 3539307))) (node (node (node (lf 73735) (lf 8264952076524132401176) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 1144042956669255786) (lf 129205167055019) (lf 129205167055019)) (lf 14966972619) (lf 7584210993)) (node (node (lf 1269907) (lf 8486276985408123666472) (lf 1269907) (lf 1269907)) (node (lf 1466419) (lf 7674728314962298044424) (lf 1466419) (lf 1466419)) (lf 14564384967) (lf 140203773386943)) (node (node (lf 981886983818403986) (lf 1008900882584829996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482925) (lf 7969876226739257507860) (lf 1482925) (lf 1482925)) (lf 123710025195735) (lf 3350935)) (node (node (lf 10773132750418941878276) (lf 8486466144289054965814) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5973270537) (lf 8781650082664010203198) (lf 5973270537) (lf 5973270537)) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 81000833945388945089052676) (lf 9371900836136794882072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234445) (lf 792721503199559712) (lf 11611234445) (lf 11611234445)) (lf 132505178579089) (lf 1007715)) (node (node (lf 86321931657363) (lf 7822239234749645635624) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187605) (lf 7305577262904345001996) (lf 3557187605) (lf 3557187605)) (lf 5973401625) (lf 3244301)) (node (node (lf 10805813389) (lf 8043618184630142189620) (lf 10805813389) (lf 10805813389)) (node (lf 139650796044462) (lf 7969885237237047148570) (lf 139650796044462) (lf 139650796044462)) (lf 53332690018385) (lf 3490125)) (node (node (lf 127005875314855) (lf 981886981401952314) (lf 127005875314855) (lf 127005875314855)) (lf 99740291233317385788735498) (lf 13355992209000575549482) (lf 83570936971271))) (node (node (node (lf 81605370723245044590002182) (lf 8264898035527627112476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 936859781019861066) (lf 7449600047) (lf 7449600047)) (lf 14698602707) (lf 2023543)) (node (node (lf 14429905049) (lf 8265096200508301541416) (lf 14429905049) (lf 14429905049)) (node (lf 16577388711) (lf 7674566187574735667212) (lf 16577388711) (lf 16577388711)) (lf 123159866687700) (lf 3473693)) (node (node (lf 53328528777241) (lf 9371900851529957670964) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 7305676355290286866468) (lf 14161600707) (lf 14161600707)) (lf 1859683) (lf 3539291)) (node (node (lf 2751782921) (lf 8634040113371674230868) (lf 2751782921) (lf 2751782921)) (lf 44535388921869) (lf 69826572574799) (lf 1035944469373550603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715371531134182948888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768366002312) (lf 1053962167626055770) (lf 96768366002312) (lf 96768366002312)) (lf 7449747535) (lf 140203773485263)) (node (node (lf 11879456905) (lf 954848890963263516) (lf 11879456905) (lf 11879456905)) (node (lf 97318524526761) (lf 6493992579054663139336) (lf 97318524526761) (lf 97318524526761)) (lf 52232775721031) (lf 1007707)) (node (node (lf 50029859676187) (lf 1144006672785539112) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104749883086422042) (lf 7969687075554907602964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 120410617757850) (lf 3473717)) (node (node (lf 11476967587) (lf 8855491096656953032756) (lf 11476967587) (lf 11476967587)) (node (lf 126457663250626) (lf 8781541988576371720240) (lf 126457663250626) (lf 126457663250626)) (lf 7449927719) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 9371756720948718764056) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944579064430763) (lf 666609718919331852) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16040845519) (lf 16175186128)) (node (node (lf 14161240211) (lf 7527082322370501181480) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 8191246156226359771144) (lf 12282405043) (lf 12282405043)) (lf 16577716439) (lf 140203706269886)) (node (node (lf 18143888236557) (lf 6863008549512073887796) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8191291198819703324692) (lf 1564735) (lf 1564735)) (lf 140202833862871) (lf 3227975)) (node (node (lf 11611218085) (lf 8634112154473037873206) (lf 11611218085) (lf 11611218085)) (node (lf 729157) (lf 7969930296323065118788) (lf 729157) (lf 729157)) (lf 8121098343) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 8265123213309972791320) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185293) (lf 855777395541000234) (lf 11611185293) (lf 11611185293)) (lf 1080978823360118928) (lf 679987)) (node (node (lf 117110136283283) (lf 8486322021404397453352) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 8191020978444014092300) (lf 12148056213) (lf 12148056213)) (lf 53332287332377) (lf 3260687)) (node (node (lf 4228128799) (lf 837768494790950964) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 6494001599448057430048) (lf 516129) (lf 516129)) (lf 1585320401457315872) (lf 3473749)) (node (node (lf 819750800968704162) (lf 1053944575440011322) (lf 819750800968704162) (lf 819750800968704162)) (lf 120410282221763) (lf 131407411962027) (lf 1035920280117379083))) (node (node (node (lf 13825851536) (lf 6715425576528734748700) (lf 13825851536) (lf 13825851536)) (node (lf 16040468655) (lf 1071971068376105040) (lf 16040468655) (lf 16040468655)) (lf 14698569875) (lf 8523800679)) (node (node (lf 14362787992) (lf 8265105207707556298792) (lf 14362787992) (lf 14362787992)) (node (lf 450601) (lf 7453250294686092181516) (lf 450601) (lf 450601)) (lf 123159866671256) (lf 3178789)) (node (node (lf 6509830161) (lf 8634040095779488186420) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 8191291207615796346916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859779) (lf 3342687)) (node (node (lf 3288670245) (lf 1008922872817385556) (lf 3288670245) (lf 3288670245)) (lf 12248998395249496195084) (lf 110620845065368920025317422) (lf 123153356161031)))) (node (node (node (node (lf 13020446866) (lf 756688308335345688) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 1035951067651424352) (lf 58827831877675) (lf 58827831877675)) (lf 6375989319) (lf 9372026984762366017742)) (node (node (lf 14027202705) (lf 981870488727535644) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 7453232278088559411208) (lf 132503030833321) (lf 132503030833321)) (lf 12618104422856315822150) (lf 69826438225983)) (node (node (lf 85232590831888008332066826) (lf 810742498980167724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824091) (lf 7305631310497920057364) (lf 12550824091) (lf 12550824091)) (lf 69825498701915) (lf 3391803)) (node (node (lf 12013854883) (lf 1144013269855305780) (lf 12013854883) (lf 12013854883)) (node (lf 5436399685) (lf 8191327243009885143088) (lf 5436399685) (lf 5436399685)) (lf 131407143526567) (lf 3359091))) (node (node (node (lf 106507) (lf 9371783742546483036184) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 792710508485935116) (lf 26941055082509) (lf 26941055082509)) (lf 62128917192781) (lf 16174940336)) (node (node (lf 46731190509587) (lf 8264952085320225423400) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 5682263784414951669772) (lf 12550856883) (lf 12550856883)) (lf 53332287348821) (lf 3227907)) (node (node (lf 1279039888305635340) (lf 8043600170231632674868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216705591) (lf 7010483408616565243930) (lf 69823216705591) (lf 69823216705591)) (lf 140202699612367) (lf 3195211)) (node (node (lf 56628540153895) (lf 1080963974181027894) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352457) (lf 8191291226307494019142) (lf 5973352457) (lf 5973352457)) (lf 843817) (lf 3359103))) (node (node (node (lf 918828892453732493) (lf 1008889887468552216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719399) (lf 936845487368699952) (lf 3288719399) (lf 3288719399)) (lf 1728595) (lf 2023603)) (node (node (lf 117110136348821) (lf 8264979106917989695528) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309031) (lf 7231817308207136849932) (lf 4228309031) (lf 4228309031)) (lf 8120967257) (lf 3195163)) (node (node (lf 6375858207) (lf 8855355988668131672116) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 7969849211738563002400) (lf 1597507) (lf 1597507)) (lf 123710025179297) (lf 3408215)) (node (node (lf 1035927981531652258) (lf 954875279242330188) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 129207314800843) (lf 130857656139946) (lf 1035926877187244043))) (node (node (node (lf 5435957261) (lf 8486313007608072929308) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 5903588682303826657288) (lf 12819226791) (lf 12819226791)) (lf 12544308436063486623764) (lf 7986798647)) (node (node (lf 10805780629) (lf 8486484150990983086120) (lf 10805780629) (lf 10805780629)) (node (lf 434201) (lf 7969786150348663422988) (lf 434201) (lf 434201)) (lf 12765696389844703002698) (lf 3227943)) (node (node (lf 123705863938193) (lf 8486484157588052852788) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704818693) (lf 8781505954281794551846) (lf 5704818693) (lf 5704818693)) (lf 15504007331) (lf 3490145)) (node (node (lf 3288670217) (lf 1080980466855444564) (lf 3288670217) (lf 3288670217)) (lf 114912724082885) (lf 132507192090855) (lf 126451891093511)))) (node (node (node (node (lf 1409392645) (lf 6862999526919656341528) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1053968764695822438) (lf 102815948431523) (lf 102815948431523)) (lf 14027448519) (lf 9372026984762097385646)) (node (node (lf 1220755) (lf 1080949680529866780) (lf 1220755) (lf 1220755)) (node (lf 1080961229026328744) (lf 8781442887394336833544) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 122610110881991) (lf 14093884496544365527102)) (node (node (lf 120409073868947) (lf 918828890037256236) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 7305676346494193844244) (lf 855786745484361882) (lf 855786745484361882)) (lf 105784551419033653416149022) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 918834387595395126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352519) (lf 8781560010671462629438) (lf 5973352519) (lf 5973352519)) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 1155085) (lf 8265096191712208519192) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 936825696159399948) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 132505178595533) (lf 958515)) (node (node (lf 46732801155093) (lf 810740299956912168) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 6272559594774731063308) (lf 12550824083) (lf 12550824083)) (lf 6510288983) (lf 3211529)) (node (node (lf 10805813403) (lf 8855256909476329340980) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866543) (lf 7969732114849716273178) (lf 140200551866543) (lf 140200551866543)) (lf 1144037465621479630) (lf 3342667)) (node (node (lf 88859811120685952352403462) (lf 9371900854828492554298) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 8781650096957661364312) (lf 58829174317131) (lf 58829174317131)) (lf 1925227) (lf 3473791))) (node (node (node (lf 385031) (lf 1080947481506611224) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 999903578733396030) (lf 4228243499) (lf 4228243499)) (lf 14430150867) (lf 135255098540210)) (node (node (lf 954862087519248530) (lf 9371783751342576058408) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819292339) (lf 7010483400919983849484) (lf 12819292339) (lf 12819292339)) (lf 123709622509781) (lf 3326235)) (node (node (lf 53328528793629) (lf 8265096207105371308084) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 8781541979780278698016) (lf 13624713411) (lf 13624713411)) (lf 123709958062240) (lf 3391835)) (node (node (lf 2751782949) (lf 1053954471044661324) (lf 2751782949) (lf 2751782949)) (lf 1053962173398221003) (lf 1957999) (lf 100063611633671))) (node (node (node (lf 3288604689) (lf 819740902141902876) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 5903624711100845686792) (lf 1450033) (lf 1450033)) (lf 117112149942421) (lf 17114783927)) (node (node (lf 14563942553) (lf 1008898683561574440) (lf 14563942553) (lf 14563942553)) (node (lf 991273) (lf 7969885229540465754124) (lf 991273) (lf 991273)) (lf 104576584825607806998102042) (lf 3195179)) (node (node (lf 123156108116120) (lf 8486511179185817124916) (lf 123156108116120) (lf 123156108116120)) (node (lf 14295867589) (lf 8191327237512327004198) (lf 14295867589) (lf 14295867589)) (lf 1851588) (lf 3391851)) (node (node (lf 97318121824421) (lf 1008923972329013334) (lf 97318121824421) (lf 97318121824421)) (lf 114362968260804) (lf 140203907735783) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 286731) (lf 702645112806801432) (lf 286731) (lf 286731)) (node (lf 96768366002340) (lf 1008926171352268890) (lf 96768366002340) (lf 96768366002340)) (lf 5436465227) (lf 140203773485287)) (node (node (lf 11879456909) (lf 8043735265026314502172) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 6493974564656153624584) (lf 62125695672337) (lf 62125695672337)) (lf 117112082825364) (lf 991321)) (node (node (lf 972865490711117960) (lf 1053934679835361320) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11585104751532957909034) (lf 7010456383720266088468) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 122060489244874) (lf 3522861)) (node (node (lf 2886000675) (lf 8855473082258443518004) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 7674755355251759988778) (lf 127008023044291) (lf 127008023044291)) (lf 1892455) (lf 3260783))) (node (node (node (lf 319495) (lf 8486313005409049673752) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 1144046255204139120) (lf 129205167022243) (lf 129205167022243)) (lf 16040714443) (lf 62129856716849)) (node (node (lf 1466515) (lf 774711502937882664) (lf 1466515) (lf 1466515)) (node (lf 3691421747) (lf 7969876220142187741192) (lf 3691421747) (lf 3691421747)) (lf 122609976631495) (lf 140204243271902)) (node (node (lf 119859250946194) (lf 1035922480349102124) (lf 119859250946194) (lf 119859250946194)) (node (lf 1482909) (lf 7969885233938512265236) (lf 1482909) (lf 1482909)) (lf 123710025195727) (lf 3408193)) (node (node (lf 11342749859) (lf 963870383869182006) (lf 11342749859) (lf 11342749859)) (node (lf 581641) (lf 7453376426261984362564) (lf 581641) (lf 581641)) (lf 1108012517094375590) (lf 3375485))) (node (node (node (lf 81000834017446539126980612) (lf 8043744270026546003992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686309) (lf 855771897982861344) (lf 11879686309) (lf 11879686309)) (lf 132506252353681) (lf 1007667)) (node (node (lf 99516071190675) (lf 7896026211044618059816) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557072917) (lf 7453151215494289850380) (lf 3557072917) (lf 3557072917)) (lf 66526426882073) (lf 3162383)) (node (node (lf 10537312397) (lf 8264979113515059462196) (lf 10537312397) (lf 10537312397)) (node (lf 139650796011694) (lf 7969903251635556663322) (lf 139650796011694) (lf 139650796011694)) (lf 53332690018337) (lf 3375445)) (node (node (lf 100617059360931) (lf 9371927876426256826426) (lf 100617059360931) (lf 100617059360931)) (lf 113813212455107) (lf 13355992209000575352874) (lf 1035913683047514123))) (node (node (node (lf 1433745) (lf 8486258964412544385052) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1071967769841221706) (lf 11879702699) (lf 11879702699)) (lf 14430134467) (lf 8523817079)) (node (node (lf 14429905043) (lf 8486457129393218813992) (lf 14429905043) (lf 14429905043)) (node (lf 1107989974220161190) (lf 7969714092754625363980) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1008925627905638552) (lf 3490077)) (node (node (lf 53328528777233) (lf 8043744285419708792884) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 8781442902787499622436) (lf 15235342531) (lf 15235342531)) (lf 7181492323) (lf 3211615)) (node (node (lf 335911) (lf 963886876543598676) (lf 335911) (lf 335911)) (lf 44535388872717) (lf 69826572574767) (lf 1035945568885194763)))) (node (node (node (node (lf 1335443) (lf 7895963151853741735960) (lf 1335443) (lf 1335443)) (node (lf 96768365985928) (lf 9371999951612480929882) (lf 96768365985928) (lf 96768365985928)) (lf 5302214727) (lf 140203773485231)) (node (node (lf 14026940553) (lf 8043744272225569259548) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 8781388844198808289288) (lf 132503030849709) (lf 132503030849709)) (lf 103367511432038939215151174) (lf 1007675)) (node (node (lf 32437539397651) (lf 6715425585324827770924) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819325099) (lf 6125039689778361270292) (lf 12819325099) (lf 12819325099)) (lf 999919527894007962) (lf 3522869)) (node (node (lf 12013838499) (lf 1053941276905127988) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121538) (lf 7969903263730184568880) (lf 126458200121538) (lf 126458200121538)) (lf 6912794663) (lf 3408241))) (node (node (node (lf 10201727113) (lf 819738703118647320) (lf 10201727113) (lf 10201727113)) (node (lf 1053944578930204834) (lf 720652914045222924) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1712209) (lf 16175186096)) (node (node (lf 1220629) (lf 7822230227550390878248) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 7969930263337716285448) (lf 12550840499) (lf 12550840499)) (lf 16577650887) (lf 1148553160883421374)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 6051252716781923729434) (lf 4228341815) (lf 4228341815)) (lf 140202833862863) (lf 3260743)) (node (node (lf 12148088997) (lf 8855473083357955145782) (lf 12148088997) (lf 12148088997)) (node (lf 5973254153) (lf 8191327254005001420868) (lf 5973254153) (lf 5973254153)) (lf 925799) (lf 3473789))) (node (node (node (lf 94568470151309) (lf 8486484142194890063896) (lf 94568470151309) (lf 94568470151309)) (node (lf 792728653582860428) (lf 999892583617118250) (lf 792728653582860428) (lf 792728653582860428)) (lf 8855446076609906966672) (lf 111830139851395718072385586)) (node (node (lf 99516339658901) (lf 8855256902879259574312) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517749035156) (lf 8781316788803793485836) (lf 99517749035156) (lf 99517749035156)) (lf 8120901717) (lf 3293455)) (node (node (lf 6375612447) (lf 9371783757939645825076) (lf 6375612447) (lf 6375612447)) (node (lf 4228259873) (lf 7010528447911373914144) (lf 4228259873) (lf 4228259873)) (lf 1585320401457250336) (lf 3490133)) (node (node (lf 1035923583082487970) (lf 9371999934020294885434) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 129206375243971) (lf 131407411765419) (lf 92367030124555))) (node (node (node (lf 1187857) (lf 6862999529118679597084) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1071978764957499486) (lf 11745452199) (lf 11745452199)) (lf 8043744303020015894674) (lf 8523800663)) (node (node (lf 14362787986) (lf 8486466136592473571368) (lf 14362787986) (lf 14362787986)) (node (lf 450585) (lf 7010555458514021908492) (lf 450585) (lf 450585)) (lf 1794139) (lf 3195173)) (node (node (lf 87046200935750735069642768) (lf 963869284357554228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 7453277330577507614758) (lf 1613893) (lf 1613893)) (lf 1859747) (lf 3375457)) (node (node (lf 2751766537) (lf 9371954912317672259668) (lf 2751766537) (lf 2751766537)) (lf 1495239061920104460) (lf 110621361578709332567638062) (lf 123153356161035)))) (node (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1053965466160939104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449731143) (lf 9372026984762366017710)) (node (node (lf 7674638256168252833928) (lf 1008892086491807772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 7969741112153366380552) (lf 132503030833297) (lf 132503030833297)) (lf 12618104422856248672326) (lf 14093884496544902529118)) (node (node (lf 85232590957989897410068490) (lf 7527091331768779194412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550758555) (lf 7453205263087864905748) (lf 12550758555) (lf 12550758555)) (lf 69825498701911) (lf 3440955)) (node (node (lf 15235080355) (lf 8264979114614571089974) (lf 15235080355) (lf 15235080355)) (node (lf 5973270597) (lf 8781532989073698357310) (lf 5973270597) (lf 5973270597)) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 221195) (lf 918817894920978456) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 855760902866583564) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 7584096337) (lf 974965)) (node (node (lf 46732801122323) (lf 8486313014205142695976) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 5903624713299868942348) (lf 12282388643) (lf 12282388643)) (lf 5973401685) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 8264961099116549947444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 7231844337501482516506) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 140202699579599) (lf 3244363)) (node (node (lf 88858040197222780681601030) (lf 1144014369366933558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 663561) (lf 8191327255104513048646) (lf 663561) (lf 663561)) (lf 991345) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 8855473066865280729112) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228259887) (lf 936845487771353136) (lf 4228259887) (lf 4228259887)) (lf 5839167571) (lf 1859795)) (node (node (lf 810733705035423890) (lf 8633913988392851816488) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7986470967) (lf 7305604284502109274124) (lf 7986470967) (lf 7986470967)) (lf 6510288921) (lf 3244315)) (node (node (lf 1318945) (lf 918833288083767348) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8781505950983259668512) (lf 5033730115) (lf 5033730115)) (lf 123710025113761) (lf 3424599)) (node (node (lf 1384489) (lf 963882478497087564) (lf 1384489) (lf 1384489)) (lf 129207314768067) (lf 130857655943338) (lf 98964099989511))) (node (node (node (lf 2214731785) (lf 8633886960198017777692) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 7305541231908302716936) (lf 16040452263) (lf 16040452263)) (lf 12544308434414017740820) (lf 7986667575)) (node (node (lf 10268876937) (lf 8855419032465845207080) (lf 10268876937) (lf 10268876937)) (node (lf 991285) (lf 7969849200743446724620) (lf 991285) (lf 991285)) (lf 12765696389844703002650) (lf 3260711)) (node (node (lf 123705863905425) (lf 8634058110177997701172) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 7453376409769309945894) (lf 117111747289283) (lf 117111747289283)) (lf 15772442819) (lf 3514795)) (node (node (lf 401449) (lf 1144030862041350228) (lf 401449) (lf 401449)) (lf 114912724082829) (lf 140203907735787) (lf 126451891093515)))) (node (node (node (node (lf 4630618117) (lf 7527082313574408159256) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1080990362460094566) (lf 129204227498147) (lf 129204227498147)) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 10403094675) (lf 1144000075715772444) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 7969849198544423469064) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 135804653084887) (lf 140204310388959)) (node (node (lf 102265051635858) (lf 954857687056285740) (lf 102265051635858) (lf 102265051635858)) (node (lf 1532085) (lf 7969759133148945661972) (lf 1532085) (lf 1532085)) (lf 105785658228184424664121374) (lf 3211583)) (node (node (lf 1351717) (lf 8265096208204882935862) (lf 1351717) (lf 1351717)) (node (lf 663623) (lf 8781587032269226901566) (lf 663623) (lf 663623)) (lf 135805189808295) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 8486457120597125791768) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 972854493581082636) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353743) (lf 974947)) (node (node (lf 46732801187861) (lf 9371756729744811786280) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 6493920523659648335884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526963769431) (lf 3227913)) (node (node (lf 10537361557) (lf 819754096281436212) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833775) (lf 7969759136447480545306) (lf 140200551833775) (lf 140200551833775)) (lf 1144037465621446862) (lf 3391821)) (node (node (lf 100616656707747) (lf 963872582892437562) (lf 100616656707747) (lf 100616656707747)) (lf 58829979623499) (lf 61030076801099) (lf 3506559))) (node (node (node (lf 385055) (lf 1143997876692516888) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1071961172771455038) (lf 7449468971) (lf 7449468971)) (lf 14698586323) (lf 991349)) (node (node (lf 954862087519273109) (lf 8486421100596199784488) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12282388647) (lf 7231844329804901122060) (lf 12282388647) (lf 12282388647)) (lf 119311441764505) (lf 3375389)) (node (node (lf 6509830175) (lf 8486457135990288580660) (lf 6509830175) (lf 6509830175)) (node (lf 14161584323) (lf 7969903254934091546656) (lf 14161584323) (lf 14161584323)) (lf 123709957996704) (lf 3440987)) (node (node (lf 3288670247) (lf 1080976068808933452) (lf 3288670247) (lf 3288670247)) (lf 1053962173263995074) (lf 62129856929895) (lf 100063611633675))) (node (node (node (lf 5436088337) (lf 7822257242551085383708) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 7674512142180183867400) (lf 62125695688749) (lf 62125695688749)) (lf 119311307415701) (lf 16577781975)) (node (node (lf 14563877001) (lf 8634112146776456478760) (lf 14563877001) (lf 14563877001)) (node (lf 991257) (lf 8191246158425383026700) (lf 991257) (lf 991257)) (lf 122610245066955) (lf 3309867)) (node (node (lf 123156108116112) (lf 8634085131775761973300) (lf 123156108116112) (lf 123156108116112)) (node (lf 116561924366530) (lf 7969849217236121141290) (lf 116561924366530) (lf 116561924366530)) (lf 1851556) (lf 3441003)) (node (node (lf 92919941079177) (lf 1035945570093285462) (lf 92919941079177) (lf 92919941079177)) (lf 114362968260748) (lf 132507192058063) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 286739) (lf 9371648634557661675544) (lf 286739) (lf 286739)) (node (lf 792726454291169416) (lf 1035947769116541018) (lf 792726454291169416) (lf 792726454291169416)) (lf 5436465223) (lf 131407411994831)) (node (node (lf 14026940557) (lf 8486457122796149047324) (lf 14026940557) (lf 14026940557)) (node (lf 7583703081) (lf 7969714090555602108424) (lf 7583703081) (lf 7583703081)) (lf 118761551593620) (lf 1040507)) (node (node (lf 1269787) (lf 1080956277599633448) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 7231817312605183361044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 122060489244826) (lf 3178801)) (node (node (lf 6644129827) (lf 1035926878395613236) (lf 6644129827) (lf 6644129827)) (node (lf 127008023109831) (lf 8191327239711350259754) (lf 127008023109831) (lf 127008023109831)) (lf 6913024039) (lf 3285391))) (node (node (node (lf 581639) (lf 8633886957998994522136) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 936823497136144392) (lf 837765199746654370) (lf 837765199746654370)) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 1728659) (lf 6715425583125804515368) (lf 1728659) (lf 1728659)) (node (lf 3959857203) (lf 7674737322161552801800) (lf 3959857203) (lf 3959857203)) (lf 14430134471) (lf 140204243271870)) (node (node (lf 1286173) (lf 1080958476622889004) (lf 1286173) (lf 1286173)) (node (lf 1417373) (lf 7969903248337021779988) (lf 1417373) (lf 1417373)) (lf 140202833862875) (lf 3522881)) (node (node (lf 11611185315) (lf 981884782378696758) (lf 11611185315) (lf 11611185315)) (node (lf 663621) (lf 7674737355146901635140) (lf 663621) (lf 663621)) (lf 1108016365720617126) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 8265105198911463276568) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 972865488294707232) (lf 97318390243469) (lf 97318390243469)) (lf 1080987069898670284) (lf 811091)) (node (node (lf 117108257235091) (lf 8043600163634562908200) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716796102272647188) (lf 7674512144379207122956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 6510288981) (lf 3211535)) (node (node (lf 720662262378037388) (lf 8486340042399976734772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019321196298414) (lf 8191291202118238208026) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 53332689952801) (lf 3391829)) (node (node (lf 127005875298467) (lf 1008908579166224442) (lf 127005875298467) (lf 127005875298467)) (lf 120410416455883) (lf 13355992207350703931434) (lf 85769960259591))) (node (node (node (lf 1695889) (lf 756690507358601244) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 972891876573773904) (lf 11879702695) (lf 11879702695)) (lf 14430134419) (lf 8121147495)) (node (node (lf 12215058578) (lf 8855392010868080934952) (lf 12215058578) (lf 12215058578)) (node (lf 450613) (lf 7453232280287582666764) (lf 450613) (lf 450613)) (lf 119311374647448) (lf 3522845)) (node (node (lf 6509830173) (lf 8265105214304626065460) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 8781505953182282924068) (lf 14161633475) (lf 14161633475)) (lf 1892579) (lf 3277151)) (node (node (lf 2751782921) (lf 9371909876321398472788) (lf 2751782921) (lf 2751782921)) (lf 1495239061920104516) (lf 69826438324327) (lf 1035947767908483083)))) (node (node (node (node (lf 1597587) (lf 8264898033328603856920) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1080983765390327898) (lf 1400875) (lf 1400875)) (lf 6375989323) (lf 140203773452495)) (node (node (lf 11879587985) (lf 963856090218020892) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 6272640657369000624136) (lf 132503030849705) (lf 132503030849705)) (lf 12618104422856315822162) (lf 25502367860)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 7010483405318030360596) (lf 12819325083) (lf 12819325083)) (lf 1826911) (lf 3309881)) (node (node (lf 15235063971) (lf 9371999930721760002100) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178887) (lf 7969930285327948841008) (lf 126458200178887) (lf 126458200178887)) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 11275468937) (lf 7822257240352062128152) (lf 11275468937) (lf 11275468937)) (node (lf 1053944579064422562) (lf 720652914447876108) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6510223437) (lf 132507124760752)) (node (node (lf 15944596496403) (lf 7896017203845363302440) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170915) (lf 8191291192222633558024) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 3162371)) (node (node (lf 18143888187405) (lf 7822239241346715402292) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341883) (lf 6125039693076896153626) (lf 8523341883) (lf 8523341883)) (lf 122610245099727) (lf 3293511)) (node (node (lf 12148121765) (lf 1035927977907241014) (lf 12148121765) (lf 12148121765)) (node (lf 565257) (lf 8781560015069509140550) (lf 565257) (lf 565257)) (lf 7584145449) (lf 3506557))) (node (node (node (lf 112160656195725) (lf 981868289704280088) (lf 112160656195725) (lf 112160656195725)) (node (lf 1433647) (lf 855780694075883568) (lf 1433647) (lf 1433647)) (lf 1080987069898670224) (lf 2023651)) (node (node (lf 117108525703317) (lf 819747499211669544) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 6125012663782550487052) (lf 1499191) (lf 1499191)) (lf 5973385241) (lf 3326223)) (node (node (lf 4228112411) (lf 8486421107193269551156) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 7969759139746015428640) (lf 401441) (lf 401441)) (lf 1585320401054597152) (lf 3539285)) (node (node (lf 1035927981128999074) (lf 1080966173204283450) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 129207314784459) (lf 129207851638955) (lf 1035922479140667403))) (node (node (node (lf 1140957193) (lf 7822230220953321111580) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 5460866824533992112136) (lf 12819226795) (lf 12819226795)) (lf 1744981) (lf 8523800631)) (node (node (lf 1253401) (lf 8855401018067335692328) (lf 1253401) (lf 1253401)) (node (lf 991287) (lf 7305703363693911605260) (lf 991287) (lf 991287)) (lf 52232909840411) (lf 3162407)) (node (node (lf 88521223381137) (lf 9371909858729212428340) (lf 88521223381137) (lf 88521223381137)) (node (lf 5704818755) (lf 7969786164642314584102) (lf 5704818755) (lf 5704818755)) (lf 15772475619) (lf 3408225)) (node (node (lf 335909) (lf 1035944470581657684) (lf 335909) (lf 335909)) (lf 1495237412451287052) (lf 110621361578709332299202606) (lf 1053968763756265483)))) (node (node (node (node (lf 2483101701) (lf 774702706844860440) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1080987063925211232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 1035913684256079900) (lf 1204243) (lf 1204243)) (node (lf 132503030800529) (lf 8781397851398063046664) (lf 132503030800529) (lf 132503030800529)) (lf 122610110882003) (lf 14093884496544902529086)) (node (node (lf 120407060603027) (lf 819749698234925100) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 7969714097152671875092) (lf 105015911276699) (lf 105015911276699)) (lf 69825364451415) (lf 3473723)) (node (node (lf 12013887651) (lf 8633913996089433210934) (lf 12013887651) (lf 12013887651)) (node (lf 581701) (lf 8781541996272953114686) (lf 581701) (lf 581701)) (lf 135805726941383) (lf 3424627))) (node (node (node (lf 352267) (lf 7896161310237346398232) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 891789699885613068) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6510223377) (lf 958563)) (node (node (lf 29139004497941) (lf 8633886966795087544360) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 6051198665889813790732) (lf 12282388627) (lf 12282388627)) (lf 66526426882133) (lf 3482023)) (node (node (lf 1279039888305586188) (lf 8486322028001467220020) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 7305631313796454940698) (lf 105015911309487) (lf 105015911309487)) (lf 1008928926708973774) (lf 3260747)) (node (node (lf 88859811084653856798556166) (lf 918836586618650682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 729097) (lf 8191327257303536304202) (lf 729097) (lf 729097)) (lf 925737) (lf 3408255))) (node (node (node (lf 647185) (lf 1035911485232824344) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 972874284790382640) (lf 7449485359) (lf 7449485359)) (lf 6107603027) (lf 1859763)) (node (node (lf 954848893111279762) (lf 8855274917277769089064) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638307680295) (lf 7969687071156861091852) (lf 34638307680295) (lf 34638307680295)) (lf 66526963769369) (lf 3277083)) (node (node (lf 18144022470681) (lf 7896161325630509187124) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033746499) (lf 7969876233336327274528) (lf 5033746499) (lf 5033746499)) (lf 123709622460577) (lf 3490135)) (node (node (lf 26940786663461) (lf 1008918474770874444) (lf 26940786663461) (lf 26940786663461)) (lf 981897982156300482) (lf 129207784521898) (lf 98964099989515))) (node (node (node (lf 3288473609) (lf 810733702887145500) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 7969624018563054534664) (lf 16040583343) (lf 16040583343)) (lf 12544308436063486509076) (lf 17114783975)) (node (node (lf 14563877013) (lf 981877085797302312) (lf 14563877013) (lf 14563877013)) (node (lf 8120606745) (lf 8781505939988143390732) (lf 8120606745) (lf 8120606745)) (lf 12765696389844702937114) (lf 3309863)) (node (node (lf 88521156264080) (lf 981883682867068980) (lf 88521156264080) (lf 88521156264080)) (node (lf 13758931139) (lf 7969885243834116915238) (lf 13758931139) (lf 13758931139)) (lf 15772442787) (lf 3539297)) (node (node (lf 3288670217) (lf 981902374564741206) (lf 3288670217) (lf 3288670217)) (lf 112713566560397) (lf 132507192090831) (lf 1144040757645852683)))) (node (node (node (node (lf 2483200005) (lf 7822230218754297856024) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1144040757646000230) (lf 129205167038635) (lf 129205167038635)) (lf 16040730831) (lf 1974385)) (node (node (lf 12013707411) (lf 6715389554328785485864) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 8781505937789120135176) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14967054551) (lf 140204310388927)) (node (node (lf 119857237680274) (lf 963864886311043116) (lf 119857237680274) (lf 119857237680274)) (node (lf 1532077) (lf 7969786154746709934100) (lf 1532077) (lf 1532077)) (lf 105785658228184424395685918) (lf 3244351)) (node (node (lf 88253503491431971867082756) (lf 8486457137089800208438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399625) (lf 8191327250706466537534) (lf 5436399625) (lf 5436399625)) (lf 1108016365720846534) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 8634031073187070640152) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 999876090942701580) (lf 11611234469) (lf 11611234469)) (lf 132506252353741) (lf 974931)) (node (node (lf 46732801122309) (lf 6863008542915004121128) (lf 46732801122309) (lf 46732801122309)) (node (lf 1482805) (lf 7010429357724455305228) (lf 1482805) (lf 1482805)) (lf 53332287348761) (lf 3178765)) (node (node (lf 10537361549) (lf 9371765743541136310324) (lf 10537361549) (lf 10537361549)) (node (lf 105015844192430) (lf 7969786158045244817434) (lf 105015844192430) (lf 105015844192430)) (lf 1144036915530088654) (lf 3440973)) (node (node (lf 127004935774371) (lf 9371909862027747311674) (lf 127004935774371) (lf 127004935774371)) (lf 99740291179273090748661770) (lf 61030076604459) (lf 3539327))) (node (node (node (lf 647199) (lf 6641584557038233780252) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 936857581996605510) (lf 4228243495) (lf 4228243495)) (lf 14295916739) (lf 958549)) (node (node (lf 12282175635) (lf 918826691014000680) (lf 12282175635) (lf 12282175635)) (node (lf 12819292327) (lf 7305631306099873546252) (lf 12819292327) (lf 12819292327)) (lf 123709622509721) (lf 3391773)) (node (node (lf 18143888220177) (lf 8634031088580233429044) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235326147) (lf 7969930276531855818784) (lf 15235326147) (lf 15235326147)) (lf 1013431976446263456) (lf 3473755)) (node (node (lf 26940786663433) (lf 1144026463994839116) (lf 26940786663433) (lf 26940786663433)) (lf 1053962173398212802) (lf 69826572574827) (lf 1035930175722176523))) (node (node (node (lf 5436219409) (lf 8264979100320919928860) (lf 5436219409) (lf 5436219409)) (node (lf 3288703017) (lf 7969660047360073564168) (lf 3288703017) (lf 3288703017)) (lf 118761551708356) (lf 16577781943)) (node (node (lf 88520954912905) (lf 8855473075661373751336) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511308763640348606488) (lf 8781559983183671934988) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 122610245066907) (lf 3375405)) (node (node (lf 123156108083344) (lf 1008905280631341108) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 8781505956480817807402) (lf 1630279) (lf 1630279)) (lf 15168209060) (lf 3457387)) (node (node (lf 97318121824393) (lf 1053959968602800214) (lf 97318121824393) (lf 97318121824393)) (lf 112713499443340) (lf 132507192058031) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 548899) (lf 6641584554839210524696) (lf 548899) (lf 548899)) (node (lf 92919873962120) (lf 9371981937213971415130) (lf 92919873962120) (lf 92919873962120)) (lf 6376005711) (lf 131407411994799)) (node (node (lf 10805715081) (lf 8634031075386093895708) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 6125057697579801018376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1761367) (lf 1007723)) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957843482) (lf 7305604288900155785236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 122060489179290) (lf 3424565)) (node (node (lf 11208532131) (lf 9371981916323250487348) (lf 11208532131) (lf 11208532131)) (node (lf 117661570228418) (lf 7969849220534656024624) (lf 117661570228418) (lf 117661570228418)) (lf 7449927751) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 810731503863889944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981860438178) (lf 666609718516678668) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 16040714439) (lf 132507191877809)) (node (node (lf 12013756563) (lf 6862999535715749363752) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7969885227341442498568) (lf 3959873587) (lf 3959873587)) (lf 14967038151) (lf 140204243140798)) (node (node (lf 18143888236565) (lf 1144008871808794668) (lf 18143888236565) (lf 18143888236565)) (node (lf 102266662387868) (lf 7969930269934786052116) (lf 102266662387868) (lf 102266662387868)) (lf 123710025162959) (lf 3547567)) (node (node (lf 12148056227) (lf 1008906380142968886) (lf 12148056227) (lf 12148056227)) (node (lf 5436383241) (lf 7969885260326791331908) (lf 5436383241) (lf 5436383241)) (lf 9076870067985174806694) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 963853891194765336) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 855775196517744678) (lf 11879686285) (lf 11879686285)) (lf 1008921229322190992) (lf 811059)) (node (node (lf 117108525670547) (lf 8264961092519480180776) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170917) (lf 7969660049559096819724) (lf 12148170917) (lf 12148170917)) (lf 66526963769429) (lf 3244303)) (node (node (lf 2214846491) (lf 8633913994989921583156) (lf 2214846491) (lf 2214846491)) (node (lf 516145) (lf 7969732118148251156512) (lf 516145) (lf 516145)) (lf 1585320401457315920) (lf 3424597)) (node (node (lf 127005875364007) (lf 1035930176930496570) (lf 127005875364007) (lf 127005875364007)) (lf 129206509478091) (lf 131407411962059) (lf 819747494782369803))) (node (node (node (lf 1695919) (lf 774704905868115996) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 999913474338046032) (lf 12819243183) (lf 12819243183)) (lf 14698569923) (lf 8121147479)) (node (node (lf 14362542226) (lf 954855488033030184) (lf 14362542226) (lf 14362542226)) (node (lf 8120623157) (lf 7305676342096147333132) (lf 8120623157) (lf 8120623157)) (lf 123159866687640) (lf 3211553)) (node (node (lf 6509830169) (lf 8486466143189543338036) (lf 6509830169) (lf 6509830169)) (node (lf 15235375299) (lf 7969885242734605287460) (lf 15235375299) (lf 15235375299)) (lf 1925347) (lf 3318163)) (node (node (lf 3288670245) (lf 981901275053113428) (lf 3288670245) (lf 3288670245)) (lf 12248998395249496195084) (lf 69826438324303) (lf 1035951066443415563)))) (node (node (node (node (lf 1597603) (lf 8486258962213521129496) (lf 1597603) (lf 1597603)) (node (lf 58826892337187) (lf 1144034160576233562) (lf 58826892337187) (lf 58826892337187)) (lf 7449731147) (lf 140203773452463)) (node (node (lf 14027071633) (lf 8486484144393913319452) (lf 14027071633) (lf 14027071633)) (node (lf 97318390276241) (lf 6494001586253917896712) (lf 97318390276241) (lf 97318390276241)) (lf 12618104419557713788998) (lf 2089087)) (node (node (lf 50031738740763) (lf 8633886968994110799916) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824107) (lf 7231844334202947633172) (lf 12550824107) (lf 12550824107)) (lf 53332690034775) (lf 3359035)) (node (node (lf 11476983971) (lf 1080962874669400116) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575865442498) (lf 8781587024572645507120) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 131407143526599) (lf 3482023))) (node (node (node (lf 11275534473) (lf 837753101628162072) (lf 11275534473) (lf 11275534473)) (node (lf 1417261) (lf 792710508083281932) (lf 1417261) (lf 1417261)) (lf 7583965261) (lf 132507124760752)) (node (node (lf 29139004465171) (lf 8043591156435308150824) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 8191327221019652587528) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3195139)) (node (node (lf 1279039888305635348) (lf 7896026217641687826484) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8523341879) (lf 6493974574551758274586) (lf 8523341879) (lf 8523341879)) (lf 140202699612375) (lf 3342663)) (node (node (lf 810742502202319010) (lf 1053942376416755766) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 729169) (lf 7969930297422576746566) (lf 729169) (lf 729169)) (lf 991335) (lf 3539325))) (node (node (node (lf 112161729937549) (lf 9371927857734559154200) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288719403) (lf 909823889604427824) (lf 3288719403) (lf 3288719403)) (lf 1080987069898653840) (lf 2023635)) (node (node (lf 117110136316053) (lf 9371765736944066543656) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309043) (lf 7010456379322219577356) (lf 4228309043) (lf 4228309043)) (lf 66526426865689) (lf 3227925)) (node (node (lf 6375596059) (lf 8633995059783214399540) (lf 6375596059) (lf 6375596059)) (node (lf 175926021586976) (lf 7969786161343779700768) (lf 175926021586976) (lf 175926021586976)) (lf 123710025179345) (lf 3359063)) (node (node (lf 1035927981531660455) (lf 1144016568390189114) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 129206509461699) (lf 130857656139978) (lf 819754091852234763))) (node (node (node (lf 2214731789) (lf 8043591149838238384156) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 5682227753418909384712) (lf 16040452267) (lf 16040452267)) (lf 12544308436063486623812) (lf 7986798679)) (node (node (lf 2214797321) (lf 963862687287787560) (lf 2214797321) (lf 2214797321)) (node (lf 434217) (lf 7674638245168773726220) (lf 434217) (lf 434217)) (lf 50033349713947) (lf 3211559)) (node (node (lf 123705863938201) (lf 8265123228703135580212) (lf 123705863938201) (lf 123705863938201)) (node (lf 5704884293) (lf 7305766428382346068006) (lf 5704884293) (lf 5704884293)) (lf 15504007363) (lf 3440993)) (node (node (lf 2751766537) (lf 1053958869091172436) (lf 2751766537) (lf 2751766537)) (lf 1495239061920055308) (lf 110621361574202983892762670) (lf 1080990361923141643)))) (node (node (node (node (lf 4630585349) (lf 6715425574329711493144) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 1144037459111116896) (lf 129204361732267) (lf 129204361732267)) (lf 14027448523) (lf 9372026984762365821102)) (node (node (lf 1812111379) (lf 1053928082765594652) (lf 1812111379) (lf 1812111379)) (node (lf 797232803100295312) (lf 7969786148149640167432) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311441748167) (lf 14093884496544902398014)) (node (node (lf 120409073885339) (lf 8486421102795223040044) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 7969732111551181389844) (lf 105015911211163) (lf 105015911211163)) (lf 69825364451407) (lf 3506491)) (node (node (lf 15235113123) (lf 837769594302578742) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 7969903271426765963326) (lf 4765294601) (lf 4765294601)) (lf 135805726941351) (lf 3506547))) (node (node (node (lf 614411) (lf 8043735262827291246616) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 891789700288266252) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 123709085573325) (lf 958547)) (node (node (lf 46731190542357) (lf 8855247895680004816936) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 6124985642184786214924) (lf 12550824099) (lf 12550824099)) (lf 48934106603545) (lf 3178761)) (node (node (lf 88521223397525) (lf 8633895980591412068404) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866551) (lf 7969714100451206758426) (lf 140200551866551) (lf 140200551866551)) (lf 1144037465621479638) (lf 3293515)) (node (node (lf 88859811120685952419553286) (lf 954865383637680186) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 8191327260602071187536) (lf 1663051) (lf 1663051)) (lf 991273) (lf 3441023))) (node (node (node (lf 385035) (lf 1053925883742339096) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 891817187676307518) (lf 3154468903) (lf 3154468903)) (lf 6107619411) (lf 1728691)) (node (node (lf 954862087250813074) (lf 837761897721184296) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65425170161703) (lf 6125039685380314759180) (lf 65425170161703) (lf 65425170161703)) (lf 8120901657) (lf 3293467)) (node (node (lf 2214846493) (lf 8043735278220454035508) (lf 2214846493) (lf 2214846493)) (node (lf 13356277955) (lf 7969885240535582031904) (lf 13356277955) (lf 13356277955)) (lf 123709958062288) (lf 3359067)) (node (node (lf 2751782949) (lf 1035940072535146572) (lf 2751782949) (lf 2751782949)) (lf 1053955576194228418) (lf 1071985919098699946) (lf 1035927976698888203))) (node (node (node (lf 5435957257) (lf 9371756723147742019612) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 5682263782215928414216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307530437) (lf 17114783959)) (node (node (lf 10805780617) (lf 8486511172588747358248) (lf 10805780617) (lf 10805780617)) (node (lf 335897) (lf 7453376395475658784780) (lf 335897) (lf 335897)) (lf 12765696388194831515674) (lf 3326247)) (node (node (lf 1008894837687255184) (lf 9371927873127721943092) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14295802051) (lf 8781559997477323096102) (lf 14295802051) (lf 14295802051)) (lf 15235326117) (lf 3359083)) (node (node (lf 335881) (lf 9371927891819419615318) (lf 335881) (lf 335881)) (lf 114912724033677) (lf 132507192090799) (lf 131949449314311)))) (node (node (node (node (lf 4630814725) (lf 8043591147639215128600) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 1080992561483350122) (lf 129204361715875) (lf 129204361715875)) (lf 13893198023) (lf 7584211025)) (node (node (lf 14161191059) (lf 7527046293573482151976) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 7305793433487435923464) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 135804250415303) (lf 140204310257855)) (node (node (lf 119859250954395) (lf 981879284820557868) (lf 119859250954395) (lf 119859250954395)) (node (lf 1532061) (lf 7969849205141493235732) (lf 1532061) (lf 1532061)) (lf 105785658223678075989245982) (lf 3277119)) (node (node (lf 10773132748219717271556) (lf 954863184614424630) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 729159) (lf 8781623061066245931070) (lf 729159) (lf 729159)) (lf 1108016365720846502) (lf 3187075))) (node (node (node (lf 80999653353768227677749252) (lf 954846691940007960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 720660610626617370) (lf 95119232770189) (lf 95119232770189)) (lf 123709085556881) (lf 974899)) (node (node (lf 83417800140907063963435012) (lf 7527091329569755938856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187621) (lf 7231790286609372577804) (lf 3557187621) (lf 3557187621)) (lf 8120901719) (lf 3195149)) (node (node (lf 88521223348365) (lf 7822257255745224917044) (lf 88521223348365) (lf 88521223348365)) (node (lf 139650796044470) (lf 7969849208440028119066) (lf 139650796044470) (lf 139650796044470)) (lf 1843297) (lf 3457357)) (node (node (lf 100617059377319) (lf 8634058113476532584506) (lf 100617059377319) (lf 100617059377319)) (lf 99740291233317385855918090) (lf 13355992209000575549514) (lf 1035911484024225803))) (node (node (node (lf 647215) (lf 6715371533333206204444) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 972886379418288198) (lf 7449468967) (lf 7449468967)) (lf 14295916691) (lf 958517)) (node (node (lf 14429659283) (lf 7896161319033439420456) (lf 14429659283) (lf 14429659283)) (node (lf 16577454263) (lf 7453205258689818394636) (lf 16577454263) (lf 16577454263)) (lf 123709622493337) (lf 3440925)) (node (node (lf 2214830105) (lf 954862085102796852) (lf 2214830105) (lf 2214830105)) (node (lf 13624729795) (lf 6494001601647080685604) (lf 13624729795) (lf 13624729795)) (lf 123709555343520) (lf 3490139)) (node (node (lf 3288670247) (lf 8265105231896812109908) (lf 3288670247) (lf 3288670247)) (lf 1679437) (lf 69826572574823) (lf 1035940071326973963))) (node (node (node (lf 9731940489) (lf 837755300651417628) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 5903651732698609958920) (lf 62125695672361) (lf 62125695672361)) (lf 118761551708308) (lf 16577650871)) (node (node (lf 119307280490633) (lf 1035920281325846568) (lf 119307280490633) (lf 119307280490633)) (node (lf 1531963) (lf 7969930265536739541004) (lf 1531963) (lf 1531963)) (lf 122610245001371) (lf 3391789)) (node (node (lf 2617548835) (lf 9371954894725486215220) (lf 2617548835) (lf 2617548835)) (node (lf 6912925767) (lf 7453376411968333201450) (lf 6912925767) (lf 6912925767)) (lf 15168209060) (lf 3506539)) (node (node (lf 97318121808009) (lf 1080981566367072342) (lf 97318121808009) (lf 97318121808009)) (lf 114362968211596) (lf 140203907735759) (lf 8486204919017992585240))))))
set_option maxRecDepth 524288 in
private def p29336 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a61bc7b10d251ece3d487af8ee2151a3d6c7410f511eae073867f05c5010e01880428f4f008c62d47a58046317a3d0c68518e11bc601186f08f3f00dc64c479d806e32c23cdc41519491e560128c748f1f1a1463747898d1631f23c3c685186d009e01080268b871a1c2e145c58d0e17122e0c6870b8116fe34385be89f31a2427c44f58d1213d2278c68909e106ce01181b2822300cc08841138066044a01fc031007d0ef601b83bc870300941c041b9804606e20dac023036906de01181b6877f00dc1df4041806201023c2c43107c90b1632f82c488eb197423a44738cba11ca238c65d08e1085601a8214878300dc1e046938d0a1a4a181c68b060513de34484f689e71a2427943098d160c22183c68b060d0c16345830488df197423746958d0a1a5234cc6850d311dce3ce87948ea71e743a9473b8f4e1e92393c7a70e751bfe3d386fe8dbb1e9c36e40098f360022367c79b0d9d1ab63cf86ac8e4b1c9c39247198e4e1c62385c7270e151c0e39387028dcb1c9c37247718ee61dc23afc7730ebd1d563b987548e971dcc3a547418ee61d02371c7730dc51df63c7877c8e7f1e3c39f46b18f661ac23bbc7b30eed1c8639087888ed31c843b447678ece1e1a386c7670e191d963c287648d5f1e8435746eb8f421baa346c7af0d191ea63d6868c8f4b1e9434647a38f461a323ccc7ab0d191e5e3d4868c8c971e6432547918f2e192a358c7910c95002635880088d5f1abc00446ad8d5a0022657c023195d32263448c888d2f1a1434b4bfb811e2fea604c35f1811331e0a0804a998b01fc0154cc384ea31ea630c0f118c133062b980108e031e3c3804b13810205d256fcadf0252049c5614adf95be04ac5894c57801a0e2238ec4610a111bd62f986a88daf1b5c37a46f184ba05341808c5706661bc43cd871c8e731c8439c4cbf883a0fea65ec09b002132ee1528bda8df31be410a4cb984de186a277c4ef17b532a60118ca88d93021c01540618d92018265bc091196b10640344cb381221b0e20d806880871b0c0214cb186aa326262fcc5f00c132be12b8c56995b02446554a0786fe281a398c7a10e6132ae131806899530b440dc4ca7852601a2652c6910a3d328e13280689943106c29e4c9f80ca0a7264ec44100d11b36366806099371a441994c998b7a0f0262dcc5b03691e4e3d387930c95325e19688bc98bf317c0db471f8f0a1c7a631c00900c2318c35746fb8ece1bea64ac2690c35324e24e80e68e5f1c8439746d78ece1b5a361c6c300c132460c481ae8d8b1b140304c8f84d218a2646c187035d322e35d86c09913115c28784f2990f099c1a04213806a084a443c7b50e231e9c388483d810609140254801900220944ae80b710e5200640080b50172221a400c83d01762002642c26518a1320e3da87598f4e1d62365c6cb00c132063aa87730f751d163d3874498ff06fc17146978cd6144c34b4c7d854e0cc41824c538102314a63dc41d00d131e6214853898ef01fc02546f980c2318c37c4c75830616340dc4c738f361bc235dc79b0d751c3e3d9870e8e0b023c2aa817c8d7f1e8435f42878e0a0a1a5edc64b0d1a2f6c3c84c718f621a5a637c65b18861ec63468bdb0f6131b63d086f898bf317c3784c69804631a2361c6c30f3e1af2363c6c700c11ca63cd872898d714e42564c69830606d2633c41700d1317e3cd86c698a704fc02546b7804e018462986b68dab1e1436a46ed98be1bb2368c7a10da1319603086d118c71e843624c618132039262fc79f0d6d0676161801d03391ace35986f498bb1ed43bcc7a70ef1316e37a80610d661b2a62cc26d0451315e0c181b298ab0284091470580c21c14629c79f0d8531460c381c8989f09c43c6c18703951ad635a878c989b003c0d74c4b88560fe20c9c5f90d4906460c881930cb131262198546988f01141ff4c45821a04ba621c66318153106047817a987f19bc61ec37f091530c6346854b18621e9261dc18d002130e62a4865d08a61dbc3a38470986f19b434b4c358a8e30ce3a28c318f4e1db2617c45909b630b6066847e98171a1434b47078d1a302c38347958f2a192a615c4410c5d30a636f87478f3a1d1a613c75f0ee61c5a612c7430eaf1ecc3ab4c23811a0a5a610c48b0e861d3e3d9874e983f1e743834c1d84da089260dc26b044d113e1e683f8888b1114032844e98331974259845308dd305e006837a847b062411e8224982b03c4609c09901a530466088aab07362a9a608c3af073e2a92607c2870dda1e7c382417780ca05da606c08701fa00aa605c79d0f5106360c5818d0cb1302620f8386980f10841ee4c05924a0c744e64c03810e03dc0ba4c018c5218c41348bff885201a25fec087020200aa5fdc553083611325fcc08903fe00b25fbc08d05352fd60d5858097d30d645f44bf388322fc61ab838897df022c0164bed88320e225f5c08b00552fa61f88be7882e0f525f2c419070d2f8e0d3801097c31a241dd8bdf89e22f76346875717b71ecc3d14bd984de08a25ebc18f04492f5634483bb0b852f4e1198bd18d1a1c043c787aa979f1a241dd84f6979b1ecc3d84bcb815204725e4c45d08be00425e3c68b054e0cac1814bc5831e09ac0e84bc38d12143c22b84f097830bb417c88c70976230a5dfc2ed05f2232a5dec28104652eee217843313a9) (q (ReplayFast.packedGroup 6 0xc940264dbf8aa214ea6dec091089536ee20783550b1a0e026dccd8907b936de12e81510d8d15062a0851c9b6b19a434a4db3811a01a26d8c427071936be131823b1b5b062411247e788c21f9a641cc8309e536ae21386a29b53023c0408ac49b4f16640e84c8b991600fa6d2c7710f51368e13680689b4315bc6cfc67d0cb1367605080ea9afb107c6be4d9b862e3666136833c9a8700f41f781339a8604ca6cbc75f0f761d743be85dd0b7e365631d8692853f020c0274299853e018c14c4d9388a612c42384d8b88a6362a6c8c5130d2e363e2a48d8d8ee21eea6c5c4b10d2e11c43a387b69b1311842824d878136046a6c2c5dd0d291b7636e876c9b07194c2bc4d8188b611f26bfc26f047935f61af83888dff1bfc3c54d7b810a013a6bcc3f51aef0d641bd47f38c9a15ea1f3c3e70fe535d628885489ae7116c23f4d71879a34ba27cc51509f135b622d84829ad70de42414d678e4e1db26afc7a30eee170a11bcbd1046d356e3cc877d0b891f5e329857906b60dea3e8c1a300211f2622c847e87cf0f9c2db87c905e60bb43e887d70356355e15482ca9aa70f3428447f586f215fa3e1c43d0abd0f9e05583e70fea196c34287a90dc60f9c3fa865b0d0a00cc01887a302661c3c3e14d4788e234c63a587a8994f17742e147138e8e1c4a5eec5670b9d1f0e3e18d5b006600d418482a51abd2ba61e685028fdf1b8c3d447ed8eda151a3f3c1170a091f962b580108fc71b9409947e184da0d023eec56b1a611f3621585468ec3116c28143e787ce1d743b087010e321f743e687ee8fbb1fb43f387e30fca14941f387610e3200cc01a87dd0fc214143548329060e359a3e6c031006a1f340198035063a0c846ab428b8516329a3f1c3e70d121fcc32d8bdc8fc30f9c3ae877d1a8d1f761f3875d0efa193c6a386a287cf00cc01b83e708a21f7427b87e48fbf05c42ad47dd9ad61fb43f38d6d07ce193c35185f30bfe180401b8031006a119c23084690fba141c1eb843d0ab601a40b980e68fbb11a432786a30bfe180435385010f7e01a408d8443062e156c6a08ae887cf0f9c3e18d6b0fda1f9c6b687bf1ae21a8a3dfc6010bfe01a40b8873d8886156a1f3c7bf0fc235ac3f687e71ada00dc01887dd085610ec221843d0fbe0dbc1f3873d0e8e30643f186770d46354630080688fbb1fb43f38d6d0ab6054c3ee8d510d4d1f7619487ed0fce35b46a987e50a0a00cc018803502620c3436d87dd0e1e0c1a3dfc7ed0fce35b46b9855709be1efc17d87f29ae735ac3f687e71ada354435185ff0c0235220b8c17100d135c63f983230fa219e417387d68f9b1f346b7c281046935b601980370a1a149429487e50fc6115c27c4d6b8fde16cc3f94d698efa1e626b3c30d0fb9359621783ea9aa71fb43f38033006e351427a84f70fc2143422884570fc619dc26c84ad0aae2fcc23e4d4f8e1e1b6a3f6cd530fda00cc01b80351a9e18d431c865f0b8a1f443c0831b0e320c243ee4d4f9aa61fb43438033006e00d434687a30dca1c643bb85c50c8e0c246a787dc9aa7354c3ee8031006a353c18e86e10f9a1c0411b8d63833635862b3857a9aa700cc01a8d610c72197c18487d10e2e0c8c3718d530f8535863458033006a1e8c346870f0dca0c246a982a50f86357e19187d09abb1e8c152870f0611356e18f87dc9ab31cfc3ae4d578fba1f4415283089aab06241134d53806600c46a64d518fe619e417687d69a9f00cc018831f0f8635360b281309a97106c6a4c44300d1351e01b80350bb217cc2e187ec9a8b115427b4d438e7e1b82396c0230e5a1ca435986c7000606d26a0c08100d10cce18083329a7f0f641ee835907fd33fe0478cfe9a7b023c3614afd8ada173a57bcafd0b1a2bda69dc2690c4e107430a4d398a5a34de23085029a6b028408d4d3389fa2f2a373c6770d4905ae01f86e702d5032e0c680cb057619640c68d318ad20042697c4610a42140a696c0e501d612740814137813604dc08d4d2b8236047c05485029a53019c2244cc18aea33022cac58f0b2a1962693c2670535349633c86a29a4702340ba436386c60d8432c46f9806a096418086f89a43317c1bd4d1f88b211f268ecc010aad346e2ff86a29a3311542784d17884e0e2268ac425071d1c1e38382c49a2719dc29486a69a2318243514d0f8ace15e2686c325052d342e2f985d298e3095c0c1803500461b1c3658c730df631c2684c269052d341e1688cae9a0b0a5c681c067088d3406275811299ff154c0bd4cfd84ce32ca67dc6190c2e15b42ea4cf98bea01a267bc089005533d604c80ea99e7160c1c44cf181ce00341c34cef82d60104373c6bf0dcd33b666e830299d70d5c1c34ce985be0b6432c4bff84a2162431085e88d9f09d45ff46c1884a33a205fc03f017e1b3c3604ce9894e0e32673c425070d3396152830299c70f8c0204ce1894e0e1a66fc419088d337638787a299b70d5c24c838699b30d5c1bd4c0f84a216243108c0f0369192e38c864a99af0b3419e4ccf999e0cf266ac5670ba931c60d98c710429050e0a1804a99a7109c5f84cd1867e0cf433b8ccf84ea1a8a666c27500d1332e33b86a299931c943464cb184ea3296213806899331a8413a834298fb1d543c84c7580fe00b2638c2cd05fe0cf2637c08507ee013a62fc35d06b6196262dc6770a52) (ReplayFast.packedGroup 6 0x302a65ec47d08fe0d6465e4f098136034a783c1370ab1309e61383088fdb1d643f64f0585de2412455c2f911553c0e178885a9e030bc442b4eff8cda0cbc34a4efd85da24b277dc2ed12613a7e19b8e9e9deb0bec4124e9f8cf21aaa6adc42304de3bd22e2cd5b0c6a18dc2e28e1d09ed356e3d18d5b0eae3a7a77cc3dd1def0d9c1ac85789deb08b400783dc9de713742564ef18ca619342564eef86d615e2776c0a102393bae32484709dd30dac2bf4ee785da24ca772c16502693b8e2198da49dc319a42ef8692900b02ec05c88049c0b11547024edf88de122c1c885469dbb004415c8edb88ca196276cc4ad01be13a276ac4551daa351276bcbcd0d2d3b56612846e9da7283c50e8a0106fe143c5d94ed185de0bcc481476b8eae1daa767c4230c5d3326664834e8ef71dcc3bd85c49d9b0dac21583fe9cdb12c405d81651cda364a765c2f31d930b944d74ec785e6273a762c899017627c2761c65b0cba257a45bc2f9116d3b062ef8db49d7f0bcc5094d5b8d0e356a75ec1651b493aee0b2812e9d730bcc41f4eb790ea0bb44344eb584de18aa36ec1650a9a1b740974eb3831e09ac1164eb18176059458a4eaf93163ab61768936927324e4176898e902f209c17688169abb1a2c6ae4eab85e6225a3f1c65d01761f8a754c4c7096225aa49ec2ed127922d617c88b49abf1a1c6af4ea78d0a1a1c4c643bd881e0ef20b5c06f02d51be60a686f899df01bc6774db7804636da728c41b0a7515062038540866709641994c0f83be303a726c3a31c9938ae1d18e509c4f053c7154ce385f6389a038c07119c53a961338db289f3115c27c479f881e1e7a3cec40b0f391e6e0a8879a8f2b096c3ca4c8d83f63232020c0190081163e33b858e9b4f09cc6d34ea3865e1e1a6e0c0851b8139a61368e6897af09ac5eb4ea186b2120a0bbc0f902ed3a7e32284f69d3b045c2834e9b885209bc0344cdb884a336a74cc4310a8d3a5e32f868b0f313a5608b8e80846b2f4411a4e9385620b8a748c66b0d253a3e13281ce9cbf020c72f4cc78102331a376c187039906de0db86ed004d32160fc8c849d1b03a467a81029d1702140284e8982fe075c0d941b9830606e2743c52f1b11399617d82f310312c365868b3e9b9b39946e68b369d0b19bc333866b1439393e33e85650b3930467278c10853b022414e4e4f8746393a645c013191513f605484fc9d0701fc0264e8188b6141273fc65918be39f62b880109cf70d5c5f2417182de05c429380e69837063c60d4e7984ba0b443d24c8b80da322c0134e7781de01cc0134d258682349419e4539884213fc29c4e758ae60f2c2e74d0d811a34340ba4613830e0742308c61100ce184a739c4b7097a130c4f44e338b1a38ca738c45108dd39be22a846e9cdb1d143b6854c99df006467741d582fe07526d2cda50a9939ae27f811c9cd30c2c11e421384261bec6e14e6788d61962732c12d024e2b52731c4df02e939861d683b31749397e1238296808304b4037804099df04b46774e5d8af2396e32984829cb311642414e4d8736393272bc211178d39562ef832f1b69394e1cf83a9153d39461d683b5174d38ee0c187a698d3095c63441d583aa38ea727c3b3076a2eba726c3951541392e2b2857a8b4b15942bf45a18b4a19342d04e4980261ada569cad3166a04ac56e4ad3825a049c5694a798cc61a4a53bc3cd0b9d29c61968c4294df29bc53c8a6d025229da537ca6f14e204ac53f4a6f825a049c5374e4788a630fa722c45308dd390e0b28b569507302c3d7c7af0f752a0654081df15052d260f281f51691390611d82969c7f15942d14c7d8cde31f461f4e3d88a630fc2a3874f0ed538ee12887a69c73194c32b81989c6f08b418e82269c6b05fc719c25f036938c640182f30ff505f603280f902f938be1ac83d49c5b19e435244fd89fa048a39bc19103910ef61de85e90ece1cda715c4ed0225326e0a88261193538a61b386588373095c0dc4e2785ee0bc445c4e258276361a581c4230b8e0d9c1eb458f8a52316c68984d91bda2c0c2ab8c6105b21164256847d17e6163c32c4e2388c218fc31d85050a0604141db83051bbe16fa710c105076e141a70fc7170ebe13ca70ec77d0eb9386e0238e199a7e0fea70bc5f91c2b19d43514e1388b2384633f86589aff159c66a8d7f0b9d383e1e683fc9aef35dc2bc4e0d807a382e3cc873f07dd382633f84ac9c0f00445e4847f018e03140ba4e058a2213c23d6c7ad0f09380e2ed85630b7d380626f8d72832719d40c94dff8cba0a9c6fec33115b137ee1aa8c629bf310c43d94df79b4a15226fac7910e9611ba6f9c3bb178537c62ec86949bdf176419486a49bdb13643e447e38fc61a326f5c3bb09e137a622a84709bcf1a2c6984de58e161d326f1c45909b611fa6f0c50d0d4d377e3be87149bbb159432c4ddb9ad217026ecc7b10d29373e3cc86b58d6a1892598c4dd16052c7e230852f0a152b663458cec959f2b645674b0d963e04ac5794ad99b9e2c340958ad8959f2b3c5984dd78a2213ca6eac4551a8d374e698846e9ba31a2439d4b038a521562567cb03025a2b3a6e7c12702522af26e6c12b15c5372e135818f03953726132818703f2072a6e3c63b0c8a122a6e2c6850bca1cec3da8db499db08446764195832a065c32c4dc3806a093c3654dc19af6))) (q (q (ReplayFast.packedGroup 6 0x3e427dec2f3142d3a4628a8e909f7710742264fb985e63d3a7c2c1c51ec7168c2cf8427070d3d360c681ae8c7717742df863b0d29282e342868914153d263448f849e3310c401e83ea987312c461c4ecb86ce15e2757c011056e39fa755c6851d4310b47064e9589161d4c3ad46e182ca152236ececb0fa21b7422d85051e723a547a68ea08dbb3d8c3708eaf0dba1f4474a83c506f20c747d083ff0096018c041861b0c591b763e8845b0a0a1b8474a83f1090602ac78c84af085604147a48eab0dba21ca755c6dd1d553ede22b84f0992b32543144fb584ca18aa7d9c2f110993ec606684e69f5f26941978a0e9f5b19f47d5c5710cb13ea628a851113f13e9617d8822915b0be44564f5f80ce0d0a370c6e11d9535a6216854698a7033472e4ba5875e0ea41cf8ba48dc31b847b14967807a3532370cfa50fa2116c28281051d2a0edc1bc84831f4202ac6b48875130a0c742b18c5312fa3aec370877d1ebe16fc4b389909ad31f447d2831d0cbe0de47d08e950d0e0edc6b488950ac61e8c3bb8f5f0b7e259c44d4d6986f2116c2418c530cbe02ac28281050d0e0edc6b48f978fde3aea6b4c65f1f421a1c6b48a110ac616fc7cb89678bb2259a7d3c56b034615ea7d2c6871ec60bcc3e883791f42116c24180ab1d2a141432d8105063a314c3d486e31f463aec2d788709f4716bc4bc4c53887a156c62983fe9f4315942bc4f9f858608e27cec16710053e6e17289149e9b10f42ad8f4d0aad3e6633d86589e9b137c7a681749d433e641eb800f1d42137c65e4f9980ca105c731c55b1cc6155a7cbca171ebe28427cac32f1b8931762f28f5f18ba36d27c9c2b106313e467af8c5d1f0d1f463e88eca9f1f11547c6c45313e93e2e2b085789ee3105c7b84f8985f620a27c3c5e50cd21a4a7c2c4551ba53d5e0e08f569f070b045ed4f8185de23d27bfc2f9115d22ee17c88ba9ee310f41ec4f65816e20a27b0cedf1e4d3b2e77b8f6107b9268628986928fa33d8c1e287d112ce18044d08ecb1c2e3cd4172899d00d211042d88631052a23027a8c64f0d4d3b2e4d08f710fa126863e889a11d5f3b2c79a8eae93433d9418f8f3513423d427acc2f310f126867ac89670bb23cd470b83b701761a1c32e87970f321d1c3be82e50b7e19142b18471134212d44d64f659c2e259c2ec8f35076e1a1c32e87990efa16fc2b1893505da26127acc6771d0e0c343534ecb9e6a3b2a358c2a30ce21ac24b3c6a90d46193c18685048fa31f444b38f5905e60c7c44449679ec604947b28f630fa23ce41e483b712ce197c7bf868505e627bc3cc877d1ebe27b4725801103463e023f2c7e50af5259e3e88ea712c225644af8ec302ca13446fb82ed05f2144c49685af12cd3e0617788e69eff0bcc4f94f6b885636923e8cf63063e1f447b2c43d0aae3d942ad4edf991e18c264acc950c6139c63b887550e9619ac76f47d19ed63d8c18f87d11efe0bcc342865d1e720f241db88970f521e643a5877d1ebe22542b2857906d60b9460c801110f2223415b8e709dbf114c2898ede9eff0bcc44d4f6b8fa20c7c43a85b70b5e0bec176885d10e21fec43485650cfa07042d180e118111f467b187d1087a156c2ab81251ecb3d347b280f909c93d9626e81749e9b023431847d19e9a3d8c3e8865d1ed63d9434283b714261e643be82e51ebe269c50882b11efa3e027b2c0bb05ca13140b28f65187226bc4fe82b11ce13dae50b84c502ca02ec5108f658cba1a1c34687a90dca1d2c0978f6508e13d367b187d1132225f426281651e72262c753865d07920edc3cc8df70efa144c7af896b1efe2612738cf7d1e991f461798f631e720f247538e711ed616bc2db897911621f447254f6b9ec60f241768f6b126e0ac47be8f831f033d342b28e4b181215e41f8863117f230427b5c65d076e1e647b58f809ce33a9c32e897f098e1ea449e874b056216bc4c385650cfa15e432c836b1ce13e0e2d789809f03197479c84c702ca0bb46fb82f90a26259c49789351eff118433d8c3b1c95259e1588f7d12ce3d362308e090cfe37746be49679812259c45685650cfa3d327bec4e91ef703842704dd38cba374a775ceeb05893de621e855a9eef10f42ab4f75852a0a340344f73887a18a27b8cf35125a0bb44af4f6f8bb218a2714c3651c513db63cc8f6b8efa3d7a7b4ce4b0b4218b47278c849ecf066c7254f6588a204142824f639dee0f5c7b0c4171eb53d7e2b185e50b7d0fb601e83ec9ebb024414b4df19be218a27adc4230c513d6618f886c9eaf19f47494f55807a1ea43a083ec9ea70dec2bf4f259dfa3c944af4efd85e63bf27a3cf4705893ade75b8f5185e63c827a7c2e5134d3d360e085a29e470bcc7914f4b9e3621d27a4ca1305e625ea7a3c64908e53d16042804c9e870b944cc4f419c1203842744f3f9e760f5a79ec2ef11b922a617c88a89e77105c7674f3988d204642824f37882e0f5a79ac3371e6719e43534c398a2630e2798cd3108e93cbe05d8d469e5b0ac46d04f2b8a2637da794c35f083e0f5a793c4230c353c96172899e9e470bbc47c4f2185ca21e278fc2e513493c7645c82e912753c6e17788649e330fc420b847d08ba116c1ee4f178cee196278ac4170aad3c4e06380109e23143c6fb4f0f8cd614543d04f0d87ba105c1ff4ea18022034c7504f0b8c7a) (ReplayFast.packedGroup 6 0x45487d90fda02614227c6d05b1f1943ee2828115002143e682d8f8d13cd3b4e29b8ed2a1ef43e417790f6a1f33e4447f50f79f22261287acf3b07b143ce2f88bdca18718c4861862aa1e3239c26288f8a1df19f4876d0c10cb143ae1568658a1d3271428989ba877b16f41de50e78cba435a46cc7770b81233e467832b11b1325e1978c96a1cb43345ee50e3854a2b627e9c4d11fa543864b582ef11dd437e2378453115922ae17988aa983330644f950dd865a26da86dc0a50cb143660318340a1af0cb46e24c19a02e3f8c500496d92c230644b650d58cba3cc2867c9490422262a647ca210422273a637c32518de433c0418c8f052d434e24a849b0319434633f8edaa19f0c946378630a19b1754865c5f7044932462b385d5192215ea156c2ad055e0042860c2b32181432631790c780c6019430d50c59242144448f50c3883a111a860c2b5002142fe20d8446a17b09cc0e550bb883618b285cc6930d3219a419689c6915b0bcc45650b7885a153285ac51313e93fe628685029fdb3fe47f684d313d1229e17982f9114d0c1e1968c0b110e0c1a791c9c90bca271a458cf23116122ee45d82f305de2422859c67f08ca0ad432c50b188ae145461f40c797920044063847ea15f0be417985af116542867f782f31fde425c2628f2293d7428426589ea9da73b4c50b50aba15626da856c6991b6a28142888a10a1570dbc4da50a986de27ca853c2e5132d3826704867f1f13195c1714f039e060bcc7c44d5d8cbe3572852cfef05e60b94851cff3133d42864f984c5142d427e77f9093213b19a44d6509b93822f1c4d250939dfe424c34a507192ea14544b54849868e0d245a74845865a0c0a421c843109214544224feb86f6035c1548c5e99c741c46718fea900f338c17c8806a133426417482eb1021426641582f71199202617d82ed05f2202284bc8e705de257a84ac32f21270cb44cb5091936e12cc4dd508f936e27044da8c35138926f61968303110e1a624dcc9bd183226e2846c9a51332267c61a89a6813f07dc0f981e3151d027604e809f0cb1422e3319062a1130ad4171416d82da01a2843c8e7096623ba45dc8bb132142161a082e2a107048c0a248b192fa0be445846f983061be2840c32d1d8141fe2888c349f9711a42824f1d914a3f2c78e5077931e0a1445c48a585e6229283ac46707ad133683b84cd20e941f64f88859096e27fa1e1c3fb1a7e0f0c60348358996135c41a49e1899612fc4f0507b88aa407a83cc67b0b3d41de4f184c1107d41d62598846902f0bec40b50738cd227ea838cce3104d41be03183429da33b444c54f039e062642836c357071541ae01582089be3198c3da8df0a0d30bb448950678cfa167a832c2f112bd407e80f87a2a0c719ac33689a2a0c3019429e505f865e1ec4760505d8672180435247bf8f7e1a8a82dc45508ae278a21bc43f086e01a270ece1d179d13d62df8e1d09e9416617888509cfb19ec32c856f1cf9415e2b881bd0b4541567d68010a0a712fc4b2505186e6120a640cc81091939fe33d8e7e9fbb19242794fcf9f9e3f727d9cfb312e9231617688c491830bb4460493d85e624f2827c9911e9f0b944d94efb9e9e25f2169c2f31df50b3e39d8723069e0b3c1698bdaa09b17e470b862b19fa18a2764cec913153d0e7a18952a0973c7c4ba4213849e084a03ec07d0c46095414347918ce60a8c3c8504986fa16726accd5907c9411e03087650a3141161db842b07f5320e33584570a2a320c6054773854619cc3b950438a1a1e826c7cd8f181536566ca85c0a08310c46d248438a22144c421503f85e2213a81ec531078a141a81dce1d0b7d40e6007846aa06f359c1f2503587760f92819c74f0f4540c61398736a05f19cc246502d80ca14ea815c6870f5136f66de809100ce0a6a814c46317c5409e33a86a49e2f118c78b4c4b876e312a6e7c2811b9d1fb63f684f0a04b118c32c50238cc637dc810c3490f41407e3ab84f2986b0dbc21684c5186a39ba3adc75b0e8e39ba80ec36f1ba5406e1b58dd2a033131c6fb50178d0a1a1c51050158e761ed434c501388420f5a808c36f1831403e343873aa01b1764351500b8f462f3453c500983123f22803c455077613141b7842d08de40161f290038e7e1d22800c36f1e913ffe22a84f29ffb0eec76a4ffb801e0dea6cfc5651b3d282e3438a0a9baf11546eb48e38b5e238a3f3c52f0fcd3fe62668fec914b0bb417c88a491c716dc4714ff78ad6068c2bf4ff58cda1a524f5c4d113d53fce26289a69fe326142d888b89fdf3fbc4be84c512bd3fbe26884cb12b1266e265899a9f970b947e54fed90a2131441f4feb85de204240bcfcf102d3fa620d83c507f13f96210853a9fc7114c6e949df93be13142688fe29ce7277c26284d1107e39cc4f149df93be132c7f249df93be12fc4f44fe7870e16827f2c4b313f13f8e25c89e29fc3158c2ed85c09fbf1a2434389729fbb209c175893a9f6311f47d884829fb716cc2d589849fb33f644bb850f12d93f66289851112c53f5e2d988b69fab16cc4c44fd389ae12fc42242b980ca14d215bc2b7057200427e8c56b03313f3e17982e505e220aa7e6c6890d0e28227e5c2ef11993c3678683fc9f93098c1134fc786b20f5a7e2c2b70ad619627e1c50f0fda2f0a7e0c67d038215942cf4fbf8776)) (q (ReplayFast.packedGroup 6 0x247c7c28c171f4e42341bd83571a72277c1b58e0903fe066c761894513961a343cb870b0e8e26e44b682a51f7a0b14055810302a637dc28682f30a0633b24a2c75b123e0a3489a831f0fae24cc14a8f85182e3e9c846837b06ae34e470481ff128a140c6598c10928b282c4ef8ec3128a3dbc8398f8c928b0bcc4a28fd91f4534e676b8f40923f1d6c1468295226a0c7c7d390a5123e34e42bc85691e7934e660b837b211a0aec62f8d390d01382670485809dfb205c7e74933a26a24cc898494585e61e3c19685af128924ce89a831f095e1d6c7d3828d126615e47c285691e7a247a499c75b226a0c7c27084af0fae3e9c60b837b211a3df415d8c5f0936140c48fd0a91266247c80049339dfa0bb41798933126241fc49550aba1561cec1968723069d45d63428e65065a1cec6f851739b3a05127c2c5810af207e47c2517186ee1d6c860917106ee004406380dd01c6139a851c61b214545c62b581a3037606628b7c02b040d296652c87a0a2db013c6bd90c8a2d705bc0a2810309ba36728b4c66320e5165e2cb8658a2cf16bc4ad516588aa11ca8b1c961099626428afc50d0ab1449e07f820882e3454c1469127068205c4704c57b0caa19346904171982e07e41bd835701ce05c47045153851a44528a7c16f028a443409151278abe32cc2ac511582de157c6a58558a21b01a421d85230ab542a649e90a8a21706fc30d50f78ace445285ac5650382336485050a3888e18a269ccd3900d1428633e85a2a10b00a40495045805208224cdc99b21451d6e192875aa05719f45e490eca04b15ac0d2857a9fe30bcc7ec4f858caa19348424c9d887232727b7cfa9216a280a79ed0fb00213b5e85f86290852186a504c56b1411338e33f902498df2564737896e8eb71d6c6378fa11c9615941bb83231e3a201c0d7867d185e3e12637c32318dd201e4038ce29d5f0de46c14c6f8eb631bc8578ce31d5e0c7c3f64eaf8eb622ec8578ce3185e22c418f86851fe2453c32f82ef065a1e8c76b88ee9b8f144c3d9480785e6201a3f6c0cd02de137c2ac814509fa11fa3adc75b0646392c7d085651e3a449c862818b035e19f40e2837505c6168c2cf8f63094a17f475783408eb70c8c3ad479395b227f23adc8bb1e3a3b0c342875b095e42846e38ce3212e05bc2af843d01c240aa3adcec311761d6c18f87ed087a42bc671909702de157c2ad84dd0a1a41cc7b787928fdb1d6c45d86851d8644d4886915302de42bc84b8ed11d9a3cf469784dd22c2157c1dd842b0fd940ae7668f3d8f521d2c79e82ef202225aa79ed01111dd3b3679e89528fdb1a1476187a90e820dbc1f2475b9d863c7445d8c6f116242bc671909722be1d6c18f8ed120561dc488590f7208a151a3adcc91076e0f348b084550a221d6c76687eca2c33e044ba475b8eb638128afc8b1215e338c45d86851d863c7489a831f1da21ea439d87710f6a457c885c51301c226ec196910aa2bf3e1c2a3842d13ad45761548da0a2b717dc89b862e8467084411951598a42455c09c8558a2af14846c44d05a26234246824c5d877631728aac3d900e243d28a9d13922a301c479d49878b5e261a8a7c9c70b62235a4e5c68b0d0e272a4e1c6890d16270a8a6c37708ba120a8a5c5f10ba1448631f8c0a9a0b18a46829130a23f44846d7911e9db719ec76d51498ace392c2f890cd0ba22f5c89e514785d224528a2c42d1b493b3e7678ef72026450e3eb85031e7644e276cc56b1db13b3e77b83db07ba10e47675141865a0c1289fd0c11c2144f62d09079181124062db85af12013f2e08a8fcaa277098c1144e1188c238427f3d0791fcd44e677b83d680e3019c038513784c609a42e851358ace0c7c88ad1150af544ce1318224a25b084418151279f4244b472550a9a152449a898d0c3218e18aa855c9b721563d244e0512f8996238a896cc4d06f544ae86c912984ce0a5a682c0911a0934268638d08a24f27cc7a48a0e80e3019414b401b803601c2892c1890455447e8669125223d062e0c581aea24b17d479d8bdca247028407251158ace35dc86650c5801606ba847c5d90c5542361ac80109ea70f6c2b483590afd33b64f990c5142d28260078f52923f1a14761891f211a33b44ba89c1222a2822846d1230a22423c198908ca247270419889a4a243159c2e885d50bea447e77b83d4a15342a44ee50c5944227748038a0e99db247c288908f0f4218fc3348ced1431247e48c891f1236431461a511da19e244288dc36507a944662418ded090a117c26f80e6a22f194c2bf5115854a33b24cdc4d1133542768149100a00327544f49001140540a686890288f0f302c3c3909c98df0c8c6374dc7899622aa637cc6f1f423c746e3857f0ad215ac886910f81ba00426e3cc6f064a06bc2b585788f271a1485c87b50f6e1d4c887911505de1e4c47788ff06fe371a88ac96b1c8e26123c9c2ef054a23bc2298792a22723fc1778984a223228c17789109f1b3e343d04ec38cbe3b0a839ce8520e53e3686e832d1f1a42ac6e9510f9376391c4e3510da15e338a7f2c5051fca1422885c9bb123a438c4b551098e9640aa883c2750c3544161bf8b80991f323c4935103939e0cac4d94ed98c9a194c76c8010a19b159c5ee85d503124332880c2a91c2143fe1e98bdc98d7019c1c48c6a954f0e5455350fb88d2) (ReplayFast.packedGroup 6 0x3c9e2f985d09bc30ca46f04f138b960f5a644c10d19113c3615283049dcf1c441824ed9817611d276bc5f317b93b4e3a28e449d9f3dc469f4333829a0cca024c04907f9356e2e58d5a93871a144e149cb8d0a272a277c68909dd39fe60b80d49c0f057c5da460f8cea183c3524d51a09a064a68ec0cf18d532360478c7a98d7137c23f4c538d161cea614c2790c553066140834e977317fc6a84bb588aa02dc2388c2918892eae1348db2970b14942ad42c18f2e1d1c2388dd305822abe1b58f8b17b51d6e03180650c2d05f61918325019605f455783790eb52abe21e8edf0c523e842bc83f90ace3c9a3adc75b019605f421e8631052a34745c28aaf09c92e16318829502de30042ad4aaf887a18c414a8edf0c5201a429381418846156c0a083fa82fb1d6c0658fa702fa0de448f85790ca60ef6789848282fb05f43ad80cb1f4e0ef42bc8569155e2e140088fcb1fd214ea5c2c01101c63bf2557c0cb077a3e843ad85790ad2210c2b3817d09d23c340228cc5155e277c553ce2b154e2a8a557cfa70af215a42b3801110861934329858109d231ac76c80e3180e184c8358cb307f1210e6be8bed07f10ef60be875b01963e9c1ba8011077a194c2b285771372210c7e581150a120f14071853a90871934329801109d22e144ef853707163c0c4218bb3155e0e6c5f58bb6937326e4031828d0056082a5c2cc6b01c626e60e8916f052a080a1dec75b1f4e032c0be837500220ef42348fcb022a14241e28efd227e14ea1dec75b1f4e032c0be837500223bf486089b921a2277c1de49b981c6292a1dec31f0eb63e9c065817d09d215ec5c2822b06ea004477e90c11e060f7c30e90d10a6e0e2c70389b921b60b7c42183bd155e431c0154aaf97660e8c557484390860bec7b74b85a29243341f88d7d177230425bcd0c121a126e664681bf127b3274608417d819605f41bc8c5282fb1d6c0658fa702fa15e4329856916f21d6c0be85790ad23e8418f8fa7002226e406e80df09c20e2c5c2893d1da52e1629b84e1067e2ed44998ff117560e545d94b7980223f2c08a850901be0f1429d49b981be277a1dec3bd170a09645ce417d8eb6032c1ba831f1f4e05f400889b906d6037c27089df16f12ee60ff863096f3037429b8a0b067e2de449e8c1896f32de45dacf6f212a2e725bccec312660b4c2889022877b2e145d98bb916f22ed42c58355077935e649e904e937311a408a85091af20fc41e28edf1371381e1f88f5b07b905f6065856702fa34e61bc857882fb1d6c065831f0ace15e42bd90cd1af20fc41e3817d137301a40b68295210905f614681718bee18b2065c3250eb63e9c065891f02e205f400880c71f96153c3188295180105f63ad81711f4e032c48f8d391dfa3c0c4dc817d18bb1594525417d863e05f462e8e0720e225d44c2898b1f7e254a703c65f05e220bc42a90d710ad2dfe1088b7e98bb0bec73282f3065a2094411881f18ba206a69cc4df018d26e60b8875b1f4e032c48f84d9018d05f62b3911f0af505c63ad80cb123e3e9c0b88f3d0eb6032c0b88fa7123e05f42b289b91dfa292c4f0d0c11c2526e618f822b185e292c4dc84af018d26e629b89e1209e418c4dc49e1927a24cc7f889e106921e3a525c67d03823d8a4dccf6f212a26e43d049e19266282c7f8865b1bed01fe03f804e82fb1d6c06581711f4e0c7c115817d22620a348b88f849373197c88e8a4a923f15a41bb857882fb032c3ad8efd185e03348a681711f4e44c414a828d009e428c8b9817d1c0d05c63ad80cb1f4e159c2bc857b06ee05c448f831f219a42341e8913f0a763f2a48fc0cb0eb605c42b3857906ee15ec7d38efd063e004461790cd1f960f4429d41718ace15ec18f911e81971d6c7d387d701963e8485a8170860f0bcc1768f49126105c660b831f057639fc07540cb8eb61f5c48f831f21ee032c4dc84af02e23b5c767862b2286456428485d90a1a04144f09091060e2d4650084b313e50c1e839830721721ed43889141054a44724f0cec313c21a1c179900b22c505c618f90f71a720c7c14681711f0926e63ad891f063e032c87b89b916a23b5c3158631218e10ec885906a9daf0c7c3eb8fa7051a3b5c7c28139182e42342844b51923e26e43ad831f21ee05bc76b862b0c62450c21d854f220e21264248b87069a2d4276bc295051a44324dcc0cb0eb6247c18f90f7137234e68b6862b0c62431c21d861b037e082483580dd01ee03cc84149b98eb6247c18f90f7019609e414a828d1f0a26e469c8ed70eb6247c18f80cb052a0a347c28c17009e454c07a914e9a73282c03480e10876149c781855b02a63b0c85549b98eb6247c18f80cb051a3e1414a8d3913723b5e272817093731d6c48f831f21ee032c14a828d1f0a0dac60b804f229e02ac4dc4d39863e3b0c03480e1087645d478149b994163b0c1798f3122cd032e3ad891f063e43dc77e816f019645b431586310876186c13982091a7226e425785590a7a03cc0a280df024534e618f90f71d9e1f5c6978d9d0a1126e6065862b063e43dc2ec8ec3141642a44dc873b0f6a427a4dcc2f312db0bb44a2c5af1269032e3ad891f1dfa0c7c70487d7052a0a340ff804f22d6030488a84dd0d02032a48fd135123e44c2499cfb91dcd247e48f89451e05247e3ad87d7126644d418f8295051a)))) (q (q (q (ReplayFast.packedGroup 6 0x38407681b7158210442038ac8836f0b346758b77070e2afc2c1867d06c6005c16d8ab703c206da203c0dd080e2af48e291c31a7b0e845634cad84a2095c55d8cad1571101e07084010822104c5648acb0d421b3c29d854f080d147607080f71a7a2b148e28abd05b20b7c8e38ac10826147413a8acaa38f0d8c5f24d3d81c234f2203c0e1080e040c0458ac51a7b10142018ac118122b0a203cda9011a1014203840915762b045648d3d159547161a48ab2a38703e464951c198be00428dfc147156203ec24e907097fb2ff46d44fe79fce2aca8dec18703f6072a28ec4110a3a2b228ddcbfd158946e617f8344a36f094c55e4bfd873a0e645368bfd158d0d962108364a367008c36687a70e72001c1e04fc7883e168271dc0351c75303e045839f0d8700ac07d8ac68c430fc47e3451d880a1b0c56240038c4216240ef825103aa00d4019800315722ac460781b5062e09b411786f704521c842dc85e883ab09443d381d503062ad47348ab886bf0d7c20f86210b1217640ef82511b462ae463486f70e4217a42dc8f2907e22afc1d6851d14d934f621291b31a7a01a45628087236b0ecc53651b384ea440e1a38abca1770c7c09150ada15a03a424e8ac707320e845628beb14d942b61d18a6d1fdb03ec1cf8ac69fcf0d3455d41d797f2075c55a45ed869a2aca2a1c26108120e1c1c48487094e12842c18ac9158e1a440a885ed0a821d943c1451d95962f945f68487094e12842c18ac9158e10547f38abd04c21a440a885ed0f061d9428e853f0a862acc3e480f710713f9e565808b0832368c55c825b17ca129c564841509422b1c5f6858300d209c41338ab71fce2aec0c1856d03be06d437b87210bd216f45618f2907e20ea455f461f8c3e18845628abb04ce32da7b2c0cd1b0d2d7e0348bb92176346a5a4c2950c62022c10549bf8d0e26fa41ccfed0996135c268883895032a0417882fb12a51a5634a866321592a2654481ce951f42548814a898c26082a420c80510812a1e2558658937f1a2434589be950320cc179881a910b14ac68d47ff8ffe221405c887090c32d245404805900a3d9443b4167950e059c0af8860950f20340b287f8814f029c08d41d983b22d7c54381d916be2a220ecc1e903de07645474a8783be2a1a8d8c457091546be89b85f70c552ec61d28bae955b2ab41d18bb0a35b059462251ab88b23e628c4ce4b23113bbe2b28eeea35310c42a651a7807a02ec09a51a58f521b8c0974dcd88aa02dc2384b0b9b9a2c2a8d1c45909b644c281dc3bb207613c28d0d0330915467e1218e4aa33b194432a859c910f084488588871dfd2366119821111b21bf28cdc1c10411398601e83ee9bf71c3c5e34c63874639825afc1e503ea07bc5af4b07881637ea085c1070216318a56bc4c51e912b4e0958ad6952b2b4c5834a8d951a16f454a514f8cea15b48a75199801e003415d4e5b86f2396c3fa4fab8cea3eaa8cbc00d08ce465608d8508a3270f142918502a32315ac0d287f4999714bc665518f8b4e30242e7518d878e173a8c5c3f7009946260e882008f1f0cb43c751879772316a8c2c5331a3545de2219176a307222405c8874a3031804315517f817626128bec28d037e08228bdcbab0c5145e62fe8c8ca2ef05cc2af44f5877613d28bac2a504220c228b8c66d0d0a0cc46ec4e8f8ada1742489c9131d1e18aa8b7c56d0c0617428b6c49918110d961b284fb07b945ae0cd8bbca2cf14bc3534f57866e3d5a8b1c45b08fe45666c38508a2a70654113514f8c0616728a5c1ad1c95450e0d4857aa26b02ac3e4513186f211f25bccb7900212eae2148baaa23f10a42108afca22b008403a824f00c13206229866b0d2e144c2588c80a21b137c2424c219c8a114c610510b86620a9c1814deb88ae37aa863c56d229542e61378c8c959b04b40938acc9f13193c7c44bad8c22185421486a68f7309bc11646358d0e1ee43be85bf0c7618d43d847b98f721e64319869496ef10641c645c58d0e17125b9c557011e1562599c65d0e752b6e56d8b730b0e2dda56dc58b0b122eb2568cad10256049c56d4ad195a204b45994b07960e2b02580cb01156d2c2e5638b0902522c52583cb1102522c1a580cb0102522c2a855c00d01d542a62b391371965428e0ca8224a13f0c5c6955091832a3072842c0910891420e05280ea9f8f105c7e3507f854e0c12839c377002109ae007800d0576317a0c7c18f04d60722838c0a101cd41ae20f835f071d41a60fe802c8afb3fa428485050afa41361ac90129e2b10542048546925710542f749178a4a1412489c273039d24362918f150a05227e17682f312550bd644f891905ea413448685af122e3e842b282e71226292c48f90b49027143c2a442f59232413448682e712260bd40708812a0c707140d7504d92324134834447588ea02ac165504d9232227c800904ca09f06ac725489f913e16dc48c504d85f6204a805c56f0706168a800c2a906bb06ac7d38bf50af60b2c1ae8ff1818600427f4c6530a0a14241b390129f9f10841ea42c188a60b027dfc6851bb13ef62fa85d09f471c3c1824f8d8eda1ed42a3861f0d2534de2978d369f1726b417289849f0b06bc18d8c1c8d87022c3614f7d812e051c0884197845208940cb85ce87e702141f9804c9eb7159c2e84f3d8be618aa798c4311861) (ReplayFast.packedGroup 6 0x284558814d00be2adc0118033014a028c004800d00c209845648489080a100c5608ac3094e16548354489801a028c052805501422ac40a680330012017c55b802302ee0184200806904c22b245628da919662ffa1bec6150c32171c34d865884c3104456085951a2d05de035807700d21074562405581422ac40a6805f156e002404a800b15960984035807700d22b1420c841b082e2b045648ac30b1a1a44276837d09122b1c02a87830e6a24ac3ce81118b7238dc55c405580ee2b1420d8ac9082e2b0c27680550daa1d94088851b024a14fc0b1817715650df66dd872b0f35098656580a11562053402f8ab7004600cc004837d0a8a1b2c03086c70d661d943948261090e165c560858d0702001c6544597890e0284558814d001a129c2508ac9158e1a442a08bed158909860508ab1006600240a6805f156e008c2a286cb0ece1acc0068597159209842c6838b15810986348805f156e0024005892b0b7238dc55c81b9059a09822cbc05f156e008c0508ab1006600240a685450d961acc0068d15158216341688e791d12077c0f08ab515762fe45364545882a104c2078ac915822b0c253906a86fb2b2c02f8ab700460284006858306fa19ec33a867d04c215142048413158a2f9456045458b72160c5658ab1029a00cc00486cb00c21d9c36a85ef0d222b2488f814d012a14f4275832d022509860508ab100be2adc0518009001638dc55c82d104c10df605280a31bb90c2e00684150812104c56482e1958a2b042538be484c3053419480230066083418081b9063226543798c730e3e1b1c2f3833280bf017c06e82dd157a09840e0834706922aec6868ab284c30984560805f05ba2af407182e101422ac4052830b00d601dc0348ac5082e107420d8ac30a162b2c56486ab09da1a4450389f686170984560805f05ba2af48f380a11562017c16e8abd04c22b041858acb191a4712185c025029a00cc004841300c21b543b2839b158a0c2c0348da901223f9a185cac50826053404a8a271452105c20d8ac3159213b434881110f36146c2448ebc84c30284558805f05ba2af405180a505c2196406e80e3001a164c8f8906b071e2b2c56184251592142c35584ed0d22213c17d8a0e80bf0294051800b03a2017c56085930b36196202fc0a50146002c0e8805f039109661e0825585fe473a02fc05b23de0df43648c291fcd015e1cd8ac48013093402b82551596002c004825903a21814034805f15820e6c562808b23dd096612a8acb00120ad412c80a500b5096602f8ac100ae0024126800b03960e8c53681fb1ac109561308abd00be015c004824d001609540e8914f068509561308abd05ba002202fc0570012017c56182591596098412a8abc84b300340058da70b32171c15a830a84ab093402f8ac3083e01a402b8009001a002c12d825515722aec2e6825903a207242cd828f044a3b748ec425980be2b0c20f805704b62ae42e6800d056a32c202fc00900be096416e8abc84b30ad402b8009001a098412c8acb157216642e4830ba1a247c202fc3b700ae0024126800b03a2369c57e40578012017c565825b15723acc130805680bf017c20e842704bb2b1412bc39b158105fe15a80a105ba016202fc009049a002c034805f045a2ae41278abb239a29b48ed8615052a072a02fc24d00d20024006800b056e029402d81d10c2a072c30d8295066e46dc55d405b8b22165a02cc31d18360c62004cab704ba095c55e8ab906162adc1288abb049a00248e68a6d04ba2af49008ac504ae2ae412f8acb001a002c11685c9067a1f8415a90d10c0647c48f64009956e097455e824d00120d0412b8ab904ba015e1858abc8013097c56584231586109c560835508522b249008ac504ae2ae41288abb04ba2af402f805b00b2015c126809500161a3c3048227045a08ec17f8317156a2ac40bf84ed1c4e1b4c36c80090ed2005428d8a6d0a8a47f2900c25f1596107465651ff8846171c6dc51f987622b1a8f2c42704d247327f6cfed158136861cc8ac098f709a463d470581f21c12614c1fd0b410d863648ab306c2368455d4361a3ca106c0458361158e153c614844ca3cb106c0458361158e153c2268bb9093a14ea1b0c36123c9368667e91ca86c347e41b0800d0d922acc36084a701d636841a482d9157947e62128ce080f70ecc562407780ee01ec8fc51fd8d922aca8f3cac5073a479c53651fb8c4e1132680c22d07ba0bfc680407580f201d48fccab30d9229b28fbcabf17e62b028fac6c91fcd47ce1da8ac68e571d94395516d882610542078ac1159245b45614bff97fe2aca658d0d1070d2ffe1a58aba86bf01a46d1824d04e2099c55c8ab71576060c65881b50dee1c841d98bff158a16f41af8ac2a3e3109c1c751ef874629b2834c08920d147b61ce8ac0a3d70b6c32c8c5f014a2f2423551e98d9217b28f3c6c9238947961cf8ac08d9303dc36451e3875a0e241ab8abe9963162c2c48ac119622b2a8f0c3010225150e565862300ce0e0c2a151df83a607740168a6ca3bb0ec453651db8b32474a8ecc2dd01d6475e05190daa3ab2ff455951d387462b028e8c5090a79473e2dc822ca39b022403451cb86922af23dcc09123862b1228ec31d0f71101e28e8a6d080203842038ac5080a2b048e4cceb23870e9c55f44078a3a29b402a805f0802)) (q (ReplayFast.packedGroup 6 0x13ac1ee8ac2800701540018ab704e2440a001c05500c6477c03a805700aa019c0508ab1006600240068003159210540038a6d00ba2b0467980751c762ae41368e79157901761cd8c0f1589001e02b802301422ac401980090d8e1ca436586b300ba2b042c68e330f4a001c00082cd07021adc24380ed01d1017602a806700ba33c402fc4a123e5017600680df070d000e00680030812104c170400380ea015c0018abd00ae0284558803300aa019c0068ce11582163473c400380ea000a02bc05500ce018c0508ab100ba053c0a3814d15922acc55e86cf0d923a941388acb14da2aec55b81dd06be2b041ce83a1158a1c14563405581422ac4006811102ee2b0402a814f19c22b2202ac11100d205745598da900ae2b2c6d98abb0812075c0358055157a017c55b80a1156200cc12a81d482bb015c565830b01422ac40a3825502ba2b0c02b8acb03ae0444034806b00be2adc011803300120254006800b00c21b2c36a8767045a38ec2f78ab90b72340212ac177158204440068cf2845b02845588147022205dc560800d0d1e33cc02f8ab700460284558803300120444034806b0d961d9c03086d502ee2b040ae8ac300ae2b2c0eb8055157a025400687a5059a0d1417f811309d60f742dc861f0bd105de0ae8ac300ae2b2c0eb811100d201ac02a8abd00be2adc01180a1156200cc0528009012a00342c6841317fa2acc0a380610d9609843d2872d0f4e1b543b38ac90b320b3400385b9070217bc28a868f2372044a0aec0571596075c088806900d6017c55b802301422ac40198009012a002c207815d0d1e05dc560858d17fa2acc0a380610d96098471d86d50ece2b2455c8e2704aa17ba0bbc111001a0e1c0ae868f00ae2b2c207811100d201ac02f8ab70046028455880330012121c2538ac9029e13b403087650a3d057602b8acb081e0444034806b00aa2af402f8ab7004602845588033001202540ae8ac102ee038c253834515920bfc0a78c651c4d05de0ae8ac100ae2b2c20783b703ae0444034806b00aa2af402f8ab701422ac40528009012a00341c78583045a4744564415d80ae2b2c02f8ab70b1a0b5202bc1d7022201a40358055157a017c55b802301422ac401980a501460024006817700ae16e416b8ac3066605741be86590b920d0c55c82cd01c6060c65786ef18e631b439886c7042a043c12c415d80aa057455e43338146029402a8abd00ae0b5c56181770b06165416a8ac085af171c0ae865880af05dc088806900aa2af405280a3001a441c30b85830b2a2b0416a8ac307ae110402b42d583ae0444034806b00aa2af402f8ab701422ac40048095081608b45648261028e4752130c0330f4a0b34856422d804600cc0a787a500c20b3436a834505fe389a0bbc1d7022201a40358055157a017c55b802301422ac401980a50146002404a800d00161a3c34e86a10cb22b240a781771586103427680610d961b3436a87650d661ce4713851f05fe121c12c822d1572335c65742598b7215b41e091f106aa2b020ebc11100be0ccc55b41778b8e16620aec69d05be0d0a088c05f156e075c02f8ab702ba044455c840100aa2af40508ab102ee2b04212841f084e2b245618acb029e16f4638417780ae05740888ab90802019402a8abd00be2adc0508ab100121064661841b15822b2c564858d029e38ea0aec05f0142029403b8177158a106420d84171582142c0ae8a6d00e62acc3828d3c82bb2ac403b8ac5082e2b0c20d8ac909da106456586c9028a16843648ab3156e01dc562841915821634447815d1fda212a0ebc1df157607840eb8a6c822302845588111029e051c5648ab3084a106c8dd8ac08223044420f841715822b14032839d07321b0c536411181422ac401980090802017c55b802300c21b5436687390222019404a800b15862f7411682ff1c4e2b24212841b15822b141ce8a6d215a037401541118802025400584270852108c5608ac9158613b4713835504b1015602f8ab700460284558803300120254005814d00aa05dc13086d505aa1004213842908461b345608ac915861ce42768e2706aa0c0408883c085ab098436a805502ee0284558814d00be2adc01980a50146002400582d50b061654560833309562ae471b82d70b72172c5648ac3082213b48d944ab829a002404a800d03060c0471d8c690226102c37784eb158631b41ee85b904290cce0ef81e51576473453642d79c6e17242e586590a12166a16ac06904c21b5402a817701422ac40a6805f156e02940518095001a002c1be84ab05aa2b0c2cb8e37180e2ae427591e085ab003402a84ab09122b040bb80a1156200cc004814d00be2adc01180a3014a01a41be86cd0e72098438f86d5012a002c51383550a8a38dc30d8ab90d1e1a6c18083330cb2044c16b82d50ac213ba2a2c0230b720f04275859b0cb217242a2459b8d3612a429e44ab80aa05dc0508ab1006600240a6805f156e008c00680a3014a01a41be86cd0e72098436a809500162b242cd8ac309da389c1808ab91c6e17242dc865907820d5456084ab23e1166e55885970b3314141ee4597804616e42e585458df22ae21bec37d159210442068ac11586146e8f891ff150d0df62448ac1080a2b141be840b15850df61be84410886404c58185f30cb212a429d4489894e47c2130c05502ee) (ReplayFast.packedGroup 6 0x11fa03ac21d0ba901ce1e685d480bf012c0318085089e089a02ec3f907fa015e042804a804f1a24011c65d20f5005e7b786928013195432682e2800f176c2b188d8800b06a47254003830e4702000c0010006024402e8ac48007000c0028ac109422b1c0118a6d07622b1455d8001011e17b2002c02314da00041ce81108007008c53691d300060004032802314da00140da8ceb000e1ee404940078006039c07680eb000201ac032802314da02440db8abb17ca2ddc65682530ade19f403b8ab6800b000c0738001004600146d48102800b2b1c01191dc8003008c536800300e62b0400b8ac50002001c2128ac902962acc00281b523f1001e0028017158a01cc5608023239229b2002c017158a01cc560802314da12848fc4001802e2b140118a6d2386009c55c8017158a07540398ac1001201ec55b8251004629b403a802106ae000436380371586107c6d18069157a09bc0028543181100160398ac1006e2b0c20f8bf08003009c55c8017158a01cc560800900020e246d18069070e2af41378542800331cc0398ac1083e2b0c01b80050716160c0004005804629b4010800900ea075403d8ab704a201cc560841f158600dc36286d103ba019c0138ab9012a2af402b868f06861f8416682ff062e06cc5588005000e044a02bc487001201ec55b825100ea008c536802103aa01cc560841f158600dc36687210ed2077400b8ac5084e2b2c3118287045e10945648067004e2ae42a085eb158e16e424b849f22a5009e00b8ac503aa01cc560800900f62adc128802314da077403a8021030638ec6e185830df61d9c1d38abf06ae35f468b838915862b2c03385bd0c4608542f5832d18e22af200bc1d500e62b04004807b156e09440118a6d03ba01d420c801700d209bc55c802702ee38ea013c01700e62b0420c806904ea052200bc073158210640118a6d001201ec55b81dd00ea077c0a48da31572015c2c18bf3157e005c02f87330d7631cc01381b9195d017e0398ac10832015c2c1838906a22ddc02f8ac31596077c0a48da31572000c3cf84eb094e2b240a5814f15662ac409c811c80af017c5618acb00e62b0420c81df0292368c55c85bd00f62adc0c181d5001209440118a6d03ba000c63486ef0dee31b43988721042a17a417f861d08920f7c1df84eb021e015a0efc05f158600dc000802314da01cc56081778b062ddc0bb81e480030754004807b156e09440118a6d03ba01d401080030f4e1e9400082cd03be1ada0a4cabd083205440a48ac915661b042538bfb0aa6064c29d405f80e62b040118a6d00be30220f2c4a1158d07560398ac1004629b400181d500be039a0eac0731582008c5368003080e017c07541b9859a000c0ef41b581f2039a03dc07b04e22af404ac347001101ee03d8073158101ee02e8cb5158901ce01191ee80bb008c8da400980122aea02ac2631c8100260118a6d00ba01cc55b81b500122b042c38acb00aa01ea004c02314da0ecc004407380ba16242c58acb158209a4652405d804629b40fb81b91596008c0ea8095156e168402e8cab00d22ae40398267006a31a455e8c73004629b41d683b5157e2b1c66d916d1b6e2b2204ac02314da02548e941df81da03920ebc191039507560118a6d00ba474c01191e314d901760118a6d00ce0e8c02e8ac08373008c536805504d22b14034842723d901de8ec8abc804747d4044802d0d922acc8f48abb004601dc56281b903aa32da0dcd1e915761b2455981b9239a075613391ca83732b040e991e9157607fc55a81fd156e008c03b8ac500aa2b2c2c48e350dee1cbc0018417158636ec2438fed01cd008e8f48abb03fa2adc011920104be2b1456591e504ad008e8f48abb00462b2c02a91e504b9008e8f48abb0372473420081fd156e008c0ff8ab503a61b2455985891c6a31cc0ea86c702962b2420d91bf084a2b146d08ac683ab2adc2c485d9006e0f9c7e38ac2837347a455d81fd156e074c3648ab3049a09a4133826315962af455c8589029238ec2048415158a0d8456441b59946024403d417787420eac8fb415d8ace15fa088cda91fcd01ce53691d314da01d455d8265156e07941348acb0b12098c55c8c690de61d9438f8267157a01cc559811101f247ca088c00301ce039424384a7059a2b243488c9b0f361bc417f84eb00ad0256132906914da017665b807a80af048c5584055812231ea004c4191589001e212841f159213b456140038012025400680a101460294558803300aa015c0018acb04d209d4137827315762af455c8ab700ea0c04011805d000e2b042448ac90a362b0c713840d18c9001e02a8003159609a455d8273156e076c13a8abd04de2ae4683805500062b2c1398ab7004602845588275157a09bc55c8301030609a455d807500ae019c0198009012a00343778c7318da1b4436382150226102c2dc800680bb01540018acb04e62adc1378ab9030609a455d807504ea2af403380a11562029405180090b06165456081df09561b5c0da400380aa000c55d826704c6099455e8ab9156e017437781110b060b440dc411180ba1bbc02a80031576099455b8267157a098c55c811115820b443ca411180aa019c62b405d81422ac402a80031576099c55e826315720c041328ab70306015c0338009012a003463686d1042a044c2dc85bd000f))) (q (q (ReplayFast.packedGroup 6 0x37dc3708f1502b605a43e2888900c2351c36a81268e53196c3428461105a1414286831d064a1e0c19082f30f1e1ec4394478f85e6118441685050a1a0c7419283210f1e196c342886b02ca13446fb4873865a1a143d187a10e1e18fc8a0486f938a21fc4a4882382ca208a425d121228120ee66e8788906b0cac83f482d863a0c9469a482596661db432e836f085a131486a854d025a382a411c65f1bed1ffe0b28df68ffb3c144c747d196161ee671887b905f621d23dcc2f11c611e9e17988a88f4b10f4318479f86d61cc23c3c79d0f0e24a23cec2f3214d02e63ce887b01721ff23cec0bb016a20b23cdc2f3132d1e56172878785da25223c1cd351d0d1dce6b980e118251da644f8f42851f0a2414780688ecf1b446f14735942a059444c4733978a07441398f5a8e6306a42c0472f9606140a396c70f0df11cae6f282c48e53250c538897e8e43159c2bd8d771afd1c7e75d87059a9e1be237dc5f319951be61968f0c8def14cc6d546f3814603aa378c4570a2a122a377d08b0ce626ca373c50f23411b661dd8fc28daf115c74a8dea8da73dbc50746d1818a0042367c08f19851b262598e708d8f19ac4d046c58792465a01ac03522291b0e00590fa893f024424f427185ba09c20c1c67b03051b060798c128d7719ec8054127824e3df209fc68f22d1013609f804c8d6f19dc8c246b3810a462a350c2a920511a7660b8fea8d2319746fa46638cbe332230fcc430f0d102615a90da80fb102403e44cd8cbe1dca208c4110999185640490988c1b0acc7d642d385a6412a2fbc4ff180d172e13785cb1aa91726326865504ad064e1388192861b0c3464345838d163322065c0cf1bc5020604080cb1312160c4c54081810225ec4c5898d0b92144c4b482ed126e0bec07088248bdf151c62584f08bdb111453345eb8a262a0a1dec379123e15e4329856b077917a66c686e08bcf10cc2a645d78a62346a2e6c5111505160e2d785828b9302044bd898b09a22634753808112f6196c81145bf838a06622dec65d1a8d166e8418cf508fd166626f8c2c8b2f3bb402c4595821a407a2c6c5650fe905de32e8176880f137c20345459b0218843b044d782de156a065c5b3131502064c58fd50196020470b89810b5e262a040c98b02fa0202203c0e1080e37b2040c4d70102253a26bc3df05da13bc2d784d7126e26042a2857da16a3e822a2c0cb09de0bec7ba88250876137c2ab44d78c6218ac221843b0b5e01a42fe89808103032c21e8f7909ae15143e883fb01020c740254545887a18c4193829109dd135e065857d1eed0d2e69890108197151421e894f019625741b784d7131614341a5858d12e61494290898d12d2198c610837f13020014277458d8a8a10ec1a5828b087a253c065895d06de135c4c5850d1cde1d0c5e6858d131a423c53c458d8a8a10ec1a5828b08862ee4315434b8a8a10f44a780cb12ba0dbc26b842b13161434487834b0a5225a43338c2106fe160e6a8898086970dbc4c5865b1d4e38340be88728197135c2a2843d129e154c2a7843b0856262c32d834b019621cc6a58583121e3a2c01e8a3b0b1a36041b58e0c8b1b14f42c6905d0cf23ab22c6c97310e6251c08f810d15a9160e439831d0516251c2c18973023e043459b834d1679160e6c08d7308b6188471285088197151421e84431316352c0658bb905da24dc19d8e2c8697151421e854f0a4214a46f68459131a11f41b580cb1316151421e894f12e63f7c26b85530a9e10ec215865b0a1a21cc12c8e0d121e0c741458947021a2cf459b834b06a1135e2a2843d129e153c215898b0cb6143425f84d7099625a4412895d0a4214a422c8c2f1fbe25cc4c6847d10e60dac706890f063a251c086832d06a115163188545180115f626f8ef48a8b0a54277454386f23e822a0c083078514765b984490aad146e05d812e89df3b4417988b4895724e4250c2e505e626c2036c06d1436179450f406d8bba177c50c4031943a288c2ed8a20804300c4010806d1c91127e20e91fa893b01a429886090a0e140c695864f0ca63a7c3558d9b0bad125e01e8bd1047112263018afc883f14741254415879a456423480d4882717542e7826f0c31104625f8834881f45ec318440798c21562200c5651f310efe15282c487570eec70e85be874f0aa484e4399832242f21c7c46115d10e06342905e86fb12c46c8436780e6194c6a94363865a1a5a1b0ccc10ba903a624e80e8847f12e428787b280bf159c039815d1c1e062411f805e86bf19d4295860d0d450d4662187b506671c443ac8fdd06090c2e031817485c31ffc17080b70176208a170c83b016a256a16bc08100a10b5633a86a685a3333c353427184e20cf2146c037160d0a1e0bd8063067909961088fe084c317046ef830284bf0aa48ae905484bb1fbc622425981360472026c0810099095e1b1838a84ab11a42338be284a317cc373423792663bea116d095136508767b78a16842b10b481b90b683cb003c112822b04de39d20efc3cd1a15077607f8bea83ab0d9c1ed41b98be61a920dbc45908ba292a0dac28d230106ce2fb8cf8830715bc1c1859c82ef02dc6a34149801a034a09cc139110602d44ab4139816e02e4437411389061392088c3bb1ab237aa087c88522ee01a204ac4592261024e01e823680f735842be407789ce) (ReplayFast.packedGroup 6 0xb4c2ab850d0abe009c79280f11bd9007e18e8061064a004c08f8321003e00d426e804319fe03846688d13167e35e484a832d065e0bcc494404389ba2cc459b8c8700d500d600980e10026137400f831d00c20c9408f8b3d068e0d3459f8b3719fe334200fc01309ba03b403083250642007c5b98559006a02b468980e101ee021403c8b91170e2e2c54b815107e6319c78e82d31af22bc412681d30085021600984dd003e038401a8061064201e40428b9080f3004c26e801f01c2090c03c8ef10af501e61908079196d02b600984dd003e2dcc18e80ac806b004c26e801f16e60c7401a80ad81c2330c62d833e806b004c26e801f0ab214fc2438325015a0fcc1208347006900ce01984ed081a411a01acb9d172e2dec0a784ed081a14643b2803518062a6a056c01309ba007c2ac8105045e0d1c57980ed01c2318407b8b0d153607c4645408589da0b4a021c5170041007e042801309ba14a42a980ad003e02c4021834d15e1010e18e8c87008502c600984dd0aa614a418e824701c20cfc424401f864a0c841178ae307e6090412482470d662d6c5a68b47169e2d540c081e7003e0d4c05886c100662c542538097033a2d5c37480250d5902c608180df01b102b62a985270a52021400984dd0a7e02b2057cc1701b102b61908ec300c20c744e180ed045e038419f8f251e3a0b4c22a80ad015e04ac6a340af83a608bc6458a85011601a41448848815b1154094814702d600646a34085802613741928321063a11646f684071a3e031435980e1095209ac3688c3b032a092c659807985123c72035c349167d010e1a48af280270c941908013003b304c6f6401381fa1a3c296820100c20c94190831d045e036c0c88527023e129c00e8b09164600cc01280130abe2c2c58a83f30482092412386b3028e2c9458d8b17163a2c842058355049e060400f80790216084a009c025063a0c9408f8b09045e0c2c2a98175180635041a08b2700d6023453e8b0d0002101458e8013029a094c05b804307c22c9200ec31d064a047c19080db0d1e02d409c810d168200741858d4101720d04586401d804a0c741908325016a04e4086811f01b6157c58583f304820924123808500d2093459b8b43167a2cec59c8079003a06040578155015a0a32057c025015e20740ab80b1051902be01280af02ae0a3209cc139106e02ec40f40b9865a02d605a80b910310f861ef83e31c5e2c8205bc3e1080502d605a80b7127d03f6100832502d21834296820100c20c94190831d0a52047c36a855f0ece1c740af884f021a1dcc68f80db01fa2c223b9c6b318262c2a38ec76704021b5418e8061064a047c294860d0a5a1c7459b4767863a14a43b3860c8dab018418e8529064a1834296820102ea023436a876785e220c2201c40300851b56294830b0682047c36a8b3f0e3b043481f46d5a07e04341a38b3c8c1b14b41008061064a0c8418e81910a52047c4bb88291296057c5da810d12c22cdc60a8dec832308040c845e982a6457a100c32506421ee4100832109b23b0c0308325063a17a4306881f103a201c36a879f1cdd183638e860d02be2ed4394c2fb12e91c7617d895e8bd30bc42f482f3020d17a675c82f3109a20bc6f482a5021a1d0c387914084031364030832506420c7429685e90e3a02ec17987290cee14a4353832905e22134100882e8e53216c4e78e07141d1c761788eb88bd317a44af82fb103917a676185e9100a02dc33b85290d461a9c40f82751e920dac1b7881b086e156c58983fe8dab1a2469845e98c1a17a434582fb1baa207a306ce65129117a64ba8e07104d14b619283210f7108066f482a5021a3e8c3a14191864a05a65b981750ab10186192831d00c234d48ab4107820e460c05b80b512bd041e41f88030176209a030c0610cfe1934190807da2863c72030c31d064a1e0c2308321105a1414286806100fa3b0c083889b142e273c0b2868b13d637da083cec30f060bcc4bf8877129625840b2868b203103f605a884080fb018418e83250f060c84781831d06420c94030878309b61dcc6bc406188c220b4282852d0a1a1c7418e83250f060c84117872900c205a42578d7308fa02ac1ac85e90c1a03143b387731876064484a86d501fa24ec03e899681fb059418e833f0a1a0c8433687a11e3a290c14780fd040101f60b286850cbe0b9438f8663186240543ec87db05de041c03e46d59e4221d2306c4af1ae602ac3dc860d0c472524178882e8c1b183426988268c1b0cb40b286850cbe1c7c1788663202a30c41778033020e1f0403e45e992fa0b943b989a682d3018434284610a0a143438e831d064a0c84437832d0bd2188c23e835902d21cec3d087670eda19b433486d50dc2269c3068a108dab21e430688948c471184282850d065a17a426d81688bd318cc32f8c0b12fa17a443a41698d0a05a412dd05912f905a639d876d1bee1b847ce406188c21414190831d064a08bc2868ec30d0a1e8c387816900c2222486e89b712be405412d8f0c80c30c7419083250a1a13ac03084c502d1096e2ec80331d8605940838c310b0610ac13c86230c5e1ff43fb81d300f905a676186850e761ed475189a702b725f4178812781c22142030cec30d0a1e8c387886f10e60cb480a87a10c7a18fc181825b00c227a44be8f2f11250186019873b0eda)) (q (ReplayFast.packedGroup 6 0xc8400f80ad00260b943dc80e110f1004e009801f015a007417881271f71007600f8061015a008c7c0801d098a018418e801f0046270434580ad01761e7c86a402383ce0414056801d0176059400f831d045e0434011874d0e8a1b943b6813505ca00e44cb867f098a152485b854d1aea092428689b5085610cc763833b1a4a0fec1ff8c050be61adc0ab4023803a02b405d802283cf02b4178831d00c2007c0568165003a02ec28d86df0e8e1b6c3ab870f05ca079c109822d049e375c070885a849f270438f8a0e84270c74030801f015a059400e80bb0a361b9436f87470db61c3c0f383290eea19dc353850d098a1b820f3cf0d1382008e2628de8803b02b4190801d05e23c9400f80e1107d0076109801f064a0184056802306420c74127825305e2007408682d2803b11640b2801d01561c7c17289b31056136c062847d024205ac63086c103cd094e12781650026007c1928061015a0c7433f80e102f2047c178884d021a094c05682c303522caa129c10d02ca46b438f86db10b61c3c7868329068e1a943538b2f08520a3a127c0ad003e0c8418e82e5010a03844cb424982ca1b846ba850d0d4e273a109c321100e038478e4191852206a46b081910c5508060b084c9176907ce086883483cf2cd453f83a1166d02b60308321064a007c18e887512ea252408680ad03ce008c00f8321130a01840098325063a252443a897d02ca25d408680ad03e6263c10080810ac61db43da854b1f0e10ac4c886770d6e084c19486a50bb22ee427a8e1b12a5084e00f8321063a0c940308013015a07cc4c78023130a252443a897d02ca25d4086820101021ed47c389910d6e19dc3b6854b08561c8c2b1834f04f218bc2ec860109ea254c70c804716bd08064ba897d04020ccc391876d0f6a0d3c2a58279085618bc2ec85f30d2a2642100c329065a09444c841f390ea25f40b281f30eda10cc2a541f3929221d44ba810d03cf1d64279863718a502b6190801f004602b40cecfdb131d02b619080130a1a007c030897512fa14444c886770d4e0ca4192887502ca02b4391834f04f21a8c2f9819103e622e20c8c32503521cc43189025016d02b6190831d12920c9443a810d0e220c1431c8c528047007c009806106420c7433d819d03ce25f44ba894902ca0434011850d0a2226443538e17065202b42c1834f0c723b9c39140ad8642001483b40238642007c18e81e7129206740308975021a004c4be8325004602b441383330eda134c37040ad92ea04344be8165015a257c7f78190815b378c07080ab127602b46a78834804725244ba810d0d1225f40b2832b1276047c011895f01c205e451f8df704ba12bc89a41e780260c840f380051161079e177801f00c2079c00288f483cf06740b282010d16079c32f825c84030bbc00f831d000a235a0f3c01f064a067419080ab0176079c083832101c200720f3c0ab0642378c0028806833b0c84192819d01c21ee20cec321064a007c43a8325003e3c820b5c67706ae1bdc1c4401f85e6007a0abc3591b71007e17d815700260184190801f0cb60c740b58819103e2084345816504b905ae19080e112da057e19080051e39055e190832502bd007e19082f3064a004c0ab8fef003e057e17c885d064a0c842d7800510e1007e009832105e6007c0b2819c803f018419082f3003e0be40af810d02d622ba0cec8b10b5e00144bc415f833a03840af419d82ae004c0308325063a05e408f84e9166d06467ff876b0dc10606043802c82d716bc002897082d316dc459415f85da0bcc1908f1d000a25120abc0ab064245340aa846d003905568608e1302a3038c3ee401f8156007c6f1831d0642399200fc01f063a0c8403082f3128224fc0a8836b1e910546190831d0e62229a01ac4331d79007e18e8321064a004c05584af0f92007c179893e803f131c43e80bb1285007677e8de31e49004e030832506420c7400e801f006a004c17680ab1bda3b0c05c89c305ca26444ba8875029b043441d410b93e602ec44d4013803e00d418e8013095e007405c8061064a0c8408582e5132225d443a810d0f121c5c38c86e30f7a02b42f48ea282170bb400f40fd83520a442c0862b204a358431880b78d66107a01ac01f063a0c843ca401f8642007418e832500c2004c01a80b91af20cb407e850d003e0bcc43c89a5021a02dc37c401f926221a400f893a81fb12bc05c89c30ab2054c07e80ab1bda042c02180bb1e49042e0558ded1276132c49640fd81fa24c4434893b0cb6097207ec2d3008604343828c44817319dc29482d0816f1c5c38c875f0f7a3c2c279406b865601aa05ac3570af10076070801c815b25d46228874803b004c2578325064200740b485291e050076190832500c202b400e832d016a041c05b850d0f7204e41a8810d027102de1928013095e05a205ac0ad06420c940308013003a12bc05a850d02d102d619680fd016a02e426780b710d902d64ba8875104e057c05a40fd85e60bc441f8803109a043422a8e1f0df102e63fd801f103d02de0af8729016b0cb40868c450db62f34387884a8163003406c40ad86420c7407080859cca188a03cc60715f901ae08684551c3e41fa00fc10d06a1004e00980e100c20c94190831d05a6007c3c3810d1d6d010e7ac8868806b1e6c494401f802613740308321003e) (ReplayFast.packedGroup 6 0x15a41d347e58b020dd43f2498d831615ea4c5c72909d2139c1bc898982a215e2394c97f06ea1ca44c0cfa7221d1ca64bf83750b22038483688f702fa262406e8be301b2260427081030e5224f24c4c0dd0fc926065f78bf90c6125fe2bc897b81ba1f7247bc91f06f21b7c2bc856b0da1181e2db85af11ed164633e85650b2225dc2c88fa10c0e18342be87d7182e097c403460d8aca19f44bb85650cfa3fec1bd83570c1a38fa303c5911f42159433e83751ec643040e2860691b301940bd45919f42159446c80e10b2125de48f8f63038a40aa2c8c591123e116487745918cfa0dec3eb84e90d76060c1c18591095923667d08e4b06ea43042b2867d1b3e42cc00188d892e7461c4b8cf7512df110c31843f7863e0fda4b6c32d1e1d25a61dd8f6c92c33dcc21e8f6104b925763458dd292af02ec2de494f836a1adc4a5cf7500d211043184947883618a24a2cf75040925061798fa48a930d242a4493f8d1637dc6f08cc8832f065c2e949398bf60e142ce49378be218a2499c45b0cb1238676987b491bf237c25d88e092630cec034492d85620b8c19ac33500d124ae233846907ae046c283473d81f21cf21b9cbc908fe11f41b986d092530ac4749907100b11cf639e8068921f1e946918f788a8315043d245918b220b6c7088c78921b10f47bb840f0f85236632984a52141230e0e0867d0bf2385c2b7c59f0b4215bc67348b5876e1d82459ccef047122be28a8a7091531a1479548a78a520f82447c0c9002105de22981769107194c2cf487b8a26196c43d487d8e522fda43dc73b1f1921de04c8b0a90e70cb4437c5131b1d1cae22980bb0e5611c2436c4631cf921ae28887a090d3063c89e485d842221723bdc2110ef521761dd8457021a309c27b47958cee459a189c1b90d460c4c3ca485b975a1a92427c50d07c121365e4847e87c30f84351484b88b635cc48b85251e0d21060678d5690270ca400447ed80c634a2394c06302f5183e33a86030d5505d603281748a6714cc03444fd8676183a103c60317b1080e1038cf7040506de32981b687ef1fb42cc80cd09be05bc242855f0ab20fdc27e872880a3020c028479b82ca1db4409449d8a4a2ba210bc525122e41d428341df8be60f340ef879b106e085c1458c2b093920de2f983cd03be29dc0cb864d04da06e23cdc06700ca1e6a418c1050a0d20be33c87be905b17cc29287b10b8e1bd432786791e4e366c48b48299a56141a389c10d1b9a1c4c83f48218f461ea47a487570ee20dac2f7481f84222ef2189c26d032e0c4c84847959a161e54793481d8cf238b467e86a289e339bc61284f09037002c81c43138c9e446c28d8d10861f0c4c327830e86270f342b385d50626354a18bcd5302320f3418b836090331f5c281430f8ace0c3a402c3cd00e6427c283430f80e6088c187846c8b8f1494329864d0a06171c3d847fb88b6149426f8b73122e1fdc486847d0ec2155c65e864d0a8a0fc422482231e4d1fde29283e10f611f1626d8d728f8305cc5c247b18a4a1a8a3cfc6e11866364a3cdc3d109391e562b98fce8e73180c70a43c18a4a1562181c73907810b5633a82d50d460ca42ec83030b83191c2e0478f8d122f7a3c4c37308f91dd60e290668ee7475c073476b88a616f23b3c45502ed1d9627583d48e9b195c241473196e2162c5ca47299b82051238fc5db01011c7634487968e2f0c6c168470588b62f2a37bc6550ca2195c2d1903123391ba62e785d504de428a36fc3791cb91b6e1db8f908dab046419346c1813a11e461d41878ad6061c2bd45e9866e06e2148cfd9052225ba2c9c5151bd50e1e85d8144851b061c0fd802d051a018c03291bd0bd2164c2bc8357218213241c34695872a2ec231aced901761caa2f4c18703f600b403191bd0bd23e84146802f0cfa1644306462397660e6c5db460d85b60384303c46d23d517a60c381fb051a00b40318e4f237914b65c6834d16b9146e27d84212235146644d88910a2a223228bc10d190513d62ee863489e709f41428924899f2f2424144c999c62de2253c4a705da0ba447744a791860be44d141c984e60722240c6d1090111b632c841f88d2119c008440d93620cac4e64097812e0ba417c8878812f217c17688648033006404b44078d4a14f2202c4b5098e23a2201c9b105d224121f9c9050502228a1f1c09901cd07ae0f58e7680f3159c03c841287c31a9c2ac86cf0aad0d4e69286a886a3374c86e434190b20bc44c743338d0a1a2c4e743158aea086c2e8430b97ae3164171430588463c4a053c315014d0a464bf851512c90a3e36e8760851b00b403181c8851303040a240bf8966280204bc097025602fa036c6a517561a9a018c06d0061097621e863107f6020c127425389fa361c23f424f80960fea124c10d0755018672582430c61008e1928013111a018433780231129018619280611112004c4468453064221d418e887f054a1a2c32f8aaf09663f8a109c6790a4a1a9a0f3c3cd15f9055e89886530fe90186192832100c246440ab81a90fea396c2b486d10f71055e19283211e9502b625c84570a1e31f2030c325064221d418e887f054a1a2c32f8013111a018444a866f015a15842b38bdb08ae224469a8fe8824f12e46d240ad864a0c8443a91431e3501861928023864221d40028f1a803b15d40cc4013864a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c0fe42638ad215ac447425f85e6260a0ffc06300ce112a0fec5b70b6616bc47e40b7880a237a04dc0b7204a03ec00f85650af2026c27081fd005e07fc1ab8c1083ff02dc2b290250022029487741fd803e15942bc81fd06ea18320fec0b7038f4094887401f803e02de05b82a90cfa392c0d38d9f1f4202948e040b7816e06fe2b2867d1c9631348318f62816f02dc2b283a71c9502de725867d016e418c71f40b79c9631342b284a521dd026e015809b0aca15e4812867d088a0dd4860801101ba13243b9409b8056159433e84450af20fc4725837501360e9c73d8f631c9e071c20e8cfb063608f204dc4451c9615942bc83f1035e32443ba875b1f7500ae015819103fa02dc015809b123e40945e4880f02ff1b44635409ba04a03ea015c0b702fa07f401586310c52026c14a81750852398a0bac631052a04e676f806881f72f2407bc91f01f5026e0fe802b1dbe18c405b891f21820a5c611855b0abe136426f906108b6367c407402b816e07f40be843d088610ec07b887102ea00ac2bb809b235e01a204dc1fd02fa02dc221843b01ee10f4438891f1f4e2f2407d8011013631ac2be409b887605fc221809b02723e4c193417f844e32e4131862a80573e9c48f801117923584193809918d600ac0bf894482eb3e9c48f80110132133a09cc335064d03ee2b290ee81ef07f421e817d085602dc48f80f712021a1449c836b0af2160407d86530ad64314447848281f7247c2bc86530c9a30ea07bc43b0886159416e8068816f05f405b80fd016e03dc3188629052a06cc0fe817d016e097c07b862901f636c4145863103fe09a409c8579182e18a40738db102ea18a476f861b0852156a09cc7dd01ba139460840fb851602dc0fe80f70c6205f412f8dc9052a18a4134867f01f617d449690f681f719fc05b828b03fa03dc31881ff1dbe18a40be825f04d2014c43887d70c36108c21384291a5e3bcc071811d01b604e207bc1fd016e110c1d1862b03661a0c0fe817d016e097c13483a30c561cf421d91070c3606fc3fc8c1701ce082407d80f710911fe600485788e7b10ec22180e10afb00ac8be8068874710ec7ba428b83fa05f405b825f04d238220bac0f9182104e60ba8a0b0cb62a043dc8f03152a04e41d1839b14f509a67b987a512c20a540d9425f8cfa3e842b281c10afa0dd44008f62816f097c05b8631048607f405b862904be0184134890111c6409444587d70b0215ec6b0836b19a63254214832105161cf44098df10e8a437a145c64d1de6201a05bc1fd04be05f40308269204a222c3eb843b051618ac05b819b035a24341b58c17211a240434288e3063a007c8ca873d0ff124362bc8d0f0c9a1f748839088816f40942c08d61016d0a2e0fe843b0516097a134cfa10aca0b7449e83571c9e17ec8cf8d490c6101867b987a5087a01841348423192a090c6b04269887a091c1fd4061887a018212fc269121a003c70481af04be0c6c87b425f921a15a42bc836b04d205f40fe890f04be240434289a1130e18c24d0c90d0ad215e41b5826903fa05f4487825f12021a140388c95130f10ac49cc65b0b6e16bc45088631c1a236a486c17d03fa243c12f8269127a1954326856b11162434318862b0886330c171490d82fa243c0fe825f04d224f42b3856b11160024133890d1a1218a2486c443087601a239ec5b70b5e12fc475426983fa05f4487825f1ee624343d2896104ba139413485f5079a14f439e425f9f42392c49c800d06b6097c62649399c96159433e8f63127a43040e28f730f4a097423685f10bf620f4767490f82fa07f407080e3121e24e40078a42927307f40be80e101c624e448789870c5218c449e85671a11243e4868c93121d261e0fe817d087a26847fd8987148715a470483a7035d261e0be81fd127210f449e89a10caa3fec4458443087601a407080e3130d2686221843b00d224e407180e10af219542b5888b130f261c3158cc30f55261e13387aa927319fc2b288010d76118c16d86589003392c4008631107a24dc33f8565127224f489f8d3f04b920062b282dd0cfe24e46a442e18ace42ca09cc2e1100225a409c49799b9642f42e84877a0e221da4b1c97b0af5256e2fa8e2e9117072c85e8fb48ff3374c22a845312c6192422a84530c6a222a2c8c2f90ff10b7633e85fd038e167a0fec1fd05ba1644438cfa7055206ac5fa857b059615a4447837a8b2321c42c889418b5e2502438c2dd1f4e21c44a6c91f221d21c616e90010b22253416e859103fa05f48008870929b0bcc4c348718d0a21c249ec37b0af121c62d782f312b62534438882512f111de23b865885bb164440782dd123e24f40678d57131703745f1493d8b2242ba3e8c53b22721d82394d0130db90b762c8880f01ba1f742c881fd1ef605f42bd82dd035a0c6c87b8d0485bb03842bc906d0af644bc3eb80af05ba06045fc8ce910910b76081817b011e3042101c7dd0af507f62c889a114863e9c4fb800d071605f4394898b02f23f4c838809903fa06ac1018cc50fa1080e8be893c83fb3e9c4fb800d0716080c0df82dd193a30440fe884894871ca42c8880f85f6203a51fc7dd147747042bc4a298fca02646ab480f8b6e16bc4074a2786f2360c89849a18e5226847d38a0781c627de00887dd13d70dd42bc49a181c61f94403899597c6) (ReplayFast.packedGroup 6 0x15be32986a08997197c35842e785ce3e2a0bfc65702fe245a23cc65918be11e41bd41938bf2064c2b744bf897e132c4f241ff83fe185a40bc5d92091204e33a846c848b091414f44c78a1e1b5a25ac4c7096a25923e8c64f20ae2f2230bc41d0c2d1dee36e85068eeb2a2410446bb96022b345698b2c8d071a2c34388d28cb714bc16846498b423ca4281864f110516de0868ffc88eb08445a5430782e601a2058c5b3060e16bc058801f05da26aa231c2a70ef50c1e231832106460c1c231891f08ea06ac7d382ad111e0b2a23ac5af0b6e02c400f8682860f11d423183070c0e16bc2db80b10cb6238c450886311b6192447d836f0d0e3d547a48dd3076e23c42298d2f11d50c1e23a8463060e181e0d58e08860f16bc2db80b111c6181c43188db060e23ea23ac4750b5e16dc058801f12c23dcc3d285ff1eea1a0a23ac2ed0b5e16dc23180b1003e196c4cd899d119226a40d58bf51f4e1a1c3cb89f706d61d1c15784748d070bb44644649875e0ea42d785b711f61a1c49c44ad887a0de43d283ff107a1602015c64d0055118e2d780b1080b007c173c2f305da24d2148c45f17c5097e28688b483f702ac09a417f8a4a097a058c5b70b6602c40bf904f03f5097e05386a683f716cc058801f095505fe00f8462816302c400f81fa82af318c7268a9f074a2a92058c0b1003e392c48f815704be06ac0d38bc902fe202212fc01f114a3e8400f8e4b0522204c2fd85fd04bd0a467d0891f1c96159433d86c11bd9055e34180b1123e392c00f829105ce069c0ab888f00ef2f2403b42e78522007c40b42918c920c6c00f8d510aca02c4324891f056e46ac69c865b080a282c25682e705221cec3b682371ad2227a256cd51141615940588649123e3e8415b91ab06d634e4725817d0b6e007c32d84ad0d7617ec40946bb8162247c15b8fa7179215948d5801f0d7617f402d877500d11aee72588131f4119266a880b11f420dac2b28d391c9605f42db801f0cb6272c42981ab05da12b6463889d10be3a8445f440588b61f442fd84050a06106c2128f68880b3ca479b8f6881631014058801f0b6e16cc2568e4a8247048c29282d0895b06ac231c2ed11951016058801f0b6612aa183c687104902c600f80b103f700148a588a48163392c058801f1e4a06ac2db88c081631a0c05841579c96069c0d58fa10aca19ec0ab865908ca4702058c0b10636007c6a88e4b016206ac7d0836b139607ec7f184a683f735444e5801f1c9602c40d58fa106d6159433d840481631a0c4298d5102fa029432488531aa205f47258fa10aca007c6bc88170162204c2ec85fb0bfa1a1400f836b0cb6252c6bb87d70e760c1c3da8ff914f102c67d38e4b1f42159433d84dd1dba003423180b106ae060c35d84ad190a07ec69691790c6119267d38e4b03363e846a8801f10e2204c2fd85fd003e0dac6bc82370d0a252c44f842d10ba19246e948719aa2392c0cd8fa106d6159400f867b1dba317c4f586bb05423214318842b10bb196c6bc889f0d0a0bb402186351c1a242a429cd51109305f419348138c563214409481d854e2172409c6291cf61682407c2111ba619146ed440582ae374c2288658870b17ec1c285a082af1bdc1c182ac814b229400fc405014a055c00f4801923e26023fcc0dd147d1cbe2be867909be043a23bc57708ed1016052801f055206ac80082cb0646026604c80d48057194c292872f0f61007e00f802b12810b6e33c857d110a097e4b88068805700ac052801f04be25ec2028fa70cf215e406e91c105b617fc5dc87759eea41122e1c4050bfe170a252c4090949007e01580a50cf2070400f816b8e7a3e82052c16b014a07f23adcf5b19aa18241ea428b813a0352052c28b055200ac6cf8565003e19e42bc873d1c960294001428b82d60a2a39ec5651c7e0d5c7b1416b82d61cf40158d510cf2069c1548a3f001a262c407473d805635444b1880e880b18a440e862a82d700ac6a890ae803f1cf400f816b0b320bcc0ab84048e7b007c015816b0d6e15f47ba891f00d243043188e13011626242bb820a8b33116407b416b85e6007c39e816b0b3206ac202459982d61cf400f82f3080a28a4438416b8e7a007c1ad82f30056196c35b8f75129e1664318842b131221c43eb836b02d602047f78f410d0e143429787970f661d1c637473d85ba007e070801f101d183635b85c38afa2d2403445998d6e25ca2bec33b0c0238b20abc1ab1aae2fd4438847b02ad10162d9840487e311f422e845f04d1026e2cc8fb080570bec2d9802b01360bcc1f885af1306400442944d9842245d471085c2816b15940e080b51c7d0fc604d867d038238fc2b283f1016b02d452544a5816a09a21f8c5b307e110162d7898287e3026c01582dd07e216bc17d885286b719fc2b38d0f05c2450c7d38269211a47041ad82b10dd10fc604d8405035600ac1f84405813610144388d570897030c3f244058056026c1f8c2dd04bf16cc2d7825e85bb15940e086bb216609a67d38010813700ac0fe802b013609a416e83a78aca19f44bb43a3979205fa16ec45909b207f423e856506ee43ba134c02b03fa16cc17c85650af20dac33e82dd0af6069c154846d005623cc48388e508aa09a42378743179a0e9c476831b115e235216ec02b05170bcc7eb42698b66132c472409b8056)) (q (ReplayFast.packedGroup 6 0x1b140d58263087205e42728411082a162415682cb015605842c4865d0f461ddc3b589fb137609944fe44158356098c20a8972845310e425b817909ca10440d58977130205840558f8f0596374c32a8ee8826f181c0d5826309ca104421c813712ee08a43b3c5ab0ecd26060bc84b712ee26040b046078646181a4b8c2750c5524f64f1837f13d924b649e90e48dd714544ce460780421bac06786069087193c326857f22b23fec8464805867a06e20f9c9c7112a28140f989ac8e9b059410a436986d20042389c5d50b9e182c6d646eb83561b340108e7f0b011b360d580c900411ae66fd87a285d70bac48a45c7943e276c4d889ff124a2264506881d139901360268f450abd16263458687139112de4c188588453103483e8228879f0f3c30485ce893b317c7334439939602c2205cb8507b90f4e0d985d086d3107c1b441f983f218aa0f2ccc103ca00421b0c01107a60d821d0c5f307420c4c317864d22663c9a1e0c5f3087a10e41d88f270c9a14d435143b1983a14d437a43a186262f9c4c4439f8cf20cec63f439d9982004471485cf0baa182c11243938852104a0bfc56d231d04de0bf83c10fee0b2c3278137122d0e4633a86030ada167c5eb916e862717cc18943898a4a171c24e88051ea10bae175881486af1a143448a0e82ef12dc0bb424d807a08d2102c1bd040908a64e68899136221644f887131419083e1d88a7483d736c45bb8628802b0d7400a41dd9ac202c20d0c00f1341005600a8021835600820cfc1ab033d005600a904f0592067e7d389b8802b06ac827897106360cfc1c88d6101622a3c00a802189060b2a00ac61100622d94190832306360af40e980ab0192005463b8021033e07745f98b9f073e2e520cfcc0d07f6157c07f8e7e8043303431083590abe156c1bd80ff0786148427240158c2200c41b58a9d002a0e4c5cc83570d662fcc57a8b9508160e844968b9f0a9e15545d08b53029603bc0f580210d7209343758229033e06841078b7c86af0e741ab83890d9a0dea1c9cd7d0c420e72064c0c904050e46827831b067e0c843a68573016218440188a8f14b62e4c2bf8ff70caa15a411582cb16fa1624647836f07222e5442189d713b60e044cc4391872e0e441c98a9d173607745cf474d8e9a03244f0c7dd0afd03a689180e91d012766696855a939706ac6b04971835625c24d5c08b0ee925ce4b982ca92e3272c725831b067e0c846b080b10c2200c44b88a8f14b627642d589aa9397098c18d833f1ac202c44e58a8f1c9602c422286110062296c5cd87a317762f345118eff136126de4db89b493b327bc4f98dc513d926de4cc89191cae27624d5c9c71246286450e8dff135926a64f789ed0bca27ca471cf23139d0e765ca8b9b073a2a722c4c9ef11c626da2c3c5890b0e2dba2b9c1ab02b90f2e2b981e583ca0f2a30cc06300ca18624d0c57321c926763428c3687672ab41d9839b15511a565d2869517520e6c5d3429b81220a6a1b4c3d306d1262632690e48f2726ec3c9891c930f057484686e893070bac4d8497385560ab40f2897293033e3c2de49778d121a2c4e049738caa0ab41e5c3cb0ba91d9e44a885513da1d9c50246d393ae024c44a4201913227c450689cd10b2080450a421d9ede0874369850f140125c64928a1f139a26c44f88dff1445078653781e10d7525965dd89db085a285237bc3830ded256648f8be287630ec457f4955893619624a8c09119bd0ed66088cd903e307c41da83a9075e2a824a7caa71c56394a4a2ca9514de0e5c5688001128a04a4582486d9db621b40084945961e0e5c58843ad808a11320f8c1f1074a0eb455548698be243cc43490c68d9b019412743b187620e7457c430386061b324a0cc091b622f7249ecfbd07a921467e98850927305748468cd4926b33042e841f197520ecc55141db83e2076c0f08a9683e32a4c0f88b6c925b27bc80b90d4921b08ec80441f783ee2432487c1a7211924360f18a8d1521242e2128cea920f23bc1bf88fe920327fc50685151445214642884d30972211a428c851098227e247ec379088923ee46e83bb11e923ce1b7901107764012478c5ab11fd23b610886a082c3222441f89e902c2291477148e586de40d2471c2111235237e214853a91b70dbc70648d58fba2782087c6790afa043a10bc679042614943d8882908460f5c10b800d0235084e19b8212918f19e43d847c186be13f421b87c100d1212e22d888f06b214223f3c7e7118d048e89c82170a06193c09147fb89be1fec42547f59cb61fd406287dc8e9b1d341654291819e0a42469c4db1a3d231e33b865a8ddf137437748bf821a3b5238bc6770a521c5a409c565102522d622b84ca896b12d44aa84bb12b122be8c88bc92261229e1bc91311fee2f22452c91f0745228612e8f730f4a108c7ba489f8a4a3852358c4df08fe117c075435d86ba06ac241c6550af50a461bc82630d620a4424145418a82300244ec85317c61f92447c45b21fa3a022c6c19b0b19220e216895090e30ddc1564863980e1b7242fcd7d1a6d12b62b184ca84c71fd41318e5a877b0ef425646ef8cee229a333c6670ddd1bc633586f082ff19440bf485d887a0ffa0f5c01503d51b0e00686c290a715a44f546f385b21bca358c45d20a1165634585948d431a1c6ed423f8d1208fa30bc1891f09) (ReplayFast.packedGroup 6 0x9f449f418f8cba271c4cb89c102ca09f42b18455059d060600a835d027302e40038677100a09441338f3c826f19743cc40b9817200540c78402817316d40c780b9002a04dc1908138826f001c00a858f064215ca05cc0b90aca001c33b80150c0604dc7ad81810b4d063e05c8007002a02c42b68603026e41e20c0cd99070615b433b860f094643aa09bc603031e3a3a05cc321002a04dc2018015017204dc2da8139853223e446688d710ca0fcc19581650b0629041438a4c826f00545df82f9002a0bb42d488c8817302e4003c321000e19d409b8139000e00540c081e10ae6078c17489b083c700542da857283030e44058413982723544003413983c6001c33a8015027242640678d6d0aca21c4499413983c2078c00a909903020a4409c4181802a0a440c041e3816207861c88006839b158c12440078642001a0d5c68311f1067e0cf89a30cde26b20cfc6710ce627ea015c1e11005001e00382c70905001e0cf802b0356001a0d8c8370df906ae00a80ab0362129c0d582e9133e265c4d3865d1bce364a0d5c0b711ae06ac47341b1894e2f0417c82ed118222f40d5c68b0ed5067e00380cf002a426406781aa823f02c430b409989661daa015c00700560264035c2c9089500ae00380990186033c00a806b023e00ac16489e1108611e208fc0b10b1206042e184390cba0ec408f85c722aa073208fc7a30e1e16b40f94099878201ae0cf80068043008426a84bb1015008647484c31019001e04c82cb042e00540d380070042047c03584e113be34d40d8841f0a0a078c3ad841083c731d466381028363277c00a840b094e025c05881e280d70b2c04c80070042047c00a86ed033601ac3c190ab0ecd01ae058857322aa01aa08fc5f30ace0d4c53b86fc8043001c16581a701320054376819b042e0a448a680530716008405891250ece0e843c180b100d7170c0d880968043159c79391af0449001e04c82cb0336085c00a811f052207f40358215079e001c4e689b113e20a9c32e8020800f0a141748915135a265c00389ae842b0854253843905d212c44d34215812e129c0f1c97708720ba459989a70f362692035c19b08c60f3c035411f823e078c3908d350f063fa46bb41e3802a047c14c809905961bb40cd8d731ada11dc1b581e3076e1d846bf85310d3e1a6c058912504ee118c034809f010e16d40588a1f0e6a10344e684751249078e25781e305f216d43418735042a276a0f1c01503c623e446e874d10c9078e00a81fc823f0b2c00a819b023e02c423181398b6a171a08fcd7f0e4245341ee40998596085c00a81a70132047c21e825d03c608a45c283c5027108a6175826283c710f4006835910ba31d4114411f8d620fd40f180150d621bb408f80b122aa170c2db88890cba0ec20f1c6b103c610f42058255170a464c09cc1730271102e0d3801505d602c42c4890311fe23bc46688a311ae239c2b1866f054e395c32e8f8f0c950bae2b382ea83c7005402981e30a4a095441685030162449483583a18d9a21920f1c015023e02c40c0c6b91145047e0d390ab0741026600a82cb0dda085c14c8607023e078c429809f18ee0604016806300ca10fc205809883c7047c00a86b103c60fd62928255005635dc28141e38162066c2e385c3050a0ba430b89ad000e265a08fc0150d62159c6bf88091afe0a64376881d1a1e027c1fa8181023e025c0f186ba903b1ac46bf85671aed181e165819b002a181c058846388c62412303c2170d620b2c2b38d7f0c0e20261c48d768c0f0b2c6bf83b7002a085c3588d0f06d607f447788e70966181a05bc0b711f223bc25888e68f83024422347839a6a420c284475b99fe103a37ec5f30ace3d6c5ee86fd07a21d6a3b3d15107ad1a0e17489a68ae702c4341857311451d6e031844722b51bf66d68a0904491b3648188a311ae23744838211007a2b9a362c1651e2101ae47a88f911de143c03541b1816209f40d886170466084437e87570e1e26dc5e3909b134e37cc4d146b991ea240c43288ef119a235c40e88dc8c2f0ba44d7406b91ea239c43288cd00d6235a303c8f511ce219445f88d6839b073437685b6839b28247a981cd0b6d0ec64bb88911102223443f889510f2225c82d83bb0cde0ec22dbc5c304fa10e40d882e91332268c4d289af06de12cc2db41b1938e265c4e089b5139206c41dd803d16d6014457245c3a28e228a2b9c90311ce233446b84b78422197435c4463920623fc45188d707e6001a21cc99f082b0ba447343cf879a35fa1d8c56308c50d4e2f981a70ace3d6c1a983cf07611046585809687bb1d6c7e786171ab61aa203bc1a700ed0f0600a835d816242621a9c3a105d70f04793915b1b59085e00a9099035700544044193918e1f043018216802b413c00a41378326385a00ac31b0029026621b83fa802b0c8c00a4021939a24942068ad9143d005609b801500421b348008098833f0b246b04137826e067c0d585c2833f00840cf80c30c0e06ac3f2428b907a18c2131cc0707ba019c2ff83528453331c4ec419f833e04de1908136840312742bf413786ba04da0b0cf8f08e504de09b86070356098c04c8d56826f181c21c81ab04c604dc33b81610b1202e441c87830ece08020b0c1ab04c615cc2b3837505160ab416541378c0e06ac1318439026e12dc11482eb0c0e))) (q (q (ReplayFast.packedGroup 6 0x19e42348fdb0b5614cc070865f0cf210cc4fd823f140a129415884810376037412844a58866197c11f8a050972248c4e3868b054a373c77185d906922b642528a1884af0ac419b8256894b159c33c90ff081209a21cac395092319f4234c565038212942d14395872a197c7ed4395886618742d58923143a1a146e7868d0bb200c43818f5b1ac208348b5425f8f66097c3d643718ace29da0c2c18518410db6289862c830b1d4c1b587590ede17ba059c5c920da15e2020c8530ace12f4234826880371a14259845312ae19ac140901d1ba61ea43cc868d0ae21dac1b8836d0eaa1c0439280b305862ef411c81850d5e1ab438d86bd0082006c1a78dcf065a326c1ca84908c5b1b2472384fb8f761d4c3b784fa8c330ac426441cb8396206c0eb4531854a14c20bbc81102ee219230bc2f7107d05de477817711cd183e17b883282cf059c45145c79242249c48e85c71235065617b885682cf0bdc40a402182ce23e44848195004223bc43988d68c0f241417b8858868f08443458bd3068e2b62301c2a50f2517ae0d98628816f219447380b70b2223ba2f4c6850c86285c50089f3113612c439545d3923602ec43345c79b160d2461c41958cd219ac475401d856606ec0c681950039170e33586ea8b7f14cc2d58340880f10dc0228e18818f0bc4299837f09ce214412d80c7080e05e43dc838b1c850bc64b582f1108d14ce42a82f11309031e20380c6870b07041c28e170bf215f47ba85330c5a022c8cd45b79e0202022d6c81505e224422d3d065107d14c625985308b23114c4ab458f8d0a371a2c1c8e10d8d0eb63b687b509f5065e7078197075a113a2b9c4b109e515c62298f830ed515be395889a8a93114c3d487a312ae1dc45e684fb113514c6229866f0d2113ee28985490d2d13ce33585130d0a408479544d592fa3aa44af44818cf21202268c31f190d130e1ac86e8897b2ba453b8073205a3a6a189c6790bd20c4a087c1bb021e38e225bcae9079a0e4a251c679066e24a224ac7c30eb63dda0b4c2f302d1085e33c8216890713840818c4111b20e3434a4481866e3a4a1c9c3930b9d065e03383c7032e0f1c20e83f88447088c00844798272463223bc3cd22c50c5e26f855e848f10f41e683fb008e091c0d9862e83bf17cc0ef8a770ca6193418b81b888eb114423f446d85461caa231c5d915f9117e009832688bb17cc62d43d38a2a0f4a225c67902721a8c716852b12610bee17d859082ff19e430181c102fd10a62ec8e8e88370bcc176892e8827180c44f44118ada21a2206c6850f2d026e617809a84e315c4138440b890e199a203c45d0f11100e32e880e87eb19ac43d43f38d0e25a20a6c68b0299053e344901e8067053c01940ad8d1202b203cc06700f10fb63d38ecc87bb19ac2f543d388ae40ea1e7c603204d0f068cc8e2887630144745863081ef116c07b42d985b238421d0c37721821b0c3ee8932873f14943df421585e608521ced11708f90e0e33c82b1066e3cd471684290a6a116c06e835d9f8a09421a9cd811ada1b44273433b8232212a195c45909b61202131c0e104c50c2e2b385d512b63d6a175c0e1100d088611083d2859f158c476428781c60a161bb88d4813b027406c41039ef6040a10cc219205509de2ad84950abd09c615985be84c737b407180d284af0e7c42d42558be63d6a114d00307d90856268905280eb0f3453b8075082610a441441fd84360c5466a860507a9066633d8edc830305cc0d9416b856e0c9a089c3cd14ee104c30c841d049d043e3f08f8881e7274401e891a81930ba44d9405b89e60fca003c3230636032400380e100b635441908007055203cc0d386790ff20322079c05b000e03242be801501e6043c0c381ca821f001c6ab80c3019e19e4154810f03620c2c3ee819908d9043e003867905520952079c0070192355c02d80f5021d016e00382a901e6016c6cf856f1c95016e0b5800701e6071402d82a91025016e0b580f3000e0aa4064811303fa016c33c822901ba06020fec2711c5906062b282150af105ae00380f30cf205aa089c0c901e6001c6ab80cf0552030c19086791b3e159410081fd061616fc40940f3800e032407080f3000e0aa40648679002a095c62781a70f1a42f403380dd0d562f8c3ee840708ce1962079c0070cf20aa4064811301e6037400a832104ae066c0d3839d0162060212bc0c912c6001a12ac7dd0401044e00380c90552355c33c80dd034e044c128c7dd08d9044e00382a90cf2032406e8d57022608543ee8578842b15dc24e4113800e032406acd57229a262a064c2150592032410a80070226038c06a40c9819208560898007042a0926071899482270f8c089422988be2562089c113000e19e43298772842f153c21b833b0d4d044e0898007055219e432c8d9f000e19e415482150aee085c12b894e842f00540174113800e0aa433c8659042a15dc08942159aae001a0fec73909f612220f9cd7d1a2e174a0f1c94f17da07c20f0c41d08361aa2010c021102223bc25e88f88357219446e803d1145001e18d8006831f3a0c7a2815683030a6404f84628273182c3048068823f0844065cad91bde1a8205cc2e91359001e19180070cee196c05c8d5102720054003818101961c5c33b8321016210e432e81ab137e15cc08f9147012e063c25b8ff302ca) (ReplayFast.packedGroup 6 0x23fc33c85d7114623bc270838d06fe114c52f809d063e235c14381b109dd0276262895710c900a600b89051aa215f433c85d708b606ec0eb848121460bac45188d7002e241412a89030422354447f88ef071a12e41bf8b6117020b0c2738b19019a0c9a00ec09d003a00a4230852f070a217c7a04029813a00742be86790bae230c4ef84e11f4e02dc085831f094605b40a891390fae14240348e250052040a0a8cfa70cb5042e04e857d003a3e9c33c85d71186042c19382b100d2037401480d92382120a05bc6790372095419b8c1c803b00742978f3302a20b6200ec67904be007448f8fa7015f223c1a9801107421b5204ec017015e005c32f8925016e27c426289ff08a6027450f8687050e1dac4e6831f1d8902764ff84e113e2131433c856702fe286c4a0837f013a0c7c0c28965088a2eba0c2c941098a0dfc52f84532036065a04ecec5013a2c8a05bc017015e116c00b867904be27fc1a089650972007450f86871b4a1cd41d0809a803b116c33c856702fe00744998941056a0ac486084c306d1010632f8017008224140be818505d6242434280b6830b005c48280c1030a081c26d8806830b05f448488ef0a2602d446e83791f4223fc02f805d0db613ba05ac4b9085a163a020c0c1030a010405a817d01c2042a115c11904a1042e41c84e906ad02d60208017015f03841a04041808219f405a409383821cf2020c017068e05f423489df0cbe08ac020901701261ea405786e313c622344e98165234d02be32f873b0a920eb44f940939f4e214c20f801102323f92020c0b302fa13844ef865f1ac2159c0208d0f033635dc05785e919aa0834369810b111a024c4e9410b8cbe0dfc591810b0e760eb2115c0b31f4e13844ef84a5045613cc26984f309c2277c289858f0856188c8168c0089e728044fd89bb21ae27f2269cc8f220a2872252c04121ed11a62e985c6870f432c5ec43478cbe288c4ff857313e106160c2891f1f4e08fa0c2c185100221420c2c0c104be197c00b818502fa247c7d3835306d620042d68f0315023aac3dc41858cbe288c0c289fe84bf116c453837909ce3fdc04d846906a506164b2858e818f1b243d440c1802e030445c898f1f4e06140638fef0972247c4b5823f81c60042063c57d1aa225d4063895f047e1adc7ba86311e7a3274040900712a508fe4af898512d6143c2d340c79aa2261433c8fa712ea247c5e4801121821964071856712d60204287866f06fe1b5c4a9862d018d06164ba81851fde134c4008826830b05f443a8165132235d43b68745030a3b0c4af900f1cde02041b58d0e830b3e9c48f8bc900224304071899112d6097c6cf8984818303044038667018208fc00b890511ea3544403865f03090a1e152865f0b7a0b0c1a3418591fe13cc344850f08ae40cc61f40c1847e061406080d7050e20047d940d789f620e2060c23f030a35440608fb3100203844f38a050cbe27d427080b30cde0dfc52f82c0818308fc0c28fa70afa197c344828701ae0e1c25286b70c1a01a40b6819b0052040c05580c100221f7478b82a10e0d12966a886790cbe43e43258683094a14347998f350d460ca44dd85f30c05129661a84a513a51a0e2878c350b4e12944eb464b8d1227b44f1866f06fe1b9a1c3c0e10d12354487c84e101660e1c32589571119192e344850f0c96169e337837f1c7a0e94610438793da22244f181650a1e0dfc5ab875b1765035e7d3857d1aa213a41ab84a30d6e038c7ba80d704d218c431588531af632341c344a38a6616b42be82f101660c7c1bf8085044a09545c082110b6d0d5e2d381790f72036c75842879f4e354433c891f1792004486086590ac2159c07180dd0cbe14cc17884a3015a0a940424185802e28341a0818509720a1a0c2c65f06ae27c407081848ce740744ed44a588aa1a24410418593fe143c61a89db030a129450d41858a1e11543378c3f06fe06143a8435786ae0334617914d13fe143c22b8673187e317450d46738d1240ca1abc6890e6a22648a289db23461b144ff423f802e0d5c11f890511ea24240be8865100e199c0b285110cbe1b848a2876d11ba1d1433988e7017637a2339c37923463e84477825f11fd199e25c84f381c223ba11fc017047e13cc40084fb81c2277a279c3570cbe13ec0be8fa709e6283c44d8165228a277431689f308aa255a2f7c6691b1d13ce32f85ef09e603844fa45ef8cbe0d5c39d876d1f4e05f42888d690bde196e429910e8c97255c44a462d90a61b4436f45ef8ffe220227dc65f144613cc143c0e113fd097e858875509f508fe1ab865f002e0d047818fb30a2205f43dc823f095e134c41c88a7106605942168c30847f05f43dc8f031f6614441ab8822840f0a1c6c040178b6a005a0ddc45b1e99005e0dd88b1003e06ec4be825b01c2248432f8017047e3d5c7e08e4b040e45bc4e2819b1d7e0a941a3423f8b56284200bc9f90cbe1fac3f482cd142e1a1400d873b13d21ed400b85ab01ee284200bc9f9142e19ac10e80171dc217647e08a108377007c0dd861d0532201c02d80e11172197c40384330c3a23bc25c823f1f0217bc1f6844514a62e3401a84e11e36116c12f836b013517be47784b9100e16ac47b88ff212e13842b2845314aa12f680d8578894b15944298a4a88d30f2402e43958b5627b20ddc01f072a)) (q (ReplayFast.packedGroup 6 0x15646a5853d1c023604055832706d60ddc6a180af020a223a039d0e101de0c5c1f6909708a601cc45d410386de12cc6e940efa1c222ec09f86851e961f0c7bc84af09be1434761909708a603bc34985d90c5e01c429e837109de040c4ab898481df114c3da87b70e8a1d4c2388e4722fd016645d813f0d0a3d2c888829900b61ff402c842b01de0fb4745803d145e1cec24b878b0336056c31240ef8ffa4384054c8f71d86425c25982c11fb5016687088bb027e1a142af84af09be3b0c84b82c10339006e0008017100e22ec3428f4b2222006c054842b087a0fb402c8ec311b6425a02cc173087601a42a98555064e0ac419a80af0a8a02fc02c8f8901e231aa05fc70504b231aa057c567044102a600b8001100e006c0b990e11e96444405482d707da00f431880712252328c7c480f9180603c41c6820f08fe12cc84b40a982e6093c0578071225232ac05440af82e6093c3178f3b199a060465c80a981ba03e419385571cd63e4a00dc7fd0b6a006a004c1cb001226341714089811200b2042c8ef1212237447a83d312050116451886511fe240c02288fb15ee1aea022c865007a237200ec81110ca23fc46e837f007a03ba00dc8ff0b562412000c01b05ba006c00b800105b61bbc2df4001803a006c057801702fa098c4b080e10001007600d80e10b7d006e00b801b05b6024c00d8085002e3b0c0be88a1003a01144b589531322114c039c4b30d0a4072022cec3003a05f43eb8045123a28044e9888d0d0a0dbc01e80bb0f523d543f1874b076e04142848160808b3b0c00e807302fa3b0c6b0819b008a1a1432180bf0add01ce80b8ec3008b3a1425982c0803b05f41d887d70166246c4f1893d13da22244f989d101e619bc51b868d0dca007456e834d0692125c6ec819b1ac226a200ec88902a61d6c0988afb020a145428289e6803712440ce85bf010a005c761801b008a007418f89cd0d16286c4ff89f108a6041a022c01b0b7e021400b8073008a0e5418f85ab13f6275c4e3845309660dbc4ae404582de0c7c06b90f912ee0e5402285ab1432248c4fd89c709660a1a022c16f01ae0c7c33c844b0ace0f2c022843f188e430424e865901520a22083c37f096619bc3cb8753091d035e33c81b080e7006c2df8085002e007633c83270562084c06b856701ba1274687401b8b7e021400b8ec30036041c0b78a230d0a27fc4f884b308a6286c1bf8e85021e19cc00e80730c2200c45ac834d06922e242688b94821f288c34289ff13e2114c48091a0820f288c34289ff13e212cc22989571131006e76182cd0b56248c4fd89ed07ce1fc400d8a1c81b70d248d340738ace0f3403984b7072601e474e82251b5a043a000ca810b5a1ee406d8107000100768358b770039021600b808501260ef47d380b3123e0e8c00882f10b5a14cc540837f05b605f478187b907621a1401e8327032e28d4413879709821d4c0c28af8832f05f41de8fa7123e0e8c299837f150216b43dc803d064e3c0c342866f00222f2432f868d0f2e1b943a9818508fe065c0fd4185895e1bc47d98f390a46153c0ba4085802e0614488898f050206fc33e81c11f82392c2b2873d1a7206dc7b185d90336343c4a9847d1e5a020421784df010a189437f8232837f06740c2c017030a19f40e08e4b0aca1cf40db8f630336367c687911908fa3cb415080ab09be021416283410b5a16dc38482110e022ef20c2c65f002e061433c85bf09be0fdc3fd88a707c214340df89ff14362834337837f08ae1c743a98492837f16ac44a8a050d1206fa0dcc481064d061600b85bf09be229c1fb8185144616ac50e41858cbe1a140c281bf037216ac4ff41bf8f321cfc4918a1b13ae10bc730836b07e106e60c280530cbe1a141bf85ab124a276c01e83f106d641b470683af15f106c63fb82171709065e0a98349208615620c2c89502ff16ac44c4001807a014c00040ef95ba03bc539416d8e9e123a0adcd6100610556344850f1bf1054634486c48217066c1068bd2820717944ce40d78cf2095a063ca21191e00a450e40af9f4e159c30c80ae802f007c00b40c185e622da05bcfa713ed02be7d38d6105c243348468d0e80830f348ca401da0da0fe200bc01d1162056c00e8017142a02bc6a88a1113f219bc2be867912fa248432f8fa704b602dc1138a130d0e158c0608041018d03066a88a111426158c3438fa713f20dfc337865f0182031e4f480d70ae103065018a131aa202cc48f862d070627541ed89c507762dfa057c01d02b600744588a1713f219ac342897d0cbe096c40089e913be0b0204ec72d0f45024e33e8fa1012606fa014c5630d41007600e8029013a074c175409d83a606fc2d8898480530bbc00ec0170182007445c8911131e3e9c0148d51016e26140408563013a14bc6658f331e6a17641948949219e1a8431c8260813b3e9c05b857d044e35444c28679122225ac05984b906fe01044af84e10b4e2e042868f35219d01067d3891f04be02ba014cfa7132205f43428875005201044af8825140e254a020c91f02a900a64c8868512d6144c0148ec3018e257a014c96b09723e9c488891f04be0d4c4a9836b085a35a46b38e60803b030400b865f0082007448288a31aa223fc014852f0df6332c79a89030bb20b3c46b40298182010400e802911ce131400b89051aa2) (ReplayFast.packedGroup 6 0x424c34c908b0a1a388a059c5d90bba177c4d781e713590216191893a80ef005477e4073819a4432035c4bf16a1018664b88ce808f07c48e3894e808b019c64f402f857242fa010c0631a05000e32f90e28003000c0708001000609240008003004219fc2c080e30fca0a1434e402185520b2c0d381030991000e001867d0aca00041548e4b1f42069c20491c0800700041918002803f23fc4818563010900264f989e313ce14541d94003800600041648008803b239c48488d711fe439c4814019933a031a004c0030002002400c8e088037421c010401990820f8a004c001000601ac1f1400380020c8415482cb0006002400c81a70636001c00a801f00a622940cd83330036421c017865d008a12cc446801d1239011625989d28037014c452819b06660084017819b066601140238a0100362772023c65d06661ea43a5827d008e22348088880808f19743cc870104721a34392849713a626d43b5832d025a0d3a022c91d00362462017c9f3066622244e890dd123603cc13e8497146644ac517402b928a2222010c8dd11ce006c477401981ba2272004c00300020aa416581a7064200244268019092a007c000801505520b2c0cd831b000e059c19981770c2e183c32e82f71006007613e84968033005418d8007003e0ccc30385b502ed0026272800300020aa416581a7000e0c8400a84cf229a15dc1bc906d001241c4154801505960c6c003801f1116014c0178167004200647408551003a0bdc015401980e2222c0298019224a1d9c6848c950aaa01140fb8194804318c404f8555003b00744774019a35e08f44964009805e0a64004809f0f1a25e403180670892007c02d80728013007c47886068007002400080070006035415482cb0636037469a87dd17c6006432782df1fca15e400385371386277c1b5890f06ea35fc00f90f9043a33b41a88b9c8033000415482cb01ba1f740d38a3a8013000400180d509c1000e00080031ce6138c15481790596069c18d8007064200540178019111600240ed883d22561eac43b82fb01de226c196887e803300bc14c80b30012076c0ad878c8013007c0104003855201dc165400180020c9408380e10032041c004810f0aca00040db80471aa2392c7d088bb034a018445283ed182e0dec0c28d770fae404479690f30e86465427787570b26000a023c0090032041c0db810f0002030407b81850966114c0b084fd03260d7c00180690d1205cc08d8437008e156c1fd83ff0a1a0edc1b584f082c300240db810f018203dc0c28453096622ec342819d023740741f640f78032041c00485650cfa000426f80f7115e000c45283ed001e069415980d7038a09c40fe842f04320b8c1b584ef0fc2213c088410f820e03840048107021e06dc1bf866f036206142598453003e16c44bf8f4b11720dac0b68ed881b3409445240878c0a3d6a00cc001064a00040098009010e06dc45881690362061400c867d1aa23e842b288bb06d6144c3358583102e308200cc087036213840048169036e201c07688b1000208bc087837f037219e42be831d02c2002c007856b034a0acc06b8ffb01b20e2c1008c9d175e2d9c591811b207a10d41618b41032e006457c4161801206dc0b481b1021e19bc1bf8185100e0584229836b1c8a05b60b6874283730614458836d117506c60009025036106de45690e0836300244a68806810f00048128086832f0acc0d28047048201a40e18fd0810f00040098086830b22ac84b400380064582043c185010e19f40cb8565033a111472585790e7a0a341da419d820e000442981c6832f13840c2c3a7010d05a64588215097243820b0c5790ad2443a087c1692225021e00080130012041c4a688b113be1384059815b018210cc087829d005a2fbc043852c821f30444a7810f0889030606087fc82b7018c033844d005a3042087c375221d041e0048806820715a411f40ef9126222444d8c811119035e2b581a50afd02a66ba8c331bd1002600481910001006e1b78fe280130004004897b2285005e1bc8580801300040d481dd000a16fa001c2f31efd000600f801700020024001867900361bbc1fb90e1212e02a41f680d70f7e0e7c189850d22c213bc8088c251bd5035e0008017003602a41f6800900060fdc84b86ef21c205bc02d87fd01ae231c5c285d90856404435a874881af000400b801b22c21a24004800307ee425c05486ef21c20fb4057c453020502a600080170012000c00d86ef21c20fdc84b845302de0c7c06b89770966374c1b585790b0243143ee400380020bac0048001002e006c45d90e10d0a000c1fb83ed1d860d2c84b40038002006c004817d015219f42b288531c9615e47b190c50316000a054c7fd117643843358685015101ce308803117120e6c5c7401b8002201a004c00105d6005c00d8679000200246a8857d110a201c034872f088605cc5c281cb03710166808836f0451002600b801b0002201c0048193064e0ac419b8481079e165a004c001002e006c40380091e9644441f6803d0ffa016c8708299085e01647458b7715da0dfc2da88fe80b3014c57740098cf20c9c47b83370426120471682730011006e000880701c2024c000880701c2000400b880721c23d2c888801b00b201cc215843d07da02bc84b836f2022400c73040af8876110c21e842b09be)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c1b78634810b2fac2ad4055810a01520d8c3f3010106b600084aa833b0dfc44641998a4a1ec413a86a6832f07641cc819703ea07a45454197953207bc5b141958cca057a0c9c18d0af5062e25a84d4830f061c0e440fd835216040028013063a0dac8a18561002e358419280fd002a08bc05880b90b1216ac0738c0513e214c44c741898b5612aa0c2c4b31c8d0276196809c82f312cc0734177878e32fc5ee41719d8a263a0b6c3bb09e902e600082e70172005447f416988ae13320b3c66d066221aa05cc0010171058632f8c5282bf19c433489b2810b0054042415b80023c92096c8790176267a07ac5130f5e1b1a073c001083625ac17289a281cb13ac29b40af8dee21b203ec65d0ae501ee0d681dc80cb0d7c27e806880bf01f477b805f07b60f5403285ea80bf01f43188ef701ee02bc03d85390a02039c02f856521de321407285f1227903961eb84230c91017e03e805f0c522c0c6bb4089834a004202fc0e700f6140407b80af0a723bdc03e812d056e3ce43ee8be3002209a432c86dd031202240f980e500be03d4608405f8f8a017a096c0e700f602bc03e86291dbe108c30d8daf025a02841b0412d8486069c424410780023c72073c07d0af62c0c314407b81ce01ec7408d7681cf3bdc329856720261412072c0e7227e039203dc4ff0a3601ec03e8edf0c522c0c12185cb015e03dc2bc8359020e090c00a90eb052e12a48164113856e0c62083c243084202bc7ba817d01e503de03e80af0c6218a476f8423160615e42bd8e2f06b209141eb83050486041c8ab80f70a36103c7ba855f022603cc0a2847b1aed044e49b805f21d5041e27f8db30ab503de121855b0a0a308c0d1841e81e70c9c0c5831881df36bc315407d800203846b0807d0346069c78e407d81c2159c68784171c5e35dc03e8e8101424232070cf370c423b2a03ec4170ace03bc223808b1a1e358420b8e2f06b2159c05780ef1ca244fc0108d772152146c070849b21a63b7424c90eb01e601f42d180210eea06ea079c5670e6e1ccc8a1914881c3159c07080efa35e352a070c4171a1e38bc2b38d771ae60d646b086c10ca202bc0be90a909fe3944315830506320b2422f40af815e1bd42f98629215218aa068c0070cf23c72060c8ef097223e2057cef7015d02ce00080071e3902be1eb901308461aa2042c0010c2901d606880cd00a9018e48188ff11f63e4202fc0010d0101560008efc8093345c5f68628808300041734035806a00540c48055063608940b89124806b018c18d8dac80670c3c02f8035134e00cc4d8804903be26cc1e690f3135a0dc466a8387020e002c042804080bf00cc4d8804903be26cc43c8035134e0f3487989ad063a004c11689a302ca144c2f7837d095e11dc4cf4049806626c418f8049064a20da024c03302fa26c201ac0331362091c057831f106e05f2019c61d079a159c059803300be15fc024831f01dd00ce059803510f20c7c019403586f2267c32e80b313661a1403a89a7133600d2059c3cd091203ca042c45b08c2267c4d1851309621b1c2c187bb06d61dc43e6844e80eb01d41e690f3010a26c203ac125071202bc2b38075022502be1e6824704b902160af8915015e02144d2831b000e26cc30e801505322454140856d079608b419f8d6117c6293478782af1db6268a057c15f024a0c9c49d80af0ada3c742a1899f1f4e343c42980bb03320dac86a84b3134502be34286891366104c4d2409d8cbe1a2c2ee84f518a61e8c3da870f0d3213b437c4033845a26cc4cb8125064624ec04e80af0a1a03044d38513134611845748032815f02cc191893b054a04944de8699041a1ed438886f9020a0d9c019c0330046245204ec997064624ec32f89b3045a1a2c04e850d0e761e8c3da870f0d3233942ec85dd041a3d6c4d7409d93320c8c49d865f0d1602744cf87a30e1e1be40828d89015e268a04ec93b0cbe1a2c7408105013901de03b9098810b001c04289b300660c6c4cb4085802a18741178299064621e4466827f000e0c6c19f822d010a2664029803d15d50216117861d079a03bc6b04033935e03dc04289990422177434285ab0b6a26b446685650a8600542bc899f12763b0c1b580e10a7e1f64141827b042217743428d5f0f321cec6ae84030efa1ed425980331b2903de04289990bba1a142d589ad0aca150c2bc899f13360dac20140ef99aa01e46d64085810a269c2ee821101ee329c3c08703103e066c07740f784221a2c1db83bb134a34bc84580f7133e1974350868d133a191c38c850d10620c2207bc45b0ec2142407b81050f6a1c443bc85c1061103be2ee8ca70efe1de43a0878b085e16ac31289ad046216941b583e8810b03bc48a808510f210c43438281025a005449d865f1c1a373c24b836b0bb6066c2d289ac825b03bc042887902ca2454140803d0c3a1a1c1ef88cd0532046c0f684968237290416b8a2e821f197c3cc4085810a197c3438915063e265c3cc82110e021df413289ad0aca035606a8bbc820f17642f2810386e226ba07bc50d0a42422c34940ef8b5626b42b280ee81e716ac4d640ef8b6a450c46640e18d421cec322878b1ba60ebc31240d5833615ea060c997016603543da80c1212626bc6b8908a81ab0a9438887790df22114082820d06ce26bc26c83251229030618f8997212a) (ReplayFast.packedGroup 6 0x1664848001019100ae02a80010106137426f801f005619342bc8c1701d500b605882d30ed20eec764402b8056007c04184df0fae00b432c8107058e15ea016c0630106137400f84df0fae00ac2bc80150af60dec016808503520dac0cd84af0cb20a84031801f001200d4058855b0856018402c863502b5021635386f30cb100b6031831f02fa20bc135402b8106137c0168063003e00d42b585651c1200ac26b832502fa0c8c3518601035e34ec000877480570214776802a810b020c00f865509be34842b284dd0b9200d40ea85610162020c05584df003e1374257802d006a02e487c8085057a055c215815b057a3f3423887490e861cfc265800105a61da447289ae810b020c26f801f0172382404184df09ba007c01a82c9010225d44a9895f12d60eec1b7837f174500ae04184df003e1954690856509ba172401a81d5005a002405880b9031e25140158897112222040ce83bb06de2e8a030c51900c1020e03180090ab100b6031801f0012020c016857b0b0219543268d2100ff137c2ac402d8106018c00f8009006a066c5fc828d21ea18ac31885d90856110c0168015035201fc2ac84af224e137426f8001010a02c402c80af13a627442368998815f43e400080bf015e26940db89e6817f00044f781b7135d02be1dd8adf179e0eac3ae85610e7e15e41b5903480b302044ba89531222257c4b583bb00b102163188035016210ac00f803521f2021444b889111122204479888c810b00d47e6800100c600242ac84af063e05f41688f250c9a12f2041c06300120212031c063010606d40578d4b0c6102be03180830a563dd2041c0af00c63e9c00a80350a4e14a40be8191018602fc31884430106038c08e81bf08bd020e03180bf0c62007c29384430c5601a42fe85d9006a14a47d380150a1a020c05c815f00aa229476180e11e9e044a070cec3133902fe03185271ee9018e0318107000e02be8308ca11801018e00f8035002602bc294850d0106018c08340af8cf63e842b28e4b003e02bc6f6891f0d8102be2b2837b0fae3fec6269101015d018e15e80630065020e01a80b080e33d7431440619102225c44681111121007e004843d003e2e147bc80350a81007e0be801f1c9610f401a8061010601c4025409f825a24ea038c0fd0365018600f8009087a3de401a8e4b07f6108464a401f80123de421e8035003e0fec42e83c306b20d942fb84210aee037c3d28c01192a3dd412190d921de0c9c0588a8f05922b3c04b401f887a0a2a00ec00100c1002600e85550c6202343148edf0aa212bc05f8035000201540b7810109be137441e8069177202c421385fb0846405c0cf80b907f61f5c121850300e2002400a865d01ce0b04089401d803a154c207401d8aae00743678557003a10ec752862a803b000402a816f006a3ddc2ab80e1087602fc00f86a90c5624345fc82431eea027c0d3831b114a00740068c171f42078a00ec0b1034e229415e8be301d6060c0e1801c813f03cc862811c803f155c8bc80bf006a2dcc7bb855701c201540b7801f1f4e005401a80b101723ddc5dc88a51d86044c07b82e5135e26941f98998803f42e431385d9016200b40c3809f22f22ee400f8eed01e2004c6f180f306360072070c54501c102fe05f80550af619542b4856b1fe20b2a031c2e900c6242205fc1b1017e015407c8556836302fc20741818cd219bc50040bf8aaa154c05f87f307c102fe01a843d0aa6155405f85451c1105de2b4857e81c3038440c40f782ee264205fc05502de03dc21e80bf1c11044e4a98991036225d207bc03500aa10f40ee8e4b017205bc2aa81811ee203dc4a9899112ea02041f983bb0ac617947618a6307a60e741bb90b90d9e25ac089845e8303154c21d843d0ef624ac28240f7887a03dc0bbc0011e9d03de07b82e5000226ba07bc65f0172405c07b816b80021da207bc5e50ac619a41f98dd90d420ca41968faf041a3e4c4e04035806a10f407b818101ee023401a843d0bd503de01a843d01ee05ac14a85ea82d703dc2b38035087a456c72f8035087a159c8ad817700d200d421e83fb079a3de442e816b016641820b5c0f7052600d41ba8567087a11740e0817d055a05aa0e1c2e9006506ce1908106830318bc0c08054806b00d407bc1b30c5500d601a85671ac215e407b8d771cd23c9c7ad830b061a3a040008c98806b159c2ea8bdd0bea189c6b0823b1eea00d464841b392de06ca0e0c55b04ee25542af40ef81de3d6a06fc31b020e0c3c06f41bf866a3e4a06fc31d01be068c061841f10a60adc05b81190a120c641e28f7512e2252a06fc30f01be15ec2c086530caa19342b58251023214241e2862102e9020e04190c8837713143ff41a18abe137c02a40df8636041a061c2271f923ad203cca1702ca226a019c0ed000220ac49d88cd000e26cc3428321122a0c6c547833f132e09f401989af042201e46e28bd31ece02e203cca4d22762922019c001119a0c8448a827d0636001c19f8a8f0ace01e4019865d149a267c14c829100be439203cc1a71ac100ce00088cd0642245413e831b000e00cc0ae80df0596030c7f8908d1272068403c822481bf159c32b8651055e261a019c00713660c6c4cb832310f22a3c48a86850336125c4cc81e5006626940868c8301be268a076c0ed00a906e601989a4836f)) (q (ReplayFast.packedGroup 6 0x150c0df88e68277197420a914b1c96057c02980090d1e0b3448f813b027a223c5f18119067e28cc17481aa827b1a3c7b7853705d206ac51e413b923e159433d845921d503ce07981071c96069c2b28009027a04ec1748902827b452c0df88a2827719b434287a10f461c3c72b82e911ae23e4155851310da0442079ce4b0cda002400a80bf000a068c04089111f7e1e8443585d90a2625d44b5841f0aca19ec0c184011dba0a846fe8948818f041c024c321002a00de01b8001037e0bb42d788c8806f01242b391af006e1764687836b000e01640af8009000206fc46688f910ca040c451832f1dfe1ed43de87bb0e4e1c943b8834f04f218c4215854d1cc212bc8788a2711b90126024865d000202c405c800700b206fc4818f951199012600080b1122610e40008007016202e40ca891f0636012419f8a8f0b0e03cc7df80c681e7291c2c58a5681bb161c39840d382fa05ea060c191020d029e27087f509cd01c61928010805f00440038ec303b602c404089110d0e3d243468dd312ea1c642298e5712d62524006802e809703a40348bb90c56099c352403780e218aa017c677000211843ca87e719962c7c30080a7067a3f1411540118022000401b80b31f4e06d401782950c62022c8c4404786ee05da01bc01108b2078c003818d006e431462690730656015201bcd51000206d40178295135618c2017c6b700d1004601b804b03c6076c0048007123e3cfc017845b0a12011c273813d1ada063c3ee81930021011e22d80071b0211fc0c7813b027a034a017c0370c62012c00490c3011618ac2fc85d903c6076c017857b03ba194c1058197018202e40cb81df0cde23ba017c009006e18c4025802f2186022c31586010bf2078c48f80b31f4e09a45e480f30cb215dc02384e701ba1dd2079d0c1056e0b4201bc04b03b6247c0f180e907ae0024003803703ca050c22d85090ec204f427380f2827b247c368856b0af21b042bd403780ea00dc025829f028a076c0f1804b01d2247c1eb803703ca04f418f8c54827b116c2848d6d027a0e848b941e5800e076c025891f03c603a41eb814308b614246b6818f064e0c441ae4143809600240f180e90f8218a42fc81db016202e4003800103c900de0f1803701d317fc4a38d1a8097012c1bc81db00021adc72c809501d23be41fc83fd0882050a025c3790012079c1fc83fd08823abc7d8804a83cf001c1bc81e303b6002400683271f62116c1b28d1b1df1078e0ed864d1a72078c33a8679016202e433b8009000e079605f80e7005a067c07b41e38c9a247c2bc8d3903b6001c030818f8676063a0efc8f5120623bc46e8907098e23e20edc0b30be63b5c3148f3d082e3dd20ecc00702b5075e00a815a83ab305c7fd82ba8227044c36541d3914e002447b84e683970af407340eb8862373c3cc8d610bb21c040cd80ea8393269c25c89a2838f17742ef8081038b3a3c05c41c38866220a0e0c685107506fe17482ef03a60be4019411f854a047a064c5f3019106de34d85ce8367226444b85dd113506c632e868c835f254c43a803d1221044e00081af02260bcc17c87cf002a1f1a0d7c2ed022506861fb8054801b3bdc006419f8a1e2f0c22b866f06fe12e474a4113833e0b943ea801502261f2a0cfc0010fb5066600a81ac82e7001c05f40e989b603a20b1c57f02b306a4083410390ca059447c40f5a116102c50040f39a663c2423f40a38d1222d2036c0a31db500de752806c806b05cc21f8316804b144c3428035004a12e46fc4025806a0f7c21880f50bc6178429f84870cd6144c079868f020614dc72884eb0332058c0ac853b084210945308a5d006e00941aa8302833300d431b84310cd6144c2a5876f0ea612e42464103806a0f7c218853f0a2618742f640f5897203d2079c61d0d1e16e42ee899d01e6394446f8a6881e729ac0ff8a66806b06640798513033e0cc40008433097200d407a85470bb21db43ac8c89020626920cfc4b908660f720cec4b90b1d0666079861d0a7e259425c83dd066200044cc40f38d0a03ca0c7c6c3064d061e288901483030cc47fa415f800e05f20abc00111960bb448241238b320e9a021c001008504760008f1e82270bbc0e1400d801a1ca2088c001094d025e0008096820300046bc40fd80023ee207cc665030101de000807681ef000416940f389760fd2078c001214903be0008bbe81d73d6c071c20d177903861db87ac819303bc6b040c39b2e37aa05fc001046d02be32f87a8810b06b415e801503862412022c0452109020e041894300020212041c01511a20004041408585ca264a041c2e91325018e02a86ef00c6193c33c8d9d122d018e02a86ef0a4a1a9c0cc8001067a3ce407540358bba03d2015c3bf0002265a00fc71f131d003606f88628013018c015801f010a140c292802b003e021403185090a06148c697808300020024007800d0ad2247c8ca8e090af20c6c18e8311189a47047ba86310c56352c2fe8680801300ac00f808500c614240418009002a064436a82688013002401580631a5e007c0428503000200d42a78bef1d1900d6015801f010a018c2818523001200d464a8fa103420dea031cef700c5020e041817c810b116c3eb4083805600d400f86c3063e00245c28525087620bc0914063803e002401a90131e6e156a030c269020d) (ReplayFast.packedGroup 6 0x4c10e4029814600a41178390805300a40d681490bb602e41178243040e1a2c0ba8ec30f461c3c0be4175835a08bc121820702ea05f65e380e882eb1c54380858d177900a61178243029206b4103813f0d1602fc0ba8ec30f461ea4014870f0eee1dc405c82d50a1a3fbc62441758a863f6a09fc149040e077c44380e88127392c05c4019801200440f682bd0cbe024c122823f027e00620a8c01102f903a60008200811b004400381ab035e0594028808d1b7a2b8206fc65f035e28e2065c2bd02b503260828f968167137c1b9404b802a025a021c1ab005f0b94021402d837e072a008c01100020322008c31d00120044059802d01d205d2016c001005a00bc82e8d51039e184c5a4804a805f0c740048011802200ba033c4b902a100b6004802d00ce180482e83390cee1aa429a80df004100b60168f3d1dae0244633402d805a064404880ca8323052464e80091aa202e40038bb918ce42fc66f8adb0d4600bc1478069077605aa016c009193a3544003808b1772319c85f8cdf0d463cd405c802f15b60a3c01640cb841202ca064c0cb01920522068c037036d032e12781911aa202e42b185b9000e004403b8ec301a208040db82430195034600880371aa202e40038ec300ee0342127c0070f0d06460c880b284930a9415181e2835306fc0d442478a5e01a204dc09b00a9034e0df81f6811f002404780d283fb06fc0c941998f6602fa08ac11500d1052600081fd037e0b940cc8015010100de01b814880b300dc02c4139806e04e208fc037023d057e01b815e81e700dc07941c7806e071a0d7c037035d091601b90e8813f00dc04f41b3806e06ca0e4c037039103d601b80f4820700dc0814019806e0062015c0370055007e01b801e810b00dc0424033806e00ca03cc03700f104b601b812c82e300dc0b840b9806e02e200dc0370035090e01b911c848300dc4b2423f806e238a11ec0370665016e01b805a804700dc0114031806e00c211dc037151d08de01b9076846700dc8494231806e3ea2116c0370fa508ae01b82fc845300dc4ff4225806e268a110c0371375087e01b89f8843b00dc4b54219806e266210bc03712a5085601b89d2842700dc4ed420f806e2752105c03710c9081e01b8948840300dc49d41ff806e257a0fec037135d07ee01b899e83f300dc47c41f7806e24220fac037124d07ce01b89a683e300dc51141ef806e27720f6c037139d07ae01b8a0083d300dc50b41e7806e26ca0f2c0371399078e01b899683bf00dc4c841dd806e24520edc0371361075e01b887e839700dc46b41c5806e226a0e1c037123906e601b88ee836f00dc48841b5806e228a0d5c03710e906a601b88b8833f00dc4664199806e240a0cbc0371119065601b8878832700dc473413b806e264409d81ac831f3f2c034418d88b601a2038c07102f906161c78068830735b4034417f876e05ee281806880cb3a04034406386be13f4031840700c905de0cc815681970a9c065414980023e6a0a1c65f0f450506743806880b3005402c40b180c601a2007c00f114902960a4914c806f00dc2d981ad016200dc0ee85af014a1014077c56721e617c40fc913c814b029401bc0b1002a16cc01b80ee827b0ddc860413b8bba020209cc5d90bbe071207bc31d001a0de402e406981ee04e400a80688273000400a81bf118901a60df88f4806b137c1b98575001600d423c8139027601a208fc9cf139a17744e4408d811a05ea03dc1c3017d00de03d8001002a104401b411d86420302068c563023d02b621b81410fbd01de03b802f0cea002400380a39fb606b203bc2f301463584017800900ee02cc0d48063014619dc87c8675017207640038ec30c9a343c6bb836b0e260c7c0bf80bb08e61d1c38e80f680ef01dc01780a3015a1a6c304860b01a20c1c2ad40d1805e028c056860b086d02b601780a300c62f740568be91a1d02b633b81cb01462f741db864d0ba200bc33a80b903b2018c068826d015a1aa2068c0a317ba0f1c017830701462f741db802f00c619d405c81d90ab602b628681850ea21d6468c811c814702c40bb802f0012010600381ac805f00bc02080b1000e076c0d64041800e19d401785a9008100be05680a301a213ac017813d000e3b0c33c899f02be19d405c85630d0e19dc33c89a308a619840a1831f1976265a068c02f01a219d405c813d000e3b0c33c864d015a267c4d38999030626c48a18915031a19042b180eb135d063621886770cf2268c22986611cda21e418f89970d1632ea0c1c6790cee268c326857903b60dac4d791091c8902b6172802e8147060c33b84e11f9a43e401780d10cea02e409e80071d8619e432685ab015a15ec2bc81b503d6075c1b5861308de1d0c3a5874f014606344d184ad13f906361bf8c3f16ea143c2c287911349028e4fc89a71406028c50940ad943e28544d889ff141a158c15180ac830719d405c813d0cee05dc270894103b627fc5068a1506fe1934287819f076e06dc5d9402f805e001c0d681778cea16ac05c402f800e257c33c893b027a19340bb857906d600ba0bbc0d10c9a450a0afc1b9135d050e4d1859110f104f633b89de8277087c49a40a38ac6028a079c68f059a0024079865d0276005405f800503ae150c0be81af12a6014c519842d20de3d7c2238a38827703cc083865d0276))) (q (q (ReplayFast.packedGroup 6 0x22c03681a3040900860108379020e01241bb805f0892106420e85a1037a01b61d1805480bf23f4010c0490aca0084024807906ee01b413440218012012403c8e7b0fa20de403f8011004200041a28e5100e201e402f817b002203d4040823b0462296203fc37906ee0adc03c80490002392c077802103460014113837704d200441a180a1063101e60248079037e048c0cf8411065e0b940794079802207dc004804906f200840a88e4b17de023c03c812318a2218424f89510b41012605c8049018201fc00885b103ed0306060807f80fe23f2060c0150092004408040818022071403c86b3002a077c32f842b06d60de40608c4103de07d4706803d14590126040807f009202fa040c08106f205ac040837900fe23f40a8868f011e1acc06e80c102123e9c5e480c7017219a41b580e9029218841f985e5133a14340bd41098cbe06ac0d78165145503a6342842b01d20d6c0ca8e0d03b903a6342842b033a065c70681c281bb041c040c0c7057a00540194049802a02e40248080818f0cbc166868f017201fc5f9837911fa008406383431f4e074406e841d093e111c0458208812b063423f40818b5616c40ab407f8172015400485b10b56055c7d388a4806b08c40f4850f03d5009e0c6817a803f095c0db8095003e085c0d78027035a0a0401d868d0f4608d43928bcd041a00d460c815300020154100808103be01fc03b86a30bb210bc6e74081835a3bfc2ec81c6806b095c0db801f012a00ec10b81ab006a054c02a807f0ab607fc21588da80771a1434480b103bd00d61948027035a095c0db8281003e06bc0d5868d046a1b941068131000204141808201040e0cbc18c81df0ca21a9a013c0090129007e04a801f001206b200fc09504ae06dc01380b10d123744391801f1b9e10ac2ad855702a6306419480550d4e137c03b401f8c3a176470a86a3017201dc00f803500a9009e12b81b7050218740138105035608b40ef86850d1a1e8c3928bcd01020424074813b0bc2178c09c820d046a04a401d8c1902260cbc076870d031103a677f80e88103077c34287a3179a1e643be861d036e04d4127812f02ee02041db813f040218ec6af8329041a3e4a013c0950256009c05881df0d0a1e8c5e6817701d104be0ef81ad0bb204ec2ef812e82ef077c0d68eff1caa176409d812f817208bc57e4027812a04ac0d6812f02a60154013807f03fd009e12b81b7012a04ac0d68689025e054c02a814f03be1e8c3ab80271a8a14541db821d09ba15742158dcf0bb22f7409d414f8ab601fc2158077201a373a097c1ab04ae37443918689012a06dc8d28c1901560ca4000805504020cbc0ef86a70c9e31ac03b412b812a095c0d580111ef23ddc21e81df02a612bc342868d0f461b943ab8131025e00e4055885d07f60dac1db832704463b5427c81ff1bda087204ac1ab017e059412f82070256098c0c8873b0d1a1e8c7cb876d0dca1d5c05581bf1a9a00e404a81770022077c12e85111aea375c0a784af08ea07fa12ec0bf044605ec1fd825d1ed5088e11786dc812b06ac095825f040e098c04a81918d121a1c0408135045e04640bd86530322088c2ea4263835602fc12b81b7042e06bc4b386e50d1a1a140ef8011035a0a04131412b817e095c0db810502561a14344868703be020400881ad050204d410b81af04c710c4130c08d14a63a2c5184135845e093a095c10504be081c0d580bf02ca095c0db873b0f321c8c380813504c201940ff824f00d208bc228865704ba1b742de81ad025630646b78329041a0c62130c1ab017e09840d68095817e10cc04a8ebc84c31cec3da801103be14440b8cea301d104d612b81ab017e059434686e50f321cfc0828217035e04d413180bf00ca05c4052823f076e09820b8c0bf043a062c82088a902e1098e0d580bf04c6019c10e4263835602fc0b282570d1a1b940d781350156085c0db873b0f461d5c3cc873f0eda098c0ff82671c0a3c640b8c1df002205c2133c1ab017e1cec3b684ed1fde1b82131c1ab04c213b437084af0f91098621683ea84bf06ac12b81b705fe1a2c629868d0e461ed4372871904be077c0008201178e3bfc10682430bb23d6a12fc68b05fe02fc0b28011005206b410b8c1905020934180896684bb02940c6818a84a706342868e99095e094c23e904d0489096e05880bf002206b4286824703163a6212cc3c10ec9095e18e82070d16009412d868d0e3206ac629876d017e096412b8141043a097428684b90dc10976012825904b60c74103868b00221a3438c81ad0356314c05f816504ae05043b68069031a062c2f34257863a081c0d5810d04ad096e012831d040e1a2c0d580b1021a1a3438c825684b30c74103868b0d1a1c640828257906a03a212ac4eb08d5094627583d8824313ac09040698a0a01a2127c50700d109162848068847f142c034422f879a01a2115c3d100d107b61e48068839f14840344119823201a208bc11700d106462338068814b1184034400f801e02920c4c1bf045505f6000818881b319742e140c382ca3cc2051c3bb0a2a030a012c31d040e077c34280a31d86009400481ad0e760cb43da8ec10172001408340a381b2009610383250356030405f81df035a00940514175824602e206cc0d900a902ce8c880b300a9025605f84af1fde12e404a821c8147) (ReplayFast.packedGroup 6 0x3d6a024c323002a06fc19081b5002207dc34281930cba0af4019832f0cda025c3d0868d0a1a1c64024831b0395012615381c1225a05340828135029101161178bdd0ace1754137857f02660ff46d6831f00ad010600380f0800b361c0714003800601040c28005026214fc00380510d1600442228045043a12e4024818d00c60edc604806f0eda46a474c81650a1a06ac032818f1f620d646ce87dd01dd01be21881310a7e1c9c39d878514ca29741b5839709ce060c07f8a2480c70014001800700a20bfc29f8041030a04c4022821d0092063425c8011088a10c4345817b048a14340828e991bf21db43b786330c6e2994388875309ce20d42458f6504020dfc0c1813d01723eac07d4049897210c40aa86d90a1e115c7e1863302923a641db876f09121d4c61e80b8808b000c29f8011088a01040c28431000a04c4003805105fe1a2c32f81610f521db43c5875f009218942d585d9017219d42b2859d0b3e30245ee81491d66018c02283bb17862e0c10881c280c704c4604853f031a05ec4858fb104a50126003805100061a2c0c2865f000a04c402080e709720d34820403f82ba0522002c00700a21a2c001853f1d861ea43b88041000a085c0ff812301d60dbc228825b02fe1eb2002c051000e3b0c001853f0d1e01040088241000a05240b5815b0d161e8c38787970e8e1e6439f80eb098a0dbc8208df921aa3b643d683ef1c8a374c0a5806f0a1a02f41db83b90a3e11443b1823f0d7e04148ba803e800b001c0b580071d86000c020805105fe1a2c2b38d6102b605641b780e10e25000e0088007035a000c03b8173000e05ac19280b1000e01440a483bb00c602e41af8251000a01162b2868b0f32056439f857f06d610bc81a4005800a0044003865f046e293c024804514c1018e05883bb000e014434585db1c061df474b8799035618dc0e6400380ee001c05f800701a201e40a480b100a208440038e9700061df4194806317aa05aa03cc0b100a20bfc0038149036e085c12183bb0b8a04340d5805501620144003868b02de0fdc76180c117c214340a740638bb2176c03186a480ef05cc2b380b100aa000402882ff0dde343c03b84df0b3501de003807704d6305c0ea80e880a3001c02880b1017e01040798191000e05dc18f80790f321c043d486e300f6061401b802f007a062203cc191063e05dc003865f00f206aa028c051000e024404681aa812301440468007005d023618f819080a30004028407b8022001c0d680c3042d01e629f81250022001c32f81b7035a06bc03d828102ca023408d4051800e05dc0928191001a03cc0088079036e06b410b821d035e0a0422b8195009202440288e8b14a102460088007145e037c0488d2703c211220cac007002206b41408125003e0934286820d0f1e2f841db819480f305dc07980110cbe0b9410c81dd00f2076c14080af049a1d041068d65076e0eec0caccd502910646003812e83130a047cf8ee481e7001c079812e830f05940eb40f38d1202c418f81770022001c07981b7035a06bc05f807b05020982079c68702921a24058831f02ee004400380f2808300440204185800e05aa0bec00103c505de003831d025f081c08cc0010f39044e32f868d0e16000409740e3848a404c03440b7814a01a2006c31f001900860008020815b07fc054c01503f900360568009015a00440008153057a197c09880e303ce1a1400687ef022500360988153057a000405680e3013e06540f981650022079c08381fb016e266c23280a902be04642dc800d048905a66b08e4b0292371405c40e385ca054a056c0e3015a054a099c22f07f1038e00080e302a60af4080813102a60b940fd82bd013e197c2068747183e04cc0cd8eeb07523d1a099ce4b0251038e0a982bd0cbe04c40b48177013e07740ca81f3026605941408643054246943cc8663020a1c0415f832901c60c620bbc153006e054c15182bd005e04ce09881d902d20af40998689018203c44ab4133857a02fc09881d90176197c0528247028205ec08283b7026605ac0c281490d0e1e8c3cb8777183e380c1628f67017104ce01e81331e3105a6377805482af14341274153863604c40ff81ab1d86007c28681530a52091c05f86890375054e0988ec3003e14340ff813f83be1a1459987b502e104c609884db00a904c63e4805511a60ddc0628269019e041a097c2c5037e0a8c0cf40ad857a06b2031c675017100a60db82ff0052018c286812b1d8601dc35186a704ea02b400f412b835a150c094c5ab0171018e0be80b90a8606dc17f802902fa02e4058868b1d86030409483b70912052419380630d1a080438c8e5682531e3c058412383fe3fbc80e4117820a045c41a8206818706ac00f850d0185044e0ca81f3013e01e477240f380a6197c00081ad017e00bc172803702ca028403c8281145a21f451840ef8cf243b2075c36f15ad00b600a802c81d3095432c40dd88461d92063c6890a2238140c3861f076e118a050c1dd03b602840f940c188aa0762050c0eb0431023e10c8169042900860f780211dfe0862045cbdd029102060df81f7002a040203fc049147101e60ee803d043101b6097899c80bf077c10e80d903fd01260d6842f042d008610985dd03dd002e02f8377004201541d1800b034e080a010c049020e0ddc02f80210122)) (q (ReplayFast.packedGroup 6 0x5c00c831f001a0de43448131002200242a181d301ee00d405c815d01f2066c0d481130cbe050c055873b0e9e12143b684af0036087c3708196803304ac006401781a200640068131025e005c008800903d6077c01a807108ae197c2ca81c4802f0064080812f000600a401783b71d2e1c0400b81ac805f00a4097800d0262039c34480af0ebe115c5e184f7021a00cc0174017850200341bc83fd007208e40cd801680330034098868f006e0884103866b08ae145432f899d0f1e1e842ec83b704762f7400c811e806f003409880e7065a0034335851712da197c0d58071006606b425c84330b9900ce006805507ee02fa00ac015020100c601e80d0803b0c8c00ac00d0262000407a8055037e005418d80cf022207dc0e5801d0062063404a8d1d095e040c43781f88063003409881b90a2e082a016c1e50106012421981268053000c00880070052081a015c00d0262039a010c00d026207bc10a819d041d006e1bf91b0800b06340024013817200c46da400d8026021400d802d0cbe0af401980370076003418e823d0d1a0b9438580630055003601d80370066006c016865f057a00842dc800105ca00bc08080d1025a1a142068281092e307c5e98219005608340af800d02720364073403b9ac6008201bc033003600b432f80210b72000c00082e5025a057c34487970e8e45941b580370336057201bc01b005a197c01085b90002000c172815f0d121e5c60f812d00560c7401085b90002000c01682e502be006c0968033057a1a2422a85bd001a05e2019c0cb005b02b400d804b005a001c00a865d004200dc11e868d0e3206fc01981f7039645c41c08051178d00de18d802d8cba008400d801304ae00b402080030052081c0a9821d08a600dc3a28b331ba200ec0c5846f06d6011201bc01b0cba095c00980030052081c0a9821d08a6007c28680368083077c3428b330f6a0192016c65d0036007c286813f0cba006c00f850d04ae004c0018029040e054c10e802d017e062c3cf402d80760262010c01b002605243438021000e000c761802d03fe095c014820702a6087404c80210292006c003802d03fe3b0c12b8013000600a41038153043a114c00f850d201e00de3a88001013e12cc817402d8042001c0ad80210036001c76181490d0e00b42298455016200dc01780e701fa03240a040378036001c031402d8042006c00380630042052434385bd00aa00b43778040805b008400380e702921a1c04c4021806e006c0098021005a015c025c04b0355015e009801b006e008401681490cba015c2ee80590275015e02b805903bd015e80787b51dfe05f4343868d0e32403c3da832d09ea3efc34c83b70c7e14348a08105021a093a016c65d02921a1c3468719201e1ed4016805b0bba015a02dc2bd0201015e32e8687201e1ed403780bb0cba1ea43a58fbf1d8218f405c8eef08e500b60a481c503ae06cc19686f9013a13d434c8105076e055a010c01b00ae005402180370cba0524009900f0f6a00b40108057002a00dc0a4805b00361974009831d201e1ed4006868700d23bfc03b801f043a017c286866b00d901de18e800d0d0e02ec04c806b80020892034c1eb03be01ac2c8405b802a05242ee810080af052402b85dd01a5015e00980370cba052418e900f0f161a1c00687a90e96016c31283a50b6a0ebc72281b8805b00b401bc0a902b500b60a4865d010217740168037201e1ed477f817c806f020432e8149063a003480787b5006e361400080f4806f052418d801b0cba403c3da8065063a1a1c00d81b10dca00dc06d802e805b0524040865d0d0e06c409b87190efa052480787b50bba0cb40df8d850c7605b434c863f0cd60edc2869141020a08fc05281b9002a039a00dc001003500a6003802880370c7c00d82bd005a056a028c20d085202e2016c01300360af40d6801b049200b402b823b064a1a2c32f82e503ce07741408ad90292103439d87a30f3203b43318c1f0f6a1d5c38787012102450405c814700a20f7c0af8f67018e22cc0154051805a004c00d82bd0492015c11d832505ca079c32f868b03ba2b643d1870f22820414422820d0e761ed484080b90292014433080f500d23354043825880d3029403481cf01410146345865f03623efc38c85d900a2339202bc01b0026128400d865f005a1a2c3cc87010f461ddc02b832505ca07741088bbd0336099404940578036197c34587990e0205241728057041a0c940ee856701a9015e8b78128805b1e7400dc01b063e00b4103401b86460c941008013035a3b0c34587a30e1e2f1c106873b0f6a0bfc121801b010204e40c0401b8052000a009c01100363b0c004801303be02fc342873b0f461ed43878065063e081c1b1821d000208040b38ea3022e015a032c1df1d86007c2868170802700040a8801b1d86004c345868d0e160194172809f077d019600982ff002208ec00d8ec3033605a408040138026002400d801102320034080815b01fa01f40734013864a0194004801301f901be000823a80cb006c0ad401380363b0c008831d047a1e5c3a380651b26004c073406580363b0c12b8063817600ba02bc50d016d01260c380828037005415e8011037e00cc0c981f70cda0cbc32e8685064206d402481b10e323efc2ec80570396003400d40579cae442c0a48051841a) (ReplayFast.packedGroup 5 0x70642001c1928005001a001c001856700020024007805509be22940d283150436175406e822b012a1474026824b215244dc6d98316800b003400380b30001000e000800d000e000c34780250cbe0c74004868502621cec3da800503ca088408f866b046616ac0ba400580061a3c0038001004a197c342873b0f6a002419681591c96004a000c00706420154003811d000e000c3478025001600340988445048200440028095046203945db82e500020722002c00b000e0c7400680cd018a00541bb8089002e3584002401784821114001868f000e009432f831d0d0a0034098823101ca04845a28023021a00b41104015801a03143ee8163000d00460058007001a0044023801508f6035c3684015895e0904222858106d6005400380030d1e009432f8685001a0084087873f07ca0edc013850d03310056001868f000e00940068131046203945b482c3165100460ac80068017001c00681310029000e005800302e607a2001c00d000e020405980028017001c192853f000e0034098800b002200568c88321179244c40ac80a68023000c0f7400b87be000c00a40078016001c00e400b803200240058011085e0212008c01102d5002e008816b001600c400b400b8016010a00bc0d10032002400b82810109005e00b8011003200240058053003e006c042401f947228bc3f6829a80371a1470584971b9e0dac0cd85dd007d0066008800302020044005800d00a604c400c821d042e02fc0d7842d016a04246208a388033197c008800d0262039c0b580b5017d005e008803880170034005818d002e0ddc04d4017801a002c0c68011000604c400b809500c204540c78245084236fc0a2804f034240b200bc07500190046006800b031a04c41bc80111f6201cc02a4011801a002c0c68d6b06f2015408380c504d207b402e400b801a04c400880030016002403880e5002e007c015802f0d12005c3d18757179a1e5c00681310006002401a8e9100523eda00bc00d0262000c004803501ca197c0d780531479002e0088003002e003409880190cbe087410b81df035a028c0a4831f00a6343c0d7800b00fd0066008801b0d1200340988019050200ec01980370b86087201dc0110073000c08040378022006c3448019050200cc00681310f460b945e68e9100d500ce2ec85dd029235840858f5a8033000c0068131045207c41098457003100be001800903be07a40e2865f00cd00a61db8689001a04c42ec8bdd029237ac2dd8001011d006e001800d0262070c0db82f503ea115c32f80198a2a19ac4ce878f17c217641db808a8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29336 : (runProg 6 (evenMask 217) (s29336,get4 s29336 0) p29336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h66 h69 h75 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29336 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1017 u92 92),(R Z5816 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1977,Z2860⟩,⟨⟨(R u71 Z362 71),(R Z5010 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1197 32),Z6780,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2186 u122 122),(R Z3069 u124 124)⟩,⟨⟨Z590,Z5186,Z590,Z590⟩,⟨Z1461,Z7055,Z1461,Z1461⟩,Z2339,Z3531⟩,⟨⟨(R u1 Z817 1),Z5408,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z7669,Z1791,Z1791⟩,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,(R Z5871 u124 124),Z1064,Z1064⟩,(R u71 Z2018 71),(R u52 Z2885 52)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5068,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1235,Z6858,Z1235,Z1235⟩,(R u75 Z2224 75),Z3257⟩,⟨⟨(R Z650 u69 69),(R Z5296 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7148,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2428,Z3613⟩,⟨⟨(R Z890 u50 50),Z5476,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u36 Z1827 36),Z7795,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2662 u116 116),Z3868⟩⟩,⟨⟨⟨Z269,Z4867,Z269,Z269⟩,⟨(R u94 Z1110 94),Z6305,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2072,(R u57 Z2942 57)⟩,⟨⟨Z467,Z5092,Z467,Z467⟩,⟨(R u28 Z1291 28),Z6894,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u36 Z2251 36),Z3375⟩,⟨⟨(R u94 Z692 94),Z5332,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7379,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2459,Z3677⟩,⟨⟨Z952,(R Z5564 u124 124),Z952,Z952⟩,Z1897,(R Z2741 u54 54),(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4914,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z6653,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2121 121),Z3018⟩,⟨⟨(R u75 Z529 75),Z5150,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1387 75),Z6941,(R u75 Z1387 75),(R u75 Z1387 75)⟩,(R (R Z2289 u100 100) u124 124),Z3455⟩,⟨⟨Z771,Z5381,Z771,Z771⟩,⟨(R u65 Z1700 65),Z7505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2507,Z3741⟩,⟨⟨(R u28 Z978 28),Z5757,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1928,Z2833,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4753,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5833 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u7 Z1987 7),Z2865⟩,⟨⟨(R u71 Z366 71),(R Z5019 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1209,Z6795,Z1209,Z1209⟩,Z2194,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z603,(R Z5192 u124 124),Z603,Z603⟩,⟨(R Z1472 u30 30),Z7064,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3568⟩,⟨⟨(R u65 Z843 65),Z5412,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7717,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u52 Z2620 52),Z3825⟩⟩,⟨⟨⟨Z184,Z4798,Z184,Z184⟩,⟨(R Z1073 u69 69),Z6031,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u71 Z2023 71),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z431 65),Z5077,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6866,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u75 Z2234 75),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z654,Z5313,Z654,Z654⟩,⟨Z1553,Z7164,Z1553,Z1553⟩,Z2433,Z3645⟩,⟨⟨(R u114 Z903 114),Z5499,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7808,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R u52 Z2671 52),Z3876⟩⟩,⟨⟨⟨Z293,Z4876,Z293,Z293⟩,⟨(R u94 Z1119 94),Z6457,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2079 u100 100),(R u57 Z2947 57)⟩,⟨⟨Z476,Z5097,Z476,Z476⟩,⟨(R u94 Z1331 94),Z6898,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2255,Z3386⟩,⟨⟨(R u7 Z713 7),(R Z5338 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7412,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2477 u46 46) u64 64),Z3712⟩,⟨⟨(R Z964 u67 67),(R Z5582 u124 124),(R Z964 u67 67),(R Z964 u67 67)⟩,Z1902,Z2758,Z4171⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4937,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u71 Z1165 71),Z6685,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2128 121),(R u57 Z3029 57)⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z5158,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6976,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2294 u100 100) u124 124),Z3488⟩,⟨⟨(R u32 Z778 32),Z5386,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1706,Z7558,Z1706,Z1706⟩,(R u121 (R u114 Z2541 114) 121),Z3757⟩,⟨⟨(R u52 Z983 52),(R Z5772 u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,(R Z1947 u54 54),Z2848,(R Z4665 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z4766 u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1032,(R Z5845 u124 124),Z1032,Z1032⟩,(R u7 Z1995 7),Z2872⟩,⟨⟨(R u71 Z370 71),(R Z5034 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1221,Z6812,Z1221,Z1221⟩,(R Z2214 u11 11),Z3231⟩,⟨⟨Z621,(R Z5206 u124 124),Z621,Z621⟩,⟨(R u94 Z1479 94),Z7075,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2404,Z3591⟩,⟨⟨(R u65 Z851 65),(R Z5417 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1819 36),Z7727,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2652,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4825,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z6059,Z1088,Z1088⟩,Z2044,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z447,Z5081,Z447,Z447⟩,⟨(R u121 Z1274 121),Z6885,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2243,Z3321⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5319,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1566,Z7298,Z1566,Z1566⟩,Z2441,Z3663⟩,⟨⟨Z926,(R Z5506 u124 124),Z926,Z926⟩,⟨(R u36 Z1836 36),Z7824,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u52 (R u36 Z2676 36) 52),Z3880⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4887 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1135 7),Z6513,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2083,(R u121 Z2957 121)⟩,⟨⟨Z485,Z5108,Z485,Z485⟩,⟨(R u28 Z1346 28),Z6924,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u36 Z2259 36),Z3443⟩,⟨⟨(R u7 Z725 7),Z5370,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z7457,Z1659,Z1659⟩,Z2487,Z3718⟩,⟨⟨(R Z969 u67 67),(R Z5715 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1911,(R (R Z2767 u118 118) u125 125),Z4295⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4947,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z6716,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2159 u46 46),(R u57 Z3033 57)⟩,⟨⟨(R u75 Z573 75),Z5167,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6988,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R Z2316 u46 46),Z3501⟩,⟨⟨Z799,Z5392,Z799,Z799⟩,⟨(R u36 Z1727 36),Z7604,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u121 Z2548 121),Z3762⟩,⟨⟨(R u28 Z987 28),(R Z5786 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,Z1951,Z2852,(R Z4701 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4785,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R Z5864 u124 124),Z1054,Z1054⟩,(R u71 Z2010 71),Z2876⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5054 u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1230 u96 96),Z6838,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2220,(R Z3235 u64 64)⟩,⟨⟨Z644,(R Z5266 u124 124),Z644,Z644⟩,⟨(R Z1499 u125 125),Z7111,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2423,Z3596⟩,⟨⟨Z859,(R Z5462 u124 124),Z859,Z859⟩,⟨(R u36 Z1823 36),Z7786,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2658,Z3841⟩⟩,⟨⟨⟨Z247,Z4861,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z6081,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2059,(R u57 Z2937 57)⟩,⟨⟨Z456,(R Z5086 u124 124),Z456,Z456⟩,⟨(R u121 Z1280 121),Z6889,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u36 Z2247 36),Z3352⟩,⟨⟨(R u94 Z681 94),Z5324,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1594,Z7316,Z1594,Z1594⟩,(R Z2451 u79 79),Z3670⟩,⟨⟨Z943,Z5550,Z943,Z943⟩,⟨Z1874,Z7850,Z1874,Z1874⟩,Z2719,Z3884⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4901 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z6589,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2112 121),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z491 u66 66),Z5114,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u75 Z1379 75),Z6937,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2269,Z3449⟩,⟨⟨Z762,Z5375,Z762,Z762⟩,⟨(R u65 Z1692 65),Z7473,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2503 u110 110) u128 128),Z3735⟩,⟨⟨(R u52 Z974 52),(R Z5748 u124 124),(R u52 Z974 52),(R u52 Z974 52)⟩,(R Z1921 u69 69),Z2825,(R Z4361 u124 124)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4964 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z6733,Z1182,Z1182⟩,Z2171,(R u121 Z3057 121)⟩,⟨⟨(R u75 Z579 75),(R Z5176 u124 124),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7018,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2321,Z3519⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5398,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u114 Z1755 114),Z7627,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z3803⟩,⟨⟨Z997,(R Z5800 u124 124),Z997,Z997⟩,(R (R Z1971 u110 110) u118 118),Z2856,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4749 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5821 u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u7 Z1981 7),Z2862⟩,⟨⟨(R u71 Z363 71),Z5013,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,Z6782,Z1198,Z1198⟩,(R (R Z2187 u110 110) u122 122),(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R Z598 u92 92),(R Z5188 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1469 u30 30),Z7059,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2342 u110 110) u125 125),Z3534⟩,⟨⟨(R u1 Z823 1),Z5409,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z7673,Z1805,Z1805⟩,Z2613,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4794,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R Z5872 u124 124),Z1067,Z1067⟩,(R u71 Z2019 71),Z2888⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5071 u124 124),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u57 Z1239 57),Z6859,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2226,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5305 u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7154,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2429,Z3615⟩,⟨⟨(R u114 Z894 114),(R Z5479 u124 124),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7797,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R Z2663 u116 116),Z3873⟩⟩,⟨⟨⟨Z270,Z4868,Z270,Z270⟩,⟨(R u94 Z1113 94),Z6313,(R u94 Z1113 94),(R u94 Z1113 94)⟩,Z2076,(R u57 Z2944 57)⟩,⟨⟨Z469,Z5093,Z469,Z469⟩,⟨(R u28 Z1302 28),Z6895,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2252,Z3382⟩,⟨⟨(R u94 Z695 94),Z5333,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7384,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2461,Z3707⟩,⟨⟨Z954,Z5565,Z954,Z954⟩,Z1898,(R Z2743 u54 54),Z4103⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4916,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z6669,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2123 121),(R u57 Z3019 57)⟩,⟨⟨(R u75 Z535 75),Z5152,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R Z1389 u92 92),Z6942,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2291 u124 124),Z3456⟩,⟨⟨Z773,Z5382,Z773,Z773⟩,⟨(R u65 Z1701 65),Z7521,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2518 57),Z3752⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R Z5759 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z1937,Z2834,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5834,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u7 Z1990 7),Z2866⟩,⟨⟨(R u71 Z367 71),Z5021,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,Z6805,Z1212,Z1212⟩,Z2210,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z605,Z5193,Z605,Z605⟩,⟨(R u94 Z1475 94),Z7069,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R Z2347 u125 125),Z3570⟩,⟨⟨(R u65 Z845 65),(R Z5413 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7719,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u52 Z2623 52),Z3827⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z4811 u124 124),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z1074 u69 69),Z6041,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2030,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z440,Z5078,Z440,Z440⟩,⟨(R u121 Z1268 121),Z6874,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u75 Z2235 75),(R Z3263 u125 125)⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨(R u32 Z1554 32),Z7293,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2435,Z3647⟩,⟨⟨(R u114 Z905 114),Z5500,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u36 Z1833 36),Z7812,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u52 (R u36 Z2672 36) 52),Z3877⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4878,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1125 u118 118),Z6481,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2080,(R u57 Z2948 57)⟩,⟨⟨Z478,Z5099,Z478,Z478⟩,⟨(R (R Z1338 u92 92) u122 122),Z6900,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u36 Z2256 36),Z3388⟩,⟨⟨(R u7 Z714 7),Z5339,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1614 32),Z7425,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2478 u46 46) u64 64),Z3713⟩,⟨⟨(R Z966 u67 67),Z5583,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1903,Z2761,(R Z4183 u124 124)⟩⟩,⟨⟨⟨Z334,Z4938,Z334,Z334⟩,⟨(R u71 Z1167 71),Z6705,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2131,(R u57 Z3030 57)⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z5160,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6983,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2295,Z3489⟩,⟨⟨Z780,(R Z5388 u124 124),Z780,Z780⟩,⟨Z1712,Z7582,Z1712,Z1712⟩,(R u121 (R u114 Z2542 114) 121),Z3758⟩,⟨⟨(R u28 Z984 28),Z5773,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z1948 u46 46) u54 54),Z2849,(R Z4667 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5848 u124 124),Z1044,Z1044⟩,(R u7 Z1996 7),Z2873⟩,⟨⟨Z386,(R Z5040 u124 124),Z386,Z386⟩,⟨Z1224,Z6814,Z1224,Z1224⟩,(R Z2215 u11 11),(R Z3232 u64 64)⟩,⟨⟨Z625,Z5211,Z625,Z625⟩,⟨(R u94 Z1481 94),Z7076,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2407,Z3593⟩,⟨⟨(R u65 Z853 65),Z5424,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1820 36),Z7775,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2655,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4857 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6065,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u36 Z2047 36),(R u57 Z2933 57)⟩,⟨⟨Z450,Z5083,Z450,Z450⟩,⟨(R u121 Z1276 121),Z6886,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u36 Z2244 36),Z3326⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5320,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1579,Z7299,Z1579,Z1579⟩,Z2444,Z3665⟩,⟨⟨Z938,(R Z5508 u124 124),Z938,Z938⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7827,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u52 (R u36 Z2683 36) 52),Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4895,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1137 7),Z6515,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2086 57),(R u121 Z2961 121)⟩,⟨⟨(R Z487 u66 66),Z5111,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1348 28),Z6925,(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R u36 Z2260 36),Z3445⟩,⟨⟨Z758,(R Z5371 u124 124),Z758,Z758⟩,⟨(R u1 Z1666 1),Z7460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2489,Z3719⟩,⟨⟨Z970,(R Z5723 u124 124),Z970,Z970⟩,Z1914,(R (R Z2769 u118 118) u125 125),(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4948,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6724,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2161 u46 46),(R u57 Z3034 57)⟩,⟨⟨(R u75 Z574 75),Z5169,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7005,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2318 u46 46),Z3503⟩,⟨⟨Z802,Z5393,Z802,Z802⟩,⟨Z1743,Z7612,Z1743,Z1743⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R Z5788 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,Z1954,Z2853,(R Z4703 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4788,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5866 u124 124),Z1056,Z1056⟩,(R u71 Z2012 71),Z2877⟩,⟨⟨(R u65 Z418 65),(R Z5056 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u96 96),Z6852,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2221,Z3254⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5275 u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7114,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2425,Z3608⟩,⟨⟨Z864,Z5466,Z864,Z864⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7790,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2659,Z3854⟩⟩,⟨⟨⟨Z261,Z4863,Z261,Z261⟩,⟨Z1103,Z6087,Z1103,Z1103⟩,Z2064,(R u57 Z2939 57)⟩,⟨⟨Z459,Z5087,Z459,Z459⟩,⟨Z1282,Z6890,Z1282,Z1282⟩,Z2248,Z3353⟩,⟨⟨(R u94 Z684 94),(R Z5325 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1597,Z7339,Z1597,Z1597⟩,(R Z2452 u79 79),Z3672⟩,⟨⟨Z945,(R Z5557 u124 124),Z945,Z945⟩,Z1879,Z2731,Z3885⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4903 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z6597,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2115 121),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z492 u66 66),Z5143,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u75 Z1381 75),Z6938,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2272,Z3451⟩,⟨⟨(R u32 Z768 32),Z5377,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1694 65),Z7475,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2504 u110 110) u128 128),Z3737⟩,⟨⟨(R u28 Z975 28),(R Z5750 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z1922 u69 69),Z2826,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4969,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,Z6743,Z1186,Z1186⟩,Z2177,(R u121 Z3058 121)⟩,⟨⟨(R u75 Z581 75),Z5183,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7019,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2332,Z3524⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5399,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R Z1760 u66 66) u100 100),Z7656,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z3805⟩,⟨⟨Z999,(R Z5809 u124 124),Z999,Z999⟩,(R (R Z1974 u110 110) u118 118),Z2857,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1019 u116 116),(R Z5830 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u7 Z1984 7),Z2863⟩,⟨⟨(R u71 Z364 71),Z5016,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1200 32),Z6789,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2188 u110 110) u122 122),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z599,(R Z5190 u124 124),Z599,Z599⟩,⟨(R Z1470 u30 30),Z7060,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3545⟩,⟨⟨(R u1 Z830 1),(R Z5410 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1808,Z7682,Z1808,Z1808⟩,(R u52 Z2617 52),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4795,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),Z6009,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2021 71),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5073,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u57 Z1242 57),Z6864,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u75 Z2230 75),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z652,(R Z5310 u124 124),Z652,Z652⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7159,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2430,Z3619⟩,⟨⟨(R u114 Z897 114),(R Z5486 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7798,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,(R Z2664 u116 116),Z3874⟩⟩,⟨⟨⟨Z288,Z4869,Z288,Z288⟩,⟨Z1114,Z6333,Z1114,Z1114⟩,(R Z2077 u100 100),(R u57 Z2945 57)⟩,⟨⟨Z470,Z5094,Z470,Z470⟩,⟨(R Z1313 u30 30),Z6896,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u36 Z2253 36),Z3384⟩,⟨⟨(R Z700 u110 110),Z5335,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1605 u79 79),Z7389,(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2463,Z3708⟩,⟨⟨Z958,(R Z5570 u124 124),Z958,Z958⟩,Z1899,(R Z2744 u54 54),(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4919 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z6673,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2125 121),(R u57 Z3020 57)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z5154,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6965,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2292 u100 100) u124 124),Z3458⟩,⟨⟨(R u32 Z774 32),Z5383,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z7538,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u114 Z2535 114) 121),Z3754⟩,⟨⟨(R u52 Z980 52),Z5760,(R u52 Z980 52),(R u52 Z980 52)⟩,(R (R Z1945 u46 46) u54 54),Z2836,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5835 u124 124),Z1023,Z1023⟩,(R u7 Z1992 7),Z2868⟩,⟨⟨(R u71 Z368 71),(R Z5027 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1215,Z6806,Z1215,Z1215⟩,(R Z2212 u11 11),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨(R u94 Z1476 94),Z7073,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2401,Z3586⟩,⟨⟨(R u65 Z847 65),Z5414,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7723,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2632,Z3829⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4816,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1075 u69 69),Z6043,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u36 Z2041 36),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z441,Z5079,Z441,Z441⟩,⟨(R u121 Z1270 121),Z6875,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,Z3317⟩,⟨⟨Z663,Z5317,Z663,Z663⟩,⟨(R u32 Z1557 32),Z7294,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2438,Z3649⟩,⟨⟨(R u114 Z908 114),(R Z5501 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7822,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R u52 Z2673 52),Z3878⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4881 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1129,Z6497,Z1129,Z1129⟩,(R Z2081 u100 100),(R u121 Z2955 121)⟩,⟨⟨Z479,(R Z5100 u124 124),Z479,Z479⟩,⟨Z1341,Z6919,Z1341,Z1341⟩,(R u36 Z2257 36),Z3390⟩,⟨⟨(R u7 Z719 7),Z5368,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7430,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2480 u46 46) u64 64),Z3715⟩,⟨⟨(R Z967 u67 67),(R Z5584 u124 124),(R Z967 u67 67),(R Z967 u67 67)⟩,Z1905,Z2764,Z4235⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4942,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z6713,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2136,(R u57 Z3031 57)⟩,⟨⟨Z546,Z5162,Z546,Z546⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6985,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2310,Z3498⟩,⟨⟨Z795,Z5389,Z795,Z795⟩,⟨(R u36 Z1714 36),Z7584,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u121 Z2544 121),Z3759⟩,⟨⟨(R u52 (R u28 Z985 28) 52),(R Z5781 u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R (R Z1949 u46 46) u54 54),Z2850,Z4695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4782 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R Z5850 u124 124),Z1049,Z1049⟩,(R u7 Z1997 7),Z2874⟩,⟨⟨Z387,(R Z5049 u124 124),Z387,Z387⟩,⟨Z1227,Z6817,Z1227,Z1227⟩,Z2216,(R Z3233 u64 64)⟩,⟨⟨Z632,(R Z5220 u124 124),Z632,Z632⟩,⟨Z1485,Z7078,Z1485,Z1485⟩,Z2413,Z3594⟩,⟨⟨(R u65 Z854 65),Z5427,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7781,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2656,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6073,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u36 Z2048 36),(R u57 Z2935 57)⟩,⟨⟨Z452,Z5084,Z452,Z452⟩,⟨(R u121 Z1277 121),Z6887,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2245,Z3335⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5322,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,Z7300,Z1590,Z1590⟩,(R Z2449 u79 79),Z3666⟩,⟨⟨Z940,(R Z5540 u124 124),Z940,Z940⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7837,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u52 (R u36 Z2685 36) 52),Z3882⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4896 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z6519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2089 57),(R u121 Z2962 121)⟩,⟨⟨(R Z488 u66 66),Z5112,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1352,Z6928,Z1352,Z1352⟩,Z2261,Z3446⟩,⟨⟨Z759,Z5373,Z759,Z759⟩,⟨(R u1 Z1672 1),Z7464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2498,Z3722⟩,⟨⟨Z971,(R Z5736 u124 124),Z971,Z971⟩,(R Z1919 u69 69),(R (R Z2770 u118 118) u125 125),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4950 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6727,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2162 u46 46),(R u121 Z3055 121)⟩,⟨⟨(R u75 Z576 75),(R Z5170 u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u28 Z1410 28),Z7008,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2319 u46 46),Z3505⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5395 u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u114 Z1744 114),Z7614,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u121 Z2551 121),Z3764⟩,⟨⟨(R u52 Z989 52),(R Z5794 u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,Z1957,Z2854,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,(R Z5868 u124 124),Z1058,Z1058⟩,(R u71 Z2013 71),Z2878⟩,⟨⟨(R u65 Z421 65),Z5058,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1233 u96 96),Z6855,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u75 Z2222 75),Z3255⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5283 u124 124),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7124,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2426,Z3609⟩,⟨⟨Z885,Z5468,Z885,Z885⟩,⟨(R u36 Z1825 36),Z7791,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2660 u116 116),Z3861⟩⟩,⟨⟨⟨Z267,Z4864,Z267,Z267⟩,⟨(R u94 Z1107 94),Z6089,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2070,(R u57 Z2940 57)⟩,⟨⟨Z460,Z5088,Z460,Z460⟩,⟨Z1288,Z6892,Z1288,Z1288⟩,Z2249,Z3372⟩,⟨⟨(R u94 Z686 94),Z5326,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7349,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2453 u79 79),Z3674⟩,⟨⟨Z947,Z5558,Z947,Z947⟩,Z1894,Z2735,Z3886⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4905,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z6633,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2117 121),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u75 Z522 75),(R Z5146 u124 124),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1384 75),Z6939,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2275,Z3452⟩,⟨⟨Z769,Z5378,Z769,Z769⟩,⟨(R u65 Z1695 65),Z7479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2505 u128 128),Z3738⟩,⟨⟨Z976,(R Z5752 u124 124),Z976,Z976⟩,(R Z1923 u69 69),Z2827,Z4403⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4972,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1193 32),Z6744,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2183 u110 110) u122 122),(R u121 Z3059 121)⟩,⟨⟨Z583,Z5184,Z583,Z583⟩,⟨(R u28 Z1418 28),Z7026,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2334,Z3527⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5401 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z7659,Z1765,Z1765⟩,(R (R (R u114 Z2610 114) u116 116) u122 122),Z3806⟩,⟨⟨Z1002,(R Z5812 u124 124),Z1002,Z1002⟩,(R (R Z1975 u110 110) u118 118),Z2858,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4752,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5831,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u7 Z1986 7),Z2864⟩,⟨⟨(R u71 Z365 71),Z5017,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z6793,Z1205,Z1205⟩,Z2189,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z602,Z5191,Z602,Z602⟩,⟨(R Z1471 u30 30),Z7061,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2345 u110 110) u125 125),Z3566⟩,⟨⟨(R u65 Z840 65),Z5411,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7701,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u52 Z2619 52),Z3824⟩⟩,⟨⟨⟨Z162,(R Z4797 u124 124),Z162,Z162⟩,⟨(R Z1072 u69 69),Z6029,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u71 Z2022 71),Z2914⟩,⟨⟨(R u65 Z430 65),Z5074,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6865,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u75 Z2233 75),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z653,(R Z5312 u124 124),Z653,Z653⟩,⟨(R (R u94 Z1547 94) u96 96),Z7163,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2432,Z3620⟩,⟨⟨(R u114 Z899 114),(R Z5492 u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1831 36),Z7799,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2665,Z3875⟩⟩,⟨⟨⟨Z289,(R Z4874 u124 124),Z289,Z289⟩,⟨(R u94 Z1116 94),Z6413,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R Z2078 u100 100),(R u57 Z2946 57)⟩,⟨⟨Z473,Z5095,Z473,Z473⟩,⟨(R u94 Z1319 94),Z6897,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2254,Z3385⟩,⟨⟨(R u7 Z707 7),Z5336,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7407,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2475 u46 46) u64 64),Z3710⟩,⟨⟨Z961,(R Z5579 u124 124),Z961,Z961⟩,Z1900,Z2757,Z4131⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4935 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z6677,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2126 121),(R u57 Z3021 57)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R Z5155 u124 124),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R u28 Z1398 28),Z6975,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2293 u100 100) u124 124),Z3470⟩,⟨⟨(R u32 Z777 32),Z5385,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1704 65),Z7548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 (R u114 Z2538 114) 121),Z3756⟩,⟨⟨(R u28 Z981 28),(R Z5766 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z1946 u46 46),Z2839,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,(R Z5837 u124 124),Z1030,Z1030⟩,(R u7 Z1993 7),Z2869⟩,⟨⟨(R u71 Z369 71),Z5031,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1220,Z6807,Z1220,Z1220⟩,(R Z2213 u11 11),Z3211⟩,⟨⟨Z615,Z5204,Z615,Z615⟩,⟨(R u94 Z1478 94),Z7074,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2402,Z3589⟩,⟨⟨(R u65 Z849 65),(R Z5415 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u67 67),Z7726,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2651,Z3830⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z4824 u124 124),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1076,Z6057,Z1076,Z1076⟩,(R u36 Z2042 36),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z446,Z5080,Z446,Z446⟩,⟨(R u121 Z1271 121),Z6878,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,Z3319⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5318,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1560 32),Z7296,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2439,Z3651⟩,⟨⟨(R Z911 u66 66),(R Z5504 u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7823,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R u52 (R u36 Z2674 36) 52),Z3879⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4882,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1132 7),Z6509,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2082 u100 100),(R u121 Z2956 121)⟩,⟨⟨Z482,Z5101,Z482,Z482⟩,⟨(R u28 Z1342 28),Z6923,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2258,Z3415⟩,⟨⟨(R u7 Z720 7),Z5369,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7440,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2485,Z3716⟩,⟨⟨(R Z968 u67 67),(R Z5586 u124 124),(R Z968 u67 67),(R Z968 u67 67)⟩,Z1909,(R (R Z2766 u118 118) u125 125),Z4255⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4944,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z6715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2157 u46 46),(R u57 Z3032 57)⟩,⟨⟨(R u28 Z563 28),(R Z5163 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6987,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2313,Z3500⟩,⟨⟨Z797,Z5390,Z797,Z797⟩,⟨(R u36 Z1723 36),Z7598,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2547 121),Z3760⟩,⟨⟨(R u52 Z986 52),(R Z5784 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,(R (R Z1950 u46 46) u54 54),Z2851,Z4699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,(R Z5852 u124 124),Z1053,Z1053⟩,(R u71 Z2007 71),Z2875⟩,⟨⟨(R u1 Z392 1),(R Z5052 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),Z6835,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2217,(R Z3234 u64 64)⟩,⟨⟨Z635,Z5263,Z635,Z635⟩,⟨Z1487,Z7091,Z1487,Z1487⟩,Z2415,Z3595⟩,⟨⟨(R u65 Z856 65),(R Z5429 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z7783,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2657,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6075,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2058,(R u57 Z2936 57)⟩,⟨⟨Z453,Z5085,Z453,Z453⟩,⟨(R u121 Z1279 121),Z6888,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2246,Z3351⟩,⟨⟨Z679,Z5323,Z679,Z679⟩,⟨Z1592,Z7303,Z1592,Z1592⟩,(R Z2450 u79 79),Z3668⟩,⟨⟨Z942,(R Z5549 u124 124),Z942,Z942⟩,⟨Z1871,Z7843,Z1871,Z1871⟩,(R u52 (R u36 Z2686 36) 52),Z3883⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4899 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z6573,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2095 57),(R u121 Z2963 121)⟩,⟨⟨(R Z490 u66 66),(R Z5113 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1359,Z6933,Z1359,Z1359⟩,(R u36 Z2262 36),Z3447⟩,⟨⟨(R u32 Z761 32),Z5374,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1689 65),Z7470,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2501 u110 110) u128 128),Z3733⟩,⟨⟨(R u28 Z972 28),(R Z5745 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z1920 u69 69),(R Z2771 u125 125),Z4351⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4951,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,Z6732,Z1177,Z1177⟩,Z2164,(R u121 Z3056 121)⟩,⟨⟨(R u75 Z577 75),Z5173,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7016,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R Z2320 u46 46),Z3506⟩,⟨⟨(R Z806 u79 79),Z5396,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u114 Z1746 114),Z7622,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u114 Z2596 114),Z3801⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z5795,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,Z1963,Z2855,(R Z4721 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4791,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R Z5869 u124 124),Z1062,Z1062⟩,(R u71 Z2016 71),(R u52 Z2884 52)⟩,⟨⟨(R u65 Z422 65),Z5062,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),Z6856,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2223,Z3256⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5290 u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7141,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2427,Z3610⟩,⟨⟨(R Z888 u50 50),(R Z5471 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7793,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R Z2661 u116 116),Z3866⟩⟩,⟨⟨⟨Z268,(R Z4866 u124 124),Z268,Z268⟩,⟨Z1108,Z6233,Z1108,Z1108⟩,Z2071,(R u57 Z2941 57)⟩,⟨⟨Z461,Z5091,Z461,Z461⟩,⟨(R u28 Z1290 28),Z6893,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u36 Z2250 36),Z3373⟩,⟨⟨Z689,Z5330,Z689,Z689⟩,⟨(R (R Z1602 u79 79) u96 96),Z7366,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2454,Z3675⟩,⟨⟨Z948,Z5562,Z948,Z948⟩,Z1895,(R Z2740 u54 54),Z4031⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4906,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z6639,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2119 121),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u75 Z523 75),Z5148,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1386 75),Z6940,(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2281,Z3454⟩,⟨⟨(R u32 Z770 32),(R Z5380 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1698 65),Z7490,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2506 u110 110) u128 128),Z3739⟩,⟨⟨(R u52 Z977 52),Z5754,(R u52 Z977 52),(R u52 Z977 52)⟩,Z1924,Z2830,Z4535⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4977 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,Z6764,Z1195,Z1195⟩,(R (R Z2185 u110 110) u122 122),(R u121 Z3060 121)⟩,⟨⟨Z587,(R Z5185 u124 124),Z587,Z587⟩,⟨Z1447,Z7027,Z1447,Z1447⟩,Z2336,Z3528⟩,⟨⟨(R u1 Z814 1),Z5402,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1773 36),Z7667,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3808⟩,⟨⟨Z1008,(R Z5814 u124 124),Z1008,Z1008⟩,(R (R Z1976 u110 110) u118 118),Z2859,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29336 ok29336)
