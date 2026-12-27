import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s38901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 8191246172719034187814) (lf 57349)) (node (lf 6375596059) (lf 1035933476472012864) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 136347495612468) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869853) (lf 792708307113869320) (lf 6241869853) (lf 6241869853))) (node (node (lf 1188989884648439812) (lf 3342663) (lf 999903577189843006) (lf 1188989884648439812)) (node (lf 55528894275589) (lf 123155772080156) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342661) (lf 9150503897146556252218) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909249589412) (lf 7305631306099873546252) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 15033172020) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 8486511192379956658252) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7674737328758622568468) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458903) (lf 1138814) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 999895882152001584) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438225983) (lf 8191291202118238208026) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204357) (lf 3309867) (lf 891813893100847152) (lf 1204357)) (node (lf 35736342749213) (lf 981896874993221643) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926222913568) (lf 8412553067204515938358) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 7453376393276635529224) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912193109417990) (lf 7084369465202851627036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7453250294686092181516) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114897932) (lf 126452293746774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974931) (lf 7305658333195195957270) (lf 974931) (lf 974931))) (node (node (lf 85231410240267290920763402) (lf 105557411659787) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8043645201829859950636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 6051162634893771505672) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 8191210140623480274976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 891817192172601406) (lf 1409359877)) (node (lf 123708011454623) (lf 136348770959446) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 8412634131997808754742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12986944728738600517664) (lf 6272559594774731063308) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 8265060165114212745244) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 8412724209487914467392) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960203) (lf 7674737324360576057356) (lf 16040960203) (lf 16040960203))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 112163608428616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 1117019159881777254) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8781541974282720559126) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 918834388602028086) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 47834326425623) (lf 6124994647185017716744) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 792723700276658212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 999910180299456586) (lf 11074183301)) (node (lf 6644097059) (lf 123153758814219) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 8781325796003048243212) (lf 1876195) (lf 1876195))) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 8265123239698251857992) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 7674539170375017906196) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312389) (lf 1106006) (lf 10537312389) (lf 10537312389)) (node (lf 12550856883) (lf 15435874390) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 1071933685383413772) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299961) (lf 7010528444612839030810) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 103914386186381) (lf 102260353220619) (lf 103914386186381) (lf 103914386186381)) (node (lf 864795044787617948) (lf 1026926274868150324) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825608357357961290) (lf 6272631650169745866760) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 828759099599880230) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3195173) (lf 999890383050309670) (lf 548869)) (node (lf 10805829787) (lf 918844280247222283) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 1035947767908483124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1826911) (lf 936849886690279432) (lf 1826911) (lf 1826911))) (node (node (lf 900799099506311300) (lf 3342667) (lf 7674755370644922777670) (lf 900799099506311300)) (node (lf 125905692565637) (lf 774704901304713244) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 9150566947541339553850) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 6493992581253686394892) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 1032244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 9150611993433217990732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976881) (lf 936830092259754004) (lf 7449976881) (lf 7449976881))) (node (node (lf 12416360585) (lf 918828887084204043) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669479) (lf 1026915279751774252) (lf 135802102669479) (lf 135802102669479)) (node (lf 8265082710607389065360) (lf 936853183950094398) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884496544365527102) (lf 6493992592248802672672) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3457325) (lf 1071957878195994672) (lf 1204359)) (node (lf 53328528777233) (lf 1026932871938015243) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269373598) (lf 7674755336560062316552) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 9150422815860589019164) (lf 127005875298467) (lf 127005875298467)) (node (lf 927851487757353094) (lf 8412634137495366893632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 855785093665898508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 819740903148535836) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871749) (lf 9150593986731289870426) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 8191147084731138834454) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 119852807651339) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 900814491930394668) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161584277) (lf 7453115184498247565320) (lf 14161584277) (lf 14161584277)) (node (lf 3547567) (lf 8191264183819008819232) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 999903583229689918) (lf 2483134469)) (node (lf 106113677893777) (lf 1008926172627337306) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 1026920777310191670) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 7231790286609372577804) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 253969) (lf 3408225) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 1026906483659030556) (lf 12550774955) (lf 12550774955)) (node (lf 48933703852101) (lf 8486529200181396406336) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 8191264172823892541452) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 425995) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 125357748158536) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449747535) (lf 666609718919331852) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 999881586957287446) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 981884780365135883) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 918834384642424884) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038389123694614) (lf 7674521149379438624776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260687) (lf 936849888569327652) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3522881) (lf 122058139484248) (lf 73735)) (node (lf 12013838499) (lf 1117019160485757030) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512800755778) (lf 7379562422871689527354) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15504007363) (lf 6493947545257412608012) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302667) (lf 3408249) (lf 1302667) (lf 1302667)) (node (lf 11068532857727317475340) (lf 119858310889516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514207752328) (lf 9150593976835685220424) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941677) (lf 7010483405318030360596) (lf 1941677) (lf 1941677))) (node (node (lf 10256777044238822162438) (lf 15033491552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 765696607303057434) (lf 16040714439) (lf 16040714439)) (node (lf 17181909176) (lf 7010555466210603302938) (lf 17181909176) (lf 17181909176))) (node (node (lf 720662262378037388) (lf 1035930177937129530) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956087) (lf 981894675969933364) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825607806998102042) (lf 738665111585325064) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 891813892429758502) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 909828291207708714) (lf 286731)) (node (lf 10671579287) (lf 1117002667811340360) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 123153758814260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701911) (lf 7305766411889671651336) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 352267) (lf 3490125) (lf 999907975236354118) (lf 352267)) (node (lf 125355399856260) (lf 837755296490618908) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412634141899923931268) (lf 1008908579568877626) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 828753600296828940) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 12214517814) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1026940568519524438) (lf 42336231399437) (lf 42336231399437)) (node (lf 893009) (lf 6272586621870053474326) (lf 893009) (lf 893009))) (node (node (lf 101165808402580) (lf 1008900880973791243) (lf 101165808402580) (lf 101165808402580)) (node (lf 100617327796375) (lf 8043600165833586163756) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008921229187940496) (lf 999910175803162698) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303889002688) (lf 828753601639006240) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1335435) (lf 3244337) (lf 7674737344151785357360) (lf 1335435)) (node (lf 10625756950164884652048) (lf 112158642372619) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744801) (lf 8412580088802280210486) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981061849222) (lf 8412580074508629049372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1008911876090413120) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991335) (lf 936849886958714892) (lf 991335) (lf 991335))) (node (node (lf 1812127763) (lf 918820094950866972) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 112163071557696) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1026940570264436826) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 101165136805910) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 136348502523956) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 14094467220) (lf 7010429355525432049672) (lf 14094467220) (lf 14094467220)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 936856486981271620) (lf 4630814725)) (node (lf 15100813457) (lf 1117012563684425818) (lf 15100813457) (lf 15100813457)) (node (lf 6644359235) (lf 8412697182392592056374) (lf 6644359235) (lf 6644359235)) (node (lf 140752589668560) (lf 666609716570521612) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 253963) (lf 3424613) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 9150566931048665137180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166948361) (lf 1116998269160849472) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723052202) (lf 999876089399148556) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10182836931262867980292) (lf 12482723851) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995944592) (lf 119860458373196) (lf 105564995944592) (lf 105564995944592)) (node (lf 6375989319) (lf 792710508485935116) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 828750302701420570) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164982626875817996) (lf 1026920777309929483) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 846779546229620890) (lf 1116992771199516724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769417) (lf 7674539163777948139528) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 8191210142822503530532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3227973) (lf 882809986475393086) (lf 1122439)) (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512800755716) (lf 8265006138411358617658) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 3539321) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 136350985551916) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435877294147) (lf 1026932871938097228) (lf 43435877294147) (lf 43435877294147)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 15301959780) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461588500) (lf 125359358771296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5436448841) (lf 999887086058979360) (lf 5436448841) (lf 5436448841)) (node (lf 1007725) (lf 909828290133966874) (lf 1007725) (lf 1007725))) (node (node (lf 846764701413179532) (lf 105562176667712) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216705567) (lf 1117002666804314164) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 999900283486847014) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 8191210146121038413866) (lf 548899)) (node (lf 14966579351) (lf 109959619084299) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 7379535399074901999670) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418639) (lf 8781505937789120135176) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1400971) (lf 3211601) (lf 999910174259609674) (lf 1400971)) (node (lf 56628540203047) (lf 1008892084880834588) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1116994970625966138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 8781397853597086302220) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940557) (lf 94567060045835) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 1035951066443415638) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260282928) (lf 8191075027137100775446) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1269787) (lf 100059182432267) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 7084387488397454164012) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151123) (lf 1071978764957499486) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3424565) (lf 8781587024572645507120) (lf 1597603)) (node (lf 106113677910173) (lf 123151745466379) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695665) (lf 8043681236124437119030) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552966797) (lf 3539291) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 8265042150715703230492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 8265123235300205346880) (lf 4899528773) (lf 4899528773)) (node (lf 8121000009) (lf 7453340366678639755276) (lf 8121000009) (lf 8121000009))) (node (node (lf 10403094675) (lf 981870486713761803) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 1035951068054077536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 8191210135125922136086) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043492070650799079562) (lf 837769590141796363) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957909018) (lf 1116987273641639980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 65427317923927) (lf 666607517547266056) (lf 65427317923927) (lf 65427317923927)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 108863999901766) (lf 13221568645)) (node (lf 2617548835) (lf 1026943867054456843) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 140752589553824) (lf 7010438364923710062604) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 1026906485403975708) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 918844283602698312) (lf 5436416009) (lf 5436416009)) (node (lf 893029) (lf 6051225691885624573972) (lf 893029) (lf 893029))) (node (node (lf 10537312403) (lf 13422878792) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 13691240524) (lf 3557187603) (lf 3557187603)) (node (lf 14027448523) (lf 936825696159399948) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 720660608680460314) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 864793387331960843) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 1116994970222805044) (lf 12685107357) (lf 12685107357)) (node (lf 12691900407449987498056) (lf 6125039683181291503624) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326229) (lf 8191291207615796346916) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3211591) (lf 8781541996272953114686) (lf 1122313)) (node (lf 1351717) (lf 109961632350236) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 7527172404258653405242) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 8781343810401557757964) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 13422362676) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500754599946) (lf 8486484170782192386124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735087) (lf 891813891221798932) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805764245) (lf 16643981323) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578646) (lf 126459138850916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858317001) (lf 101166210834470) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105581) (lf 8191210137324945391642) (lf 2105581) (lf 2105581))) (node (node (lf 4228128799) (lf 981890281211904064) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 1035940071326974004) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410617757850) (lf 828759097586614280) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490077) (lf 855775194571587622) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 936839987864404006) (lf 90117)) (node (lf 4228112407) (lf 1116998269764829248) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 8456421428) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 855785093397463048) (lf 6510321741) (lf 6510321741))) (node (node (lf 1188989885118226438) (lf 3162443) (lf 7674737355146901635140) (lf 1188989885118226438)) (node (lf 10773132750418740527108) (lf 125354795368476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 1116994970223034426) (lf 15369576645) (lf 15369576645)) (node (lf 1062975421309026468) (lf 7453205258689818394636) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 15301640244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 9150593979034708475980) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 891794095985967124) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416376969) (lf 819749693805658123) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 16644030584) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 114361558278224) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544902529118) (lf 8781587012478017601562) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335429) (lf 3375405) (lf 936849889374634032) (lf 1335429)) (node (lf 53328528793629) (lf 981896878281670732) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421881) (lf 8486340043499488362550) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195679) (lf 7674737322161552801800) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 8486403099391829803072) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 8191120057635816423436) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027071633) (lf 774704900767711243) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 12482953274) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 136347898544214) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 8191102048734865047574) (lf 974899) (lf 974899))) (node (node (lf 85232590831888008332066826) (lf 105562444922932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 8412580083304722071596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 6272523563778688778248) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 891800693055733792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 909831590682116158) (lf 2483101701)) (node (lf 10805813393) (lf 9060728918) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595480224) (lf 8486421108292781178934) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12986944728738600452128) (lf 6493920523659648335884) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 8412634117704157593628) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 8486511185782886891584) (lf 5973286983) (lf 5973286983)) (node (lf 15906463915) (lf 891789697939456012) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161207443) (lf 85770362912779) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 13422477384) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 74775045799944) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 7674755344256643710998) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 100064618528822) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 9150611975841031946284) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232641372183) (lf 828744803935240200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 8191147092427720228900) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 114361558040656) (lf 13221666949)) (node (lf 3422904355) (lf 1117018060974129252) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 1026920779055136822) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 6051225687487578062860) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 693635712381304852) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 704523) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 16643981398) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 936830094205911060) (lf 14966972619) (lf 14966972619)) (node (lf 17181909238) (lf 7674611231267590848538) (lf 17181909238) (lf 17181909238))) (node (node (lf 88521223348365) (lf 981886979388424203) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 6493992579054663139336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 7674638259462424887334) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 8781650069469870669862) (lf 155655)) (node (lf 10805829783) (lf 109960223178824) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299327662) (lf 1117012562409111604) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690034775) (lf 101164197281800) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1138699) (lf 3375437) (lf 909835982286176326) (lf 1138699)) (node (lf 94569074278532) (lf 8264916049926136627228) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931077) (lf 981886981804605498) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 7010501415318493364236) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 102266795671606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1026932873683042380) (lf 1679437) (lf 1679437)) (node (lf 909393) (lf 8191291198819703324692) (lf 909393) (lf 909393))) (node (node (lf 12416458889) (lf 94567060389932) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669463) (lf 1116987273641361452) (lf 135802102669463) (lf 135802102669463)) (node (lf 941365585509941392) (lf 936857581996605510) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 7453223284083444187168) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3506477) (lf 7453340386469849055280) (lf 1335431)) (node (lf 53330676293661) (lf 1035940073810214988) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 864791189785149494) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 909801897425715208) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000834017453136398098442) (lf 3277145) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875364007) (lf 837755301054070812) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 8486421113790339317824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 843877) (lf 882806691430170636) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 819740897712504843) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 1008926171754922074) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 855785094336987158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102814874558611) (lf 119856096297012) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 8043699245025388494892) (lf 16711622839) (lf 16711622839)) (node (lf 1720516) (lf 630578720528236552) (lf 1720516) (lf 1720516)) (node (lf 3383707) (lf 936836689329520672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1071961177267748926) (lf 4630618117)) (node (lf 123705863938193) (lf 1026940568519524363) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 1116992771199778870) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 7305577262904345001996) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 3440993) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 1116978477548617756) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 9150611986836148224064) (lf 5436416069) (lf 5436416069)) (node (lf 15235375275) (lf 8781559983183671934988) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 1138740) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 126457259802696) (lf 97318457409680) (lf 97318457409680)) (node (lf 5302214727) (lf 675616918174089228) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1071939182068957206) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521685) (lf 981884783653765174) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844221098) (lf 100061329932340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287348809) (lf 675614716802023432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 999900283352629284) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3547567) (lf 130854232637528) (lf 188423)) (node (lf 15235063971) (lf 126452897923174) (lf 15235063971) (lf 15235063971)) (node (lf 11953832472922519257092) (lf 7527136375461634375738) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433739) (lf 3424633) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786243596) (lf 123156845821996) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114362699792520) (lf 1008916276150272072) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906676941) (lf 7305631310497920057364) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044239291965446) (lf 15033171979) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 126458467762266) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040845519) (lf 909811795379175450) (lf 16040845519) (lf 16040845519)) (node (lf 1040507) (lf 7674638252865355120666) (lf 1040507) (lf 1040507))) (node (node (lf 846764701413228692) (lf 1116994971229945914) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956079) (lf 1008916274136809524) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 6272640657369000624136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 936849888971980842) (lf 548875)) (node (lf 12819095707) (lf 1117002668079775816) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 1117018059967332404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825498701855) (lf 7674701293364533772296) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 614411) (lf 3539277) (lf 1071965570348023878) (lf 614411)) (node (lf 1026915284114751620) (lf 864776894657495068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 9150611983537613340730) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7305658327697637818380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 85771235328007) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 59928820162629) (lf 1035947767908483158) (lf 59928820162629) (lf 59928820162629)) (node (lf 892977) (lf 7010456384819777716246) (lf 892977) (lf 892977))) (node (node (lf 101165137297544) (lf 1116987274916986924) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642742935) (lf 8412535047308448284716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 114357061746768) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 828755800662294560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3309873) (lf 891809489148756016) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 119855827861590) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557171377) (lf 8486367065097252634678) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690051161) (lf 999873890375893000) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 95118293049477) (lf 3440987) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 9150449837458353291292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1026926274868330560) (lf 1646665) (lf 1646665)) (node (lf 843849) (lf 999900281742016524) (lf 843849) (lf 843849))) (node (node (lf 3422740499) (lf 918820090991050763) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 12885606464) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 1035947769519194202) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 136348770959412) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 918828890439909420) (lf 34638576115739) (lf 34638576115739)) (node (lf 1605780) (lf 7231790284410349322248) (lf 1605780) (lf 1605780)) (node (lf 3260681) (lf 7674593222366639472676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 107764488273988) (lf 9463472261)) (node (lf 15101075617) (lf 119855828156506) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 8486484158687564480566) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 8191020978444014092300) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385035) (lf 3457381) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 8043699260418551283784) (lf 4899512329) (lf 4899512329)) (node (lf 129757540335786) (lf 8781650055176219508748) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1243008891726479364) (lf 12886007872) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 855760903269236748) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7010483408616565243930) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164980977407000588) (lf 1116992772206690358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 864793387331960884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549291054346977352) (lf 693629115311538184) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195157) (lf 891802892078989348) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3260741) (lf 7674737351848366751806) (lf 1237127)) (node (lf 12013887651) (lf 10469408796) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 8412580091001303466042) (lf 13490495683) (lf 13490495683)) (node (lf 6778806309) (lf 7674539165976971395084) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 11543756844) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 1117004865827684428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523735143) (lf 8191093040436098662420) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282224791) (lf 15436144742) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 792723702222815268) (lf 6510223437) (lf 6510223437)) (node (lf 1007709) (lf 999900282681540634) (lf 1007709) (lf 1007709))) (node (node (lf 1302559) (lf 105558888153099) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 109959619084340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489244874) (lf 747672310840082440) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391773) (lf 1071957877524906022) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 891806190613872682) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 109960491941960) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 7527109351664846848054) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 7305793433487435923464) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1663115) (lf 3244369) (lf 999913472794493008) (lf 1663115)) (node (lf 10846928735012479320070) (lf 1026906483658752028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 828755799320117260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715081) (lf 100064618266635) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939109294114947140) (lf 1117015860944044118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 6493992586751244533782) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 102263641554996) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 8043618180232095678508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586627) (lf 5460866824533992112136) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 999895880608448560) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 125353386082390) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8265042165009354391606) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332555800609) (lf 5903624713299868942348) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 6346382602072256233604) (lf 3162463) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 9150485866255372320796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 8412697187890150195264) (lf 40136939708425) (lf 40136939708425)) (node (lf 991305) (lf 8191210129628363997196) (lf 991305) (lf 991305))) (node (node (lf 12013707411) (lf 1008892084880637963) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 126456722931776) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697804) (lf 1117015861346893920) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 991349) (lf 7674737329858134196246) (lf 991349) (lf 991349))) (node (node (lf 8043618172539944263818) (lf 864791193073483830) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957843482) (lf 8265123224305089069100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232775720983) (lf 8191020976244990836744) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 999907981276201030) (lf 10000375941)) (node (lf 2885984291) (lf 1117015861950873696) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150593966940080570422) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7453160222693544607756) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (node (lf 59926403964965) (lf 1116978477951549468) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973286921) (lf 981894675970048072) (lf 5973286921) (lf 5973286921)) (node (lf 893005) (lf 828747003763834900) (lf 893005) (lf 893005))) (node (node (lf 10537312389) (lf 13422362635) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 14630469718) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 936825696562053132) (lf 14027448519) (lf 14027448519)) (node (lf 136356019617974) (lf 738675007189975066) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 103914654638235) (lf 900822184887795723) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 900825483422728244) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248956297288) (lf 7305631303900850290696) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162391) (lf 999889283538681892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188959098322862084) (lf 3227975) (lf 909831584239665214) (lf 1188959098322862084)) (node (lf 55528894275619) (lf 112160655638556) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 9150485882748046737466) (lf 15369543875) (lf 15369543875)) (node (lf 130307497435301) (lf 6051252709085342334988) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 13690830900) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 7305766418486741418004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659209) (lf 16644137080) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 136354743648356) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 909820591472197674) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105533) (lf 7674737332057157451802) (lf 2105533) (lf 2105533))) (node (node (lf 6375612447) (lf 1008911876090232843) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405495) (lf 1117004865827602484) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 7010555456314998652936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522845) (lf 8781505954281794551846) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 8191291208715307974694) (lf 155653)) (node (lf 6375596055) (lf 105562176995392) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 1008926169741606964) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321693) (lf 882806691161735176) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004101) (lf 3195211) (lf 891820484265033796) (lf 13490004101)) (node (lf 10773348923200854310916) (lf 136349911810076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 102263037804602) (lf 13490495621) (lf 13490495621)) (node (lf 129757741613220) (lf 7674566187574735667212) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 15435874356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 1008918475173527628) (lf 14698537163) (lf 14698537163)) (node (lf 131407076245678) (lf 8191246162823429537812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805747849) (lf 837764092583575563) (lf 10805747849) (lf 10805747849)) (node (lf 135802505339063) (lf 918828887084269612) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085524113) (lf 114361558327376) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902529086) (lf 999883785980543002) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597573) (lf 3391789) (lf 101166881636400) (lf 1597573)) (node (lf 53330676293663) (lf 1008918473160097803) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421873) (lf 9150422830154240180278) (lf 106115691421873) (lf 106115691421873)) (node (lf 123160269373646) (lf 891787498916200456) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360931) (lf 819740902544556060) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007083520195) (lf 9150485886046581620800) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 8781415867995595816972) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14027202705) (lf 85770967089180) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323595) (lf 8412724223781565628506) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007667) (lf 7305703369191469744150) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957989897410068490) (lf 9060401204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 8191246169420499304480) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 936853188446388286) (lf 4630585349)) (node (lf 12953329821) (lf 8456421387) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933327044768) (lf 9150503894947532996662) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738332016672) (lf 828743704692031500) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 139275) (lf 3342687) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 8486421093999130017820) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964745) (lf 9150593972437638709312) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 8191246158425383026700) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 119860189937736) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465223) (lf 999873891919446024) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 936831191771381782) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 100061329932299) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1116987274044571692) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151174) (lf 7010438362724686807048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 999913478834339920) (lf 13221798021)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1035927978309894198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 6125012663782550487052) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114362699792580) (lf 981894678385999944) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941733) (lf 6051252713483388846100) (lf 1941733) (lf 1941733))) (node (node (lf 10256632915856606773254) (lf 14630838362) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 1032278) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 936830094608564244) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477880) (lf 765696604954247194) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914654638221) (lf 1008908580172857402) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 1116998268757737524) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357895706) (lf 7305649318299359805448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 855785095410728998) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 7010555475006696325162) (lf 548871)) (node (lf 12819112095) (lf 981894678989979720) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327646) (lf 119855223881780) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825498701915) (lf 999900281473581064) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 106507) (lf 3391821) (lf 936857580050448454) (lf 106507)) (node (lf 125355869642914) (lf 9150359765465805717532) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311429) (lf 8412724206189379584058) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 8191093036038052151308) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 105565330604086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 9150621000632472748108) (lf 44535388921925) (lf 44535388921925)) (node (lf 909361) (lf 999880487445659668) (lf 909361) (lf 909361))) (node (node (lf 828750302433935496) (lf 94563771711499) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 6863008545114027376684) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322190992) (lf 999907976779907142) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 7674584212968361459744) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3522861) (lf 7674701315354766327856) (lf 1597575)) (node (lf 53330676293649) (lf 1117004866834595916) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 8043645207327418089526) (lf 106115691323553) (lf 106115691323553)) (node (lf 123160269275294) (lf 936823495189987336) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 95117487743109) (lf 3342681) (lf 95117487743109) (lf 95117487743109)) (node (lf 819750800901554310) (lf 8043645193033766928412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 9150503900445091135552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121016421) (lf 891813890684928012) (lf 8121016421) (lf 8121016421))) (node (node (lf 1812111379) (lf 837755296490422283) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 12483280954) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 8486529214475047567450) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 891813891356016662) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 125353386082356) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 8265060173910305767468) (lf 16711688377) (lf 16711688377)) (node (lf 1720468) (lf 5534689829625983565832) (lf 1720468) (lf 1720468)) (node (lf 3178761) (lf 8781587015776552484896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 891820490707484740) (lf 2483200005)) (node (lf 123708011454621) (lf 1117012562409111559) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 100064014549046) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490593) (lf 7453151215494289850380) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 8265123215508996046876) (lf 12550791339) (lf 12550791339)) (node (lf 44535120437257) (lf 1026926276613275712) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857723248842) (lf 936825694213242892) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 29139004465171) (lf 12214919222) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 136352864600136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989323) (lf 693631316683603980) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 6051252716781923729434) (lf 8523800631) (lf 8523800631))) (node (node (lf 10477894764999764770828) (lf 1008906378532012043) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855787295844221082) (lf 1026920777309929524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 1071957877390688292) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3178821) (lf 7305793463174249873470) (lf 319495)) (node (lf 11476983971) (lf 136348502573176) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 864793388808405050) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 7010456379322219577356) (lf 1859779) (lf 1859779))) (node (node (lf 1695883) (lf 3449251) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 125355869110316) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699776136) (lf 1026930674659786824) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676909) (lf 7674566191972782178324) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387172460461703204) (lf 136354072559706) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1712209) (lf 936833392740794394) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 8191147086930162090010) (lf 1007707) (lf 1007707))) (node (node (lf 846764701413228684) (lf 102263037575179) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956063) (lf 1026930672914726964) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 828753600028393480) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 999900283755282474) (lf 286739)) (node (lf 14966579355) (lf 109959619084295) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 125352782102580) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 855758701897170952) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1155211) (lf 3457359) (lf 8781650087062056714310) (lf 1155211)) (node (lf 125355869642884) (lf 918820090991247388) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 1026922978078392378) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 85770966892555) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 1117012562409111638) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315529777) (lf 7674539171474529533974) (lf 7315529777) (lf 7315529777))) (node (node (lf 101165808402568) (lf 94566456066059) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802505322663) (lf 9150404810258172526636) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107619411) (lf 999913474338046032) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7674611234566125731872) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3375413) (lf 8191246178216592326704) (lf 1335443)) (node (lf 10625756967207516225552) (lf 119852807929867) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557105825) (lf 9150449851752004452406) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018385) (lf 1071931485487562760) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112710479093893) (lf 3473755) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 864776898818342940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1116998268757917760) (lf 44535120453701) (lf 44535120453701)) (node (lf 991333) (lf 1071957875780075532) (lf 991333) (lf 991333))) (node (node (lf 82814444134824463330082835) (lf 85770967367708) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 1117012562812010586) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7305766419586253045782) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 9060728884) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 981879282807259180) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106587207) (lf 7305577260705321746440) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293449) (lf 828755800930730020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3162431) (lf 999906881764573252) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 119855223881739) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 9150566945342316298294) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668512) (lf 8781316788803793485836) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 385031) (lf 3309929) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 9150593952646429409308) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 8486421118188385828936) (lf 5973352521) (lf 5973352521)) (node (lf 130857051963562) (lf 7674521155976508391444) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10537312403) (lf 12885426187) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 891789700288266252) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7305631313796454940698) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875768844) (lf 100064618856502) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559227) (lf 900822184887795764) (lf 12953559227) (lf 12953559227)) (node (lf 1549304248956297302) (lf 8191047997842755108872) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3227925) (lf 8191246171619522560036) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3342661) (lf 891817185730150462) (lf 1368199)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 8486367067296275890234) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693605) (lf 693631314334793740) (lf 7315693605) (lf 7315693605))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 12214255668) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175202411205714526218) (lf 8265123241897275113548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7449927727) (lf 828753600833699860) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488019) (lf 15435874315) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 136354475212896) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223433) (lf 792723702625468452) (lf 6510223433) (lf 6510223433)) (node (lf 893021) (lf 7674701303260138422298) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 981890277923356679) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 1008918473160097844) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122060489244826) (lf 8191102041038283653128) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440925) (lf 7305766428382346068006) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 855785096081817648) (lf 1106053)) (node (lf 8191210140627843104918) (lf 112159246434380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 837769592020877366) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424664121374) (lf 7674728314962298044424) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1155085) (lf 3260753) (lf 1071971067906162768) (lf 1155085)) (node (lf 10847144907794593103878) (lf 1116978477548339228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 900825484362317888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 7010528436916257636364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456905) (lf 102263641554955) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 12214845494) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939109294114947084) (lf 1117018059967332438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 7674584207470803320854) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 102258474123275) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 9150422824656682041388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586579) (lf 5534653800828964536328) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 7674701306558673305632) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1071953475720118320) (lf 1089541)) (node (lf 12953329823) (lf 126452897726550) (lf 12953329823) (lf 12953329823)) (node (lf 7121298999747529801888) (lf 8412616117599299239990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 6051198665889813790732) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7526974222789667537028) (lf 3211615) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994520702001000833034) (lf 900805695837372444) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852103) (lf 8486484164185122619456) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621361843396968520) (lf 8191237151226128269324) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 14161191059) (lf 1026906483658555403) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (node (lf 1062962225558880396) (lf 1035953267077333092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 891795195497594902) (lf 958565) (lf 958565))) (node (node (lf 8043618171440365453450) (lf 864791188308672523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 48934106488855) (lf 5903633718300100444168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7231916400593078714404) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1071965575314260038) (lf 11074117765)) (node (lf 2886000675) (lf 1117015862219309152) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1008906380545622070) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 7674521151578461880332) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 3457393) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1008916274136924232) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 7010456383720266088468) (lf 892973) (lf 892973))) (node (node (lf 1286293) (lf 13422911560) (lf 1286293) (lf 1286293)) (node (lf 3959840803) (lf 15033172054) (lf 3959840803) (lf 3959840803)) (node (lf 14966989007) (lf 76974069055500) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8191093043734633545754) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 918836583665713163) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 918839882200645684) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 7674566185375712411656) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 936853182003937342) (lf 9740205138888510980100)) (node (lf 29140078338053) (lf 10469687324) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758963909) (lf 900822188511789114) (lf 13758963909) (lf 13758963909)) (node (lf 129757741859012) (lf 828750301761896460) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 704564) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 981896877409255500) (lf 13893214411) (lf 13893214411)) (node (lf 69826438291503) (lf 8191210134026410508308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416376981) (lf 1106046) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 15301853284) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 936842189236469802) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941693) (lf 8191246166121964421146) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 1026926274868150283) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 119852807929908) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321755) (lf 7305703361494888349704) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7674737338654227218470) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 8781587019075087368230) (lf 286725)) (node (lf 6375858207) (lf 105561572507659) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 1026940568519524404) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 891813890416492552) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490069641) (lf 3244363) (lf 936856480538820676) (lf 13490069641)) (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 8412697184591615311930) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 720652912099065868) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 16643981364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 8486529206778466173004) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 7674755343157132083220) (lf 909421) (lf 909421))) (node (node (lf 12416458901) (lf 864785690750451723) (lf 12416458901) (lf 12416458901)) (node (lf 101717107859607) (lf 981879282806980652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 12349038680) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 14093884496544902398014) (lf 8781650062872800903194) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3440941) (lf 999900284157935664) (lf 1138823)) (node (lf 35736342732817) (lf 1008918476045942860) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 7379562420672666271798) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708908190) (lf 8191246156226359771144) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338427555) (lf 7084387479601361141788) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 900825487046672448) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 7010555458514021908492) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7674638256168252833928) (lf 85765396856843) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 8486511200076538052698) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 87421711769747) (lf 119855827861556) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 864785694911365164) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 7305541231908302716936) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 909815091565248544) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 104465953390654) (lf 1409392645)) (node (lf 15100813469) (lf 1008926169741606923) (lf 15100813469) (lf 15100813469)) (node (lf 9445602263833815416992) (lf 981884780365398070) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944727638820388896) (lf 7010429357724455305228) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 139271) (lf 3375457) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 9150503880653881835548) (lf 11611234467) (lf 11611234467)) (node (lf 4899528713) (lf 1008911878103760960) (lf 4899528713) (lf 4899528713)) (node (lf 16040878251) (lf 8781541968785162420236) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 11543085067) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 8191291199919214952470) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 981884780365135879) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 864791188308672564) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 891813892295540772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1071971072872398928) (lf 1105927)) (node (lf 11476967587) (lf 125352782102539) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1116992771602710582) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 6272586616372495335436) (lf 1892579) (lf 1892579))) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292748) (lf 11543429164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 936859236700815496) (lf 8486511190180933402696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941709) (lf 828750302298767380) (lf 1941709) (lf 1941709))) (node (node (lf 10256777031044682629126) (lf 14630469643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 936831193717538838) (lf 14966972615) (lf 14966972615)) (node (lf 16712122552) (lf 8191120065332397817882) (lf 16712122552) (lf 16712122552))) (node (node (lf 103914386137229) (lf 1026922976333217803) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956091) (lf 918844280247222324) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 7453223270889304653832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 855785095679164458) (lf 155659)) (node (lf 14966595743) (lf 1008916277022687304) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 1026943867054456884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690001999) (lf 7231979435594699227144) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 221195) (lf 3457357) (lf 8191291226307494019142) (lf 221195)) (node (lf 1026915284114751620) (lf 819740897712701468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 9150593969139103825978) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 6272640659568023879692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1117004866230616140) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 5903651740395191353366) (lf 7449747505) (lf 7449747505))) (node (node (lf 87970997764232) (lf 981879282806915083) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 7084369473998944649260) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 936859781019861066) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 8191093047033168429088) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3178801) (lf 8191210149419573297200) (lf 1204363)) (node (lf 10625612834976808796176) (lf 1117004867103031372) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744817) (lf 8265006136212335362102) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610177917086) (lf 8191291192222633558024) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 981890277923536960) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 6913040457) (lf 909828289194442764) (lf 6913040457) (lf 6913040457))) (node (node (lf 5570207763) (lf 864776894657298443) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 109964048269376) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 9150612001129799385178) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 126452897726516) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 8412634126500250615852) (lf 136352328261814) (lf 136352328261814)) (node (lf 14094467220) (lf 5903624711100845686792) (lf 14094467220) (lf 14094467220)) (node (lf 3211529) (lf 999887084515426336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 909834889216999492) (lf 4630683653)) (node (lf 12953329809) (lf 1117012563415990362) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 8265123229802647207990) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 7674512144379207122956) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 8412697168098940895260) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 1035933475868033088) (lf 5973286981) (lf 5973286981)) (node (lf 130857723248810) (lf 8191291194421656813580) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 29139004465157) (lf 12214255627) (lf 29139004465157) (lf 29139004465157)) (node (lf 105564995960976) (lf 13422805064) (lf 105564995960976) (lf 105564995960976)) (node (lf 7449731147) (lf 792710508083281932) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 6272613645666841002010) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164982626875818004) (lf 1026920777309929479) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844155546) (lf 1035927976698888244) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426882121) (lf 7305604282303086018568) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424531) (lf 7674701308757696561188) (lf 3424531) (lf 3424531)))) (node (node (node (lf 581639) (lf 3195205) (lf 7674728344649111994430) (lf 581639)) (node (lf 12013854883) (lf 136348771008632) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 8043645209526441345082) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 7305604284502109274124) (lf 1859747) (lf 1859747))) (node (node (lf 1302663) (lf 3506553) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 1117002667207360584) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 720657310145576980) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671546515) (lf 15301640203) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460461703188) (lf 14630764634) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5436465229) (lf 936836691275677728) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 855785094605422618) (lf 1007675) (lf 1007675))) (node (node (lf 846763051944411276) (lf 918839882200645643) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216705591) (lf 1035937872303685684) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 7305658325498614562824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 101166210547750) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 7453340383171314171946) (lf 548883)) (node (lf 12819095703) (lf 109960223506504) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 136347898544180) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 8191210127429340741640) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1269899) (lf 3178833) (lf 936859779073704010) (lf 1269899)) (node (lf 1368103) (lf 981870486713958428) (lf 1368103) (lf 1368103)) (node (lf 47834057990211) (lf 1035930177333149754) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805726941383) (lf 8191102043237306908684) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456909) (lf 1105931) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 51132727140365) (lf 1026943867054456918) (lf 51132727140365) (lf 51132727140365)) (node (lf 663601) (lf 7010483406417541988374) (lf 663601) (lf 663601))) (node (node (lf 101165808386184) (lf 100064618266676) (lf 101165808386184) (lf 101165808386184)) (node (lf 135802505322647) (lf 819749698637578284) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839151171) (lf 1071971068376105040) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 7674638256163890004000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3391797) (lf 936845485422542896) (lf 1597587)) (node (lf 10805829789) (lf 123154362794070) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 900819986804178998) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 5534689831825006821388) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835717) (lf 3490139) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 7527172387765978988572) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 105561572687936) (lf 48933166964805) (lf 48933166964805)) (node (lf 827465) (lf 7305766414088694906892) (lf 827465) (lf 827465))) (node (node (lf 10134659219) (lf 85767678558219) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027697860) (lf 1026943868799320160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 855766398478565398) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 8456142859) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909034) (lf 1026915279752052780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232775721031) (lf 7674512142180183867400) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 7010528450110397169700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 936857586492899398) (lf 11074084997)) (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564843680) (lf 6272568601973985820684) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 8191029990041315360788) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 12886040640) (lf 1220755) (lf 1220755)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 909804098797781004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130743) (lf 7674566195271317061658) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 100064014286859) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 981886979388424244) (lf 12685107373) (lf 12685107373)) (node (lf 1549304248486510664) (lf 6051252706886319079432) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3277077) (lf 936838888352776228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3162439) (lf 8191246185913173721150) (lf 1630343)) (node (lf 8338730055520019054755) (lf 102265050841116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931139) (lf 9150449853951027707962) (lf 13758931139) (lf 13758931139)) (node (lf 6778560549) (lf 8191048000041778364428) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 12885426228) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175256455500821782538) (lf 8412697194487219961932) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523735119) (lf 855785094202769428) (lf 8523735119) (lf 8523735119))) (node (node (lf 819742003734659206) (lf 16644104312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578662) (lf 15033417824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553310987325458780586000) (lf 101166210785318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1711434936395595868) (lf 855768597501820954) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846487) (lf 981890277923356683) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 1026932871938015284) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122060489179290) (lf 7305676339897124077576) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473693) (lf 7674701309857208188966) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 882806693846089776) (lf 1138821)) (node (lf 1318945) (lf 112155958018059) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 8264979114614571089974) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658223678075989245982) (lf 882780299661443080) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 42333143965709) (lf 3342673) (lf 42333143965709) (lf 42333143965709)) (node (lf 10847144912192639614982) (lf 6863008536317934354460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 8265042170506912530496) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 7305676342096147333132) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14026940553) (lf 9060401163) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939107644646129676) (lf 125352782102614) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 828753600967917590) (lf 1007735) (lf 1007735))) (node (node (lf 50031738707987) (lf 105562176487476) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 837764097147093036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794259) (lf 5903588682303826657288) (lf 1794259) (lf 1794259)) (node (lf 3285391) (lf 855771896036704288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3522869) (lf 882809992917844030) (lf 872488965)) (node (lf 15100813471) (lf 136348502523990) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933595545776) (lf 900819989488533558) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 6124985642184786214924) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7527046280383705464964) (lf 3244383) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994520702000933650442) (lf 8043699236229295472668) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436416071) (lf 9150566950839874437184) (lf 5436416071) (lf 5436416071)) (node (lf 16040960227) (lf 7453376395475658784780) (lf 16040960227) (lf 16040960227))) (node (node (lf 10403111059) (lf 1116978478555529244) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 12885934144) (lf 4362477585) (lf 4362477585)) (node (lf 1062963875027648652) (lf 1117018060370149476) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958517) (lf 8191246163922941165590) (lf 958517) (lf 958517))) (node (node (lf 8043618172539877081226) (lf 900819990092513334) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 9150566939844758159404) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641470487) (lf 6051207670890045292552) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 7674638258362913259556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 936859785516154954) (lf 13221601413)) (node (lf 3422871587) (lf 123154363039840) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 8191029985643268849676) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 3482023) (lf 1187979) (lf 1187979)) (node (lf 59926672416805) (lf 102266124582956) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 109959619199048) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 7305604288900155785236) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220741) (lf 13691314252) (lf 1220741) (lf 1220741)) (node (lf 3959840787) (lf 15301640278) (lf 3959840787) (lf 3959840787)) (node (lf 16040730831) (lf 999876090942701580) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 828753601236353050) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914386186389) (lf 102263641784378) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 981890277923356724) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 720650713075810312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7674611237864660615206) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 8191291221909447508030) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 8043699252721969889338) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741858980) (lf 7010483400919983849484) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1140957193) (lf 3473789) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 14630469684) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503584176538181550126) (lf 882786896731209748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805764233) (lf 1032203) (lf 10805764233) (lf 10805764233)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 101166881923120) (lf 123709085556937) (lf 123709085556937)) (node (lf 17181802684) (lf 7674755346455666966554) (lf 17181802684) (lf 17181802684))) (node (node (lf 4228112411) (lf 1026926277485690944) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 123151745466420) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869901) (lf 7674638242969750470664) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 891803991590617126) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p38901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c03d5219876a0fca90bc7b1106148568bc8082a427041c1898816a42301a402284d300f90fde0f980e301ea1e041fb9187882a0d3a40bc0692362230c40b829b002a001c8c351b180d21ed43f191b0a34b469415051938f020fda42cc8d710b11e5e00d80dd23261e5a410c8c3104121c64728870a41f099c184488190ba2202906c429069d1ee63dc80dca4170174179920984ce0a2a3e2c7c501b9481e08b8346a33709948cd520580d203fc052807d24071ec43de52018262059215cc3b5057147fe2fe85950c16178a8fec60b1a6d237603a88dca3f7084c8fcc329081d47ae07a91eaa3ef024415c51f587ce10628f9c4830cf947c6484884b91f6212a3edc7db11e61f440a951ef80d2041c0fb822f02ca47b68d48800a3d7038c1a751e982420d3a8f3c89f10ba1f02254c0770ab6114c25451e5864e0d3a8e0c095022e0be48e051e384a619628f0c3270559477e3bb88e911f623e28eec4890d05237619388dc8b23164432051db921222c647d88b091d723b447547cb8f96037288fc73f06ae0dba40dc81b223e0d028abc4191093455c42447878e9618443c351d986ae0db28ebc213082547561ad83ef077145de08a9176920b241c4829166a3a7157c07d51d18ad618aa3d1c1130f45451e39f8357228d207615d80dd232620728e7c8f3103547364728812a39720043d8c8e50f61471603691c4a39301ac06e91a702d9451e1b691470771471e4838848a38b010403d47bb91ea1eea862c72b0eee431447051c38f561e1a8e0c05d017546de048806d04ba46dc15d8811237f23d440e51a5a34a204a8d1c06d236d203e0fa81c501ba029c3dcc7c311e61ee23d1c09500a602ea3d0c88101ba1e8c3e64795901e205c3ca87a10f5a21fc8d151bd8f8e03723cdc0dd0f861f1c3ca879b0f5a21ec8d1d1a300fd46ee06e849b0f8e46e6472887aa36f097414e51b5889e170c25051b382621e7a8d8c07b000a05928d7c09b235b156407d51aba34e03723cfc79f01b946a647287dea34f1f7c8d2c8e50f8d1e7e3cf87c890671e8441951a38012126a8bbc09503c645da8d0c8f30fb5467e0358043020e467603d917981ba45e43d6519b866601d41c082ac8fdb235c3f647e189ba12423cfc79f0fc205928c1d183101d46660fe8164a32f23cc40747e991ea1fa243bc8f310ed465606e87e9232723d43e25191885a103a8c7c7fd0461463640788f30ff9462e06e91790ff906ee04b81baa3131f8446b8814a30f059403d91858fb6460e47987aca3031ffc8bfc8f50fa545f63d08816852b205c06e87a10f950a361468023052906fe04b81bea2f7097414d41bf827e06fa417c34101ba20bc8bcc8f30f8545de02d80baa2eb01d419988dd84ca0ab23d3c7a711b945ce03b8453095945c601280390515437602c90dca2df1e143d5c9050f5623de47b8776a2db120c2d54847812e06fa206c5670c5d102e20680f508151ea63d48846a28f451c424516b84de09c439c436b84f20daa8b4c14b031d459e3a18838906f23ec41b51658b3e458e23e85aaa2c3218c20c515f824609528aec59f0b59453e3bb8643229e23e28adc7570f1a0ea43b25159a20a00ea8abc7ab10bd45563a68786a2a7217c420c9071081454607c862ca29f23ec464514d8486452e0ae81ea90731dac3c347a59072106c3d28862a29324148a3c907106945161b791078eee441c41c475f8e761d7a471c8e30e5522be45789070fe1450e45b88cf10a1450648388aea27f093432c513d8f4a21141bc48a1920e228289dc7f5227323b441c5137865e0b4289ac6eb091214da899c72d22631e2c3b1459d8b3a11ac00d886d11e61e4a897c6e70a0614da896c63f0b2323ac47688ca8b0f161c0738590a2571d341f48376a25309a413383d0a24f159c87e50e188b64382892c6ab0d6a3432890d1211c5a12fc71251238f161da2890c4d50986388a88fc8f3105d44761eb83d0a237038c0738626a233159c88bc2190c4d21564798854a22b0f6c3bf511380ee12a2888c009000a00042a284bd0b7a12640b3910f90fa443646b87e0a21703b4079803aa2131ddc468910791da23f2882c26904d61ce2881c0770ac212a2880c0770ec61d5425850ff8ad603ea76bcf0d1dae16f478250fd841e189a87dc78d0ed143e63aa8766a1ef183432148bb91e622ea87ac0e101de0952879c64b21e315742c750ef869e43b607a8254a1d701c408e8088a1d30484873c437069d43962bb887711e6225a871c32b0e09438604d85610a11193e327877ea1bf19243bf50d58136115486a46298ab601dc26e84530955189631480f70c4943462ad90d0a1bb01c408f84e30111436e107864b21b3157431550d780e2156c27084aaa1ab148c2ac8508a1a7156c27084a8a1a313842c750cf8eee106447c88fb10c1433637790cb87be1dfa864c3dd0efd431e2f08777115e431648388f6a18709b416842e585ca43063bb882911be23fa85fc6ef0efd42f634d90a6a17717f42f150b98afa161407d50b791ce42d64838904a1671e2c858c3ab0ec942be0a381b8a15b1cec3a3875ea15716842d1803aa1531dbc1ad83e5076d429e136832d056942962fe876d0c1616542f050a38db6180c28d4cb1996217342e78c9e996332742e88cb0996b32d466285cb1949428619e86dd05c9427e2b885751a05) (ReplayFast.packedGroup 6 0x462415152a582ce443400d52a38ab616221d1c11507454a862fc862e86030394071840e85ff0c0417f877ea53f114c889529d86e60eba94dc03909214a6626b808282a323940a8529782ce46843e852958b8605b28c7c883231d4a4e19b8704a523484c118528f8436189a946c45309614a2e1d88408a46748cc15d52898f6201f2943c1c102a54a16225849aa507156c25852818a6602fa93bc6e906090c1e2b480fa86070c1c3be8302a4bb1b6444a5251866e103a922c6e70efd44268848678a427484c400523b8fa601f291bc3b1082a10228d2c0a5234a1ef2918c7b1010548be08c8531017d489e37483089037024416a825b1035487e3de92138faa054a902c77723ab21a420d445988b2115c39c51c380ba0c0429a80bea36f01ec8c29198a36b0cdc20851a58f6201ea405c80b103d467e47088cd0c7d455644888e08747163c93b858a87370e6c39883a28f8f01d43e3481b8622206a3dcc08d0f710a560368294a28f01b48d2480f8ed6470a2cec101101d166e2cd859ca1df024c91847a18a961e823cac06f0f2942ee0fb919e902701b440942b981220ae2851c10b248932d604992508c3f155430f4cb1863e48ea483c54d2369240e04692049203048487748ff996232d247ec07724b923ee0fb922691f307dc90948f58a8a48ba479c08d246d23b618c91b691cb1dbc8a348e38ede475246fc0610515236e3b5915480f701a403d408180d2020203ec06900f9020e03480828bd31db42f445e58eda17922f0c76d0bc119e639e86788343023c0d0429b80da0a6a054c08d01510aee04882ba8347023c0d141a5811e069224ec06f0939126e037849a814b023405244f5812613d224cc06f0931128603784a0893f01bc24f429f80da0a7a151c06d05450a76036829c854301b4150416d80d605b20b3c06b02cd05a6035816882d701ac0b5416580d60592279c09309e513de04984f6814f023405340ab811a02aa46cc57321450dbe39f836e86e31cfc1b8436d8e7e0db215fc091057d13e604984f88f071dac3c143b78ede0eda2f3c76d0bcd178e3b685e291af1db485d43bd8ede0ef21ddc76f07750ee63b783b88f0b1dac3c247898ed61e2215ec0910579234647688e2826b23b409a48a591da2292422c8ed1089233e47688d0912b23ec44a488d91f62232412c8fb10491fce47d87f28f3323943cc48a991ca22a2405c8e510151f5647287d4910723cc90f479391e61e4a435c8f3110521a6435886890a721ac429483f90d620fa416c86b10591fee43587fa919b233c46648b7919e22da448c8cf11211fe646787f88aaf237c2ab488f91be223a469c8df11a51cae483872a90bb217446d48c590ba2312456c85d1159227e42e889e90eb217443a48c39186236246ac8c311a9230646b88c09157235c455480391ae200a437c8f510dd202647a88088eef240c3bb48e192021dda44ac8f90eed1f3e47f87768f3b23f43bb472b91c21caa2abc8950aad04d63e7813480371e7400d47998f32006a3c9c7930035493e036924ea33304c40359198a4f707d493d51e180ea47828ecc73f23b147fe3b691fe8f0f1dac3c3527f8eaa1d8a89bc099226d434e03b90d2a1a3047c86850f3824643ca284c09b0a11030e04a80c2817f025405f50bd80ea42f2156c07505590ad603a82b4856301d415842af80ea0aba159c07505650b4604c82d0a187026486144ab80ee12aa0bbc07302ed02f604a80bc8177025405d40c1812a0302044c071011142be04b90ae8373025c0dc41b7812e06da0dec097037912b603b84ac895f01dc257510388b6440a875c05721d5429e03a90a6a4fb0cdc8e9481b90360aea3e9c7af11ea1f4c0a9527b811e04b40e181a0a4f319b401d482991be20a28e2c109238949de299864ea4eb0c540868417068142fe3c783db217d49ce3778536a40307fc0368375240112c603b84b090af46a442b5219841e18b28bdc3d7079d216e461885a888b0c7c03681ff243211148bd4813863e07fc1da917b07f2111640988e510ad10f6222877b08792ed63088bb49113217444447e791e61f9a938c08d02060b7402480a4a4df0c2c936c117069d49ae1d3834ea4d3025c10a9224a4cf0c9c1a55265841603ea931c0e301ce18ba930c07100ae02223e4c631046903763e480dca4bf060c1d2525d824a156c07d5225824a2a9e2ae80fa8f731ee40544a9f953e0fa455347df86560d3a3ebc8d70fad1f1e03480dd00d21f1c47287df244a059292dc417045d496604891c8a4af21dc3d647a180d2024c3d0922ca4ab1fa443c52538a16162a8f6d1ed0469494622784f8a34b469406e524f863245ea926c1250f85492e43c888591ea22123e1c099064a03ea03fc06901ba1f0c47987ad00fe001c14a461f8f02187a924c0692491469e06e91a702cd21ee06e87c30f8e23cc47287ad10f6492603e80090931491e03a832701f549162668576a47707fc047923aa487039c07c834aa4831574317523f86ea205a91ec56b0c5d48ee098923986ea472291bc03f015148d6073834ea4671ec440f52318212152c910522d8a8601a4227922ca45f01a4916c4c1093548ae06e87c70f6201fa3e6c7cd01b948a6169834aa44f01a40b3522586e60ab2911c7b111354886263879b80d21e6a90fc7c301b90a5614a829ca43b0f9c585521b80d2)) (q (ReplayFast.packedGroup 6 0x23c43af5479812a026418483030dda516a469c8d3107551de1aa836ea8eb025404b815d03dd51ce77281c51c794efe9df87769d4f0b6416a8ea6a20f441c8ec5471a5aa1b427ddc0ed01d2026c04b862d0bed3a2e74582d71f7551be0ae81e8a8db2944a35c09b012e4c2aa34c60911b5519e18480eb01be0d3a9a2c54b2689516e00f803105213ba63e787a70e313b763b788949cff3b74a2d8ee9038e39faa32d13d12153b7676e8f52a8c7163c29d546186ae4512901c03f00fa480c479545f848a1102a2ec1c9038639ca76ecedd039239b2a2dc1c3038a391a743c1c71d0d5166196826d055d515e9089455a30a0592a29c3272899514602f80be85c71cfc41b889505c60dc2139c27304ea1ce2a27c09106221f2aa26c265055d512e9d983df01795126316944781c61632a22c54b089e1284925d24b09f1510e092858ca883048421b8346a87f153c227868f094150f6347849ea87704c48d35439812615344415437863e081c8de5435820604346cf54338c6e18f4717428384b20a0a7d4c10902163efa7d3cfa9213218e47d34fa98c6a18f47d45431822e0bc405f542f84260f1c0db542d8e921e12a15c1212853083407d54278242509610780faa84715a42575421864a0d2aa0fc32505da507613382d0920b2414473541b867a433a996d32d093150668ed85e2a82f1b543738508a82b048c08a8e4e9e833d043458f20a8271514260932d093d504601f940f8a1e029aa06c5df09e5502e18883131d1d502646688e0a5d303fc01f92e10c9616240e092e8a80f013c0a9540581320cbc07d54038dce1b3a91dc4d12475500609581311c714ffe0a28846a34f01ac8d353fd80ca00ea9fdc25b05b247da9fcc6690eb21ce29fbc34507b61bbc0588308a7eb0c4412d82d505754fce2a9868909354fc6108813f02ed46ae0fb91ab02d5102610983c7065e10229f7c3c7226d4d4e30380a30a424d4c0e953ed87c64fae15b83ca86a3045c05f434986a203941a453e9a272218a9f3c3fb06c20f2a9f2c0b903e14f8e58393e18d6a2c0a9efc6f31fe54f7632093db919a243a9ecc78d0efd4f5e09c81b6a7ab1fcc46453d388fa16ca9e8c6d911ed4f3e37293cd89064bba9e5c7330cf94f260ae915ca78f0cbc20853c58b3e16aa9e1c56b0e094f0608c858ca77f1fec0e953bd8dda1dfa9ddc6e50efd4ee61ef93b78dd21dfa9dac73f0f9d4ece08c80bea7630d5441f836ca75f087c32a53ad8bfa19022f4c6150bd14eae2cf85b0a7530f9c1dd53a7811a02449ba53a58db61e729d1c4830b654e861aa83e906f14e7e4269139223d4e76164911ca73702c429d53998cc21b329cbc5030be54e56464863ea72706bc2fa53918cca00ea9c7c70b0f054e3630685e4a7171ca41de53898e861d7a9c3c32f081d4e164378898a70715cc36d851ca6ff4dfc1b753818cca198c01d535b8c0a4d6a9bfc7230ebd4df62cf85f2a6f706bc9bcc59f0be908ee125823b01f54dde0ae85aca6eb0cf4173537387ae1dfa9b8c893105a0ba29b7c2c90d9d4db645b85e6a6d71ddc38f875ea6d323dc1ab91c707794d9e1ea877ea6cb0b241e55363911e22d29b0c35707794d76049808d26b9477e8ef875ea6bf4d543fa535d8ae614729adc08f011a4d6611581d0a6af47fc459935591d61d7a8ebc32f078e475a9a9c88f0fed4d46036887f237245f48de801105394d3e04a811501f54d36010828aa59308bc96480a4a697017c05e534980c20a429a3c1fd268d4b8609192e0a68f08040ff8f38a68b113c263932ea687159c10493250bda092c3135341841e048c553533f80d6170c483910f02d94cf60e480a4a6770c5420b83f2a673011408484d300f94cde33386cca66b0c5420b87cb10b60fca999c1030a22012c0545331808a12ec997c49b265b495c03e532b80a602f2994c211027e06da993c6ef0a794c962f690aea647039c3339292a64302949648230a63f080c1ba8164a63b04e410481d7036d4b0e37292c2a63706dc0dd81470be54c661a5931781f2162a98ac125069549e63379278a627177431353118aba18b2987c037027604f425886918d221a5c39c530d8bba18ba985c59f0bf1117e22f845d0e714c26263868d01024c1e8c1829ca4030dd4900918905354c168c4816488774c1421ac43b086a1dfa982c1e50c9e0d3c1a880f901721632940c55b09551096212842f0efd0bf617e9280885b0ca4090842d068d4c0e318858ea603096490d918305354bfe092834ea5fb151c44152fb80e6085c07d52f988520d1a97bc4330efd4bd603e92f3a406029a978c6e70da54bbe330867ca5bb103c20883d925b94bb62fe879ca5d70cac1a3526580e64992974c50b014d4b9e092858aa5cb197433c52e3863a46f2970c64b04a90e8e2a4888285f70bec1d152df88224b761b083d0a5b70ca41a743ff87fe03ea96cc3290436489296bc21b21fd202e12d82bb10160a1296ac70525a7199c36952d18c7a15da967c44b09314b36374830aa59704dc0bb527d842e01cc93e52c98f761ffa963c56b25254b162b384b0a1ff0cdc87f52c38cc21b4a960c6670d494afe26b863d0106472c11852bd88a64aee2b39112a5730d5c1db52b78a2a029a95ac37308114ace01f807aa563071c0a952af8ab6444a956c36d106e218420c52ab8c7a08c2954c167254f) (q (ReplayFast.packedGroup 6 0xbbc142901b0d5e237e18c91a285ef0bdc46f4d9f89b616724a2c0f301c251ea48cc64900ee53ec82d464981e201dc3c78919128a367c32494fe9b3f01dca75903109ae40ca4a2c78f01e2130426289450c9253ac81b4945a9fa426a48cc4c700ee01d44a28919200219247fe4945a0b2416c26b864920ad24664a2878b0f1e01dc26d8919253a23e24c5c203247d251603b80731e7a3cfc26b86491e752466848864d1f45167603b80710b3a4482417c1870cb11efe03b80711c0e382c25e8e088b3b1ae4a80807300e2192c0ca84b301e603842c595010b3a03cc07785ab0b3e18ba2cecdaf0b3a00ac24493488b3b54646d786b92a02142c29185310a5e1efc07880e10b3a0d3c03b8071105d1676a8c8daf0d72540428585230a6214bc3df90df0c9652bc1eb859d0786262c4a2459d80ea01c4033815d1232130c6f98ddf1c5636ac6f48dd30626024c2a5859c923301dc0388ddb1b4e373c0e289208f7f192c324936712321efc015911511bd246603b807121be10cc417cdfd098638023dfc41506721efc1ed830c8f7f3684038943501e201dc039806700560b4448c882f1b3e1efc6f28dbf1bae379c0fb8de10a96462a3dfc04901521efc41983409bc307dc11a4d9f80ea01c418983111bd520be038943500ee01d403980671b4e367c6d48d9d281607dc2a5882e9b4303c4038802b05a60b446f08da105aa368aa57cdaf0a5e1ae4a808523295e437a4c5c0711316378403b807300e236ac6d385bd1b39378616b82dd1bc1262e4f8833d131552be07794af01e616a4950550180ee01c471984c31c4d53ee0c38654a8f714bc2c54a5b835e0d841e64a57a8f6447a35cc6b9096603cc0778a57098218b4a7d4a5781e603bc038952f0c5a38ca35cc6b901e603bc03b952f212254042d546b9aa32253452d950509121ae452b552faa322534a978a5aaa6723a4a98c83728ed5416a82952f8b9e28daa82c4b301e603842c4807700e23c147124ffd80ee01d47ff95051ff93c1626c84db211936be03b80711b5e36d47828f0189b23c02782c07100ee36bc78280731b76192c0c74dbb896653926d7c4c71b5d09868ae862e84bf098412f872a9b6f36e425e8db69b5f01c46dd80731b5a5464a978daf1b7212f42de8db70c9628daa97c07100e654b610f818eaa4721f48dc910d237a003c0b355198c622534a8c952300e203cc07084b30aea163c716552b8cbe19fa2cec0490b3954a649f822b1405549e047859caa4b0c7c91f55238aea12cc07980e100ee131c26d858f21191a9e41b83708d471a9c39686a2aa4312ec8284f558392487a740d5211eaa071c74055218392070c737551fa3420592a8ec7430f05546e28186cca3570dd418f91aaaa3317442e58a3eaa2f1bbc05c853eaa2b0f642075513889e13caa1dc1fd28755446474950f906e0db290fd21f014d5436a838e06a65f0064003932ea9db0f64a76550b88da21bc3d755098bfa203aa83c4c1099a41324afc07700e238cc2609090929b4254a83894d00ee01c47199091098215b403b807112be25a2a83c94d0ada01dc038896912c2172c4afc95909ce11f42b9895ea55b0d54956533188964cc2a82c07700ea01c425e84d71bdd54062cf8626a9f3112c2354f2387c60e924a6d09529f20eb47918075201201cc7a494f901e203bc1d5894d06ea104484054fda5fe40ea791c96129fa01cca808f4729f601cc03b8f3f00ea3c8c07980e10d1a25cc3aa86a50b1a1ccc8b155038f5e21bc2355501a9f20eb403a807712c216f480094f901e203bc1d5894d06ea104483b54ffa5fe40d2a7ec07700e601c47198dcd0b7a389aa7cd09529f153ee039807701e603842c7909b1e8e423c26285bd141553e6834807720b601cc79985bd12c1425607980ef0c59402e84a90010d12402a84ac68d0d164252a7bc07700ea1d5496054f58de61e0aa79c3e911b653c620c94ef90d224429f2c3df27c953b60d781eaa9d703c4070834ea9d301dc03a94e78cbe1a92a72c0f301c2163a924c7b310fa130492454e38d921b2c34f533b83f24ceaa70c31305291e563ca829ca9bf1ccc39b8276a9bb0f5c1e654db889612dc24c54d986420a72944c5772512226aa6bc025005a00cc01c94d5a15616baa69c5690955534638094cf8cce1a7aa66c52b2997115428454c9862e040c8de45ed8bda211aa63d16b055953161ec877ea987177c0d254c183fa04c40b654bf88c61ce2a5ec0e101be1154031803aa97717bc87054b986320a8aa5bc14302ed52d6101816ca967044c04454b1891e018434154af83be4f5a9f3c3d527cd52b603a82af006203ea457c8af03a144563c79114a50713a494184eca9570834a0254a98efa529e0f681eb00b602faa52c5030a79528e32f867ca943198416186cea93f1b8c051949d8f9e223c290549b8c06455446c448787be1bbc05c830888eb11d4243803aa9330fa420d549780be030a969c09b01324b4a883c73f220d52566f68fe709763fa2a49c09b01321ad49618970a9231bb48f9c65f23e5523e3ce913906d952363c68764a917120c2745307a60e01f2a44c8a10b8d51fe07680eb01360264396875528fd521e04d80970bed1e5e2278796a90b03b406f858ea90700c415654818afe1962a3fc7050da93b9e37887849db73b9c76d81c51c8951f61b7947b907e) (ReplayFast.packedGroup 6 0x3be602f80ba9ceb11ac9c285769c6b0d548624dcb8b1a139a327c68f29b10986130864f098e01cc03884c31b9538ae43584f49bfb07246fe4e218f5a01ea700c1d9017937ce3c190b70ebd37be12c94e09bd750243234de78bde06e26e9c1f7021a469a6d3d1f71042513a4afc373081125160e481012591246e0e481c31ce90bbe8ae862684c3379c13084c30c9d0986177814b00e601c40c78da70c9e0bbc0388dd31c5a12d42a28e1f1c42246c4af8261025601c403381650f3e1f740468093000645fc6d58e2b0a5625124afc07101e204446f7426180e2374c71682ef029603cc077820504c2257a48dc0710c9e374c7168da705de04ac2a2891b00ea37cc077837306ea38548da8deb1c6a38026f5cdeb1b4d38d6038870f1c69388603a80711be603c41898defa1d2380248dc07500e237cc03384370856380470a831302220dd4101879f074e246a6e9c64f05de12cc07980e10b1e04ac07780e100e200a400e86310c9638cc10285510b86247c3f28247118a24d430d85dd0372374c0e385df1b5638ac29380bc9bcf131c3274dd78a46162a6d3c07105de052c4c5c0730325247e10287b98b86059a327c2ef00e6193c038814b0325193e6eb8da700ee37ac48f8def1bae0bbc6d3864f0f712516070801d250e02f2327c077096603cc070801d1bce3c144a285892896193a3dcc7b9029612cc03b8f051df23bfc26d810901e603bc070807700ea019c7ff898b21160c4c8e2842b0f5a1ebc3dd92e91c42424277fd15d21a93be626d8ec29c430814a1c47b980ee01cc3dc4dfd85ba02926f7cdef05dd37de19e84209bdf052c2d9498b821201dc03a80731e7a3ffc83a83131315251625980771e0a25142ce4deb886e53aa6f4c2032a49379e78285310b3907960f2877e9bcb04ac0a94dd79bd20bba6d3c07700e20bbc7038dd71b4d371e0e48101014d369e038807700e6052c077802922ba379c6d38dc71b9e06e40ec818e9b8f01c403b80731b8e052c8ae8de71b4e04ac07980e1003a07f40b387dd0fd2379405e80bb0dde37a449a8a330b66066ca6689df1c420f5ca61877f1c4e193487e4de980e201cc8b44de580e201dc0398dc7025607f40b387dd22fe1fa46f38da7029603cc0e081530346013c0268e1b1bca533471085df1c4e063c07091c301e603bc0f2877f0c9a189a6f3c07100ee01cc6e3812b1bce373c0fe92971bc1379e023807100ee01cc6e3812b00ea37bc07880ef005206e442381c102a61f443ea91a10f7a4c7c0b38e11019207dc1e380a51bb637dc16982d7288237f26ebc2ef00e201dc0398dc71c4a16ec6eb8e269bc3011c9584ddf8faa1faa6ebc14b01e603bc1304dc388ce4eaa6dfc72f0b5936ee02381011ea936e633e8db78e6616c26dac37511f136ce16e80a89b5b186c46287e4946f21e4417c88509e910e621c92f68f7f096414d46af8de60fa4a164649907e0dc2211c7450ebd0bbe17784230f7e20bc32486af00ee01c430480731c4638946e386350b76367c51b46498c9201dc7824d9f830e194a324c073098a13046cf8f4488471924263864900ee01d421184db1ffd108e324807700e6108c3dcc4db1e79108e211864900ee1ee448fc4db20651ee6189864902120bbc102891f1b76182440b923f06e61ee403b8f0320ea53ec07880ef0f1e10426d0c1090626220c8d387ad000a01ea48fc64900ee0bbc039891f20b2367c798491f80ee0bbc03984c51e5a1ee62dd89608c93108c17784b301e6038403b807500e601c43248df91c0e37b46e18e0b0aa216dc25b8313040a38146dd858b0a6236940ca850b123e019c12989f1067a0cfc3dc8005234d19266dd82ef00ee01c43248e2500e6367c6e5464985de18246d08dad096636cc4a286490b6e2582324c07700e601c46e3877f0b761e2c3244db380ee01c46d7c4c3099e386a6d6c77b29f53686177807700e601c46da8dad1b3f170c4b04423896603cc07880e100ee01c4211882f1b3e36d46dc84b71b664bfc4a28da10b1d367e211882f096603c40708d9f0976131477f94e525fe25146d0d1150695367e41780f100ee01cc0388ef9031e10dc97f482f80ee20bc78084c509823c22417c07700e236dc6da442385de108c41787bf086653aa417c77b0efa182425980f301e203842c78655086a4bfa211c4b301e6038403b807300e2108c3df8d9f1c0e382c25b8e05105e163a6cfc7bf096603cc070807700e601c42c78d9f20b21344417904c9b3f1efc259807300e212ec2629053105f251432781948f7f01dc3df882f098a24662609062905f416435cc4d720ad1abe03b8071098e4482211c2ef084610e4a7546498d7628fa2cec4d309b64212211c609030e1954a7584b329ca10a4211859d098601cc0388ddf1c5a372c31c85c3146d16762a8807500e6019c26084c51f56400c7a2907d020e170c48f91aa884712cca7280771e0a182403b807300e2376c71294331b8e16ec51b42f784ba0a52177c59d098e36bc35c859d0c9201dc17782f709ae20bc82b42f780ee20bc82c42ef9b5e1ae42ce89190c9212cc077807700ea01cc3258d9f20b23cf47ff8fa3020e07dc2699085128a1dfc1779033062623e491f837320ea108c8da870d21250bbe03b802b08660bdc7e9804300ee01d47ff80f101c201ec3d687af232e20241a6825905a6)))) (q (q (ReplayFast.packedGroup 6 0x4941a353b1a7621ddaad7c3d506c20fec1e655ad8e5e17d2ad5d0c105d156a605188e11122147aad3c05d017956861aa95a0ab4b08ac902555b86720c129acc3e92ab510763fd886904560f5c88e83cb03320f8c9ac841d013a0ce418455a3823202f2ad0c27906d9567e2d381b50be9567639f91dea3ab475448852df83724b7aacdc361080e0f2aaccd11d2b2f0f2c10981b8ab2b1fcc430551186aa5442ac9c5590b1d564688f836f06aa3082ac7c22b1f5d1a9e353875eab1b18542f0558b8e9618544075589a7b618faac3c0f7082156163088d10a6ab1d0c9aa558387b64f62609c73b0e7a304aac0c261142d55fe1308a10aafb1cec39f89b0a93f1d14a4f557b865e55e6109840ea72b22c49ca5577823e0222abac58101f555ce1f18838aae31e2c3bf556f86721082ab6c72906d955ae3a683e90f0955a611b80faa8c31dbc39f9460aacf115433e427584ea099c33f5565a2921e12ab1c47f294555861cf955f842204fc0dc555d8246163aaadc7a528ed556632f9554aaaf08ac0ea54f58e9253d2aaac7550d3d554e89c83708d4f1a9c47455518c2a3462aa7d141118d55361b891391165552e0128290aa934a3c0ca5547868a0c32482c9050ebd55161f38c92aa8711fc341554180ca14faa9fc4810a7d54cea9990acaa7b1234a9dc2890d0554e689c836ea85b1bcca165537841203eaa9ac3a7073523961f388e4aa5f1b643bb5519864a0d3aa80d13b06e153fe11581cea7ab08ac32393d5039d53961048254a6d31dbc9b454e18ed61d0c8ef549f8b9a477a6f5c22b1bd54a260859288a643181ca4f52bf82024c82924c10b257d37f60868dfc9d4f042c9244e8b9d4e3a2aa64c08d299150de0369436a987041c11854498aba51229a9c6e326a5504e0859412a67f081499f5201863e4802987c569261d1e8608587a0a1ff025487f4f038dd23c0a6f0c12d1bc136ce0248db28b3b131c2ce54b98402530aa59c2470ca90a0e0218282a87b154ca1e52b7820a4adaa15c32928554cf6023933c8bd316542f4538d8bfa4e329aec6db26b90ae618d82b8a943152c65a461f840e187a483c06f120d240e01f8902a1ef17f487b532f84de4cba80dc54320353d5610a8f54a91b08546f34dc7808e371aa25c6e9294151061d6948ca4cf047493353a787d2236a9ccc21b23694dc608c944aa5c3083c97042fd82320bf2479c0ff11e54c9637293988bdb08542f650c380a652ca7d5c215264935ee19690c29ad717f43018a209ad31a3c3ca4d57835e17da533c5f50e6e0f424fec08f01224d82449c56b066203ea2f2c5730c7d0306a7289491f561db44fe894929ca3eac6b4876f0ed61ba42f294410a161df43bc8093011a02442f78d6b1af6355c53380c11126045408b83c7088527f637286e90dae0234048898f149609fc9b889fc9f57252439f86d722aa299e4a494e513fb024c04686d7288214742b6851f08ce4d74a5c86e90ef2023c04886590b6616ac10791770b3e3eac73886c31ccd1796304873f0dae023c049808d13fa53843748a670eee23dc3fd882d22824e9c2f28923131e53f60e994fb82964572533c6d72882538437486e5011e024c046876b1ad2085499294fd0a3e119c533882b0ff2250c0e9814b0b61538637489fd0c12510439f86d7011e024c04694fb274e53843e788f7111e450428f85e508ce4f144c754e18dca1b5c3b6876f1ad2263c0d794e0a9f7182439f86d7011e024c411882d105245043bb94fb0bca1dac6b48a551ad706bc4f64d69811e024c0488d6b0d8635a24fec73f0dae1ba437289fd1052281ca75c76b0f9d5396a7289489127224c447882d29d55396a2087790dae024c04694ff29ca54024fec08d0122261ca6c89fca9fb224c447882d29f954163b5876d14a9540628e856d0ca153fea5c86d728824d74a72c88f112620b4a7254fd8e7e1f3c533c76b14cd53ae37494eaa9f71cfc3b787cea9d71cfc36b87cf0ede1b94a7054e58e7e1b5c3e7876b0dd21b94533c08d01222654a6c8a66a9c3023404889e7130a536613f82e8a973510436b8093011a024437486e51322296413f82e9104e208c41591392282224428f8467297216c40a58370a973023c04985930b3e179c52354af84ca0ab2a20c6e5288151ee86082e6a88351043738a28a88351ec3749440a8f71b5c048808d04fe0ba44139139105a1cfc1b687250eed51063738988a8730d841ce54358ef216ac3978764a8671d2c3c154178b56502e3978762a8130c9c159538590f6000c009932ca65f0df4158532b84ca0ac297bd32f053d4ba633086e50cfd4b26a0b86cea56304243ca529d8e6e0e8294bc44b09394a3e9658196a50f0b5493a4795a65e1e527acc56b251d3a1e12e94b89237246c7438f58a38b04940908652a3471adc8d151c38eb2197c34f51218d622d2a782cf05224146ae08e834e9e0b131c78251a59692468e35d8b7a9ffb00fc7fe45ed828e17b287fc071022643fa8c5c259063e0a6a874c11326550a3e133828ea11708549eb50538e721164819c66b0075406e226850d09e5400e209841107aa0f427fec0ff23493f4e0a385f1108d3eae0eb90ae9f470144265867708d93d562b185ef0c553d16373866d0a021b3279eca71150609fc53943998d461a7c1cc81769e13085c2084f0385920c12780c327055d) (q (ReplayFast.packedGroup 6 0x5b06855803b02b216b2b5fc1f103de08dc42356bd817214eab5dc73707394da639f9368983b0f9c1f48c1cad73091c329538580de4e12b5bc3e907ce3092b5ac84512155a3e09d813d0e7155a63a1968e8487090cab456b3841a103ab58c35706aa307a4f2c9e50c22277a8a4d1492ad55abe1f3942cad5b01cc077840f0735559e05781ecaa73169c2fa54e982b207aa533c6230ca50ffe1ef86610dd20b2436783ff29d206bc53383cf066e086c96e54e98cc21ba416486cf0da61594a7495670a1153a61ff86610dd20b24369809b0d9e0f7c05c953d090e1404185832b050e0d3c0708121007606ac0f65095a39e1ff2217c79126e50ffe33086e905921b3c369809b2c2e42541ff82c90cc21ba436986cf0aca5aa42178731013654f424385012c6a53a487143ff8592198437486d30d9e1594b54842f0e6e0f7c04d8509005a11541fe83cf035203ec1a1953906110ff61fe83fea12b5aa41ef81af14ce0f3c84a92d6ad5706a41e756178dd24452217c09b07be44741e581a9035e0ff407d802d0a12585c2178486ad530f7c057834506115a9e2b384eaad4b4fc40c756a3835e17e2b50c2dd1ff95a7e39785aaad3b4094831870f20d55a6e2d0969988ee16aa8a5c3d922955a5e07280e308213c8e3a58f22ad2b18249d3569386521042b48c3e9083155b641f956caca7594c47b568f8e961d34625568da9de1e12b45c755226150663a586150b2a50643c156898f165202b43c74b22dd5a161f487ab2859160e2c1857b01f55a0e1aa9680a93f1ceca4f53eda7da1062b40d6810b59523e39e948ead03052c8a2567f8e661684b0d50338cd240cab10c3e32c42178a791c8a1216a165430a85c71072058c79154898e52178a33cc6e10cf124163a18904a6ab1e1c9aa890a919f522447346798e7a09fc3ce88cf22720dc41b6814b0e4e19e42d8567d88ce16ca9abc5cd26ad59ee4128860acf3479c2bb4da78622369ab3bd653106959d613f8b00ace71d2c2ca8615283220e2b38cb530bfe2d9ab37c0b503e159b613f8af2a7bb4f7441c566ba88259a63979376accf1c8446b555390c237da33cc4670cf12ed63068bb4a2934524ad942e984fe554c174547b867a51eab32d3e906dd598e23e9604aaeb15e4aba430780ee0c1aa47c27f291d59860d7930aacbf117c258565d866a531ab2dc75f216e1e129abc74526ad596607b85889dcf42d477354e18e765382b2bc33d16694e562fe93950bc159568bf88789dd30cf47745653a282178a87dc3ad21f5594630894f491ab017c0f746bd91aa1af2b27c3ab0ecd59360c38764a78f0f449e383cc95d72bacb25c33d166d592644a89090f051e2644a89090f11591e19a82acac8b0d548a256438cbe1a029b5c35506f144b6896875ea3bf07ac0f78115017d1c969b5883f06da1c9439191deac830d543a38376a8c7025404d80df01da518ab1fc097004e58e2b1ed635079558ee2fe963a97cf15cc2ba8be6a29b4534a2881eeac7747fc3059394a797158c3164c0d8b561de49e54c03ac7630343058c02ac7718443068bfcac730f341e780992c6958de04b8099079d3e767ce907f0c7a3e827cec6370c6a3e727cfcf9f20fa18e4840563586ce0da401d5633848607c4089818e8bcb180c2f25631a2fe1f128a2c73f22894dae478936aac5f04642c7562d87961b1c39c562b8ae6180c8cf56298c164e54852562782961c7a8d9c06b236558963c6927eac4718442e695892a39418683090550a223aca221c249088557360ae95ccac4306641e654f1a9e21e12a1cc3fb287150ce30a9432ac3f1854a8e53eb86c24faab0ec2a92c371a9435096198ad2444aab1c6eb2ac5585e37594c4ac2b55ac1f494f0ac27052ca3e5611a20a0a2aa87d50f121156362ca958caaa7554c4134865a14220a44328418ac1f2254b06c8610841582e115960303a914762b980a30a39582601d836720a534ae16e83708e3f34ac38f872528f9581e02d80baac0b05742d9451b91c21fe444881cf0c7a146ab01c73f0fea1fec89c96018eee1c941b754ff8c0a53fa9eac60527a957fe2ca85e0ab0b1834ac255fd87d21e1aafdc27f15d557e6afc85ff0bfa340aafccd290c0633eaafbc15d0b6157d629585b2abe71d643358738abe309fc57855ef8c2a183468d4ad5abde34a43008ad4abdf17f43028ad0abdb02d4af5c48b0a7d54e60ee85b0953354e454c8601180954e62fe8605152d34ae39d953899fb34ac2fe860319f934ae68285ff1a5557a62fe8a7e955f2ab42fe8aaeabcf1cd41e555e58296074aaf1c59f0b56457422a8063092157860a59476aa7356743ce87232a71577e1b0840507955776aee8ac70c062b52aeec6070c0a340aaecd5d90c06181456155db8c0e2a02aecccff0c0e2b4aaebc75920a52fd61159498952b2a545fa860715312a5630186051529575603280610b614ec639f93b0aba70fa486755d186c21d5c39c5439874e50e2ae7c73f11294ab61f492ac95c309fc57055cd848a07c2ae5c6151a2d57263058d1eab8f08ac9ac55c5822a02ea96fc1b925be0f3aae1c73f291d57063088782a7231a1433f848d2721234e4698370ab7f0d84adec759074156ee2f88738aa23544485655b98a7e02740ea55b784a61952adac27f2b670d541b654bf88c252fa324c6490eed56c60cc85f4868f) (ReplayFast.packedGroup 6 0x26ec3ac862d07da2804a7a8a0487db25f43a0875f14d623bc466972d0eb20dcc47390b5120a0fb41f383eb11422594490872f272627a2450c75f11de233447388a111d222c42fe859526ae429431f85c7011e150c8d949bb8e821d7c47390b5137628344da93a7132d28364dd89690e821d7c47788cd2e5a00743978a0c94d723c443488ef119a08b4322811108412836039807126ee43d4494818f06aa584a4ddc01d0e821cbc0398071133e26ec1aa937721ea45a4a3e49d5803a27543a0875f11ce42d44f889c3274e290a4eac7590d6228f24e0c6cf056e4d824dfd04b0d1e4102498c3d9079900b627786cc803b27044988a6b2ea203cc077862d0e5e038403b807500e601c4033802d005200744ea89bf0966458c8048f491c6642449bb8509017a06e484c8ed11f0a024c227854b007e03fc0fe807d0f5a21dc8d0888309360a648cc49bf81e603bc31689690eba1d0403a807300e25604130875f1be6241450688e911ce23bc19183e30bfa16549ab88b111422334bab9347214a171c2e2863f0eb626fc34383750f4237d24eaca4300ee01d480490910d1a28f43ac89c32ebe24124e0d0012ea225a42e6872f0ba2282c8b18a1d126228cc2fe8a430ed6372c51e875913860d546df814b0db64512498d00112d25d4439795ad138217342e893c522ba290c505847d090605743b59759143a28ec498974313852706ad690012ea21d044e0975913aa0d54ba349c1ab5a03cc077862d14d65d444b4975d0e8203bc0398071005209843af890511de23344e081b7048a5d860ae818e93831cbc9c9975f125226fc3029163138218fabafc07500e640241ba8f48aebb5d64ad649e9a9ea27a2badc3e312095d66077807300e200a41d3975707f606dc122815d031956b607980ef0c5a56b2babc07500e654d2498c6050c0624c248ec19b23fd245648a89fd272624726e5c26114161cbc07980e100ee01c48b18dcb04c2282c24186ad147556c61ab83b894d7182452f8a6b0e5e56c2ba3d4fb28f956c6077802922ba5d1c2fa4a6b92d229ac52f860920025d443a0872f272624d430297572e8a0d54a7d947728fa20f431b87f92b62073ababc07500e60feca9a4a6baea225a42e6842311d220dc3088a5f200253eca3b89d50eb21ac453549c18ae62702800d75112d226942e680f301de18b44da86112eae01d403b900100e63cfc482905b06ea0e9c4cb575792d226944da861101e603bc31697510b9a01d480487410d1a26bc3ac8997119e17040398f48919f24141ba88cf08455d5630889b4aea71d0441c878306ea1a3c4e9875914d1297e4b48a5f0c221834519575192d20984ba6894d0eaa285cba78a43147a183451993c509061aac51d574f8c2225f250bca0b0c22285aba6c26114221cbcba5c0f301c201dc03891630b1a13aaba4ca6d0c2228faba3c15d036d5d164e1861113a95d0e36f9682ae830d6c1f28376a6cb0f5c9b2573fa6de0b24af3536f8dd24dbab9ec48327895cee34d96c29bfb011c6fe573981724c9aa9ec6ef2a79477637591dca1ff086c87f4f0387ae3c0a6d9c1031b65529637394a4a9671e2ca59533d82024cf29aec60326b95cde376970899171dac6454c138e7e304a859c757216538d639f8e3487ef0c8c1fb479f80d61e7a99ac1f9266910ee08c843aaa4701aca91573583ee5b92996c4cd008a01f2753cea70982443447d8017000a4cb2695c05722b10b8e69582e18ee20b84171960c9a5722543ce8861227234ac21057338c7e4f6c41c4343868a0d0c07d57318246474ab97c32b284d5996b3296dcae5b08ac3028640ae57183446d5547815e551ab94c6cf1af61aa2b93c3e729e15c9604a809b0a795c8e04b809b0bf15b6e2ce96db1c3d5c8683485c320b15c7e3978731029158fe1ec8097013203a407592dd2c7d5c7608980beae37198c23d867cae335b9c2fc4bd587ce2f52b8bc7350e5a0e7ab8ac7e90f5d5c4e34c8738ae23086c207570f8eb21a92b86c59f0b46211ab85d387041a084c0f657098cca0a1c33f57078412211ab82c365108d5b7eb6f8cd0ae0700ec0d59638ae0318448cf56ff82ba091c32a81e90bda16b2ab2c3e72aca47629d7c609275e106ab7ec089031d5bee1ab96eeadf3122429f56298bfa58a2645c76d0ede322ab7bc47b29ad3f163c08fc4adeb0adc95c500d812e02641e84fb78ef607c2745ce8b201a3a7416e8fb6adcf026cb7356f38c563d54b78c21b07992e361f483e717195bbe1f383b8addb4c442fb5539835a54e2b75c32506561b3ab2cc0e32cb15b36330867f2d9a019433e52b780964adab74c213108d4d3601a934cadcf115401d56e58256059a230c4610a113456af78d150c2234a23d2c7a506d95b8e19982aeadc307640ee8196a7431d349d0543b8b8650eab6fcc9907ca319ab6ec3e708355b6e25c8e24adb31a3c5bf56d78e5e586ab5bc7592d921ce261ad6b7186930661f38c18adab010403e56c5963a2cb41f28b3ea43b5b1490e8b0cada70e84b68c1430e715b3eb64839cad9b198436992090cfd5b261b196c8ad5b01d407896aca45f017c91756cb84320652b64c36500755b1e2ae8588ad8b0fa41f78b1e92b309844ac56c3866a0abab2dc7432cb537ce3a18df29b4301b46d04c3598ee0fbc61a51f187ce20e48f883ba94bf297c529860b1485))) (q (ReplayFast.packedGroup 6 0x68c3f488bc94171b9c9ec4a05991a0fbc62b4a03847a100c21e4a018a0e17ca4f8c3a7048a10f24f4c6011129279603296e693bf149c9e049d5919224249c7863e9377177c7af49a786264ac24cfc74d28ca236a4cdc6e7298925f61048097024646b24b4c209036d006e226805100352596106919092c301a4915494d808204b40e1810703465c5403e493fa65e12c4b2f803907120ac2494c2050b765b92492c55129b524862a285bd29b5245608f807104362a9a467c54b089e126242bc4dd257920f609681f5034520ee268851125e91c9631b81fb29851c5609f948c8d4f010491d443183fa059a213c431084e1dfa28dc2052529098622584b708d5097e08c85590a4e02f40128508839f198436741a18ae6453a079c10900f902ae333936e803b007407980ef0c5a25a403b807500e602ac3b581cf0e761d0c28d938911ce42d40d086110f0e42448048f491dae5d7c18f85c10d1a04ac101816504be4a9a0d0c1cf0156146c00e80f301de18b40d0826100ee01d4039909120123d247868df3120a1a342a9849f0256080c43e910d02cd146e05581cf0e7625a43b58261003a01dc03980710b9a282c8ae8a5f1466063c2fe821f09d211f42418a1d14761b7c8a7856d09d5073e4b480ab039e18444a68976839f00740e78a3e815700740398071031e087c0558a6d039f06844a640ab948625a42e680aa8343457452f40ab884623bc466915d14be4eb4529401d803a25f2033c6db2935007600e8960805b54c4484401d803a297c4a6957d01e603bc31680670156293c07980ef0c5a06842ca89690bfa1d2c4a6876b029605740e789d306aa51dc8a288350dae42d48a0872b0f06429432d86f10059068603b807303423cca0e7c94d01e603bc3168969030e0e9ca9487151f5d068683485bd20b502ae033874b12d2052c077807700ea01cc01485cd212240247a485c1119e02ac0e081b91f0a46643f1917d120a462c35340ab8e9625a42e68075201201cc7a48077212217044678067029603bc014815d03723e140fe813123321f743f48a570341019e3a5894d12d201d44d889a70b9a165480488cf132e019c0ae892480cf269c4b480ef005207040dc8f850336266cad781ce803b25a407980ef0c5a01dc03a80730b3e17d4055894d00ce1d2c00e89b10b9a42448048f490b82233c4cb9377124a5d640e7d0f52b1e267a00ec94d0b3e17cc27785f5278a00744b481cf0e4a2534abe819908ce25a43b5814b0382181441d85cb1422458c2418a2d14c61b7c28d483b929a25a43b5814b2afe41a48b18483030e28b45318faf0dbe54a48a2975906aa274a0e7c74b0b3e17d40cc814b01de01dc03a80730052173484890091e92170446781cf038224840db83b128fa24141ac831f04064c7c42b83f2839f01d42cf85f501de01cc0149377036e24a41b0975b0749019e4a6859f12d2007451f883d0e86167c4d285f503321dac0a5807500e618140e789f1045653fc9ac80670fe2270c1a990b52ae60e920e7d75913865a0c1308a0b22c61b6c50e40ab8b3e03cc077862d0bea06644b4814b003a18444d281cf0156070441d8a3f0e8624844f8891528f924869af94fe907725a4308807300e2510449090f513860eac0ca40ab8b3e18442f984ef278a119c055835704c20dbc50b883b22c6223c46c8a1c924318442cf89f126b208ac41ed3771269073e4b486110b3e03cc077862d0bea06640a586330c6e20f44f8975913864ddc49a94772276073a48ac9690c2201d41aa8357138650e44f2483d8c6e18cc308859f0bea06649e2826100ce285c1ab9163090602ac50e8a3b29fe1b7cb014067acca0dbc055883d0ff253fa00ec969003a253439782612e96285a00ec067003a25a4ba685cd13e20074b3490f512d2019cba685cd00e601c44d28935031e08ac6e58a4302964d6451e875913851c5651f896901e603bc03b80732e9218b478c85bd1f490fb6a7796dc80cf0074033871501e603bc316894d14da25a41f6872f00ee01d4039909120123d24ba9890f119a5cb4392d377127d1c5600e806707da25a407880ef00ee01d438a8a3f0eae1d542089745147a290c1f490750d1a3fe238ad74f12d1183e82c868d1fdd0fb64b48a030c1e2532033c01d00ce0fb44b4860f93e21844502406787da297c4b483ed12421cbc30485f50332019c11589690c121d043af88e910965d3c397860f2b6202aa033c72f07da18242fa896912421d043af88e90fe6212c48a801d00ce1c52307c72f14860f9c055c9352726277a033c9690e82019c307896080cf25a43af88f110d2108419f8df70c06181420d8315040e23a441b826100ee01d4039806701ba1f343e287cb221a216444087bb22fa02ac392911f28fa1a9c1aa835907f2462c30886b1296a127c790472580ce081c44187ad0f9645f406e910d0fae01d403980710e4a0014003804d008256cc3cf829b1b811c96103807700ea01cc038807d0e4a36f46ed8dd906ea04ac94a472592d2181407780e100e601c412a81d91bca367238ac74112d21d7c47888690836108418a82070e5e182447487f31096245447788cd04c21cec03880670c8e151c08888830f5a1c54392959d0e3e013403e8d42922b4d6c48a492187da25a4baa89a49143180c44a43ed92d200743a080f301de1d7c47390b513aa) (q (ReplayFast.packedGroup 6 0x5e160c18d9b2f0713147285781830238ec0fa93f11c715dfe0c18e44adbf009c385870d1c9e390c19488fcaa8b1a3c225855309413e4e9cf95b09db70efc1ef91369cfb0f7c05781f0999716b49bb93d6992f325c70f84c1210d325e25a84bb1c59325631e86351f1d31c631c8f92986739f476d4c23aa8a332a5d3cc33192e0f946324b9f98c633341f28c9497332e5c61883ef18e52e5e1f483e718412e3e61983e907ce308a5c6cb8d171e2e641f78ba6971b2e345cb83e5173d30d661a96de985f30bc1f78c70aedf041c1174fbb87ae3eea783d76f1e0e1444727576f8a2a14347265769876a0afab07c5692e761a6c01c84b0ab4b07dc2de816aa92704ac3cf5485a37e0ae2901c0ff240551be190807ea68f15a425851358aaa42ea87bd1a72a46431600b84989f77447410983ca9dc708fc3294c1f87ce0fa460f4cb787de5cca315c62b1f7603ea642c145036d30661f48c18989b321462683e5196d2b8657b8ae1167117162ca85c494cb1cfc9904a5d8ed61dbc63e4a4180b20222513d3db21ed288e39d90ce804f524c01346738ce64312509c6eb1425246e48d8ee294271224b9249938e8645ba4bdc97b144e17f4511497b8bfe180c52449418e76583a149d347274d009e4bd976928d6294452e977f2ed225ec0138293145e2974a358a510bfa1db407680e9012a025c31595a50ae63b3c7c08d95229e087c0e2946f12810a4e07680df0b19009e4bd946b01da03a43138a130ada25ecbb48a5d28d629442fe876d004e026c04a801f0062025ca4284dd2cc65c94993976f1482250436b860b0526264c609914f1d1a07147ae4a13aed2026c04a8539226a11f453286b714255dfe3058a40aed3009c076803309625da493f577d8ef649fa4bdc02701da00cc4bd968b09615dee1ea900ca8db17fca3657798dd24b4abbbd1430bcd599639887350d3d569636c975714c9506e36e941aa8e71814ad24ee586ae599276cd4731db139ee73d8f4d038e3b92bbac77b0ec551fe04a801f013200c4181947f05211e5e2a58796a22b1bb488a576f8dd6518c23f97249dbf026404b836122393a067408edea8ff025404c86ed28fd37ae3028dea804f5dd4013547f87ae0c22013c02712f54a9e71e86771c91009e07680eb01d2009c06f92a728fe03b4075809b01324b04bb7577592f65dce3ab964eaee30fbc407576f8da21de43b1576d838a08c2bb5c099012e49528bdc099012e45ea92ac3d5079d241e483925529715da63bc92d2aecf0d3c18153918dd64e42bb2c4891b6e47726fac0370b4a32e62fc8df50be52abe55786050c0232e2bb1c2452ebf05749f2575d87ae5d74162963caebb00ec0da9638aeb713ec31085f2aeb3198401b82c906d24dbc961911d0aca06d428457578132026c961553b8dda123ca9d575585920f5c78197538616045c05e57518cca0a1c8ee568d87ce5a34b6e435986b205341b7574f8c0a2252ba6c2f10f455d2e19b86ceae93159494957478bde43f20b4c12b02d10a7e12c829eabf757ec5b847278e4e0db2ba2c877114d495e92b88ceae870b249f3572f84b25c76189829cade3495c04056bb8c621632b34c87710d9599e27484eb2c2258b6298934aac27080cb72532d82164cb2502ca051a6d584608c811309d509860278260ab771ba4ad6c6670d9d56761e48fab2c59563e2fc908b0be55606162911ca537008c94d557f8dd6122433e557d891216aaab9c56b2e5d355e2818d56aa6315ac2b19336aa530854b7842338c7208caa85c10b020e3e5aa5ac06902120c4406e402b807200c4015802307b258f2a4dc26526914026804921aa9071834a8e5291825607dc948547d80a65c721dbc0630b550d6e1f7835b076d5106add83d09ea31ba416483cf07961cd40a2948d0da539f6a208f511cf951963758684a883072473e4d698392070c7324ccf863e0a8263ac72f2d7530ce6678c7507de30ca3efc5531ad110de21b87dea783011422685112a164eb607f807ca71f07e408787cca6bf156c2575157a1520f948ab53558c1a42d48a096670f054d1ea779498a65f194409186549dbf3b7c72552c1a5821c12777d2af1dd700940444ee39ca23b8c0e28eee9dbf3bac0e28ede9cfb39f40e18e6a9ea3071c7a852f5a5622dec3558b7ea5a32decaf88b06a5631ad43588b78a557015cb08499394ca264c13f89b2a54f520c07d5295808601f291dc03f014948ae0988166a35b198437291aca42f44149a451ed8262068a8f2c70305961b3a8d6d6eb244946461ee81eca31709cc16851698ac617bca65513b84260f1c98d50f58ac6532a84cc5dd0371402690b83409e2707e47895001a5f606527fcc5bd0ba53e9626e84a89f3f113c2a5849a9f3b00fc03e4f4981c603dc2c54f198f1e065c32a818f0b5a0e9c10c94b69bcb00846f24f0d86b60ee26fac215036d37ce048808f1ccd206e7218e3d103639026f2c0370921376e0fb91ed02c937667f4837520811f0643a87c09b97015c148828b0dda19f26e0c3df0dd255c26dec78b0cb1367608792aa9a873e747cf4c8d84da0cb41564aa7823a4792535c56108b612c2531c12514bf13840444a57a6a2126c529c01300320a52527c32b246a438a51ec4bd25a1073e37281ce9467155437f4a2d8a0617e250bc335056528462e69354941b158c28448bd8c36) (ReplayFast.packedGroup 6 0x38dc71c941f303738f402191b730330dcc156541f91ba101ca0f581780ee009c07d83292ff5605634484c72de2127a97cc10b12c144d6106821b1c7644d47294a6384da0994199866b0062008cbda8089302a392c25384df25f61a04953819114c64be4be1581580460224259826d1c82395418e82a9006a1a1c2a99815093e605cc048e36b02f5ed471d833302c607dca91810d021e390c72792ff08520642c0ac03530126042c09c5eb2591604671b980f8b7a3942980c69b268d1f2618e8e550622390c3e49300954f2a9c3438a16b013085c0bb4aa78196602472188dd154e38f2c04c311300d5eb601398091c8e602cbd68e40b01b49ac6465809862a0c8cc04580b86220c74c04ce431caa04942af9246a5ef131c34692f6b00f3234720526b823a0c9c9358e44b00b04849325803a1561ce2c00c543089a13d2bffd7fb1ca9435e2708eeb21ad5ff63858e4eaff71c3472157f986ea493c40c88810b7a4a5abfbc4e11c9d12ae25984d30956114c724544f8d0e5fcc727832d1c8202441938e43066a3954035830f289e220c46187fd2fee1bfabcbd7970b155fde07c80f50f02394c31686310c9638ecbfac41704695fce1938e43066a5ef2bf8c20300d60dd495491bd2392473400a82a2a553003c00892a8a9830c3c19383291c7e391c12e837505464624a6056d183ee07e4a09ce370726391a3e4c0e701c6039406f87c91b36047cbee97bb1c9d1f2634d8e4b01fa010c263807d0f5a473c3e493f51c851f260928e4f0f9215142a48e4b0d3639523e4c1211c76049472780fd01ce038c8d0887700861a1c04897f11c961304a0988f52f72005c3d988032fe6035c18d831d1c8e395434986992da238dc2e181651ca60dcc9cc862d082a1f22b68c39302ee0504b6857f380d242ec4418e3703ea07e471c8e4707264fc2bf8c1251c9e010c26c97b90d0e1eb48cb97f11c7e1a6cbdb57f184b60c6414e5301824a393cbf880fd023a366c0928e4f024238ec9808e3f01ca5fd472597f3055d5fd60908e3b023a366c0fb809100d2049472780fd09823a9c2e192951ca61eb43d888832faa0c7472392c71ca95fce01c80e709615fc62a185452fdf39345358e4aa60302440fb8319260242eca9283730a8e15247228e471ca63954bf6c429273148de18882d5201248dc8fb4b978b862e5abf5c8772f5642f48538e4b0d0e131c24f57e98a92393abf3c21b25431b24950519b9c8a466c71e57e5823e393c08e97baafc7005c00c816723120a72bf0c87d10fe44348be8167002a0a72befd0d31c9d5f76038811d01f55f6e72082ed06915f661d881c1036d5f5e0fc831511055f56048831b23795f4e04297d52f97060472257958a8a150c2a385491c9639347298e55013655ccbca8e42a49b0c4c18c8e43249a3902042c17f010a393cbe98e47071e0e5cb678e4b0aa6245419b8e54ad9f117c8694085830601cc2a285430a92392c7268e550136116c53591032f961d6434d80852d9d5f560cb83871c7e366c1b980cd0a8239440cb838b06fe0e0c72397d31c9e151426b8e4b0106597c3d686872fa95f4e71d817300e63944be980df01ca049408f8e43032e105c1d383ab167a2ccc2e685cf166e42e459757d382e601cc1b980cd0a823944bbf8d9b032e0e1c1c5837f1c7e5f4c725965f08be1a1c95784dd1c9248443d697d5a32e333abe9c0cd01b61504262854b0aa6393472a809b01f60cc4720825d2fa30a6cbe7d18301055f3622d90d2af97150404d85450a8e15247258e531caa116c889808725ad5f2672283871c7d4ff622c93fcaf8f3914be2c3871c6d461e8c38234af831c1472a57b1aefe38daa42c0e501ce1c12873c70f1c852a9e0219344900f09b413283031c9e151403782d321ce38ec087880707b607c455384291c892e5e0bb8e36954f09b4720809104de095c01a8e4707965ec418d81b70f8a521471c4a63804609b413283031c82298c7288e4f1c8a062c0c18e3b1c6e18f403581f7100e38ec087841521f608d43fe84291c76043c0488e4706364bd434d8883101b152472a480784da0994553830280a300c41328e3d2f8209b4011808904e2137c34092a72f86491c724805109c2390412b97c505a60a14403880d239e200c5cb820d0412391c15c8e38972f07cc7278e5104de09b401c8e3b021e18f45b882350ca6085410d84b116fa447472382a9172d5f16132826d004638f4be0808904e2137c34092a724ce5f0e7208e3d1c860c0c16a8aecaf8309c41368e4104f2039c08e8e4306060b54be084df0d024a9c57657c18072444abdfd11301ce022248ac551122a394aa6dd4db21ba3922bdec70f1ca95eee38b8e42af73042c03e50e79c8a5edc195811b21cd5ede3858e54af6b062c72257b3897a3942bd8c1f9040638ec0bf8e36af5f0e1c72257ad991a5eae1c08e44af53466471c57a7889e11347258e492f4b137c52057a380da1f3414a8889003213e217bc09105ed5e8672084091c715e7e09f942e9c430a848a3919700063882bcec111064213043ef579b80e2047cbccc02725ad24562a585451c9a393c04d8914af2f148c724546f8d1651bc983c00300224c1abcac20f0ace18b4325978eaf2703241018e3702fe5e460418d9aaf1f1c5c727523fa47e38dabc6c3d903e15e2ebc08e44af13516472057879c8a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c14c8e470f7205d2218ce510862000c21943f780fa002424d423d87ee08f224ec4b5259d08f60988e4f047a38dc1058e3b0432394c31c8e510ca612f42db8cdc87ef04c47278545047a38dc1088e39011e07cc0288e3f00da082c71d810f042e391c18f91bd2372086472980f701ea12cc72885b7093e50f416dc6872f8109c67238e3928020c7c1ba8270847b39440988e4f0a8a014471f85bd047a38ecbda8209041a366c71c8e47021632c211ec5bd0262393c25e863d047a07563f288ad0ba504c60988d9b2f6a38ec72881d50fca127471b823d1c96138416d423d80a238fcad2823d07ed1276098977f1b35075644082db0262366c0288e3f096613842718e511c96392434692970b6e16f40ea8e5285b704c46cd80e301120094010926121ba4a9c72480ef01d23d249c88b49099e39420eac2191c6d04c60288e3f05b6041c71d820b0412083471b8e391c8e0dd409892010fc64434003917d0f6607543438cce85b70b6c0288e3f03e61274725868d098e295c18f8e47047a1ee68c28082893b1ee4726809305b63944218c0511c7e127472984db01061eb43d891a1286e391c10b82131c6e38e42dd940108611ee60288e3f05b607cc88184b309ba392402287b91caa10cc18c86c91c8110ce0288e3f00da07cc8ce808f1c72084410984328f730c84a3744378cce1b2435042db81ee038c066849d1ca6153472682db0966134cbcb42db886e3954066849d1ca6154472582db0f5a020a24ec0511c7e07cc10c821b1c6e54947234437819a036c0288e3f03e615547298219043610ce91f8e4687ef0dd472342dba32e468406d80511c7e0b6c34388df053a0a84720801507ee38dc1ba8e47041a086c71d8e53244223ea1fbc2191ca615341c8c6c91c990b6e06680511c7e07cc1c88e4705b6394c10c95251c6d0e4610d8e5305b715345358e4c8573043408482439c765ed46cd423d83e6085c109821b1c6e50043dc8e5283ab01ec040810b09a6131c7278e490c52392a098c20b041204c20bac217042604c6bd48e3680a301440988d9b2f5e10ca098c13100a2082c71d8107042238e410b8e4701c603d403d87ad0f6a473c4198175055a323412b82651c8238f494382b92452390a0bad7af00a104c602880f501de03a402180451c7a392413282af055a1d641c8817527f9014671b823d1caa01446cd8131103607520b5d7ab1c8d04c671b81f31b3607540838e51026205ac88687b309b6020a11ec49d00a254b4132826d1c8209bc0718e3b0412083471c83d31c8e39141da84371c8238f4721830305aa2b7a0eace3b041a391c1078e53041238e407a81d5055a12741b98e552332155419187e3303a216c08483f683ab38ec1068e47041238e407b80f501de03a46a38d4904de09941368e3d1c820f4c1da823f048608f45938a77163e18140ea87fb0ff21ddc43382db15be55bc18141319ca216ec0988e5280a310cc07b8b2300a2127472a926b2ff52c8ebda81911ca238dc21983731c76392c2de95a50fca22045918e530aa218dca6d8ee316b92c8e219838906fa0e04591826d28b21274a674b23842a38e47238b231c8110ce07b80f5055a323413780511c82392c9668e371ca216f4219821b042a391c71c8b2387a60ed45914433991a03d4156826f01ee014472592cd1c6e0acca578e451ca216f4bda8e3b1ca618dc5ae86532d1643742198b632c861ad4be152cd9c82085c10882191c8e38e41e98e531ca20ed42db8b22a4cf1f94440849e886703d41568c8d04ca4bfc9338433259949d61a58e428263086410d820f1c6e04c471d449d81ea0abcb9d8e4b055a0dcc34381f31ca2130c0b98e370b7a05ac3f2910d11021ecc24e9297093e002472485450102393c86e8d9aa26b12c472548c1918221f21fbc3f71c85298e2e1849e90371bc41b980e301ea0ab464682b304ca390471e8091063a206c89a8a631b35206e1b98c8d1c820c7404880f5055a099471e8023056607cc07b80e30262022402884b31c9639442a985bd21ee043c72790dd1c92590c33b8b5e84e3023c3cf4131903604c472a8d9b020e391c0f980f500d209c41b988dd1c7a010c50b82ad191a01ec34d82571c821eb43d88e4b06365f548e785511ca60854bb48e3884e3366c08381f304e238f402191b700f638e43d682152342394c0b592218b763942138c1311caa366c0838e472442392c26382710106394c3d6821523634684bd4481b826239546cd81071c8e07cc07b80f51c86105c80483732362216c419933b24ea0ec41698d7b0e0a390434d83b51c96206c71c8271042a394a804cd9b1c8e105c18a8107295e38f4021900905aa390485e90a71c961a1c36493451c9904c6bfd8d9b020e04c471c8215283e394c2aa945706e6237471e90bb302732340488e40a8af391c729810703e646c442d83f6a44303d434d944c84e3041c0f980e301ea131c2e18551270a0c5418d8e431c820bb41a54131a83e07cc6cd808f0262392c3448553244104c610f816303320874047941f01ee1bc46cd8131007209c4132826d1c7a12c434e90bb22d6153cc098e4c826304c4a0f80f51b3660742a4854f1c9e3934c0d845b03e603dc07a8d9b295e0dcca2b8e4909ba444ac0ec131011e07cc07a87c6a83f03d46cd80cb063a0c8c18b8e411c8e390c13682170426) (ReplayFast.packedGroup 6 0x5ed4a0a97b30fbe366a460c4f70e0a014409f814102860fdc72388c11c9a1a1c34892a11c95230636286c911821ce2950c02f0052014427b80fb01fa1a7471f813f1c7205ac2a5929703ea38ecbda94152f661e546cd5297af0e295a65ac3831c8923061cb90028c9f113c94b87cc89ef13dc34e813f028608f430f8e4f0aba15642fd8e39047a393c2ac8e4d0aba394c2ef855b1caa1a8c71f823d1c9e156c725868f16d513de1fb8e4709ee39141c1978089ef150434e8e3f00da04fc71c808f02d61f2c8de87cd22fa46e444488c11caa13dc2b085591c96393c3478cb50032193a65ac5412f66126a27bc13f1c72023c0b585410d3a38fc03687cd111223047268e550a82023c0b5806d0f9a22248de87b123724c9427b85df1ca6159c2ae8e4b1c9e1a3c227849b0ae213d227bc541006e008427c84f7089e11342858e4b1c92124425984df2f2123062a085690ad615947258e53196a39321fbc69d1c7e01b409f8e39011e05ac0ff83f70c3e23042a085690ad615943e68e4b1ca639344448cb58bbe32d2460c3f70c3e04fc71c81ff0d3a38fc0478143028205ac02888c10d0e1a4472591371c824a843648e531c9a15442ef97a2a26f05ac12e83b511be2044461d1bf057d230638283f68fdf4d1c725461f805200bc02880fd047a03ec2af8e4e87ef04fc71c869d1c7e00a401780511caa0fdc07e823d01f6393c2ad855d0ab2392c7298e4d0bbe187c37fc5b71ca1187ea1f88c10c3d0fde72a86ff027e38e4047816b03fe1a7471f806d0fda1f2c46183f71ca61a2c3c0816b14650fde3f68037258a392c722869d1c7e1a3c036813f1c72023c0b581ff237a1ec48dc81832f0a0fdc6cd47ed8aa6153cbf746ff9caa1a7471f806d027e00dc014802f00a21fbc39686ff0a8215542a485531ca6393c725862d21724aba37fc6871caa38e40ff83e3011e05ac01b8021005200d43e580dd11861fb440186ff0f02394c89b85632a621b543be86e92c720b4289bc1ff025200a4017805101f618bc31685dd0c6209440d28e3b07ce08d23f7c1430282199c39c469daf5e44da34ac6950d3a1ce20b5c30f006a1fbc0b582aca453393c08f8d9b098e020a0b5d2cd1caa05ac72587ef01b604a4017805106e60d9498086870e02376c0a185a71c6e18bc729851b267e1f9472688810d92298c72084bf2452393a980c7ef061e00d415752cd8fde0c3c01a82ad06464b34723524d806e4c020b5c7ef249a05ac3f7803706464c0472a52cdaf561fba926c7ef061e44de01a82ac9bb71a4cb8949658c5e394a3f7ce3f0632390418f8e471bb60f1c4b283211caa01443f78e532fce169c31747ef9c7e0c6472083211caa1b24726831f1c8e376c1e38e3907620c4c7218051005e0c3c4b297dd1b3600a4a158e3b01b604a401b85df29721fac3f787b1111213e4004844f1c96586425987b89bb738fc1898e4300a200bc1878965063e391c01480fb0632390401a9137068a4e1a4b2c0291c7e493472783191c820c4c721831f1c8e0c8472a80cb061e04a4028856b1ca64b342098965081e0dcc1b28e3b082a10a436386392da60e5c6ed8e36a59b0c8472a85651c9a15a4725844f0ad6394c18c8e41063e391c06d812907620f1c71c85df29721fbc94bc88909f149361908e5500a2157c9265229b0160c6471f5201840a07ec71b91d3af9638ea7d1c75905521a82775c5490aa6153c7278e4b1c9a026c47e4ee384061ec4035823d2faa39043d68877001e005c441831f062a38fc721980d1b365164343869b11ea392a591c20300d608f46588ee30f5a1ec443b91a102ca003c00b8b231caa583c725854511ea5f5434397889dc708f4667c4d900f932c6101806b047a000c00480050086059471e87e52352514c440868711ea392c34d8e551647152419191bc963f060471d4a778ad2014419580272fb923ee08e920c90370cac8e947b9820e01f2219c819232e22043d6849b0012020214cc31d0575090e728811f0aba090c72597b51c7601c40288027098603ec14c8e43021a5ffcbcd83350662391c71f8e4103f2105c34688df102a200c981823488631c3472a429980e2157408f8051004e03ec7259247065638fc34686a3169509c6a91849884874aec22d8e4d08a6392422482431c9e3c1c2a18e4f099608f4bda8e3b1ca218f42bb889b10e23e8c71e90eb2f75090e95d811f1dd505d6028830f062e5f747214131a2fa3a1a028c1751b36014425981311c9e038c7288a41099239220bac0510262393c26b8e5080a339440288e3f0262393c0ba85471ca6086c72382191c6e0dd41078e3b042a500411e863d0862376a0bac1311c9e07cc1218e3b02ea391c10b8213043638dca008e530c7239442dd81d502cd05d60988e4f047a05d413882431c76014471f806d03e60c7c06e8803053238dc10c8e530c7208d4218c0e301ea105420b834f1c850a660288e3f00da04c4727823d04e207cc18f91bd239a0dd415180150f3d09c60988e4f047a014471f808f01a638e41088213042a38dc7238e5324425fc2121c1311c9e08f40288e3f03e6082c104820d04e238da11ec10b021e090a0bac687047a392c0988e4f02ea366cbda8e3b0532137c7248e510c7a08f47258a6b0262393c7268f07089a15dc4178898853308f472580f7095d05d621880511c7e)) (q (ReplayFast.packedGroup 6 0x462472187ed0052014415c900301f61fbc72a80dd1c7e0fdc0cc807f1c9638dc01b8021101a152c2a289151c9a50546cd8e3b11f20dcc780480d9182391c01791891c861fb401480510572400c07d83f71c6e07f4047806b02d604a43e287e9101a0dcc20983b112ca0692406c08f07ee38dc0fe91891c860ae440648c1a312390c06e8e3f07ee38dc1ba88c0a3131fbc72a80dd1c7e0fdc71b81fd011e01fc725816b025200a401780510656187c80180fb024a393c2a28e4528761e7c729837306ea5fb472350038fde39541fb8e3703fa023c03f8e4b00d605ac2a085650ad6157c3e68e4d1ca6393c440844f0b865ecc24c4f018d92104cb1a9002920f4b1c72948c18fda0ae406e8e3f120e23024b2c5dd24c5241e03f8e4b07ee38dc014802f00a215042a280fb1c9e047ca0a8d9b1b6a38ea3f6c2b90fde395406e8e3f07ee38dc0fe807f1c9605ac094805101f20cdc1988e471c820dd41da87ed118206942a885dd12c91fbebfd87ef00fe392c06e8e3f0d1e0fdc71b83251c82603ca6047ef80fe392c06e8e3f0d1e0fdc71b8129005200bc02887ef1e0203f411e82b9029203ec7278e4306ea15742ac8e471c8a394c72684292516241a780cf012ff54026003919c9e030fdc71b80dd1c7e402472283751c8e1fbc02884308fdf01fc725855301ba38fc34783f71c6e07f4047816b02520dcc3cf814980fe392c1fb8e37025200a4017805101fa08f407d8e4f0aba1564729933f1c99037601a80dd02920ae47808e428293066406e8149006a1fbc460414980fe392c1fb8029005e00d402885410aa6154472a8e53066a0ad407d83650292169c93140dd806a03741999137af560ab2804c07f1c96154c460c3f71c6e023c0fe880d825205ac3cf42ef8bba4b2206ec19900fe392c1fb8e37005200bc02882ef066a187c06e85410a8a03ec72794152452049408f8e3b0f5a390c8d0919906e6402206ec3f700fe066417783350c3e1a4c71b81fd011e392c035816b025200dc0108029005e00d402880dd221a230428d8e530ad618bc2d396b705590bbeb8f96650d3e1ccc0a440f38ab6393a03fd1371b36203434380f306e60fdc71b816b006e462471f83751c8e391403f80c9040a07dc0fe8e531c7638e42b3842b0812390412e829d232e1eb4950407f87ee38dc07991891c7e39141ba8e4705de2034343837302d60144910807f1c8610c6214841080ff44dc6cd82ef101a1a1c0b58037057210c42b4911309664c1c03f522186520cbc7218e4105720bda8c4c80d01e60dcc01a869b23c25ffa89bc0f306e60fdc71b80352312391c1ba8e3f226e0ab427097f31c9d462689b880d005200bc02884a72fca03ec19b83292ffd44de01b80212f7d333e073911285df0bbc6678e4685df0bbc6cd80f306e60fdc71b8037006a0dd471f82ad2fe65f7a667c2ef1b36150401b8029005e0144bf280fb066e395486997e885df0bbc0668541006e4a82177c0790a8203cc1b983f71c6e00a43d6919705de393c2a485472f2a39547298ccf1c7e0dd489b8e471c8a5fb409342ef806e150409480d907ee38dc3d691a102ce444c07980511ca216ec7298b1f1c8646242c282eea3131eb48cb8541101a44dc71f869b086144de406868701e60fdc71b802900a20dd446f8e47280a390258fc3f71c6e00a40178051163d203601b880d09612c7e96c81251c8e491c1ba8e3e901b0fdc71b816b025215042b385610ab6394c7268e4f040a024c11e91a707ee38dc2b392211ca503ce07985671ca60fdc71b8541040a156c727823d025205ac2b08e4d01261e7a079c037222612cc89b910d0f6620346cd80f31c7e2c7c72182b90105451e26e92111c91333e2a4924d1ca92c7e01a8051199e0c9c58f40f3901a366c89b910d0f661f8c8be84b302d603cc8a38e43019a333a406c4e11c9e1c5c7218ccf14ee20328a3c4b302d6451c03e40f381e6451e003829aa26f0fdc71b803700a244dc723914701b207dc0fe8e3b1c7205140a384b123121a44a0a98171ca946266678e43006e12c434897bca28f0fdc71b812902c944de1fb8e370252080c0b24e87a60e451a667c3f71c6e04a4667832b064e0ca41928e551c7e391c720868b1d0e45f43f1931e9dd746247434ccf87ee38dc0b58129005200bc02880fb11fa5f7407e81211c9e366c71d81f702ca1e7c88680030f66333a58fceeb1caa1a6c15748c3864e230601a98188fdf0dcc15847ed8fd6473412e837505350fde01b87ed1caa23043f783f70fda39541958e43066a38fc09f8e39066e391c1988e41076a097415c816b1c8a060c6cd978501061eb48e782be91830fdc3f68e55066a38fc1988e41066e391c09f8e390d0e44da3f6c3f70e1a390c19283271c8238fc46188110fda1a1c46f47ed91860fdc3868e43064e38fc036813f1c722304047816b0fda1f14bbf8e451b36041c58f48c3827e38e41fb870d1c860ca472383251c820ed41938e3f04ba05ac46152a1810612cc88948c187ee03e4072813f1c7205ac014802f019208040fa81ff1ca638ec72392d72f6a0ccc72a8d9b1c7e23047259297af061f7a460c051302d13de726868714d50fde02884f71c96230472a83f70d3b5b7c72344f791823954017802900a213dc07d80fd0d3a38fc09f8e3902d61a3c2a992a11c7607d494b52a181fa) (q (ReplayFast.packedGroup 6 0x5d40388051023a1f0c72088df1032217451943f9804e01443868e4306525f72196d7b51c76014419681f90d390cb6bfd802702ea01c4028811d0f865f7472083291c8e0cb41ba97b087e7060c71b432d91be205442c8811110a0474014805107e60cb4409891507f10cb620a88df102246fc12e83e706590fce0148051088a0fcc48ace390762211c2ee85ef1c9a153cbd384f88fdf1fbc0db4085810a05da47cc56506565f72460c545096a4a1237fce4b1c7e0c4c11e85410e1e39542b2856b1c9a394cbd986ff0d1a295a37fc1fb1c765ed437f8d9b119e22043db808290f7081410394128f8f1f1c2b497b68f8f1f1c02894ac903701442b3881b064e1f1ca56481b8ace390c25880392d865ef2406c0510f8e491a3f7c3b126751f1ea0481251c9e146e722838186e60e1c1c08e371646391a250c02900a216f471b839302ed10ce15c9230886338dc101923e87ef198434143919c8e10548c942b5820e474a0b6c0270572390c11e8e4f00a201e412188fd1c9638dcc078e37004e0ae4721823d1c9e014403c824311fa392c26380cd0192032c0b68e53244a01d471f868d2fc65f8424d416d9c6e009c15c8e43047a393c0288079048623f472584c7019a0ad40b68a6300ea1a3471f42b5898e21f4440910d0f6e247c00280808487366c15c8e43019a0cac19383251caa38fc720868b11be090c72584c70865090e6cd81071c765f2c71b82b91c860c9c71f83291c8e0dd41958e550d160c9472088df232e1eb440a910d047a393c0648165000a020425984d3095239220b6c05101fa08f472780270572390c40d8e5511fa03ec72585590262113c726416b864e44da0a4d42f27de3b6c374830c8263131c9f940dd824a206a03fc163031d00a6028802f005200dc1fb8e3700fe392c06e8e39026215042a985510a96151472a8e531c9a393c2f7850921b63d5471d85830afe0cd419583371c7e390c72382431b6a366a098c0dd1c720fdc71b816b025200a401780510292394c28d813102da39541c8856b01f60ad4727941524d238ec6e98e42856b0ad42508e3a856b01fc72582b51c7e5ecc017802902da39540a48e532ae6390cbda8d9b134e1a1c1fb8e3702d601ac28d813108620e4443d8203258e391a250c13102da39541c881491ca610c428d83f71c6e05ac09481f7234d05b60a48e53026210c428d80dd1c7201fc72583f71c6e05ac0948029005e01440b68e4324d2393c2508e3b03ee3a9c6cd97dd0ac6393404991a6894304c40a48e5302da390c28d83f71c6e0ad471f843102d601fc725868f118105b603f8e4b056a38fc34781491ca604c4218851b07ee38dc0b58029005e1fbc0fb8e3b2f6a4d046cd979d1c9d04c628d82b51c7e01fc72583f71c6e05ac25081310f8e395434797f11c8e0ca41978e431c821c3c46f8e4f10322204a1f95451c9a4354724413181f2146c15a8e3f0292394c03f8e4b07ee38dc09480c9047a0ae47278e43163e0cac192816d1caa39043f1868f02611f1e28d82b51c7e0fdc71b816b02520cdc1988e471c82080c1ba92588943146c15a8e3f0292394c06e8e3907ee38dc0b581290bde393404984a10f8e395419b8e47040648e23e3c0dd1c72052472985ef1c9a177428d82b51c7e01fc725868f2889128607c851b0292394c1fb8e370252032411e82b91c9e390c58f816d0fba2214250451b80fe392c1fb9810865b47dc1698348856b052472982b5065a3904048816b064e390c15c83f71c6e01ac1998e4704061f3444484a101f2014431744a181ba38e403f8e4b0bba17bca508e4c856b12840a48e530862037471c8147028a0fdc71b816b025200d428d8d9b2f6a38ec0fb87c71caa376c1c882b506e61e7a3e3c035055a49ac873451b87ee38dc25081491ca610c40b58129006a146c3e382031c8e00d489b461f8ac65d1a28dc07f1c9613040a48e5301ba38e401b80510126000c726807d0ac617bc28487b70c4e142c44f86310aed12860a48e53086201fc72583f71c6e00a401780511c9e4d042ae8e3b01f607dc08f8d9b301e052472980dd1c7201fc72583f71c6e05ac09491a7270a024c25d8e4d1c9217bc86a4431805200bc02880fd047a03ec2ae8e4e829300d42188e3f0c3e0cccc0c84311c7e187c19983f71c6e081403f8e4b0b86037471c8147028a05ac09480350a361f9444081492392024404980131c8239342508687056a1b2c1ca8738829300d40a4461f886238fc01a8e470c3e203415c8e43064e05260a488c38d0e0aba406ce4700fe392c09483f71c6e187c10285c302d647241c88e550f02291230fc4311c7e230c72182b906e60fdc71b8205006a0ac4a2782ac88630fdc71b861f06ea10c4723461f901a390c03f8e4b0c3e395434788f907ee38dc10285c302d604a40a492a9239110c64068e4300fe392c30f8e550d1e23e402883730862391247cc07f1c960fdc71b8129064a0ca47208e4706ea3bac28d48c1afe2391c722842923d1187e4068e4307ee38dc102807f1c96170c0b581290656187c460480d87ee38dc102807f1c96170c0b581290572203472a88c18722469a406c2b907ee38dc102807f1c96170c0b5868f0fdd0e460488093072239023f7d35114a6128206ec07f1c960fdc71b816b011e462472182b901ba394c3f6c551287503764608e47005e) (ReplayFast.packedGroup 6 0x38ec92791832f250e660fb8e3a8727391c10381f91ca643cc71d432d852a392c03b80f305aa38fc18980851b360ae40288541065a10c472394051c820e4c727839907e639543148e49008a01ec3d691970d16237a1c9c3931ca603cc16a8e3f06260ae40428d9b065a10c472382951c9601dc2a485431caa393404d92d687e7014414a8e4b00ee0e6472a854f1c9a150407982d51c7e0c4c15c80851b360cb42188e47280a390434388df2206465c3d6914687330e4c72980f305aa38fc18982b9010a366c19684311c8e0a5472580772f310e4e07982d51c7e0c4c15c80851b360cb42188e47052a392c03b80510a8e15542a68e4f1caa393419b91ae865b00a40288392852b00a4028832d01b20a541c9d7d302ed0cb616a8e3f0d1a02146cd80f306260ae4bc18794852b0e4c72780f305aa38fc18980851b360ae40288e37052a1a1c1cc8e550abe0cb42a88e5300fe192c3164399810a366c07982d51c7e0c4c15c9296852b03cc16a8e3f062602146cd82b900d20e6472a868f0aa625d48048294873303cc16a8e3f062602146cd82b90d1a131c8778e4d0d923904be788de8727124c07982d51c7e0c4c0428d9b05720144bce86ff0982151472a87950d0e0e4c7208099066203ec0398e3707e6245c1cc43f384061114723439385aa38fc0428d9b01e60c4c2a282b909821e54343979d1caa124c37f825d0726391c19b83f3088a38dc97d8097013638e4726844f0866207c44382bf033a13e2222c205120d0fce16a8e3f012215140428d9b098203cc18982b9073301a490a439385aa38fc12e80910a8a02146cd84c101e60c4c15c8069242a02146cd84c101e60b5471f831305725f44121c20304850e46325861e85ab0b5419a83079caa1c3407942d580ea014416a8e4f235e39341c883071c950e4616a8e4f00ea01442ad8390860f0b54727807500a20c1c729855d0723009c07d430785aa393c03a80f3010a366c028802701f6157c72a8689062e480487742d581e60ce4bdd40f381e6390a15ac58b217e163a121c3732f1638da11ec4c12f7105d62b684cd1e0e1134bdc8e2b0f5904c6378932481e702146cd802900a2009c098868702ea38fc4069453056a38f402180f31c961a242638e5500fa15942b587ad1c9a394c43b88cf1c8a170cbe28b9681e70c9c0428d9b0f8e03ca0bac131004e0144345868d1caa392c0b6c32b060d04c6722813102da03c4906416d810a366c03a8e3f00e605b4723831f086104c616a8e55004e02146cd8051026238fc1f987c301f6390412188df232e1eb404180851b36136c728413182ea0b5472a8027010a366c02892470a820e647259665098e08f472785590aba5eb47268e53089e04c444087b70722237471e804301010e460428d9b089e04c443e88590126131c193837310f61e6c083816d1c760e4c1c891e8847b02146cd84c7004e00a411e84451c7a2374132875927fa3924460804511021edcbdc4399864e009c028839882eb009c0428d9b00a205d471f880d064e514c71e82b5088a392c47e87c71c9d12ae8b582ae888b02146cd84c7008615040148051268a01f472687ad0ac621dc729849f14c65f1c5cb417585aa395401380851b36014419083f30f8603ec720824311be465c3d681751c96154c1964175810a366c255817487e70c8401380851b36014407c8541056a0cb4725839991fa5ff2196c4c70f290ad60428d9b056a05b216ac027010a366c02880dd0656393c07d85651c9a15a4725922d11021edc26c823d02eb5e44042c32d0d0e5f9404283991c850216bf2832d0d0e0b5472581751caa009cbda8e3b00e200a402882b90e2e393c2af90dd01f63924187833506620cdc25c8e3f1c82391c048825d03f2394414a97f9010a38da196d7e505aa392c1968e3f0d1a05d472a80272f6a38ec03880510732390c38b8e4f0abe437407d8e4906620cdc25c8e411c8e105c7288b3b2ff20fcc21e439985aa392c0ba8e55004e5ed471d807100a2037419588f9069e393c07d8e4d082a08f42a284bf0ad6113c729849b03f618e443e880304690cb616a8e4b02ea3954013807100a20cd4b6197e501f6157c72788070e2e49d216ac1751caa29dc72182d5023e5e3a16ac1751caa29dc7218569004e5ed471d807100a203ec187833506620cdc71f8e411c8e097416a8687053a473441892871c7a1c5cbfb926085ab05d472a8a771c860b54bc7417582ea1a1c3448e4b2ffa0b5608f90d682eb1c2c72781751c96154c86e8e490972112c24d887f22fa0b5471f832105421c34721977f1c8a38dc1ba8e47065223ea16ac39912ea05d472585530e16393c86e8e490972112c24d8881023e01bcbda8e3b28b2390418e82d52da21f3415c8e43064e514c157832d2e6e0d2a16ad4591c8250249958e43060638f416a8aee873305d472585530e16393c86e8e490972112c24d91b900de1bc401397b51c7601c401480510d46111402b8265007619a434f83990eb238dc46e8c8d22ea07dc7218e411c8e0ae4bea44458de205d4351870b1c9e4374b21832d301a5fea1fcc31723790cb63858e4f21ba4a9c71e81751c96154c72484b90896126c43c91bf023e3904be1825b064e0d2c169829882eb05d42ad97fc82eb009c02881751c7e1c34721811d248d05d6bfd832d1ca60fe47238781004e)))) (q (q (ReplayFast.packedGroup 6 0x2a9c34c94e31c9900a60a48e3f024e38dc0428d9b00fe001407980fd005200f47218311062a01447208e471c9609b4263808302ca46c43d6403d829238fc00281271c6e03cc06d8e47007a39043e48e3d04ca05aa01ec0db1c8e052471f81271c6e02146cd807f01e603f4014826d02ca38e48db803d008638f4176828a81b703cc0928e4f029238fc0938e37010a366c00280db01ae03f41918cb11caa01ec3d68ee32a3d0596a178e7d27dd052672280851b3603cc07e81491c7a486c3d78809000a0c4c721831f1c8e10a41a482d304b2010c14292a72d2e02146cd80f301fa052471e921b0f5a465c002831f1c8e036c0738373070a0dec14f92f708b21a1c89a4149800a0c7c72383131c8610a418c97da80ff001407981211c860c5472383111c820c5c72a83131c7e036c0428d9b00a2392c03f87ad2fd61284728407f848603ca028c005062a391c1888e41062e39541898e3f2f5642f2002c0f301c20014028979528290146042812700fe38da002c1271c6e00141cc8005060e1eb443b91cf024e38dc0fe8e3902ea0a7471f816505aa390c0148051071a0e5415c8e4b05b638f49fa8e4104da052216dc0f3282a039407080df0052099414a8e491186230215cc0f3282a049c71b82051ca607f471c80851b36206c9a1869480a303cc00283070f5a473c0938e3703fa38e40ba829d1c7e059416a8e4301fa03940428d9b0052014416d8e410572466a16dd42f0492102215cc25b246d00160ba829d1c7e05940938e3701e603f40428d9b00d2467400280430f3e38f41b982b882cb049c71b80f301fa03940428d9b00520144048808f01a2000c0078e411c7201ec13683c7285e1eb49f791a10dd2059473e842725690a760ba81271c6e03cc07e80851b3601a46a38d4905b6390c17b8415053a1eb43d987b5065a200c4198e3b068207dcbb782350dba220c302808f277d0a7607980fd010a366c03d830700060a72196c42b1c890bde16d8e4302ea0bdc14e80f3024e38dc0fb8e3b0e2e5052183c0f3024e38dc0fb8e3b0487505407e80850486366a14ec2db1c86049c71b80f301fa039c0428d9b00d2220c8de919d1b421eb48e6800701060a7425984950d0e12bc72542f7824e38dc07980fd010a366c048808f01a2390471c895f102d0b6e0ba81271c6e03cc07e80851b36048471d81f7102e39141b9842905aa024404797a085ab049c71b80f3024238ec0fb81251c9e03f40428d9b00d2220c3d68243a53239420bac0f301fa02146cd81271c6e391c10181752a4a38fa0bac175010a366c12180431c7a0ae613280f3054303941564243824e38dc7238203010a366c03480f301fa46740ba81271c6e391c1218e3f06ea253a121d81302eb049c71b8e47040603cc07e80e1010a366c014837302ea38fc12180910126003c7208e4d04da0a8472489e51c7a05948c2921a8543090c007800306e6049c71b820301e603f40428d9b0542390c0928e4f099a515403e42a18486023c71c800f06e6049c71b820301e602146cd802900a21c5ca0a8e3b082e05948f787e30382216c3f7424386e6049c71b820301e603f40428d9b00d2220c8de87ad0ffa46a415c82430542390c99c8e488573049c71b820301e603f40428d9b00d200a40288e4f282a049471d8e432332105c99a8e392fb25dba150c1271c6e080c0428d9b01e603f407080df005239141be8389052a38f402184d912c10a5613293fc8487021428d8d9a82eb049c71b8e47040603cc07e80852a4a366a093c02900a205dcbe481271c961a340ba8e43062602146cd81271c9600a402881772fa603cc07e97870f2905d6014805102ee05d465a8e4682eb03cc0938e4b005201440bb97d306e6039c07281751c7e090c34782da848703cc07e80851b360c7c0908e3b03f2049472784c11d0d05d601480512f5e05da093c02900a205dcbe9837301e603f407380851b36049c7279415024a38ec0cb8e43070e0e0c1c5837f1c7e391cb2f831303f21a1c71041279ca200a402881772fa60dcc07980fd01ce02146cd84d7024e390c0908e3b032e0e041c1838b06fe38fc723965f063e07e43438e86824f02142b680f306725f2c09340f3852a392c17b80f30ace480472940f385ee090c72782951c9601dc07981751c6e080c0fe82051c8e38e4729809725ae5ef20bac2431c9e0cb414a8e4b01e60b5471f8313010a366c014805102ee0dcc15c87ad232e0a6c15080070d0e29ac9468e4d02ea392215cc2431c9e0a5472580851b3603cc15c932d01063924259929e85ef090c727832d052a392c07982d51c7e0c4c0428d9b05720bdc7248045099a2584983809309ed0bde17b8e4101320cb414a8e4b00ee03cc16a8e3f062602146cd82b900d201442298307237a024c726856101f60cc472a83930d0e4c1c1f9c4b322050e4e16a8e3f0d1625d2183c2951c960c1c88982431c9e0a5472580f30ad25ef217bc2431c9e0cb414a8e4b01e60b5471f8313010a366c15c806901220bdc8de86870f624cb47248453060e534cbde4307810a366c07984b30865090e19682951c9601dc07982d51c7e0c4c0428d9b057201a4028855b060e009c07d83311c82024412191bd05ee1ec434393390c523922121c307052a392c03b855b00a2009c07d83371c8e0cc472082d51c7e0e4c0fc82430966) (q (ReplayFast.packedGroup 6 0x427684e870d206d35066a086ab1a7d49d62de88cea4d70104083807aa4d3024418891bca4b304942c74e9f8122023474f51d5a3aa50b2927c5b70b763cd277cc53b1df214da926c5652995491e36d88f6a47f140c014523b87be2a1291cd57d0e66477291bc7490c1a20e24d3c9a708350ee642588b107721ca446b522b842a06ea8a1d143271911fe23f9136a453114c2d54c7d983231f242ec3e710b9488608d9260a43715942845215a6b251dc10f88350caa42d4b4a402d805a4e9a906c2b72b752ad63819336954b066cb3b911e90bb066c300885c953f2a7c550caa5156a0fbc550520181fe4aca7d6c41b10c2218c41b88eb26fd1c8e1f3876b11ee203c8e387232ddd323e647860515512a961f383e515493e6611596dc9f2f3e647cb870d1f593e6638b870b1f3128ce39a8a32a3df411480e870f2095479636c8b54a3a708acb464e459c8a4e9a18fc6cb0e710c6e18f831b1fb90dee1bd840a973f070cb6e4b9997322e7a845c141301125a684589690ca547360a281bca3930fbc3c351b787de236a3a9d5690ea6319a8d8c3ef14212d6e5b38b6f0c222d6a69acd151a69466e2ba857119e9464e0ab815f00753b8e0fa8ee2929b07d44a64df58e96570227fc4ff1be93d461eb8f5088870f742215191812252d28c4c10901053c661298f18a30b0f74aa350c18e6643028c1c54b2a254606286980094ef049453b517d8f1e56da24ec545093923e604d88f8a2eb049497551598cd647928a9c1092a15451e01f93ac93bf15644ef49258b6e249241ec1c31079280e1d38a02803f00cc00f47c983c61f223f1c1d70fc544de37292ee9be702346f941bf842206fa89ac1192c5934ae0388d2aa1df158cb7950e787b25c0a28ec6050a393ba636e8ee8a1af1d5435050c18b4a5b5a85ec6e129b10ba637082e8803f007cb1f50858c064e0a804c3632be5336e66d8ce50c2233826d6cdad2dc912a688184a90a75400e1ea96389e0f04549a54f0189ba4a8a700c1151c013bae03091589dc70404bb64edb83fa48aa753c2d724751f2e03582030f953a1e02f84550a5612426ebc5591bad39f60398097042242e270dc2132809325e397929c871b0e3464b84c5097a12dc70e438d871a386c26884c91c45386e84184d71c350e361c690849cab543482b4e538f161942199c33305651f8622987e09ca320741de4e4f843e5d7a726c6112e65392ea0593769c9321141bb4e478c223882722d3db2e59390e37794c49c831cecba74e3f8c225dc22c8c591084538f630697329c771c3c2104e3989da4a342754e37a1e21574715c0e30c5938961d590f89c4308ac1494ddb82be12142d74db5855209da6d0c2471b79366e19e8d498e960f9c8fa94ef1071351e85981769a2742cc65ad4b7259616b2658c4730b5530ae300819b2ca52e5e32f91dc96471bbc9b9438d871a423258fd32f0b161942553c73706c20d8c0db971894ef157c2c74a638146181c86082ea94af1b4c3668a5386621c1240ec091103928ce1cf83a1066612aa1dacfdd076a3f924d3d15306ed0fde37283f692cb0fbc5ce495f8ed65a123e0c04b08d61f04053491782921a8247dc5cd0845237e1f3878690ff33bc67585cd19bd111e0f881e907b25c32209c337043621fc2b58447082521ee35b86b519dd111e47d887b066e086c43f88df07ba15ac1fd85ed05ee1e3c963875926461ce41bd8447024a196248ac6b51699241e36c8d3e91f70cdc10d88fb10fd104e31781af082523ee963807700ea086c19b856b0c5e06bc20987592581237e19b821b10fe15ac20781af0c5d230e0fb823090ff07b48c8951490f7086c19b856b25ae501404b919125b921e62cf85032b1e16c214ec661053e1bac1fb94a500ba0bcc14e485da2ce242442588b129120ee222fc45f222503663c79366819b174c45388a910ee200424c80d9019a08c242dc5510c6e16dc24c97450ba521661f283ef194d20c62ac8508903736748c094068d4f04b435348198a9a503240bc0f7288d20560f6805b03d51e5e04987969027037c074825490230f5c164975907fe5662406c6e92b05201e09c81b88fdf016cad147e3827208240dc47c9822a1f1e02d80bc8f37307461547958c82553c2f046ff8da60c2c2b294cc8d3b345469d46998d321aac3598b488d332d2c35b8b788d2b1b9ca8d451b8cde0a7a27bc6e905920f5c18544bf8e7e433a25cc7570ecd128624585b0888b181c3bb443f87be07aa219c607274910c604d8563284910ae3bc877d087d10a62bf853e8813344c3088d2687f30f542204399842a211a1cac3612e090e4eb6186ce871b325c2668e2487131bbc2c5429580ea0a521c3c6e32b510e0e37180a30c0e56aa1c0c36106590dfe397916c86fb1bc40e7432d87b20cb21bcc3790b76236a196d3932d4654a49e543078de213bc99242f7843618b216dc6e905921b4a16ad4a508ee0ae601d866f059e0a7e28192f0853b02ec08c912e848714dc29e8175823202ea0b5c0b5091614f20b2c6ef2d79052639a872d0739049e2a38207110503ce19b942881b704341fc4085821e4bf203fc7050aca1b4a028c11705e2508201ec4fd00531b9c99b400580520dcc0a48e3f024e38dc00280f3007a237471e87c9300d00f60148373029238fc0428d9b000a390c18b831100a239547208e4b214e) (ReplayFast.packedGroup 6 0x30ca4b805d07ed29a6516850325e21a5416690f70ad61d54382487f803a0f640d796a3298a141c32688152c711dc6b759206857300743b5876d19ca286c52e8771057229a410d859f155621fc330915d0b56018c23d96350e721d5431692c70a0a4c92555caab078e28b243fc76b0eda33942cf82b919d6286c52e8cd90ae6578c8ae85ab2cc217e40a5806308ce2af40cc81b514864d4c43f4aab8dce140c14f86d10cce4b1a534c76b0ee21db46728a5d077e167c9bc937d03660f041e395e30dca19840e793d92ba246d243fc2db17510efe9cb8d570e6629a215cc7710ed61db46728a1b14ba2aac2cf915d0b56018c1df82b908aa59842fc8c11078e11649428755258d0efe372866101b255c4ae89399077e073a3b8c76b0ee221fc00e8bf30ed61db46728a1b14ba45740af92990b3e16ac0ab887b0dca11ec06c91932c6a0b3c36792c72bae4e6243dc76b10f633b25f9c7710ed621fc555c01d0ed61db46728a1b14ba567c2cf937b26f24df48ae85ab272e06cc60883c70a0a578c03181cf22fa4a4caeb91b494db1dac43d47738ad618b23b8c76b19de1db467287730ee22fcc2cf96270b5929a6281829f227617da500c01d2672280401d42b9803a124451681b50571296e39c8a43803a49e251fc70d083128ee19e8ae2943b1ba49b9437d856e0df24f5d70703e1270e300965292ef1db4863496d803a025401d90ab2d31254e1e381ba80eb007437492a905920b6c36887351f760372038c1212a3100764a98075075a01c400e495986422aaa220c78f04a611024a9c97712b2254c35a896c936b1ba4367407387ba1e3c9dd407180ea01cc0388253032926c66df9130935f0f6452d49ad8a8a12624b9c5dd0a1124d637690ca81c33fec346907880ef07ac9b881e880eb038449a83ab00ea01dc4bb896d0d5a25ca4d2c48307ed01de4a9895880eb24d403b80750cce5c3a49ac93512b1265e6db8f38931717342c84935926a254e03b8071291524d6070896d0d560ebca7b897281e3111c9bb40ef87be02e4377830c8193032403e40e181e203bc070807300e2262c0ca815d04a903c64a989b10e76256403a807300e2262c0ca814b043e091c07889a5132e0e6c64b83e30b56458c49a841b0906287443088691476181c41b86df2c01265e07889a500e201cc0ca898b043e052c4a989c326b2290a078c0f100e625644d88075136a37644cb8c972d5a16acadf8483135e1ab44d640f1936201c40398959032a091c4c5814b00ee03c451f8a6913d65c82534c07700e63cb479885b71e6528fe03b807125c213aa4f5c953043e27ac03a807700e216f42dd8e071fd2416c9709057021637a24f5c07700e63eb498f8f2a81e325649a180f101de01d40398411081e325cadf85ab13a7120c97a49b1a68601cc038898b032a052c10f8a3f268626c44a98a6d1bb23b944e98a6913d54d460fd823094d301d4039839b2b7e0f8c8ea8a689bb3254c07880ef06e60fa42088dd8a68b16f47f74dd980e6376479585bd208d376603b807500e6376479a5343a24600729a0c6950e664e5a7a5c5c31e953cde6db8f36a65f0924ab351c3859e0f4246ac06311a94696164939d079e1cd41b0821b236a4dba8c5c59f215d43de39c83c9231542c639a87310e6e1a94b2e9664931701c44c54c798aea15cc63c4db98dd612246dc5083a2064c92606c483181a1d8a81ec75721613bb608d8a410b653b66b4785a91dd53b06331917108f61a0a742c66504ca19fa73dc0550111398eafd8b008d271a4c76c4005800a071c0e28eec800b00140e18e84999f1c2c38b903c980b49cc3d14bff812e54da349ce7b0392070c731467b98062ffc60242af855e1ad48d242afa3462d32150c45309be333a02bc05704ca0abc04480e501ce5134150929f265d0a86038805704ca0abc150808901be0394a2687591d821a4c99782910cf6600cb8d96c89d83099402b82af0542022407291c3289909c676090890a22420a009d0f7002609c2738c08d012639c28d9c08f236517ae2f5856308c1499e9338166a66b066cb3952f787ae0f2a8f3c5430a1e15dc8f380a8a06b112c8dd4dcb8b7a16ec81a47ed811e1fb26dbcdb70b8616ec83a4db7a0ee16f484042afa5ee09946db932f04ca015c038932b055e05c414880eb2702372a6dbd2f704ca4cd499596e31b6e06249a04db784ca4bdc6db8dcaa6835c5c6e551bb80de154c8dd446f809e11ba99fc7392673169c99c533b848e10fa99cc5a500754cd697b8265265f015c148865f1b954c8e3778428a63f16f48205307841a09528e1c26523860a42981c1f71b394c06578833d16794bf602381c7281d4bde02b826509060a42975d2ff01f2496296ec659041e1942966c661156a295a964c2db0aca4dba95ac05d05214ace30195da9ea71dac3b78c988633097418c82ba9e2f20f4b8a926a9c57039c7154dff8e161c346ff4f138dd219bc16386ce9e1f3c3c0fe81f704063d4a787cf0f03ea07fc78b4f0f9e263c3a954c3d70592489a449c09911254a9e2dd8eda9823084c1e28c84955703fc3ef4aa181c603dc2c74a9f953e2a845554bff982218545ff52a1ab9634da94ec60d0c16337a94cc66d0cde464a85bc3d5079542b685690b72ad54a5e3b593b085430a84044528bacda2c22943c18522b94a1633685070da9))) (q (ReplayFast.packedGroup 6 0x1b7c45046ad8d5a2df29c8c3dd2b994e169508d248d5b1ab45c0538380aa55da9c0c1c71f094dfe2cf958ea6e318445af535780be07c29a9c59f0e714d3e50c9052a4bf121427680550b650e7692f839ca687101420380faa67f0e741d0840525f54ce62299618a63f4c5c2d685ab08ee431a98bc5a11432431c24585b28cd319ac33452b58c5a08542fc52299482063a334c7330cd244b686385ac9f4716849144aa5860a4ad418443b7876e16b2531c7430bfa18348964a1b9dd616c24e1c21b01f50aae35a82aa928304e40de49178ad60cac07d485d86c20fecab095ae81e3057407845918b2a0f4a200c6e314c50f4e3008aa485574ac45af83d31f4616443ae873b055e2a0c5be876b0f1e009c1d3825329022d5436d82ab08022da42ca861518562ca41fcc3fb07f1100632c86550c46286a155c4010556245c21e43d387a62d7a38fc6dd067a25021e9c75d055e3e8c5be876b16722a0c39d931b16d2180430a885d16520d844e181990e3e0f8c1e9471f8ed61ceca0d931e87a7066439d94dd07a62bb415b871f067a1ddc98b8940938718542ca86010ed6506438389c2a63f4e74576531b804e167c8ae93c5201211cc8635317905a071417349178eb20ca41958916a5c347649f491f49f471d747d192f4a5b3113c8dd4fa396fa2d7c3b5875d055e1cec01393772792598cb0287330b4616845b48b55090a00ec30a86db0bfe3e8c44a86f1121254722c8c59116e14b5e154970ea533199c829487982b200ea2c8c59110f21d741578b29250a1dbc6c38b7d0e8627545af4d878c06598c5aa49d58c221cec4ea48798b2221e41fd8d872b5d21e62c88b3916fa21e4942c5cd16bd361e4d7819916d24d5c5af487986c221e49c483e311d226bc49888b116d206645af95850b2a235a43cd38911e221a451f965a8b232dc454188790b224f9c38f83a71b0d1c7e36e82c915d91646302875d27c62ce4115928516be17342c8871f29f62da2942c75d0dae1b742178aec9b0f18145af85cd1b0e527a4eac9d5250a22528b7c76b22dd4a1638887072c4521e63ae82af16e221e45be876b0e862d7c30885cd293e1c448964879abb218142fe847d10f22b3a93cc3d72e7d49be2b99320a44b0ff47d647138e261c1cb0a520d87de5cac306819b0772242266eccdb0c1a185466e51af87be02e40f646738ce6441a63ec60d2a1131a63068292987f483495c4c27833618046134491892202e48274c2791ee471c4714c198e021c0c07d48599832309c60c885918d1306663e83e5183230fa354c6a9266d16462e68590915f22bc2f351a5943216b28cac0e5262d43b607290eca0bf071c481434383520d0a827d15d0b5a168cb5f4eaba0be413c287850d1d55413e82785151d5d417e758905f0a2241424f5d1a515f112468ae85ad0b66168c2d08491232a017c4f551ad8a0659828d2c27f15c5465646a8490a3270b1c369429d87be0a728bed26f06093b6621f922e80ef5bfc9bb815d048e16cc32c865500be14c42f68076803b007476c513b803a5352449c01d11252ffe00e8bfea1cf007499f50cf803a4ce2775c01d1dd5431e00e9192954f00745534e1b803a386a218c01d086140ce00e9032a17300748d750b7803a4ff24f2c01d13c9037600e80dc81e7007407950ab803a5d72829c01d2d6d400e00e93808c5700743154ffb803a46b27d6c01d2c790d0e00e83429e730074b98497d803a25f2798c01d2ae53cb600e90e69bb30074b7343fd803a0ff26dbc01d2d81160e00e85829ac30074b644d5d803a55d26aac01d2c69354e00e96389a9b0074b044d4b803a414a23ac01d08e9339600e94aa8f8700743e14cdf803a509a66cc01d28092ea600e942a957b00749a7423b803a08ea536c01d25ad29a600e92d894bb007491240fb803a03ea50dc01d217100ee00e803a943300748554a1594864dba2c8c60b0b211aa688186a894074c6c2fb44a18dde560a232c6672e510f0e07a80e30696280a16ac3e5219d0ae61f29472853b1bbc05c830a836b0f5c8d241a58592579c16d40c38ed61db46728a5d0572167c16a86e50cc221ec53480c309120a72061c01d0ed629743b68ce50572167c16a86e50cc221ec5348abd1432286c50a876f19b212847a88ba90186028c6a981b50a0a141c2f79635200635341e98ca703fe444c16782cd0d920cf46aa803b1ac23544094855306460d340d280fd232906d600e859f0dca198443d8a6925864c942fc82cf059a0f0cace856b036a00ec382869708f61192534c01d07b206bcb3085072c7112863b58cd90eda33942cf82d50dca198443d82b914362974acf85f326f628042838abd06ce0b3c25090b71752030c65380a3067a0d246a8487b891e52c42d844a1803a54ecbae42d58ed61db4672859f0572286c52e8ced10f6140c9cb8a2d2cc206d47a882d514da29a4521805b09410b5600e82d50916529243dc76b0eda339452e8cd910f633ac2c385731b6e337c689d5e32cc1337e3b58cd90eda33942cf82b914ba3d4455e8ba90146356c43fc0c3292e016c2d8487b803a1dac66c876d19ca167c15c8a1b14ba36dc3118cdf10fe3d4455e8ba9014621ec8ae8d132bc616ac2fc929b292e018c0da8d5d1a9600ec2de84531aa921fe2cf83d9035e598443f86c3079d36de3b5876d19ca167caf185f297e7) (q (ReplayFast.packedGroup 6 0x1b1e3638c1f185d546e3708c7caa330f44a868806aa2b1824378934098d70494635551387961044a86c3cb04260f42a02c0b700752f0e36e86d9178536ae2d6872f2cfd246648c8daaa70b082c65a46bf8cde1afa635d6eb069930a6b6595489837306c1f783e918d5306e60d83e7185147f69d6955c9feb564c29e46bf94861afc04c8e1e9c93521c86785f49a435afc05f80e3108d331e0d785a50a0e17e2648c0f92b0d31b634586891fe9313608f858c8d8f324466383e518b91afe52186c70d7e03ac690479b8f36313260ec74d0f0a3924485479b8f360fbc60e8c6ca2171dacb2450e39c2e41dc260907ea13f116c2518a569d9b5d4c1824d418dce4bc487186cc9a73427ca8946ad8d5a350269ac57f0dce14fa699c6db0db2342267ac60519e932e601b8cb89a6347f46984cb98a0e32e2690c66d1c3e442c3824d158a024bc23cac5950f292ebe36e86db0db22eba204cd1508121aacac2940488131024699860b1a41345668a86ab270934562048d388d3b345434e8d350c16348a322c5750c89387628092c29b5f3cbc82283751fd9246648c8ecc8997132c26d84cf09aa38722ced6db0b3a36ba66ed50d168d132e66e84cb09a638b2a89ccd70ae633a2761c6e70a79246626b84c11d851ae635c8918aa1b18445a7550baa1637b2705ce0b0d161a3482e4e0b9fd21a247f944ad804a12b248cd0591232382aa85cfe909823fb203fc07f0d9d438e19882d0a10f387c871807f0cda442a70fc6cf0da2026c5214cdda10e136470f42d99f623a4416c8fdc99b7337466d929d19d554260838234aa0f157432a5319824a4c6272ace552a0e548470446b98d72382425e8e068d73131435c5507aa0e12d470254fb813614e2a7bc1230b1953bea2893b3284b498c3294d01a84a33e42fe8d00959b180c2ff86071599536e11d8814a9b318042ff8ac095032a043008b66a9ab4fe48199052973f5bec5cf911ea8cf026404a94669b87052c6e154d3aeca1224ba882892275533e04c8095061553168618deca98307aca3e96a4a97351ac4bd54ad9a4a180456950cb8f22432a806c15d07ae4034a5690c69427284cba893172af952d653584e6a9630f5ca56c367058a0f447dd8806a917522ca55c77b29430f6403b548b848e05749d181eb0b664fc424796332df95226030828ea90709e40a59764a8df00e4158546581de01c414e5003aeca47740b0815920055116bb291dd02c20564509900282cb545c6ec8164a65f043c9484abfa88a2afa97ec4ad233b11742d5483b81fe20ea845c3db265d1d4e08292fc8e8b1d143a94ea781fe3a9a51ec10f147908ce087823292a7084c4a941a587ae0692738c08f1ce10e3e1c7908a86f31d2c1bc42e38e7e0b8a37fc6ff0d9d2a9e034919c883b181420e436586ca2a9a3cbc06f0f2d1e562fe8794870f181c1c354578aa6605241dc04b107522f610088bca8ab0434beb408583f60212665d70d19951f7e374975486430c843ef4a3d8a8a28f2119c1fb0465006e049801aa20f1dbc883517b8dca5b3228ec6e30a3942ae8bd90aa9ff75d5c7fd4fadac6e3eb2a29c5a90e712b3e2fe8605159d427655886011975333e667909ca27f44fcb02544f82ba10faa26cd0b0c0e2b626c3cd8716e150063bc877b060944fe0ae878f227e437478c435185f20d42615c5950c2a30aa9f9d4010c0e4fca8f1c78f23c5511e3c7825329014efe37593bea88b17f4560543f9506181c5aa543d832e04dc0ca543b842646d2a1bc47d0a7d50ae50c8cb18b5a32c486352b3ab0a4e125d3d1d92b6630825c7c1b3171e17dc39b9528971f06cc2fc4a7b971e2e9a204c4090c1a554232bd2b316a6181453d42418482195a912c3d5244950a665486071561509e233827907ed286e2448a1aa84b17fc3018d26a7774eec182541f822a0c22a0ac75d055d504e3789482a2d745acb0d540f829616b29bfd37f22b9503647b90b5274e0fa431b9204a80b57246985401959e17fc56153f38c0233da9e5c7430f094d3e1f48b4e8c77433c0d885f88c6718cc31d8292a5df197c013971b27e619f2955c143073d45c602e806103e144b632f94e708a6586a6dcc47b269d275630289d494371bac6dc946502b2286a3d5c6030f5637d2864c78f2191448686785f29f0b1de432c49a5943244b21d0d1711f0a448415583a103124e8a1d0d171134a3e1489082ab00ae120c1d0837f25564e8c0bd8c9688eb00e423a51719f0a448415589a52802120c97786ed274645c49e55401934a0aac7c2912109060e848b89282934b0aac7c289a522410e863768289074219f223ac037004a45c43768474a7fb039407c858ca2431aec8904f8585564f3c155865f004e3e1437697370cfa5c6c9a74f8585561b947c253f3ac360aa49a7c65f091e4d3a7c2c2ab2a56197c33e80650eb20a2c8b88f84a7d312242c353db8ad6194232bc6230cad3e16742961a94375c6c013867d0e661cb450d4ed19da23e140e28fae872751641c94475804e11d4801867ca7b3120cb0253cb83124a0a201c3a7080605cc1cd43a1804e0e840b89002a4a3084c928515facb2457a9ddd5a706110e8639a83a08d0b009c342867f091e400a1d0c72d07424eec1cf53bf804e5c6c2448db90cfa199486353bb9d0a5b8a9d6c0e701ee09529d2c3e72b154e4e22a90c69143) (ReplayFast.packedGroup 6 0x552ea6f85aaaa8309cc7664acda72e1a5414f8a2d1c5608544494abf959a2afa64acc951fb1529637393970a064e6a897cd3b0c06343a6a0c503225e52946a0802302e933d660c86a0957f2afc68a8cf4aa7f3064a0140f39c3e1b4c2b280f2a62f0b1c98b551fa186498408f853ea4e70b1401544e589ca49caa8cd0d10a712b0e374815d07be58149e49377090a11cc39985a314322b0cac15515816656a2a77cc0d08ee1404179853ca9d35c8cbad80faa9c358140ae848529dd536605a9540a8cb02d4a9f442988fa10a2a26c2c7053950361679512a7e7306401e539baa3e1b32564c501007503be05c83df0dce519414e80ef27ca07b416182c725fe04e41a7853b297a14fa3b9c3d915921ccc3b95317aa72280284fc1ab29d1355e37384fd0abe14da685c5592ab933c6252909e97ef286452d434386864aa25c7cf4528060b3c01d4ad982b659ba1fec4fd07f92b2628196a28ee7140c34a8d57171e1dca561c6e92b925afc17986d30d9e15942304a9b8072552a540d6a907f9173e2e78f2c93a30a340d949cf8a064dfa38fd317196118eeab59515274d186616495128b9f0b3c7d643bf8cce1b9c0d283bf0a0613fc55a8029053e0b1c01d863b183235749cd456f859e5462240c2b707790efe05b84812949069628182db034a1ccc1df455785924d9496493f707f913c654086052bd1125e37380d887d70b2405587032a250d666ec82da844f0e8435a92e906b206cc1138ca917ee31049f98cf086b3089c97486b517ee342c0d992e90d6a089c6548ac306b20e8462043598ed60d64389964486b30fa40a58cf122ba33dc13ec6152ce6070c149422787424ba4a608a9b0c0e4ba435a85cf0db61cec3b594e111ee2b64564822706aa0fa4a064227a5d206cc35a86db0c0e538439d876b112a210c48488610eee214c3ce9139173e51341ac882d0f9e27444e795211726028c19e871f28364dd417581f9044e0fac12d82bf04fa207c8df87990f8a13c424b856f0dee18642ab544d973230841aa837895931cec3b58895121221845648c4895b31cec3b58895121221845e68ac9ad221c34ab54a9ba5d21ad42e78a9b15462b2456c93f3a89a4ba435a93f306aa0fa48ae814b2a6651dca43d40d10692b6635a92e915460d5456486db15b21cec3b594e107d2503447b45cf874206cc97486b517c250a436d8ccd18620d5465989ff0e761daca7088f72c8a173c85a940d029645742d68ca1173232ec2c987330b4216cc242861512ee587c4d284ef0de20b3c36a543f89de0adc369540da16a21041bc53e1890a16ca977c5dd21c14b361b09352a4ab1dac3ce4d21874234828d9c6d90db62fda65cc59f19712afe5668abe8c77008431d51858dca46126dac66b1b6934562fe94d884831e3c1204c0d8cda34521bfc37f181938fe3b5940c93ab1d2c4ea4c27a3e64bba555c6db2c551dbe3b78c2692db1d2c71f449187be1242457c601115d016e02d896c85c31dd4170463b81d218ea500d48714010efe55583bea36307f48d9518581f24b32776c1851dd939363a58e4c92d304e44b447df86aa0d5c58541b38d6a4ba4a1f94c12b760e840d9918516e22ca458b91b116bd06ce97493e10eba50fc0d995bb2bb20e843b58b7116522a0c58b920d16d2167c8f296828367009c78182c90fbe0d1401292f50cce02ac96495c918320ff40d99254ab97212c95c51858dd23c0c27b9185012a02cc1a183fd25921cd452181ab2739548616487df2b3a548401080252756572439a956f2739572616d92c90a110fe61d383f8ab8354a431653e1a5d24f821a1c2c9034a495493c8565068556eeb0b943f87424ba4a1f94c18d6a2df2a1fc6b5287e0f74a4fc15d27220914a60543fa87e1dac39d95d9175e1ddc41f95bb293e2d7aa1fcbaf227e1d749f1876b162e50fcb2295bf8296478c78c90dd0b6556f635a8aecab77398c60795b318ad56de86e95ab831216caacfcaf316fa56d4584493187c624c26dcc65f2a7611ecad5959f1b7156aea35859f20a553be12394ef03e12ece36d8bb2a243376489051e7820a479a9abc15b26ad541ea83865894671ccc51955a5a7ce56bca2c95a4ab5300840b096beab4b557c1cd4db586c636d24c9c73b13250a96152807e94c715d45314bad8db61b745d64b858db61b745c255a38ede2cb2682cceb0ae23412501c5030d2a0b6c52b856b01ee280a37fc3d705921bfaacfc2c71e264b0c3808508ab3b1f7c02f84f6ab33085407d5593832e064c1058176ab17140c34a8a57290a157c77c5587855236d4ade8c7502e64e1a6d6c2051b5956166918acb190648346255583858e1bfaabad5750e7155de04c809501be03acbb3557584ee2862ab9d3fd25fd1aa633386a8aadf3eec0dc445188a246ea1a8c05d06a152b6a569670aacf1b6c36c8ca8a3cb1b6c8f25561856e554627792c2aa9f1b7436c8aecaa8f38e432855458e661b32272ca6b09c954de3728e85056152b62fe860316a12b7e19e8ade989b1394274855918992ec636e86db17612b3e56794ac985f5afc617914c9bd71b846f5552d8b0614ea71cd6a71c71442639e91089847308c69f4ac18aea15c45605525858e3b32a91c7c90fde1962a90c7df00b613da11ec0430479547e2b58a56a96b52d429b4d218d62317a617c05f1a41307e36e86d91745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x280448788cd1c9e1912500cdf50f0e237c37883e324f22ca24f8c52321aa375c94d8de5297a45724e1cc350d6a2e624cbd2d3183121ee9a78b0e90bb265c79b4441a15a1c24b48442b8c2256246fa43fb8bde28321fcc55d13850e6e3558bcc87170244971428b8bba1892127c5df1179092668694f51a1d052612480fa80a3052497493e7059e01440a486610dca0a2c3979743049d0a2e1ea828a829301441ea93e7059e0d84b1383fb2a6a0524ba1828d0366014437393e7059e0d84bbd95af07f604fc1cd872f0e5a0e2ca5295a508565764564439b80a20f549f382cf05170d84b139438849f21ec1454149a7ce0b341b0977b2e860fec1d383c307f210ac0a489f1087a5694127850501f505261ea836107f60e9c9f38051059e589c63a937727ce0b34ba1834b024a0d841fc83fb07aa0b3c0289627074e0524ad7844108563d5453586c922b60e6c09f8c752b4a562c50096391bb634e21fcc3a707f60fe2215c3fb07aa4f9c167836100a2589c1d3814918ea5d0c9cd8a570be6490c4f895a480a34f9c1fd875908560e9c42e89f100a24e424f5c16114312466af88b7a8857199c3ac92cc87f31de4215834b049e0fe2480c21b19b10fae330953d07ae0694164936f05b638747d68d552e924e742ab8fbb07d642bc94c46ff8dda19841ff82c907ee1bfc14f959c86ef1d341bb96b511b5216632f87552c3652bc07c833522265562409cb4307db0fb446f47df95365722381d0832ab11ae6b4b92da80e31c0cb4596591026087c2cf86b924fe4f4c3bc877b0b665dcc8278485120250ac55f87df00e2099ca0f47df991618945d78c370e7a1ddc41f88590cf648743ef920515c20db242cc73d081648741468fd1240a2b8235cc59f2d1618942d187032e0e596410f85a10e6e1ccc39786b909224eb4876845f2aba5accbb995930302062c42c8d1f1732438c61e485992020b4c42c827906063234b0d4859a75a5574480862510b21adc66d4859a1da5acc4f5922110b2438c77e8e171d76417c7bc485990b22a7c363879b0b963b5c9c0891893d73f647798fc31d1a3f447ae8fd5022202340ff83151bc201bc2a296308d73167cb4586250e06596414686b9081630dc5f689eb10b2336c7e84bedad16204c5f685870246557455093f2986f102c1a486251a3e2e64576902e97db1ae4ac9968b0e061cbcbba818b0e6e1cbc82793ad08be3c1235cd659051a1c0cb4588130b3e1cdc399872f075640f4ac38bed0ef64c7c776904f0b0e4eb422f86b88e071cbcb27870297db0a341a4862519b6409c7e589eb15d91c0e381881317da167c399927f0ef25554870933695db2bb459c4bed8b461ccc2d9848b171d1c0e40996592d161cdc378965b186e2fb498f87030ef6502a61bc73724fe1dec2d9848514321c0e381940c97db087c2cf8cdb17da30f464e8b4119b6030c36f8c3719fa06846754c3781860a4c61d87ab186d32760618c9b194e327464f86df0f5530f661e8ca1052633b25f6c73d0e7e2fb2b2dd68b0966564c0c585a10966586425987012aba3c12ac9c5a31dda564ab2cc8132c931684397873306fe586c2d187370ec616cc3bc82952a55204eb4588132efa51d25cfc869107e214c5cf564387ae0b2496f4bd597aa2f6a7ffc289050e00ea4b2c96517293c867ff85bb1e4158fe0838082ac7b0fbc72656399fda415cb6c9066a56701bc049854b23791efe18987bea5031de429f4d318ef61de41a491eb0f860c2a617d15d0b5a16cc2d18c2e9a3f34c49598d1e93271dac4c949599fca380c8208ea912b2412a2cec4cb25021672b1ac6e71406562aa94d5290c5d58b69ce873505b553be14386eb29de431ca69562b9222237a961d4d90521461696191852839550e3759542a5cb09fc97250e584f2441a324c73f0c910e4e28a90e51181040e0819268854b51641528392a49f4ddc3978766a18b150c28690a2878b0f149ff4f2990d6406a792d1a110ee170c2a890c5123d34c69598d309b9740ec6e58f290b6e3c924cbd24f132d487690e96c495cf2b9c19e8b32a46b03e491a4eada97e14226d2cead1b4a1304758545d8abe1c1269fcfe90aa23fc2576c33d15d9324e69f8c23266a324a7abc6652c3e16aa038c0711d993b86185807180e20c32002c0051eae0014a2e8ee0ac4f5164b7183caac4716ac23d90c695832b0455c46658dda19941438682ac3f1ccca9d8a18a83f507c9dd5541a20a5502955d2ab0e7158264d28a1908f616aa2bdc57f0ca24b742bd862eac0309e415b82e4abf71b745c5535389de57fa6b0c6610d2932e62cf86e50cc24d4c65c887b1ac157e639f8b02abe711e42468d608f2b182c3ca5087add6421aa70d66329564f24a7049c18b2a25da450c73d114123461649365083a0f8c48887868cb70d5c3a586050ed6066c2ca9419123a1bc445988b911a2214c32d89c0ab4b56943ac885cabd3598cafc55dd95aa4594aee55a38f161d92ac7d6631585282e50591e4a72719a42cf93c522ba4ddc80495d12726563a7fac76b2b453be67fa858691ab056452d45b182c223542d8457b8dce039c27e857b1df1579e2809738abc71cf436c95a8abb75a6c6db848b02c216caaecc3dd048a2b62aebc5751c9957363b59700ab770d849b255a98e9e1bccad4417580ba05d2254d103095214f2ad4c6112215) (ReplayFast.packedGroup 6 0x45c7f081131bda00747f6823d1fba0c446f087a0847b017c7f581131bda00747f688f5047a0bcc8bd828e847b37b411e8fb091eb00747f687ad10ee37849164583822a3e440fd81171fc201bc00e8fed0a8e03f447a87b124d21c3c2c148f5822a3e440fd81171fc201bc00e8fed0a8e03f43878ff30d923f749348de7237223d26f3c1151f22044c6f6854f00121ee247ac01d1fda045c7f0870f1fe6044c6f688f51bc31a1ca4242a18542254e74881170e4b37847f042a19fe237f41508feb0e4a37b408e8fe1062e0c442c1c5831fe51c966f08fe102420a847f580d7003a3fb42a3854f01fa3e444a987ad0f661edc45d8803113e15dc28590e10bba187437c8a6b1fe61a447f785f10e4a07147af49538a9e451a150c01d1fda151c2a78de7113622643d888850f760a847f08117023a116474842a18a9e00747f6831506223f947ee8e1d1d22254c7f39147054237b24a9d01b256e17742ef81c112a63d7a70ec54f022646246f64de78a9e00747f680fd0aee143c6f34dfd803a3fb40068de79d22045c6864de1803a225e38b8fec801b00747f68ff10a8e153c07e808d001a3c7c035820511061f3444b88c50aee142c2878feb21c2177430d8db38b763fba006c01d1fda039c07280df001a3e44c028d0d8e2e3f8267ecded007e00747f685470a9e143c944400d811a00747f68ff10a8e33f44358085001a34347f5850f09e934360348ded010e440a67ec54f003a3fb407e87ad112e15dc28a850f1fce3fac88184df1f3a37b22a7c01d1fda039c2598fef099212f47f3929f1fd1088677a80a98aa63faa00ec119023e3a446f69201023e37b400e84db1fdd00763d787bb0f5a473c1108ff3023e37b408c8e91007e048c7c881251fc203f42a780d703f607e40fa81f71fe23f947af8f1f08264ca4bcf813f0e2a0ec47ee80a91fd64fec2888fb1003a3f9a2a7c7b310061ebc3dd87ad0fce047c6f681231f22046474881251fc203f4072854f1dea07246fe933d045e3a9c7d882d3082e3f74a0e82671fca0ec49f7927b1ebd154e0e081c51ebe04e46f3454f8aa6153a676d48d1ebd20ee901869785ae160e3648fdc8aa71ebc3dd87ad239e08847f9811f1bda048c7c881191d2204947f080e30d923f741888ea705ae07040e282bd1ebe0ec4a1e81b68a9f1ebc3dd811f1bda046474881251fc23fac2a98fe90a9e13747f3851126664f046d982d305ae19c47d894891fb9153e7f585530a9e3fa22a9cfef0f5a21dc1108ff3023e37b403481191d2202340918f91024a3f842a588cf1f3e51542db86871fca4b1c7f8454f9fd61ecc40187af0f76047c6f681231f22046474881251fc2153c3189509067a4ccc7d28fe68a9f3fbc1108ff328462d0c34b8767168e17345a6422184423fba22cd1471bd9088622c8fe7024a3f8418b811f1bda01a408c8e91007e02340918f9101fa13443dc87ad04423fc42aa81fb1105088607e8125023e046474881231f2211647f38ded007e13443dc82210f5e1eec7f0854f1ebe071441d8ea7014a1a9c7f58fdd05a63bd403086cb0d8619f4147454f8f5e1eec3d684591fce04947f08317023e37b403481191d2200fc04681231f2203f42a7945511063f940fb8f1f027e02a42888feb0bde1c540df81c11d4e0f1c7ee40a98152029c16b81c1285e3f722a7c0e301ca037c2a9854f1fd23faca5d85ef0b06446a110c7b510661ebc3dd87b11fc20c5c6f680691f6237f46d9927105ba3bd428881c1038a0d047f58f5f044204e4a64948d0aaa3fc222cc1251fc20c5c08f8ded00d20464748803f011a048c7c880fd1f4a3fa42a98fef098a1ee43d687af0f6a515444187bb10663f940fa81f71ebe3c7c00e8fb124e20b741108340803b047c0918197027e047c09180e301be4a3c1c78397216e1164135801c994f3a14b234ca18e7a4f4264fc6f10e05327664e92e88ea31d441f486f329e13276281918498eb1ba41ef830d24ee02cc98b4c3d867a4ab2246c6eb0eae528cab1865f091a57cc39c90e71d0a430223ccc3b02b211e4330953d2eae3ffca26803a88f311e4af34c3baeae534a61bc1f9110530d61ff83ea97db3d6487786d0959306bc0da937a9587447ca4191d8877318340cd83b894471bbc6ae946502c9282e374936505921cd403f4a018bfa38f24c9c74d07de31f2406c2b72aa2179a32dc76b2ba519163b583a1162e0fa438989930e1a288a211c64516e2108c5418b5f0c22196c4878bed119a2ce42f28b55101a2de435884a116f5203632d890b11d6589461a465b8c221dac6fa96510de22de4374933701562ca4581873f0cb62aac5b4850316a919165b88b5f0b9a2dec322965114022de4b128b388c8b2dc45af85cd16f6108c54186050ed624245f68b3907b6282cae78b0288472dc45af8971084617342e58b7b16921914561442396e22d7c56488cb118e23ac85a8a01167220342118b7a95932dc45af8611159217945aa8c371bea59443788b79005213bc2818b690b2a1c2c9ca4c3796f62d7c5b8890b11d623ea5f6c90f119a242c4758b5f16e22fb45418ac9186b23ec5bd4bed921e233448487f30c221814b96822b0b96190c5a4856d0ae62d5437793d308fa052cadc4ac996e22d7c30889710c8a2d542f285cb15862d22322cb7116be2df430896631692172c866878d1672)) (q (ReplayFast.packedGroup 6 0x45c0008f011fd23fbc7f583631fe215742c64363889e16dc42d81271f221f2474842d1ae8a175a150c1170b0d08f634e86b51a3d049e262812683ef3b6c7af413b898a16f4093d257228d045e2858fef2d36045c7f393c5024e12cc09d84e11bda01140fb817922323e447f886370f721ebc3d9886f115608ce23886b50bb507de6f680451fde3c7c0ca90db0fc63fc47af85bb1db61f743f2886f115a07dc238413b9fde5a6c08b8fe7278a049c2bc84b30a163fa4225813b1e3e16f43128ff11e4a21b4453846903ef1ad42eb413b82f23e4442d91171fe1049e9578fe9096e2d0c2de85b71e3e3fc410c90d8822f5a6c7f7850b0a6211f42918feb022e05ec9578fef1fd2130c78f8fef1fd204862de8b42822f3a446f692af1fd21314227854b228e1eb443b886b0932460c2db85dd0c4a3fc2081cfa51fd103f637a8ff281af4d1c054c70b1fe50126195856524c9007616991e6801b15242a38ff31e623fc2003c5150f8100064a980011fe20a847c881fb003a3fb431c85470a9e03f40068577113a200c11880491dea0a847c8800701c607040e28582801b00747f68515001a3f9a024c01d1fda00047f882a11f2218e42a3854f01fa011c0e4813b1fce0034b3c80a6801b001c00e8fed01ce142c28794cb1fd5001e00085dd26f2001c0e0801d1fda00047f885470152038c0a28c11036e3f941e482071fba00347488113022e04546f68fe11f22464431c841710065422006c0a9000e07046088fe5028a038c0db83c91fba00047f88207003a3fb42a380fd001a3f8408e8ded00d223d4bea400d8152001c0e0814501c606dc1e48fdd012230447f2831b00023fc4103801d1fda03f40068ded02363e4431c80492fe9003600e8fed00023fc42a3854f007e4be2003c01d1fda00047f880070c6a3fba003c1271f22046c0038e9100023fc409080d7001a33f47f481031fd5048600e8fed0a9e00047f88547000e3a440938f91023637b40908fe1046602a430d81f71e3e0e3c7f28315047908ce3d088be824f00747f680011fe2151c05480fd0c7207ec0938fe5071e3c7c0fb861b118a201411841f7800236cc7f8413b8a2a59e495b412780023fc40fd801d1fda18e40038e9101fa08c4024c0011fe207ec00e8fed0c7202342a3854f01fa1ff440288bb113e18742bb87810a1e3fcc7f586c906360034441806f1fd1001e00e8fed00023fc405480fd0226045c08a8ded1fc23e440348639000e0e3c7f2843d082e0c5411987fd024e194c4fd4007803a3fb40008ff1022a3e4431c811301fa3c7c46188010f621462000d263278a3fbc1b18ded02263a4408e8fe101520e4c7c8813b0a9e00747f680fd01c618f402481c1038a154c7af8feb0e4a32142a191e707620f2400080071b4e3f72024c3631bda044c74880a907263e4409d801d1fda3674402889f03ee012422984551fd23fac2878a3c83ef00747f683931f2202a409d8d9d0ffe1eec31e83631bda044c748811d1fc203f495f80a705a2143c22a8fea827707e40fb8fe5071e3c7a024c1131d2202a4398873701be01240238fb11dea04ec6954363872601e41b181948aa707242a94807929a3d7a1b1c0790726065c05480e3028205dc1b18361071e3f941c98f91297a3fbc40381c126fe498a403c1f9003a49247f6439381be039c072839285a302a407280df05a60b7416b8fb11fba09a40328d5505a11c9605487350e621cdc07282d305ae43dc7ee45199bda153cb1f423d9bda00fc046854f01fa2582054c95301be039c11e80e501523e441c9ccdf0e4908862a18fea815314646f6803f1fde08f42a7801d1fda18f43dc87af0f661edc3dd8803113e3b8c7af82211fce02a4285850f072502a62a7801d1fda03f40718dc7014e15dc77a85430151088628c8ded1fde00fc2a787b90f6e227c3d787bb003a3fb431e823d01c6145495b90c51b8e08822a9c5531de91a5e2de817b1e3d160e4038f5e8a33047439244599ebe0e4e8b48fea847b00747f68ff1047a18e47c882a182421c9211ecff105423fa411e8e9108b23e4408d810319fa3faa081c11b1bda04847f08393003a3fb42a3854f01fa040c2bb88990f761a5c479410382423f8408d8ded003a3fb42a3854f0a2a1b247f38fdd02061e8440f410385ae0c4403782bb27ea095c7d889e50f42040c10082051ebe04fc78f4459811a01bc00e8fed0a8e03f40fd8459237a23d46f6811d1a1911661c9801d1fda151c2a784591bda04747f0831506223f947ee8519113622648dc88850d923fac227850f119e206427985c31ebe177478f83c7037d14662a7801d1fda03f42bb850f0d923faa22cc1fb07261bc400e8fed0a8e153c07e80e71aee35e447a889b117e15dc285850f0a2e146428a8feb1fce532c36485dd06361874b43861a872700747f685470a9e03f47f985831fc204746f683931fd6143c2bb88f511350e4e7f985831fc20474090806f08b2160c7f081211f2207ec08e8ded003a3fb42a3854f01fa039c37a86f907263f9c47a889b117e15dc30e850b1bc31774a6548f58a9e1e863d8914688b33e44046801d1fda153c04287ad08b1160e00e870f1fd908f61508fe91fe200747f681171fc2160c11e870f1fe508f67f581131bda00747f68ff1051e08f47f3428fa18a22644429180847b3fac08a8f9103f6) (q (ReplayFast.packedGroup 6 0x50ec7f9400d807e3fa40048fe71fde057402586310002003401b81391ebe035c0938ded008a04f47f680810f5a1ecc8d088031db64a9c1b18ff10afe192c3e38f911dc63a4209ec1271bda003401f8fe900123f9c2388549261e3fca093c00d007e3fa40938fed261e02a2093c00d006e00fc8698fe881af002402acfe7099e3fba006c0091fce3fbc000800d0966134406b400d82c600fc7f480090096003402a8ded0b564f1439787372d9e3fb432991e3081a03d48d58d0c80ab01e40ca400d80123f9c0ae804b000201547f8864d041e192c7f682a1030a37b400684711d221524b0387c71fe60bfc449954b00b5015602a8f5f1fde012c31885bb03aa4a9a02ac00900aa4f143f14055824e3fc47f785bb007e3fa40048fe7009618c40008f910ca601546f681210f6622ac2e9405580aa297a093c00902ba3eac2d54121808a1ee201fc0091fce3fbc0ae804b0c6212dc2d5813d007e3c7c2de8ff9114e21dc8d08f25119e3b6c7f88ced1fd500fe0258009278a3f9c7f784b702ba18c400081792abe3e447af817b1bda0114083807d0f5e1ecc437880329f23b8c28581cc80133fbc0ae804b0c6200040048fe900de00fc7f691351d2202340b38feb0a9607dc0908ded228e03fc09387ad0f6616dc2de88031fe23c7c2ae864b04323e446148ee31ebe025c9eb80fb26860c3c61b8fe4824307dc0048fe9007e3fb47f784e302f6048478f41f780123fa401f8fed1fde13142344167807e3fb40048fe91fde43746f684c5007e3fb486e8ded02ba44d474880091fd2451c3d9880311563fbc0ae804b0c623fe42e98f1f0b6e04dc0bc8ff1291a059a01fc009007d059e7af8ee31f2100fe0ae800102ce00dc22a969b1fd64d2c748850f001a00fc6f641679fd23fbc25e803f1bda042c0b383651135059e0858fef097a15140258631093215dc748850b03ed00fe7f48fef097a15142b6804b0c621a5c5a185d308fa229c43b8717119e127c7f08feb1c1623e4926818514cd00267f78453001237b426f817b1e3e0d8c01f8fed07922d0a01fc0091bda114c869400980123e947f6400980123a4401f804b001a142c2878feb0136158487080a90ada000438b8fe1065603ec12091ea801b3fbc26b91470f6e227c3d9880301fe057402586310aee151c2a485431fe23fcc7f5948d013620ec7af8fe11dc600347c840099fde057400087c7226a14ac2858fed1fd6150c0b38ded0216135c24c889b11321ec4442807d001213d20b3c0630002137c044403f88a63fbc0ae804b0c620004094813702723c7c7af81fd007e3a443e391351fda0e8c1b181670fca227c24c8a411bd912660ae91351fda00043e38fef009618c408584d704410e8e25984df1bda042c1109231113500fe09b8f1f02723d7c0fe808f00d600bc2298fef0002126425984df09ba37b47f680ff228e00fc3d681c523423e449538ff1041e159c98780fb1fe60c3c1d14499826e3c7c09c8f5f03fa04a47f7804b0c620d8c0b391a9221a20043d98ee31f2206146f684db228d11c60ae804b0c620a849969223214511a686e8dec8443142c29582210aed029e07f9147014e1ecc7f8880326a111667ee8ea71fc100fe0fe803f09b210f48a3850b0a1e1eb47f587e723da177492680a88897137c95e443da28e03fc9794437861e03ea040c0811bd90e4e43b91a10932005c0b340a7821e00fc8a387af0f661eec40180a728223b8c285845886cb48c46f642a18002142c28a81cd8f8e3a4206bce7b1bd9012e0a5804b1fda3fbc06b83651fd20e4c78f83c9086e37b408582a108a610f40ae819517d62ae410f83630ba6229c45591a10f663b6c8a392952a0207321b1c5bb06c510f61b28fe90542114c0258fed1fde035c31a8363a5763fc2150c4371bda012c7f68fef01ae0d947f48fe7278a0d8c99687b7113e4314150443781ae000473d43c98002132426b8fe71bda018c04443939fde012c7f6839309ae05ec6f643939fde012c7f680d706ca3fa41e48ff10c6a0574881839287934af49e2911887273fac7f8937d19c2557c4dd43659fde012c7f684bd01ae2d0c2db85bd1fe23c7c0af815702ba05e410c92cb1f2218f45078625278a167c1b294d519ce18b4675856b27bd07de8a387b30f6e200c44f81f70b6e16f47f88f1f02f23e4431e8ee3147a3d7c28783fb1fd507de8a387b311561eb48d081270ba63fac31e86351f223fc40bc83fb03ee3c7a06bcfef00963fb406b8fe909d606140bd8f911e3e18f42de8b5c81af0e4c1bf876701ae5a7a1c9d3cf02ba009c7f7804b1fda035c27693c5030a3e4431e92f5094a431c1c991630e5e0f2437384370a7e537c8e08d0c8793301429c4393a1d243847558d030d6a33fa06bc15d00963fb4000847d0b5211cc9a584df1d22035c2598ded228e1edc44f87b3115604140138cb11fde35e4253900907263fc42a386350bb615dc35a87110a2e315cb418c0e8727486461443638c7a18d47c891271fe10a868818fea822f3fac2668045265a143422695028097000408b82a11fce012c95196c71fe23fa47f784b70b6e2d0a025c2a11fce0d8c7f5844d022e00042598fef02ba1f1c748804b0a2211ac436887510ee1edc8a38ded09c205ec7f492751e3d0d8e08b800106c50a8608b800105420d8e2ac858c85430a842718ded0966) (ReplayFast.packedGroup 6 0x12dc42d40a78a4e17bc10a83fb04be00dc012866d03c2211c05f86e926de437c8e8401380123bd404e804700263e4408081c902ce3fc40538f5f020a3c7c94886311ea904162f782410e29029e0098f9102ce3fc40048ef50392001c0b68219014e1f5409b40a790020752009cfef0136002477a81051bda03fc1018fe9098a451c0098f5f038e1a9c0ff800702f23f9a009c10509de029c7f885ef21b613bc08280a71fe217bc6f68fef04063fa4262856301fe3fb400381c10e2a43f40098f1e840713bc08280a71fe237b400482031ebe0e4400381c10e2a064a101c45b00123bd40e383f306c90416101845b21a6080c1038fe70ac202747f780091dea3fb40038515038e3d7c0bf8f1f220604147f894bb0bde34d487e4105820a151c2dd82a0840f0004bd242039fde00247f482071fce3bfc7f684bd0405081e7f48fef047e05fc78f80091dea12dc103820305af43cc7f8423f801212cc1018eff0b65081e494910f1249080e7f48fef00123bd47f68007020a07040e38f5f02fe3c7c009861f1fe218d410340138b7a15140048ef5000218c41038ff10bde10c4326948d24560c3c01b8013141a080c92283c11fc9081e2de812b0a8a08147929267114e1ac42ec416789de029c0048ef51fde04040fd81c90c6e001c1188eff10023f9c8dc892502cd029e6f680ff002d012e004852708b1005e7f78feb00123bd46f68041002e3fb426b86350a8e01f43d687b30f6e21dc455889f0aee142c03d804b1fce249422c8fe880f718d47f585611fd216dc2e9404b9fde005c7f686351bda135c2a380091dea010403e87b7113e15dc285915d299501266f68fef1fda135c0048ef5008201f43d691a112523c7c00e803f09d500760048ef5041608444038f90802f3fbc6f680010ab2005c2c6855900123bd402080010a16149c29185251d223f9c268807d087a1eb40e081c9038e21548d08f911ebe24a45ff94e51e3e0c3c20a8435084e4ca47f08fe5076220ec10383f50f023fca00bc009002e148c2d940178c6215643048fef0136002477a8ded0082000403d87ad0f6621dc8d088bb115624a478f80171fce134449285db1fd2438422d8a6b0bba199c1d093f11ebe012c78b8c19047e3e4200bc6311fde37b486a85dd0c12026c0048ef5008200046eb84dd1fd234fc2db94570c363fcc103927d1fc9001e003801700ca00746f680491fc23ff416982d680930074003840d05a60124259950b08a6490c8894049803a10341698ded000e005c03280091dea0ed40968f5f012e04ac78f800b02523fb40828047000210f48a3850b0a1e1ec47f584551bb20fec1338ff11fba151c0538f91009210b47f98fe5040e0e2a00ec007002e01940048ef5076a04ac78f812d1ebe08447f68047000202240bf84b31f223fbc31e870b0e2e3fcc7f088f906563fac00e834a802f02740008fb1002e0b4c16c82dd28423f8200bcfed020a002477a8047014a1ef48dc800706c601641da812d1ebe025c0958f1f002e0004044817f0966137c7c88fef1fd218f495f8545093607e40fd8e0b1fca29b47f8436386c610366f68fed1206135c7f743b59fda002477a80471fde0ed41e4840d1bda1f4c8a342d785ae48247ee436385a60274000836328420b62206c00700025e942064459a2ba4382206cfed000e3fbc1da83c900123bd40238fe9081a142c0a987d10fb21f9c45684591fe216dc31a85d288b311540048ef507f643d47af85dd107a4a1c7c8440d9fda04140048ef5008e487a1e4c4bd07e63fa21dacfed020a002477a80471fd6143c90f40079fda3f9c00384c91fdd001e7f68fe700123bd495b87bd0faa0414a038017000d0d9604d80091dea011c8a3843d0a1643841fd85dd03fe3d7a1b1cded1f625a847f040a780123bd40e48639014d0a8604680091dea00040958205234e5b9418787dd17fe1eec6e38f9083ff002477a81c7025a1eb43d787e70f76068c0048ef5038e000410081ff1fe23f942b18ce517521162120d78d037d07de0048ef50256072402387db2e6904de0048ef5038604b4a03813683ab000485c855900123bd43f5927b03aa3f843e18329076907560048ef5025a07d43f581a30bba04341188fef0c62156431b86271fe1073619583371fc204f47f241798bba43520b6c21f001206420b3d7cd1fd104f6086925a826f3bfc7f3412780123bd409685510b6e22f42ee90d51fce035e4929655280d012e2fa84b10e5e1a82022c5b71fdd00fe01380010e2e1c2c7f0816d1fe500360048ef50432083c10a8f1f1f223d7c0e188c28013012c004803f1fd2003478f804501034f140bc865304321032022c03f1fd200247f3855b01ae16ac39787372d9e117c6f684b3008a020206bc03f1fd2156c06b9113007e3fa4004919c81af1ebc437803f1fd200247f3815d0096000425984e10afe37b43e39123008a3a4406b844908b612947f58511224a11b206bc0270096448c2bf800d1e3e04dc0048fe702ba035c39b87310e6a3bac7d88681044e19dc5bd40d7807e3fa4000815d009615fc3e38e91004e1ecc40187b10ab6003478f863102f23e447718f5f2652035c9f892c50eb24cfa06bc00d1e3e012c73e830f02ba4ca4000803f1fd205e47c884e11bda15fc3e38e9101fe02340348ff10caa07ec3bd878f237a0b342aa95df0796)))) (q (q (ReplayFast.packedGroup 6 0x430c0048ef50256004c7f5854d0966138400b8fe8819b44343d9800924d63bd2006c00d21ba37b42638102801b3fbc006800b03f6002477a863708d2029602080478f72472ca61400d80123bd40e081c9226a3a42005c0131fd63fc4005854b0a863fa47f6812110ae3f9a005cff1001600340668fec801b3fbc00584db1bda003486e8fe6801b3fbc267800b808e3fcc0528fe503f23fbc7f880131fd6024c0048ef50002002c6f68041020e1ee40a987af0f660c5418d87bb10063f844498145001a0854748863d1ebe0bc47f681c30d4e48bc7f3400b808e3fcc0528fe51fe2087c00480010202002c082831b027a224a005cff100263fac035800b00de3c7c7f481671fda112c7f3850d024d059e0378fe90012215c2708151a9ae4aba080cff1043e00240878101021a3fb47488fe1012a037409ec219032104167f880471fe615ac0528fe503f23fbc0098feb0126002477a8001237a1f1444188710f761ff40a28e91012a014c08281c1038602f47af850b042a03ec1958fe1082e08d4318863d01123fb486884e31fd209847f3410583f2004c7f580930f8a1eec44187fd028a3a448de8871231e04f46ce86311fc23fb453b84e3020a3f9a0a2c1f900123bd40e480c7267a04f411782d31fc210548ba4047814a3f940fc80131fd6024c0048ef5064604847f381451d22011c08080c702a211a40a9c06902a505460a28e91018e04847f38fef1fe2215c2618fe8828b04847f38ff10002051425980cd1fda157491791350a6205420a2c0a51fca0c8c0fc80131fd6024c0048ef5028a37b40348041020e054e8bc87b8828b04847f380a51fca0c8c7f78ff10002112c7f4806f028a3fb42ae922f226a14c4271815187be0e2486f8588828b07e40098feb01260004087863d271e463c44f8137838208849a5412780263fac22680091dea013c235886d10e621ac3eb84f302a617740e081c32abe3d7a090c0092cf904160098feb089a002477a804f08de11ac33b850b06a23ec2054c06909a2041c8bc8120814b087c004819700123bd40528fe71fe2004c7f5800101523fcc87f8a6d1d22025c2888dbb025a3d7a054c0091dea02947f3804f1fe2086c00080a90aba33647ee821f00263fac18e810514d2025c04a8f5f03d230cc74889130a22549a082c70d1fc10296054846901523fbc05284c50205029608380091dea01047f8821b000202a42ae8cd91fba1ee43d787bb020a3a440e480a51d4e0b4c7f08329262904163d7917f0f5a473c3d8810700123bd40208069043600042ae8cd91fba0f8c04a922f226a29b41fc8a6905a607047f9830f1fc20a641c582bd27ea00540fa815081533fb40008ff1018e3a4404a8a6d015103367f784b3099212f47f392bd1fd1031e0048ef50392001a05fc8850516406a025c02700021c5c3858fe1122e3fca00cd2b50c49005e48f85c30fca220496740138012004c748804b002e3f9c2958458802f03340e0804b08b6158400b80191ebe02fc7f8820100123bd409680131d223fbca0387d123421f9c49481a31e3e177428485271fda206c06340cd80263a4409b80168097004c748801700a602fc7f88fef00123bd40008fe90b6e012c05e850b0a4e14ac7f68fe7093a59a4130404b817e3fc47f78fe90b6e34fc0048ef500323d7c09680131d22070406b8fe70a563bfc7f68635117a17749268e0b0d465ae468c4017817e3fc400c8f5f00263a447f784ef000237b400b810502123fb47f085590a4e012c1a88fe9098a03340e096bb024d03362db9135044e3f9c1688924818f05fc7c840bf8012004c74895f50bd6029e00485ac810b192c2c6407b80420da49ce80ba8033004c748809b000201ec7f885630bde085407d8019038252340dd80350042051405e80bb26ca14b416083d714da0ca4a258aa48033029c7f68fef00263a4403d8ff10ac617bca668fe70992002477a804f042a000404d80fb010a3c7c09594070fa21f648e7887710ea24847f490e10a1611ac00c80bf245607647c8863d265d02fe18783b1059a0afc7ee408580f63fc40098e910e2a5b840098e9100f63fc438a81d91f2207842f781bf027e158ca668fe7042a000404d80fb014e3fb47f78053010a142c29680bf059a173c5368e1e817f13240048ef5009e112422d846b1fd221c444d8a3c810b004c748805300f63fc42f781bf027e085404d947d247a285203dc0a71fda004c7488fef09de002477a8635020a031c0b381d91f2207ec05f810f046220048d488a912523c7c108813f010a3f9c29583c900f6026c00080cd01f50216087863503f608c440088a90faa1ff404d84ef00123bd400084c9280e002c007807b086e02120b3c0131d2213bc0538fed020a04de00495f521d1031e0098e9109de029c7f681051fde18d42a380091dea0704874850b0a563f9c02784c9018e15dc44d8871115208ca063c0a71fda3fbc0098e91038213bc08290e90a563f9c26480091dea013c28587a30c6a151c0cc80c7018a043c0888f911fc205fc17891c11e3e3f747d885bb04b636b42cd88ae820b37b40858016814f029c004915c819b0c3c029947d00760b4c16182571e263f7415d9095039902fe31b844908aa116c7f38fe9096e16dc06640a78002004c74880a71fe2149c2ac8fef04be5334870850903b23f9c7f484491f22) (q (ReplayFast.packedGroup 6 0x4c7f58fe92de2233a003c00b1f223fa40048fef0b6e3fc40038fed22ba436a003c00d00163e44004820b000e52dc2d640079fd23fbc006800b1f22001c0bf8ded098a004c7f580091dea0104085807d0f5a1ebc3dd886b0a96005c7f3844f02e201147488f070a1613d2022c00b1f2200341058fe900263fac0048ef50ea6143c7af9099230500760058f9100263fac0048ef50082042c147807d1fce1edc44f85770a16143c7838e90800f00746f681c100163e447f48fef0b6e3fc4022824700163e44006820b000e4c447488fed00be005c7f340459fd23fbc2db8ff1003a37b40058f91048e3fa47f784c5014e00340a180091dea01040e0800b1f22082c0098feb1fd2113c0378093000e3a4404a81d926223d7c7f6812d0216005c03e8fe70f5a115c3c982570075001e0058f91001a082c9888006803b002c7c8817f001b3fa478f9345001a004c7f58fe9089e152c04280131fd63fa478f800d008a233c259844f0a9600740048ef5025601bc049800102d23b6cb0983731ebe3f949308fb1009a13d4443879904b6475c7ee404580263fac227854b146d007678f8fe900263fac0048ef51bda010400e8045009e233a022c0091dea003478f812b00263fac7f4844f0a9612cca8580451fe2247c042c82f0fb9011600590f31f21007678f93451fd1005e0098116801b002477a8f1f0256004c7f58fe90a96002c7c880010a1600347f6801d1fce14447488045292a005c7f8855d0109013e43e8881221a1edc06496e4808b002477a812b00263fac2a5800b1f22014c8748e0103823d7c7f781fd096e16f4a0383930fa1007678f800d1fda142c7f4800b1f22000400e8e91008a37b427180a51fe2081402740a58c965b1a027cfef0b7a002477a80131fd65b943f288810986233a022c0131fd604ec7f7401d9e3e00347f680131fd63fa42a5800b1f22002477a913503b23d7c0fe801d1fc243746f6804102123fbc26285bd00fa0e4c3d6401da26a017c17e843a801b142c0048ef50256004c7f58fe9089e01bc0058f9101260004287850d1d223f9c02f8f0728a238040e08f5f03fa00340888fe105e20be47f78fdd1f6216f4888825b254900360fe80091dea04ac7f4800b1f22004c7f5800d0fba46a43f492b303460c3c2ef8ff1041e2af42b58ff3062e0c747f082f11fb900360fe80091dea3fa49a296e4801700340638e91003a002c03494c48017002c0068fed0c72043c0098feb0a9a07ec04980091dea02948de87c5231e46a48df81c103863d7c022804f1fce002c0048ef508a602ec78f89291fdd02ee000800d018e3a440278fe700be02ec1698095027e557c994803b21560ec41e3825723ee3f72052c04f1fce00740528f1f0196011499c8ff3062e03547f04045801a3fb47f48045097a3fba022c0131fd6113c8dc800d1fda01144d640cb801a031c748804f1fce017c04a800b1fda18e408781fb0c12004c0048ef50002200411882350382070c19d80bb1ebe3f8417882f9027e557c89094df0be50296187800d00163fb431c810f03f600040528fe101aa3fcc06591a91002461a065c0091dea04ac0278fe7003a032c00540d5861e00340638e91009e3f9c02f800106460c747f28fdd28620bc429a84250699032e48f93391fd102960068896809f007400680c71d22002c7f6863900263fac14794c4803b002c0068fed0c72043c0098feb0a9a002477a84b3003a3f9c027844d0a1a39d200ec0cb1fd212cc00680c71d22002c7f6863903f6002477a800109be37b405283a30039032e259800d018e3a440058fed0c72043c0fd80131fd6000422780cb1fce3fbc2db89ad10fa46e4401889b026e3672065c0131fd6113c005800d1fda18e4087854d0a1a15dc44d8045237226b200ec1c12695006e2998389276500367f7800d1fce004c7f580091dea002c00e8f5f003605b406584cf1685006e0098feb012600347f3800b0a9a07ec00d80a91bda113425984e110b63fa2066c55b24a5032e1088609002616dc9f88fe90ab64abc257845d27f217cc1ca401d825a070c2ef94071bbe20f200dc00b0002006c00e8ded019601147778fe8808b011400540cb89c201147f4401d81960c3c0048ef5001a3f9c02780131fd6002c2a680cd01aa12cc03e87ad01ae3fa49988f251e3e040c00e8fe1004e037470540d78966002477a80010ab63fbc49480271e3e007407d40d5801a00247f3800b01aa05447f440d581960c3c0098feb0a9a4cc4343945d01f900760098feb042226ec00e401b819600347f3801b1bda03542698b4281ab002477a800d1fce013c00584b300fa1ecc4558fef0c6e174a00dc0131fd600347f3844d0016006c25984e11fd2216c7f7401b82023c7c0818fe1061e00347f380091dea006c0968f5f012e084447e8fe9168612dc7f7401b82023c7c0818fe121d63ec406a80cb001a3f9c00581fb00263fac0048ef50002035c7ee831b063a096c7f28ff3003649f453b8803012e02543188d690461035e0808f1f02063f84187800d1fce002c0048ef5013204147f983231fca085c47e8fe9024e035c7f7412780123bd40e081c92e9a3a42082c0131fd6002c2a680091dea037453b82110c623d7c0e1824e8207000418a8311062e3f947ee8ff3013249f2080c00d1fce002477a800b2e6a03346f681f71d22) (ReplayFast.packedGroup 6 0x7fe2418f5683fb51ac9c941f987be54520fbc3d9213d07d63968a3283c311d454d41df8cd64b5a0eac213078900f6380803c839b1ba450141bb8b9a27520dcc4891b71068e374958282e31db4615416d8eb2309a0b1c76b0f55045e36e9374821719b467840d78cce1afa061c55f27b501ce30282dd05be582a00dcb4f1686058c039937702ba257406b964916961d3cb02848916822be40618b4722ba2d142fe966b165e006c590873f07ce31f440996730dc6087c0cc843f15c5035e039816302ba45745a2966b165e030c5a38af900362c845a1873f169212445a78ae30e960f9ca8d40c3969e006c5908b4315f2058c3a580c3043e093459783e71dca5b740a5885f216a457441c86151689030e0b180731b8201cc3c581630caa36f42ae80c315f2006c59080d70b164c6408c81ed03e206640a58f9307c60f9c2218b2e81af01cc3c59245018701cc3c580c30c121952061c01b1642058c1ee8b2f07be2d0c06b8d488037058c03983d9018655c46d094b3048e157400d40c3969e2d1c5a1811702161e1c484883715f22c3c66e816302a22cbc1499477043e052ca768b450bfa030a085c16307b201cc1f1887b165e0eb40854117968633740b1807322b60eac0b68625022e035c0b3c349204d045e5a38163169e2d0c3a58cdd02ce2d040b68b450bfa11e405c811709ed05b62cf838082cf2be45a78b47168633743a5873f02c6180c0b68b45135e0f8c40786e302ce2b8a0b6c07307562d1c5a18cdd0bba18940b4c50b0b0e15cc832416782c61b7c1ff8b4881872d3c57c873f12ba256c061941b15c6059c36d86d9168230d45a441678e7e225490284bf12be210c484822d0279058e0b1873f15f1058e0b38b0f02c62d1c0a88b2f14f208ac5a78b4307da2c841b08cdd0e96181406181690dae1b744688ae282d31ddc8a7910b10d238ea0b3cb4314f2058c5a38b4f02a22cbc66e8e2082c72be40a88b2f00e642cc43d8b0f0f162d3c0b1935928ee087c41a8655216a51a20b1c07321662c3c0a88b2f10f62d3c53c814b22ba2d145a1860104f9054687d8072822f2be439f827916920a3436c880f220e0f8cadd8b2080e72d34039827925d25052039c07315f1005e1b08017102101ce5a683a1161e56cc41a8837108221845a683a100e62cbc43d811716422d34587874700e60ebc597936b0832106c0b18339043e065486192a901ad045e5a68b0f00e62cbc1f28151282901ce0b38b4d15f206cc13c8915169201cc59091d9106a42d48e383a1161e1d1c5a783ef06b60df43c24073922a2d245a68167036609e45a0873b018644dc33086e508ce01940398a79022e2b8c143975906b101ce5a68915169244dc233816716821cec06183ff00e645ec5a384ef00cd059e5a686b5277e2d220a8c3a125d22c3c13c8b4f16862be41aa9511290e56ca0a2cce919de31ec55d8ca5028708ac1f6401b803606bc0d49240827b0d54ab593a7252e44ac2aa81fb1bdd04ee4258c3e826f066cbbb93a8825b1ba4865412793d607ba090c3d70c31045e1c1943f070d0446653912c82171e34a2f41058eda1ddc42987232dde4ea430b82631039040e39f86dd11c10406a3b8c1481fb005c37f40fb88fa15fc2d5803f2502167cb0391772849037619e8b3e81af28ec59740d5a46a47ac09292ff0f86577a066d23525cd032e2d585b30e6e16842b790c68193180c33c40c78de210aa05fc1df145902eeb75926c814f411c82084c51c0502963318682810b3f147e5407d973a2f141f38ba480ab2bd456e827f162d013e9458b7c80973cf4024ce6304562b82022cc19015500fe8b2857a803707b440a8119003500762f890ae802f198416d828705125d64283803a802702cc184400d87d253c2005c33d15ed00260048c13055e0e841d795bd06921ad459c8aed1afe1ad41d08b170dba002c3bb8645107e567a005c28d1f72002c6c3828d1f725384005c28d044e3cf4300916516d10026578834926020a3496892f5055e3ee41d78d75178600340058008801b4f8c609877705ca441c59e8869105a20fc15b8b2b283637dc175837106c20f8c0e483cb07b22a12005c00b29c22a12005c60126362db2004d5dd263657a2003d053298d000600080171fe100060908fe7000e000426e8fed00263fac004850f1d22017c285800b1f2238047af800d1bda042c2ef8048802f002c7c881211fce001c00084dd1fda083c01f4009801a37b400084b300123bd4020800702423f9c26e8fed021601f43db889f00263fac2a18fef00163e442bb86351fe2083c025400180163e440228fed002e000416b4017802e0152000c0451fda001c00e9113004a002477a800d1bda002c7c88001009e5b548a381091d223f8400d843b05f65712027c0131fd615340278007003a444c01b80171fce11340058f910f5a21ac27988190bba3d7c10481b9048e336a027c0451fda001c00080cc808b004c7f580171fce00346f684cd265a0a3c3d687af0c6221ac05f901b253a3fc200ec0171fce00346f6800700263fac2ad85671fda3fc4266932d051e2d0c3d6860b1e51005e0068ded000e002c7c884531f4a444cb0c8fed01f215042b38ff31fe23fbc26b8635003a1c3c12291e91fc100360038207001216ca003c00b1f2200340bf8fe91bda001c2628fee800f002477a8041000e))) (q (ReplayFast.packedGroup 6 0x27c76e88a307ce1e740e083b10142028c4a28153002a02a403381290b6a04cc9948dd521a23df2099cf3f21a23732094c5c908a21caa033c76b0c222aac2e586f90de61d2c394835d0b9240d43cb8066815316641af8134813f07041d8809f014607147c093291e8e00563e5879f1042005409982bb0779027e28585211d9e02a48748e2e80d7142c0e083b1289238ac035862d0ac6159c04f81c50a42119c054903504e243a4711409f813e04a49948f7f25b23dea094cf4325b23cea04fc5bd0f3e3dec09481b680d7142c10a8219013e3c5403594930f3e074c00a81330146394204fc1c1038607148d88ed50f8e3972037c1430a161b6c2b981450df21bdc31881510c4a51242ee809f0452088c03782f70c5a362410a821907de35b48d88d6680df158c2b38d8f1b16024c037864e813f18c40a886250bba050c28594490e361b6c2b981450df21bdc379874b0c2218143218d6f1192232c46392190fe6223445290b50ac6159c9ae8839236e363c6c583f100de113c27c8887111246e48d487cd0936027c2e591990b8d05460a1850b0db615cc0a286f90dee1bcc31886110c0a36542c384b302a235c432194f71192156c2ac88b11b1a364448e844f24963e7a0a8c6310b0e12cc114822302a2156c2ac8d8d1b22113c04991ba82a3161c259858d2886047c08c8d811a8a357c03491470f6253220a2c1bb0c0a18443a586311bea442c215890d121e1cf42e587a7119a1c6432181451b3236549fe855f0e0a1634343811f1a8a462435e87b4828b0704a248e2b1b2e15ac31682151ada070c0e28d630f8e35620a1c1c7028a054430881bd03fa050c1209165044224248db823e8483050c0fe815111be24248b282208287050c0de81fd0eaa054437392d30cce051430281c107621dac1208503077e48fc14f8d7b1a821bc415b86a509ba37d43b1853b12121e3404e8825046a307c5d18aed05cd09060de81510cce0514302876b0482066c48e941911724504378885328060adc1de871d0e0e23da120d7730482589465d42418c0a1cf436c896d2c4a30b20fec1bd02a21b9c30286110e9607f41208667007a1d54127873d0db20934885424f837a07f4120875502a200f433386e7028a18145a485750b9610ac126c6f11e8a500c366911329c509060e381450c22088448491b711be08fe11f873d0db205c465e915b18a508fe664915b18bd08860e381450c0a1dac4588235123a34b20fec15103820ec44e741bd82a2071c0a281bb0c622dfc333823f044206ec30286110e9618c431281fd1192242441c91b7037a1cf436c8171049a338a11fc151038e06ec5bf8667028a18443a5863122ca18940fe8909107246dc0de873d0db205c45b641bd87c607041d88d2f184631840cd8759074e3dcc0de91cd255507f60dd86050ed622c411a891d1a5d071e0a281510c0a5944af186b312122d2441b88b1123a45949e9814b223e301a0a2c15108fe05440fe83e707de1bac0dd86050382184431881450aea1acc2e5842b0c7e1bc44648837109622c448e823f048219846b086cf264a1c0c31282b718a630249b083a9223e071c832825f1d65090641b8b7f0dd60ec46b0932518163154881911f0eb211940a58c3a847f1bc411f8d61197d08fe3788d610e0632f20a2c15103fa0f9c1f781bb03820ec4308874b0c6208fc48496510f061bc412081450e06328a120c6f10dd619846b086cf264a0adc88182410336247445c885326c22fc4aac8bee848330e48ad8ce2847f054441b8ac3116224740a881fd03760ec41208bd483fb06ec30286110e961e1c484890f106e212c1dc88cd03fa5cb472693dd0aea08fc5ed824187622fc45f484a1193908fead881c3223d07f63c38909077220dc2e59239091209e49e291d917d105460a8814304b5054612086050c221dac0a8824f03fa08fc8db8909046a5894683423fac4a456c62141fd82a2093c12083b10c221d2c0fe883911be306c7128caa83fb18143b58909122208d44348f99195105463028151028609820a8c1c1047e054412086050c221dac2ba85cb1c9a18fc1f788c9116208d448e8c4103fa33da130cca91936559c39e85750b96573212dc2410c0a070412d823f04c2326c2ba85cb193e10aa130d625047d096e1bf824184824f3c12081bb145e18140e083b10c2218c411f8cd71a72172c726863f07de232462288b10eb2247465c8cfa848306ec30286110ed618c46848d330e7a578c11a896d02e22dfc4648c4519f64c6c66b8d39048106ee3b581ba849f18143b596512bc62424458891d0376093c67d973d1a11093e30295e306fe2d5211fc74b04b608fc66a86f30d62474c66b90fb193508fe12d8605047e0ec4308876b0d7615d435985cb1c9a28ac5bf863f07de232462182350eae32e4683423f84b618c455f824f047d096e56286b3156d093e308819b123a506445886f311923354126c5750483172c31f423f99f21acc669402f806a00bc98f42358e7a497205fc78b248a45742cf80bf139d08ce97491392b41027e04f822903a108be39f84bf220e1ddc19c827910a65bd4182422d8bfa18343c442218b3e2b3209ec76b112a2424430879d108a0fa432d841b067e04f210dc4952119080e469820284272c341158a74840f1de47708fb681fb5d5c07e401387be004a101c6e125c9) (q (ReplayFast.packedGroup 6 0x18407741d58476081a082c12500ea4f24001808d21c2532c2848ead006e07540df96e9040e033c11d8d5f1cbe3b1475e81fd0b82079c08289fa83cf024c6b58215118e18fc0f38a3114aa144c4bb423b819e02340b28ec70b863982103c08d1d763adc72c85c3147229143068a3483ab049403a93c90006023c0468e771cf20594736837b1cd505963c080cf14c2182c52a4125a792189203ac00300ea023c046809103520b247334075800607541ef8075235e07bc047808d030e39aa03ac1d5000601d41e3848704965a4a03ad27303aa01d41668487065649e203ac1ab000607541ef899b0dce01d4a8b816529b2018c1034075811606ac51180750a46049495440758dce022c03a853a83ab0754049808d000602441648ea083ab0b249e480031be606a4125823b03aa3244120424b811a02441d58e9a84833ab495487572d2508ee27b83ff24f21b143ef41dd93da0a244db410594c20f9c59340cf93e629141f389e0818b223ca75400381720b4c06280cf01a2034c0478093012209040ee800303ce27ec5128a47164e1b6c2ff93a9020a214438d936c83cf023c049808d012235ac10a888b210a08ec4f741dd94c2079c518400387be07741209505015e02cc05c824b144a1b6c00140f38c2a28e2001c0b9144a291c2ff80af01660f7c0e080c50006022c0478091273a1ba4164873506c20da470f83cf259227340798b01066e4bec7a7964525223c42125c08b011e02449ce86e92c5a0b2439a836913be387c7b183cf01e629b47a786391ecd09060ee80b904820b0405c808f01222b2412582d105ae3d8c7ba82f305e20cbcb888c7485af023c0488573146227749d488531222237c50f42d181720b442b98a3107ce2772168c08f012602447bf8f6305e21b247b5870d1f050b064ef88172dd9092e047809113de276430186db26d22682120c1dd01662b24530930b13f6022c0478091164e4ea41f3885312225abc4ba85070cce090472490cf0c12414c8db89cc84831ba40478091058e45647b0971126f108ee4ee8a2122864ea210ac08f0122471c10a89f714aa4ea44f14215a38e4504047809301224e342f3938b13d9035e06b82da83cf023c049808d14aa2914842936323fd07760ee80b9011607e42d641e5815e02cc05c8ac9035206ac1648f03008a090406b908682d3282466d8168808f370402341db9d2e3b4c3478ec4808f09f46d081db05a20b0412385852d161e2c31881c10caa52a40f281dd008e138ca0b40478966011c2f783fb08c600e42f594bb02720314046809107321b0c36095d11b463a7c75282b106423a3a023c00301a2024c0468e83008e36a20f2c58529521df40f8947d276600843c58655042a351c0c741db85a20b04b45878b2ae2092c2be81db0caa079410a87630c5e1cb42f78a5683cb1e2c32a83d92d1607940f3947d276600840c782191a8d07964ba808f011a02447338e711af61b24732868b1cf1076e2be808b2ae21e2c047808d0122192c0f281db047639dc7338e71065e0c943648e6d1cd239e43c08995067a281a125d57107b225d43c5808f011a02446de865125ba092c0f281db1cce39c44498d7b1cf239943478a6b1cdd0b46373878b058252040f284288583252416c957101820b04ab8878b05a21b9416b82df0a1617fc6898a4a85bf1e2c9228a2885af1e2c0478093011a024433890bd1336208c689914105ae287c51085e914610b5e2ff896685a31b944cd89891a2617fc4c742c185a20b044ed878b0d660b5a16ec08d0122045a16cc78b29410b5e93f897485a3023c049898d130a27f41448851029622dc8ae898f0bd22652160c08d012227f44278829022e255215fc9fd057b213c15dc829022d0a8608b967b1bed0a66964828f8dd20b245404289a73e27f213ed0fb12f109c64ba808d012209c47478e930d921a2474c4271811a1a2c3468ec70d923a7a134c6050c0624ca0fcc7330b46167c2d082412b9207e401d4263a15223b4ba0426187b2167c66381af065a16c46aa425f8dba2e22054c0a91601096e04c809b01d603b4a38424faeae1bb47ff95250075049609285870dde3be20d1c66f03450936907830c848300e4374866f0481088e04c822284830b1c111423f80763554ac04229abaa0a42111c6cf24361b4a110d14506ae2caa02cc5b300b24692109d5690e8a348a0fece5f0b7a3b120e3c26904ce55bc89441c58c6e32520e1c2b301f224fa0dec5672201054e7829173099500be0178de482a3108c5be41458db259120a1c5cb2bad04d66c995cc826734746498d2e814f029c4ac41298e7a57e2054d11f164d02861098b14813f038c520406f95ca0cf4598406b8eee442441f872680cf476459340158c0a18443a5876b0c6206ec0a1850b0db615cc0a286f30dee1be40378aab02e2203c76e88f711c225b48a785cb07e20f9c45191c70ff22244114935d00d600540cc83b3038a46c409490850b26165c27784f90bf622243e689f5149a456c4e340158c2218140a186db0ae61d2c28581450dee1be43b5806f1556203c4b6914f07e22384448822926ba1bcc2e587f91dba228c00a852103a6119c81a814b292617242c985ae802b184430281430db615cc318874b0a16051437b86f90ed601bc555880f12da453c1f888f7238e2384448822926ba1bcc2e587f900d6) (ReplayFast.packedGroup 6 0x23c049808d134227dc9c688b51172223c3fd885303a627f40a589d902ca011e98f85b3006a071c0d1401192fe000c13e801101a224bc02381a513b200544f9404781a209f40088003125e18143b589ef26ba1b6c447804681a3023c048801101a24d6c3f891c7275242d43fb888f0ff618143b589790006022c049808d210a03bc07981a50c76279c4dc8661091a0732079c9dd01fa28a2077c73d2a5d0346008876b0006024c04680d1034a03f41348933127a1cf436f91552109034600180ef002102fe001877b07ae034405f80ef925a031449b88532c5502fe4bc827d011e02449ad87f1216a471c9d489e10f0e57f405f40d192f209f44d089d913e627f442989110f0e472405fd03d01dd00463748979000609f4047808d002224bc4fd878b26e627644d089fd10a21fe48ae80bf029627bc30381d280231ba43b58979000600441eb81a501fa55c45128a590dbe24ec303873d011e024c04687cf0eee223c3fd851f1b86074a008c979000603444968b27133a1cfc3b5808f011a02fc4ee86db0c0e004447040d38c0e491a068c08f01224ea442989112d5e25d44bc968b12d50316001827d011e024449693a9125d01d685989b8808f4ed44d040118ff253f2007c6590b6616b489a90d50caa3eac738400392f209f4023896b000601d4062800f12ce541404680910bfa004405a8995136e1cfc36e947a802317f4047809313ae260c0088998816b0fa40478093271a476cb95400f801e02d416783610eae022c0688db7006e2fda068c0d301a24dda069c05f2c09034600780d1018a189405a82cd06c21d5c1ec8093011a07c40f78071078e0eac7578eb3073e3aa436186c912fa29acb02817f1d6a3ac46d295ed090a1e040b48d0481a3003c05a82cf06c21d5c04589eb02c2235205ac00f000603141d5836107b20f443ab8093011a02448088e9b297e43bc0ec901501a23ed406980b500be20c41fb810514b259d44c840d38122024c808808d1d36034c082896a81a302440499011011a3a6c02e80d3020a29840798a46818b003c045826080eb000c007898713f601d44fb91ad13de1b8c30189a10e7e281c062935c80eb27ec0018075130d033e2fe876d020501d64d085fd0eda023c0498a070023040c45b938c801f2554008800f000625441d5808f012602447b890112af6410c1f380748023003c0018093011a02442058011019e26144f689b907d2405c75c833d20560c9490340cf80060044047808d0122033c4ca89d707ca0af478640cf8006004404780912752214c48880cf139a237c4e240cf811e02449d488531222213c41482dd132257f44c64011811e276450389fb137a238c4298911239227ca007c00f0c12000c4aa80cf12d625fc008890912a2237c4b14011811a02444128116801f000c03a8091001e004406889d9024a102c4dc83e9203104961d5901481a30044048808f01a21d2c8f8895481a327cc0018011019e0f9c09240cf811e02444c38985132a47c43a5898c8023000c06780d100222644308898c8023000c06780d100222c9c30889e08023000c0088003019e0344306808f01220eec427888f024a27dc2818165a6ba27ba092c08f01220eec4278829011a045a068c08f011a0244503899501a227b2067c003019e25fc3088010820b31c480940ef937a0f9c4dc40d1857a0eea03ac08d0122281c4ca89ed057e26da007c0030d9235ec365800f21ae25d4535900a801f000c00786cb0d9235ec86b8d7b14d609c2007c6cb0d86000c364800f03b2277c00887711f2e1b0c36586c90ee218dc667400f801e1b240078003011e023436186cb00ea39dc7c389df1f021dc43878f6c80eb003c001807501a20c941a340d38a4e4eca068c9df011e023473c870d1cd101d600786cb0d86000c047808d00ea39cc7c187710e1a3daa03ac00f0d96000c00886390ae6034403a8a0713de183434a89f681a326244ca86950c1a263a03ac08d01220a82007c003011e02340488df31ece277c7b18f650c6a003a008c08f011a0244007c9fb14c22c9c4c882bd2751000e082800301de39c4046809301223a8403a800f1d720c0470d400f812603bc0468003001e3b2c9e48075024a0594764400f8006023404980ef00ea39c49288eb9020a4f240df8e5b024a3b2406785c31d7e003c04680930122294c750400f811a024c008800f01a2034c343869b1d2a0dd498282a2820b4f2403a800301de0494046809301f239c40df8e5b1d9255e475c81050ad2079c75f41058126023476481651d9503be09280752792000c04680ef01f203dc2b28561081e069c08281bf27fe3f4c36587390eae1d541038975214e08ec0ed40ef824a01d49e4800301de069c1ef8df303aa023404892511d3a07f424391eb03b907f6048808d1be606fc72b8ea321c23a7c0f3c5c3019d07764238037027247a49f2850883ab0cac91341a7800637cc03a83df034e47ec91341a7811a000c0488ea5024a3a8c03a93c902ca3a72077c12500ea4f24001808d0d9203bc3ab8755081625d453590a7020a076c0df81d481df01d49e486c901de4e1c08293ff1fa60c7a082c12500ea4f24001808f011a39dc73c81651cd903be09280750d92000c1ef808f011a0414b8580ef1cee39e40f78e6d0f02052c0ee40ef87be3d147898003011608240d381f10076))))) (q (q (q (ReplayFast.packedGroup 6 0xeac1cf40ef9dbe0f5c115860516de1dac1b082bf2b764e7416486e907c61014203841d25be475485780ef004200dc94c8d2c85a30e841608b6f0ed60afc1b089ab16022e1c5ef8a9900220b243748c07083a03ba160cb6f05825dcc60542c1857e1dac39f9773197e01d469442bfa1f609f613e8b6c853f1b7436d8baa84fb003c35a8b6881f703ec9e9403f8d6a003401f9429044e2f8465486db04f21cecad9913924aa333210ac83f042900fe35a800d19662f8401f8cc10b9a54cc0a593d304c500fe1b9800d0d6a2ac465989ff263e333401f877b027631cc5cc89cf1976427499a413b8cde00d4167836703ce0a7cacb403f8dce1dfc09d83d7007e098e35d801a827700341b986b5199a2f841aa8c7307c22e64169813a83b319bc01a80231e262e3c1f0400da9821ac41b986b50e8e1d7413e800d03b24e9c1498e211212242c10f88371096211497a8aed16e20b4c37482c12b5a0afc9cc8f5104c62ca2160c2b7059242a459441d98d6a09f40ec9499043e2fd43048b7107d21d1c15e82bf8eba0abc329857f044e09e4ad993e283b30fa43a3885f1dce0762006c7472d2253cc00686f103b309f435a860910d221843b5873b0e2608540ec427d8d6a2a0a0ecc1d916aa4d045b4425f9862097c6108743057a0dc413c827d29e20ce419e8f03172509f635d801b1a42199c61886f10e1a4dbc20c8c4910be284485a8c5722ce182430a8c5129c2167c13e425f8e860f9c1ab825f06de0af641a8837216a218451f878484bf1d0c15e804d057e4f2ca78825f12120cec40595ca857f052c3868c491a9218548ae8c50857b4b84386956482771ac43a182bb199204ec47692b91966213442988eb108a24441bc875e8277590460e88430de204ea15dc6b1057623b4b208c1d108a1c348b042bba572455c429870d12224f2a099c13315ad0a8e64695ac85431acc35d8b7e844b132400d4117844a045a144c3570ce509f69cb822684e30b0cb75922684d30f9c902426197ea5654a7f41cda2921c24956412f912a1ddc48481cc824b1cf43bb883f112a242442187490cba38d4ab5947707d24e849d392050cb604bc37e86fb0b7e049212fc33d2e4d092eb578b9f122102160428fcc848302bc05995bb06c24d0c9ce92c90356290a11dcbe7160108ce39f895f0005085636d8444840f1b6c87292e883fb1cfcada9139038d07ee1478667259107be1158a728133026404d92f083cf0d9c8e14011986a00420eec65d1c6903ce36d80f283431b6c0d041db8eda594a0ecc76d13d1019e0338b0083ab289c91b41d38b6e3d2a0e8c85d16c2038663680e0839b55ac9d3855507d20d54434883f0f52106420d95b3225604340fd8136838f1db497641bf87b2173a052c47b0149069e36c825e83471b745d9417f96561ad4594413d8dd65be2001c003027905a600192a481b7000c06d416580062a9a09bc0031bdd04960018dd2822f000c4414105800642ea081cc79164d037606e8af281fb18048e39141033620349b040f38c0608cc3ce40d1ac3e588c2d640c5ab5a2dfa060cc9105ed02fe122944e816b595c57440758dba08ac03a409387d22df2048c32f01323394800408f8d1a416a046c55d2b31022e1648667008a0a64b554075ae9e554a016cbfb153a028c5c540178dce13f46ab86cc802303f4408400380061ad44b7800f8d764f3c00d4003800609f44aa40038022251c00b808d012201d4045821f045625ac00182bb0fed000e4a789790f16005c001808f011a19543048949005a259c00786012bc900b68ae814b005a25fa045c33d002e5834047808d01221fcc41281d10eea0b9a03ac01712f20234048811710561fe49ad90b312d5011e42491f4802f000c49380031286000c00b8939011a09f449780111246024408b8823228202fa00bc003011a09f449780111246024408b8823238e27f44968827227225e42cf915d029651dc49595d105d2198449e401192f2005c0238a610f16000c4a1801114aa18040478093011a29142ca85e7115e22e410f87fb03a6052c0074047802e0044047809300ea291c02387f12282022a023c01700ea004405a8a470c0209f44fd808f008e2c9c1f396731471011e00b80750022023c5238093008e022e2f48a38808f005c03a80b5011e02340088a470c02074c0a58b010e7e0f5ca828003011622dc8a088e10182296436f80471449030661d9247144901d605a801104fa01d44fb860104fa00444fb89790f16023c060941924fe1bcc4ba407592f202d40478093011a0244068860100ea03149d4813710a2164c3fc940f03a503164bc878b018903460088966818b03149db4075811e024c2f488b7121e18542ca8601012204dc9d3967328320f8c378927900e903161eb89e0818309f44f940b58006005c49d8011000624e405f88b7016902fe04780930bd224da05ac9790dd21e2c42893730189005e0088979000609f40478093012218c400b892f128624e405f85fd271a183405a88b91256214c062836101820b249b28bed0249005e13e8011011e024c046801714aa281c11588af0b2a291200bc011011e024c13e80d126b61fc48a0938d1352181410a87f522721fec00895050e7e1ddc001808b002e0fac0778a4a802f022c51095210dbe09e452595b3002e2722068c0bf0c0a0044001827d0116) (q (ReplayFast.packedGroup 6 0x3bc07d8b01153a2f645e8920d182d03ee07d91652cc600fc56a847d27a6057c040824309de16ac2c9814b016a246407e954d0bc103f601f91650d3903ee23e966327a6057c040824309de016c2d587330b26052c01f9165016a47745b18279150a0dc441a914101fa4294593408188fa5c9438f803f01de459423e866527a616ac39985930296598c1638f1325e21bc4277823d182602d4040821315aa17844bb88b7121e1e0c4834081816a1ad456781bb0bc222cc45b9139121e5474080403facc611f49e9857f043600fc33280fa807f11f42d5859327a6052c02d857f2cc625a43189165016a03bc25991e301f6102c27283af0d0e270c7b79045207e411c01f85db114e22a44558877234220043d988c1265a41047018081030a3cac7878f9b27c62cac953810f07a608c201fc6b5007e318c12f8bcc80b7598c8b2847d02ce4f4c07d85ab264652c42d1805a82cf1b9c8b2847d2e4a059c1ea847d0195059e8b282050d3a189421780ef075e4c040b34205a2ca03bc35a820526ce4f3c01f8acf1a3e2a8c62b8c49186208ac4c542058ef611f4b92813b0e3d05fe6128c8f2c8905ee5b186b516bd05ce7c78f4d0bbe3e2a099c6eb1d8103be23e9605278a4f4c0ab85ab016a052c0af85930e5e1ccc39b86e701322fdc07794370a6e13bc099920b0d920b3c163826d2a861e8ca5a90d70012304ca2384f102fe09a4aa7911f0152300c4bb41338dce03bca1b847d2c0a04cc3d184ec82671b9c9e9815702be11f407794370b561ccc04c872f0e6e2fdcb4d93c5201a04cca5a818902f60a9464b413381621ccc04c86e70e6e1cbc8ac953f1b6a0aa4201817305fe325c1d283ab030e5c44329879081df4f4c0ab847d0b561ccc04c815f0e5e1cdc5fb86e72c0a160407796070a4e464a077c57f27a6055c23e85ab0e6602640af872f0e6e2fdc2c9814b2d364f14b028ec309de08d413c826501de3ffc8068205080605cc64b83ab09e2304c05a826901520dc460189770db20e840994269816a20d48a085e107421a72102d3d302ae08d423e85ab0e660264373815f0e5e1cdc5fb82671c3e099476185812172265c19b839d040903be23e85ab0e6603bc146423588fa4f4c0ab85ab0e6602640af872f0e6e2fdc3739543046a0b2c163826d1aba0f0c0b980090756325a11acbf72aea36d4152421bad36055c863805b29f50816b4d847d250500ce01c80332c110736254855b2c5d053e0a7953683772a8c6318c57037631220d8c2a1003505a631181b11c91053e3728ca70545043672a801a816b02d40b440ef8dca19f205acaff04fa02d472580ee816b09f43c58b5b016a2dbc0e6841504d102d613e8b6f039a03bc1ef8205016a04343c5937702ba51d45ad8293043e4f940fc410d84360fa41aa81c10c6252cc0a786092b660a4ca79899f06ee0434461918d2e5d02d635580b484374334a564205839a02d45b786d9024b1dac39f8124839b2c4c05a827d075609f435590f916d502d6077815d04fa58149bb8205016a311c11a89cb06fe1224a4596490036466c2c38c4f18a645cc2e5821a816b2dbc077827d016a01de9bb87370f1652ac12380772966541ca9440b596d203bc0ae827d2c0a4ddc1bf8489003602d44bd96490d66340205ac3e90ed61cfc077823328361b5c0e686db04f254ac05a847916a102d620a8bbd016a1d42134c0b529e5092e359801a846b0814628422f87ce08ba102c27d01de0eac92741cb8d6e006a062c6f10de603120a6c6e1291d04de2b8801a81df05345b680ef216604dc589414f87d220d441b90b510c24ebc9d3413782d22dbc1f48aff01de04dc20c8861106e51dc0a589b0826f2bfc5b7814f02d208cc3a683e906aa03bc3c5833f03961abcab593a70dee182432a821f134e106c3d28863026e211410293a0839705a45b783e915fe2424488883710d251dc20d81cb14fd05a615f8b34829f03bc0a7816921661e2c15f927f016a1b745c88ba1177a1d445b74169829a1b745df414f829a03bc0a7878b16d9053e0a786d726e5053e15f8b35029a05a4644814d046a2dfc605814f15a108d60a68a510db234bc32f86db19f654f4ba8960882d349fc57f8b6b164a29fc0a7c24b16dd053600783a102990496092812e829b0afc01f86b518a103be5b78b67029a0afc0778c6f155a0054657414d96ce03bc0a68a9717ae2ff400a8b6e829b03bc5b38a7f029e2dbc39f876b00ea08ac0a686d70db605a41f6835707ce092c3d282791a2254ac91c8cf882d32e6c6438a1318fd053639f876b045618140a6414f8456181439f86d916de322c0a6c269164903be5b38b6f14fe03bc15f8aff166a0d543a6822b07d2571c7238bf51c4247544d387a5029e0534431885f0c2601b412c8845216a4e84ab581690df25f8a077cb1314fe2dbc3b582bf07420d8416080ef13f22abc5d095bb07c61014203939d0022590c8578cbb004200dc11a9299121250b465e40ef87420b041b080ef1a522eec3ab829f29ba557c16b429f81de0a7c69283a105822eec52482bf06c21014203939d2c8642bc010803725321aac693429f87420b040778bbb14920d8400840ef85a21cfc1d082c116de0d84077829f1dbe004214fc22b0c0a1dac16c842110c2219c44a88cd053e11fc00d8575176a190a16cc2bf016903be0778ae885af) (ReplayFast.packedGroup 6 0x71610f81c484e35d5ca774077a79201da120c6e904e10046bab8010812b02541204045aef20112019c6052aad00960128032811b025c04643d38dd2096a003c00709550f263198e3e813302645c74343aed60d0a1e0d77b0aad06e6bab81b8876b5d5c61a4381845606820e0c1c127c50d6e30a832c8287050c9ec801a83831bb41ad86612a765c24b04417b8cbe1d640bd40b186b60f240e083810db61b64190800d0cc230d4a9e82d1076a0f040588b0087930a741e3c3810db61b6419083c588f200321e0c0b505fe1dd436d86d907020c8400683b508f22c0414e9115060a0f9c99a832c81631b9c281963509fe2ad405843b587020d6c36c800d186a0bfc23c83b4877f19841dec03f00361adcabf800c877715cc19043b5876a0a721dcc60305f50ed600a832c87671cfc0168d5887630eb418b860705510eb601f801b277e468a0b4d337071102c60b480b10075074e0e986890759074e0e98f410b76424a1d6c68b1e410ea68158f690bbe40ba1d2ce6315c251cc79e415382a6006a1d1d10504510b5e1ab835505ad0e86941800e873f2c047c98b26846b569ca90407b87ae04ec04d80b70a5600ec11a813900f50e76ae182d08733088c113812505f10e5611182f9057625b415141ad835a02d21c9c60312d90e469bd80b4837708ac0dd400d801a2dea0bfc00d02fd031600680c4871b0034ac2402d801a00b2109c00d04250886006822080fb003403e438b801a25921c4c00d16fd0e1e00692d0849300341244381801a57ea1bec00d225d0dee0068d3886f300345d84377801a34ca1b8c00d17850dbe0068f5286db00349804365801a48ea1b1c00d28d90d7e00695ee86bb0034517435b801a26ca1acc00d14dd0d4600685da869b00342ea434b801a312a19fc00d19050ce60068d1a865b00346004329801a31da192c00d19890c8e0068c44864300345fd431f801a33ca18ec00d19590c6e0068d02862f00345424315801a2b1a185c00d15190c160068be485ff00345ec42fd801a2f4217dc00d16e90be60068b8285e700345e042f1801a2f12175c00d18b50ba60068cd085cf003468742e5801a3262171c00d1a450b860068d3a85bf003463342dd801a320216cc00d17390b5e0068c2485a3003460b42cb801a2e52160c00d15650afe0068aa88577003459542ab801a2b6a154c00d16ad0a960068bb8854700345b142a1801a2e2a14fc00d15e10a760068a9c84c700345834227801a2cf2111c00d163508760068aca842b450485a962111b507761e3957a836754e405a41a58b3e02d20bdc3610e71020639c92c905b611841eb82db05925102007c59d0035003613193cf0d6a0aac58b8b7d0102003c1138279001a2d54301873b160656cc8f2913924a9003e35a8b7d02f6003c1ec800d0d6a02045aa8603271223bc46681a5016a06bc9b889050c8207741f1821f16720f3c0f6920b036507760d280b502f64e2447390b5001e1ad448293a707c626bc58b41a582f64e2447788cd0d6a02045aa800d0c1a17920bdc00d0d6a4a12040c00d0d6a06945be817b016a298c040417b8d6a05ec541800f001a18c43b9417b8d6a2df40d2938911d21dac0bd8e41001905ee35a8b7d034a4e240d286b511e221a40bd8b390d6a11041d08b16834b00342e8808082f7239c85a86b512e2003c006954f034a0774a0980b4801f003c35a8b7d07421ad40078b2902f6239c85a800d162e47245af417b801a1d7447d817a801b0e8410e800d0d6a0a7c14e90bf044644540d982790d6a1cec58b8b7d15062d54ad9876b04290876006800f043a098a14fc00d0d6a44fc14ec00f16e1088e35a8b03129607fc131400d801e1ad43ae8b03162e00241aa86b5167200343a382d307be2df41f492b1057a0aec333836d165209e416480ba83f3167c2d087330dd2088c0fc40bb8dd20c1405d830a84fb4fe494c42698dd2096c0fc937684bf4eac05a424388ce16aa11ec29d058a576a11ad725227508c6a2d957682d30b1c28d40b180421bbc28190cf02d254b405894e8843b00fc4e8421b8be602d2102d379016904ae095828d1bc504ae86181890306062c1468e891de23c6c0958f8884073e9c84b41dda4f20b2437486d127ee0ff20ddc07305c6582a039c77505c2555c3fa87f92272219c1b880730841069e3b585fd0c1a31f447b87212282235a0c2c73f11ed011e02396fa82cf0f5caef917c825704ac6dd410f8b2a1d3c0ee410196721aac59d40fd871a139c00d40fb96c21aac5db40ef84fe080a040c01b007f020401f91630e5e4f4c3c5964d2d11020623e96050101032e20581d10f361b1c53d860b2015020601f90fb22c61cbc8b2837f01de11f404094350eca43e4b92877b019610242058625243a4122040c03f22ca458c397847d0ec61de43bd9725019611f401f91630e5e1d8c3bc97250e3e4f4c0c484ed0b424a0c0be818721f6459431280ef0816250410e91591ab9016e324964500a900fe373803f2cc6016c8b280ef01f602049e78b270d6a02d45678d1715a6066c69b8a052ce5020607e80ef007e03ec35a847d2cc64f4c0af8081048613bc02d85ab0b26052c8b280b50bfa4f3c11e85e1116644e4ac840fd81f64f4c01f91652cc62a6439d847d02be020412184ef0b56164c05a867b12ee4efc0d340fb80b6598c01f9165016a))) (q (ReplayFast.packedGroup 6 0x182c45b88b111c223240ae8c132746286c13b84030c7d004e1ec808b227e007c05781a9035600ac0ee80b30026101404a92a923d20d3c8b88a1508264712009c6e9003e5a4c8da80128057022c89f80af07fe0f6416483cb00561cdc11480b38dd2007c0f284f6815f4ddc39b808b227e007c1ec911d058a049c0598a188117022c0d783d9059258b49dc83cf01360fc41478790811702e421b808b07fe003436c80af0ed61cf41ec86e905924e7412d83cf018a1cd41b083e3053207041168124815f0bec0e085fd011606643b583ff01720ddc0d392790de202ba0d3c3ff01720ddc0458199001a1cf41f181a6815f4d540c2408b83f6022c3c883d90efe02bc0d283f9016a158c17b9219079e0bd40f6408b815e0a441ac908b07b2022a0fdc76d015e0ffc00680b905ce1b7c1be829107b21ba4164939d079e0d4c1f181fb073a070417482792ab612fa057c0b905220ffc0d481af0592199c374804525921b4c0578973153613da148c3ff0d59004e0098a1481730b2437480b91336121c3c88425068509ae2b982e0847b06bc1fd412585c20c9409282ea82d700fc3779463047a0f7c23c826b05224b0c56c8d0b02d509ae721878d007e1bbca31823d01720f7c1b382c5049a09ac015950d246a4964b498ba92a2e57442d493e4857b402465842ad84ee356206cd5bf0dae036436e830b05b21644152427b8dba0bc213bc1370641001ebb9802704f611ec247848304ee1d5432f8027222644b407c800684f716a4b2442778eaa539caac865f2162329c3bc940b0e7109ce03480cd0eaa44c4049802f04f64ddc03480cd0eaa009c399940b034a28643bc8fa502f2077c34f86a5191a157c19a92d4805f09ec06680690eaa44c4013802f007e137493f93fd0ef209cc39981a514321a7c352817903be32342af92d484e700bc03480cd04f613743aa9131007e4ff423985ad0eaa009cbb9942b0cd242c490b800704e609da017cfa5019a01a43aa9131005e43ec8fe4289a1f6457a017c27b019a01a43aa90dd2262009cbb9802f21622a840bb8d4b0b52063a13dc0cd00d21d5489884850916161a066c0cd090a123c15740cd855a122414480cd222a48bc2b68467272209ea066c069055a197c23d8483004e03341d789a50eb25872066c2ad0906122406690dd08f6009c4d2973706da40942048df884f70be43b5827a855b003439e82890ada119c0e5803f055a0aa417c829f0ed64c8419d8316855b00340e584dd00d20a2423982ad004e0dcc6db913f03be084c0e081cb007e0aa417c82270732088c1f482bd0bfe041ca3b437380d20a2400681cb09ba070427182ad004e50ac0ef83b1039600fc39e82a905f20c5c11183990ed610cc78c91392bc10cee89f8008855b1b64006428981260abc26e82ad007e53dc40b848509c601a401382890b5228640ef8cb5031d0a2615182ad007e510c04984dd08e61214034846705120bec01f8817004e4a64a248cb5043613bc15482f911b218444458dcb216a1c346fa4289807e1634a21802725320bec2b6800d007e0aa41098595086e1db4b08873d067600fc1bb800d0e7a4ddc144827b25520aea19dc1c1054249bc9bb829c855b01a42ad82ad0eb25342156c2ad00d2156c2af86a30ab2024c0138063055e19a4a15826d0da90ab6034855b0abe1a8c07c82ad0cd636fc34f428187160bc2035c73d00d509ee154829f04c6299418b4117880610aa034c0690712092c03489d28127120c9f4406980d2024c35597731631024e034843d0126120c08b803f16e247945aa8b7d02521bcc0b18b5e822f5dcc62f4093887a024a034c43d00d2024e2c384890d3101a621e862909c6120c04986ab00d22e02083c14b01c306942d640698d5643ec1b9803f102e4ff4208802701c21bdc38686f916760dcc1f4827b274e242c488884510d20a0420f8069255a04149d0406980d2041c04187ad022e2c02140ce1714ba37ea13dc60916c232d442e40e18d5643ec1b9881727fa1044a2e80e1167655ac484876b160222845fc40e18db21aac39e835501c20fa48a49615183a41e470c827b05020cec98440e1a1f632ac66181631665024e87d8373007e205c9fe8411167251741b982b316f2024c070443d887e120c221843d16061aac582443da5ea44c43a0843d1362052c87d878b088a112441a9476889343ec85a8b7d0d5e2ce2222ccc9242a34f221ec9b1029643ec355843c888710fc24192f522621d5c220cb190d562c5a21fc1b121f644c44d887410eae052c21f824b163110fe125843d960a2cec5c0947707d20af2107c20f262510ee1af82e10c160b8a21bc5fd0bfe0c6a1fbc61108065cb2058c3b10382125c17f82d1053a02c4373843509120fdc196918509de0fcc0cd81712b1a506438e88b9018a214c2404435807e0aba218c1a5043510be1f983fa810712cc041435189660d4200dc4b5003510b625e801a885312ec00d44278982006a211c4c500351076268801a8837135400d44198986006a20bc5750035105625b801a881f133c00d440d89ae006a204c4db0035101e24a801a8807172c00d43fd8bba211a05ac5f501690fee2fb80b487f317e405a43f589f602d21f9c50301690fc628280b487db141c05a43eb8c4202d21f2c623016906be0d780b487c3169405a43d58b4e02d20fdd77903f5) (q (ReplayFast.packedGroup 6 0x294090866705b613bc05586f107a604c4a9081c10e7e0ec40228213018e03ac17181cd014a070402282130e7e04c4a9083d30242199c16d80ab0de20ec406380eb05c213bc171815925920b241f695d51aaa48940088691068a003495481cb21d2599a075c1310762442c8b7843b07c606941f693652baa3552063c06506ee1b6ca48831f05ce0dec08b40a5818e0de405240c7818e1cb41de40c782620ec4022812101d61b5c1b8827b0dba47cc0a78207054a0bcc3548403018d03ae052803f055e0efc052c131008a032439f8c13014a4f3c5f985870765032615480c905f203cc1d8876b05f603ac18b40f385420bcc17882cb0ed603ca064c38705520c5c15182f905f60a7c0b1876b0e1a1002022c051008a1b9402286e9019103561dc82a8819310d402280d5001a0dbc06440d5886a069436b84370dd20e1c06a409b8b42286486393e0808b011404d82a90ae60bea04dc1210266069404d8019886254c400c409b824204cc0d2810d01360af41574133874e0114090843b051604cc2c393fd102e0aa412d866702d21b3460c8f39010e04640cb82bd0b5241820b4c58702f24bbc626413388760a2c832410d82da0482022c121007e518c21a8b9709120114a8f8271074e122401f810d02422e5c3ac816902660f0c98881f50876416c82a84291c1907d60d28eeb04bd073621d89c0831b0e5417d417585ce0c7c18d832312da0b720b3c32d05a22c0417f839305f9051e0d283f3003204fe1f984308273101c2e24121a5ea4f3c0d840d78b4216aa06ac263220e0aea05bc0f522a102ce1f986e7085e0fe4399939a815b0fcc99286610da60cc4341822d0a7a507400b817481032fcc6a840118cc2004414782da80cb1b6c18d4061a8ce0a5413682a722f901765528265280101168818537004307342c34013802601141b0939d004213dc032813900c20172032c02125520b241eb80452bbe13dcadd8361273a566c37480b3002601941c2923528e200741d1406580424aa416483d7008a577c8d5806523d20632032c02109ee4aa40228361273a0f5c164959b2b761ba40598013027e0e5c84c805d00ca035411680810cce4bd2010c013004202dc05682348043004c022802106c24e7416483d72bbe1ba412d805d028e04fc13e81f500fd01761b0939d05920f5caef959b0dd2096c52180d700fe007413e40218dd2096c022805d006e008401a86e904b6269202ec2c900260f5c02e813b181a501202ec361059256ec1c286e90102290c02e8166808b004c05982c90dd2096c1eb81210e6a0da43698045079e08a411e80e3015a4264147c3ed1aa908a61b38737045213da022c2c902421cd44da92c90dd21b4cb4b9293008a08f48f592a8847b1ba403d823482430b2437483d702424d947dd80e52d260cdc9dd92a90da201ee280807a81671bb41eb825b05920ed4bac80b3004a3ffa11cc3f307f108b61f98536844759141114207882e0bca0fdc417160105fe1d8946106de05fa0fbc209213107967df840d1bc5012e5708e63009e01540258c68835738a42ef8e2e817702ec7bd840d1b9d02ee21680ba834f533caa0803a82d34d345cb416186c60d72064c263053e0aa406482fa82b3164c0d2860b0bfa25da098c0950dca005a075c7cf25d2223c13c851d2ac20e0a05dc4231ba102e610383148167198405d40af8db60b72052c3bb160100ae1968b33054a0cf425f4017812a005c13c80a50026096c3308683091e400c05983d90056477c0ac81488057025400b827904b61984341848f200602940d580b2802f03ac36e8095143602e486480af002e0664059843b02622c04015832c82631db439f87772ada076a05cc095016603ac1ec81a702c217fc18e832105ce30f41918361017205a40cc88b912220c7c2f486150e9613bc0988782834f286c04a416181661db407583d902c20b44174873f27621ddc16f836102d1058604a801304b602cc1ec81a702c207920d5c1ab0291058639f8305012a004c12d871b02c207dc7608d5483ef02cc07583d9017206640b488b906b6178a0b4c33d10d220b40b441a781661db407583d90eee20b40fb814b0c920c14a0d90a107c64fac0d341f781660254009825b07b20796b7b81dd23be06ac330814883bb123c2d941b3806a00e43378148812b025421a83d900260144a4f41af81360fe2057c013086e52e405741a785fa0fa41824125824a19520b4d3ed2141052601d82cf1c3e1b4c093c56512e50496a83930c81d7004c14f40c5880658ea057c3d9035e06942d883d9035e02bc0f3887923bd02e619e83d1079a0adc1f18864816b1bc437984ef02d102ce0d780b4802f56bc00983d903ce02cc073824503d62054a5380b9007a096c3ad8159148600ec52d8457002d02e612d87351aaa11dc00b40b384b60314059914a816b02d404d80df01d203ac076801f047a432431540b587b21dfc05c812503ce02bc05a873707aa0f341e8803b065e536a05ac3d9015e079c05a864d102a07dc01d412587d60e4205cc3d90efe031405c83f1047a0fe42b59544818b0f6416683d1079e1cd4ba540b9815e0f640f380b9102a3cb46aa803b07a206cc715890081731e44059c239029102be1f083ed07f10256009800881170f64a3a81af034a0fe40f385b107da36da015c3c7033206bc3b685fd23fe) (ReplayFast.packedGroup 6 0x2b605680af1c22107483a40af882a10a470a40ada0e2383c211906c814b0d2442e8ae7075102569d6820e81032ccc53e8deb16bd01ee73f8e8b14e101960859346808f105c84d402d95062ce45b88b1716fa571c581402b80120dfc2c340258312054a00bc173038a080c7ed85df1eb5004e847909b084638ba008c0090ec61d540a9400d80121e2c6de8f490249002600b83ad04d20eb400480170cc254ec006801103fe1bb401280d1006a0a1c78982c7049e1b4c3bd812707e2038458f952307ca0c0c7fd96eb19be1962008d7570011003600497570012005c0ff801705f2070439f801100260eb43b580090dda1e442c3837b005a038421b835f0516426c49a88ff008e22544708777121222dc015800d0439011e00888ff002e0be40e0873f00261dac0048065015e100c05c8381063d00b600b80090dda055c016847b1ffe1a12016c0091eae005a015d433016a563200bc0170022089a00bc009002e06948b6802d026e02941d8802b00120de4040876b002e06948b6802d04ee01ec11982dd017e0c8a016c0810ed600ac0048379014a0ec400b81a5005a2b94190807b0e7e061411982dd1dd2506c85a832302f61e04124402d808e02043b5802b00120de400b81a522da02941d880ad01460314016404781021dac0158379014a0ec410e830b053a0cf439f80471dd2025415f40ad81021dac015800906f2005c0d2916d014a0ec405682a1018b01ec11982d9059602fe0bd81b0815b0cf4040876b005600241bc8017034a45b4052887f076200440568243293902b66ac8d4f232a0d1a040c02b0012005c0d2916d014a21fc16882e705e20aac39f80a3026e0cf406380090022356c04086e50cc231aa052c017016101f604b81ae8057005c00486eb091202b200bc017075a0de200bc3ad0056002400b873f02622fcc89b802d019a120c1564017814a0eb403e833d00561db400482e70bfe1ddc4348df7043e02fc06280170556031e2009427264103163728008817f00242b6826b026e3e149e640a5875a01f401580a50bfe0aa2052c76d067a025447b90b528660a8a04ac0090de204c497481cf0762580203ec009054a0a8457282f10b2a1cfc2ff86150e960292015c2f9001201f404a802b067e0bfc3a585950c2a1cfc052d10b060e25da015c76d00220f9c01593a50e7e02fa04ac07d054a0b64150873f274901f60088009076217fc04a82a515ca0b6403e82a10e961854a22883906ae09e4a874095876217fc004809514360b7204ac5ff0762002405f80a504f2511404a831e817f0cb430a8d9a816306949bb40aba20610c204ac33d008d00361718b9f067d00260088095001204b40064095801a0254004815d2c0a091c9bb933b199608442f6818f21ba194a052d1d9106a42d41f388e503320a8c04ec74b1072182430a8204808f352402386090c2a0664102400d80220024009843507620ddc04e81c1014a0aec006873d06de1ddc5cf82f8814b0044009836f07620aac1b282bf0dd208ba04ec01100260ddc006873d07620dbc59982c105d20ca40b881a5038201ee1ab968080a3093402c404589de1e541f940198e6e54348c583d080130024008c011003206948f180cd0b5500660089617053e01ec022876d002256fc1d8809d00a200641bc822106410066008809d00a20ec43b695bf01560064110409d813a0294055c0b10021029605280198032004413d861501b102961d8876d002256fc111409d876201143b680112b7e0de4111832080f744fc008404584c60044adf86e30bfe01143b68222808b00443c782530786049200cc019054a0b8c19680110f1e56fc36e804500a20cfca3083b10bfe0f74922831e808b0a9436e832d0e7e0d2c1aa8045067e1dbc89f821c808b0cb43b695bf228a04c41d84019ac2e00460228011003201ec04e80ab065a0ce4171834b071a1cfc2fe8993014a1b7436c83c5054902ae04e807b003210ec008836f01560b44170873f080617f420b80c5233e06640cd827b017e0aaa055c09d00f6006421d8045042602ac58082fd03f6100c2fe8cb68157004403d801902420bec39f843b06de105c2fe8403022e58a48cf86f109de1b5c99b409d80f6006421d8011008a084c09082ff164e0cfc1728417080617f408b8a012c5218fc37884ef119a4cdc06786e9050101ee022803f279e0ddc00c84370022304c0c64019834a4ddc00c803f034a00441b7804502420ec403d83db0382524439f82d706ee1ddc41f86e907a6376c65880e1058e052c1b58ecc80f700649e78019007e0de400880450762304c0ba816701c2052c0bf4019824200f403d8019034a01141bc858706f621fc1d980c880f701ec06a803d024101ee090803d0022011404e873f00f60b4204ec04500320dec1bc81a52bee119c008836f02ea527404e939080f71cfc609832d16020bfc17e83ef0285006603d83db008a0ec4bb1816100321bb49de80ab050e09140ae944f27e2064421c82c7280102ae0d295f708f6123c01d8245035a513a00cc3b1034a57dc09086e900323a1c9c84019834a006203dc011008a048403d803d014b0dec03280af0db60c7c1738323080658f203dc1c10e7e0044022818c807b00f40a34011824204c40528011007e1bbca3186ef007e199c16492c905b60f0460693f71aaa01ec15a95ea8023)))) (q (q (ReplayFast.packedGroup 6 0x104208bc0c50691043e0628b36820b031459d40c18ece0022031c765001100560628009002a01e406a809309da13ac031845301821de43bd8761069200fc1bf815d02ae16a490b81a68183002406292352201018606286b8802b03140048061002a01e406a80931fc6009c087817d030e13b42758f2722a6018c2298de9205a324420591011aaa1d8403181570b52352c946406181aa0054060810f00c103ce1d5800880c300240628079281247843aa803504de1d8c3bc877b0692018427640c180f2024c08780f302fa030479340f380121d5464687630ef213acb0795ac8183031414b932b06660acc50b80c1205a0c3c81c80330de61bdc3c08b3b1632041414940c19f6650247df4043818a0d241468fbe802b031400480f302120354049811701060eac0be81870f6636f445580151fae3c747c683511bd207140608fce802b0024079809306fe03541d5815d030e36f401f86570212020c3d691970f5e20240628033005a1dac00a827f0085045e004837f0126035414682d32692099c12b8279007e03cc18981090106061c0ae87ad0f6a36f432b91cf232e20cc14d971d0682479408b86ab16e1045e18c8d7d1f2a4ec40f740f38012042406a837f01e64d24a4d828d04ae099c1698fdf062204469198082821f00241d5809281e7002403c809309da13ac1d580c5006603542d48473012603cc0e1928d258a4d1c6489005200e1e047fb40f3801200cc92f837f007e1d54b45927f0ef21dec8f2876b02ae05740d3801500b7195c02d4043808609643df8283028a0a1206ac0091aca03844d8828b1e16031c5ae860d0089031e30a860b16ed02d606280c0815703145994015802a29ca051c77d00fd024e00480a3001243e400484b900120314049912303c202ac9f8932b1e5e00040639023149e47ac91a90672d2618b43458daf016a4192063c70d20ce4d1c83190570d1a02ba055c009018a024c87c9773015609e40f0932b0002031c811870d0066419c9a390570d1a2c1459d91491631031e00480c521f25dcc055932b00021d9c3988349149e0bb48f59067223a47e43458a7b208902ae00480a38ed21de43b3872d2ee6448c83190f91b0636147e4867f0882031401980a302a219d43558b0516762dcc319812e814703145708e632a9e0f22049c00921f2418c05180ab01263822055c0ab023a5214811870d20cd02ae05184ad0111028e82b841920c5024e20e917320a1022e00489b122464efc0c3800c80eb355416292f680e75cdc068404fa57a02aa023c0c5051a013c06e834903ca0352019c033150e011c3b6808b1fe9011e0198a870162011600480c716ee17f40198a87008a2c24b028467008e00fc1bf81a316fa013c0354047801200cc543960516ca031c5bb860b051617f40228af31612100c83483ab163a0d540a68b7d0126011a019c0c5008a2bcc584873f167e031c5bb8033029603843b680748067031459f80c716ee2c240228af30456181403981bb2c061db401994ff034a028c0cc823916b1011600480c5167e031c5bb80f3150e08ac30286e916ca2c244c0804516b204441bf802916fa00e43378f13058e1b7c369812701c2052cb0194ff28c2043a088c0c51302031c5bb8b3f16ca03cc543822b008a2d643028b09080615cc32388c9106e0434070814b27aa447c087c199165a06d4102410d8012100c145860b1f5e0a2484d4045807e4c7c201866f058e011497840f38012031c4c0815d26ee563c0fc816b08f21242077c0c5051a013c06e83491ae90356062828d009e03741a48fc0818f002406a8b7d01de2d6436f8b0900ee031a06ac00906fe035400440ef801200fc06ac78b24fe092c5c040cf84e60042063c009150e181c3c5903d163a031cb458b80818f00245b2878b019e069407085ab0296119ca3080ef165a287457940c3a2e64bf204dc015161100a604d8cb0802b2bf40638015005218040d2957d019100a600480c500521e2c06380c30de21b9c922825b03b24c7a061c03d001203143c586e7248a096c98f81d90cde030c52b84ef07e656348ed9432807b5a2c004402995fa03145808605018e0054308840301aa08ac1fb8e451192232c46388b1114a42d46fa86f100521b9c01e86d10d9a516439a872d01e6051c09f9235275a15747cb40f38e9604e47918bce807b13bcaff83f280531bc458086110c0a00a49a9803c81ab031457b40c7802a031c00a80f301aa00243aa86d7170a528c38181b90221035606a80088217568c00440f3801246cc06ac755002a44c454a8b010b0e08ec57e84030269005600497730029034ebb98008802b0024062837f007e1dac0698b3313462f745f08bc70c0e03545f1927f2d161dec5808611002a2f4c07985930e6e069410a8ca081e700243aa85ad0b560edc23981571a99035600480c506fe1aac5f040d381a600241bf803f0ed62f2c5e68bc90e7a181c06a8b01045618440d040d580120dfc004968b07362f3a069c00906fe00fc06a8b010f16034c304865501d7036400481872245034e9d390b50ed62bec09480d281b326c400440d59c421824306820501c206640a58260819f1db4300810e819b0fd410d40c983962c0a063c24b1609031687d8008817f06ac6e840078012001ca5140b985660ac407a803502ed02d65b08c590c223192057c5bd16c1) (q (ReplayFast.packedGroup 6 0x7bc0fc811d0f861cb44da405380d2018c0a887790ef60c340898053007e078405e406980c600fc0a8877b28f2018c043806904ce00a2034c1510ef61de40f093ba80c7018c08a816100d1045604c815080c705640b080628207056406582b1142e3c4a07cc20d042e065204cc1f90131032e0a280c08177408405d809302b24ff4a2e870d20b902ee38b902080d3023403485870836024a034c0692186023405d8103019610b407c8e370125040e881951881f3430c21684150126415480f811f0b6e163c1078559264d032e03480bb011a103c82640bb948202ce06f8005263d01a60ac806382a602349af806900c502c62db820e811b05640464099823a43ac86181fe811b02648348e2b016e01ec096969d1c5602dc1459449011a02ca04cc09916c200cc3088b7280cb0194a1140a3841e184410340a18c1a2d7204cc0c1028a0264050906b0d121a2c82c800128de12c2050c0c1028a05443bc824b142e01943074099818205140a88779049603e40fc82b3204a0004386868d20d6019482c407f829a195203dc0b7278501e60ae81ba80c7018c703841d2099018e20a84231c09015e0168013018e070a025caa12622163c2ac821a802f04cc00b40318176108c2ef9088805b00c4016840d085a3842018ce1320e6108c83e402d9c2a109c83a401d807200c401181be8037007483a907d003641c200ec01d20e61054837401d844a10b4836400f83ea47ba002c00f023e00b407380e301ca00d40c8800501c218b400e8205036e06240698159030a028200ec0050161005e0e881ad0386074c8054005800a039c01c800f0226047c00b813d12e603940c481590e0a4c92002c00f0226047c00b813d0062039c016819101c64c4c01c911301ca16b410184472316001400e809302fe1c143bc877b04ea3a1400c804a803b105c560400592363a042168004802f039c007811f005a064407193130eda00e48898113023a01e401180a32536142c00e86d70ef21df4377852900ae16b40f8872f2316018c14681b5030601ec6a983e3002e026c349873f0425005e1468f3d002e04ac0ba8a8a80f7039c0719313031a04540524057803a1de4007818902a100760078099031202640738039001e047c051929b022614ec016819101c64c4c88985ad0e5e111c0bf877b0276007413686c929c6012e069818301950076051929b001e044c01680e3004600e42d6844701ce047c29d817f0ef604ec0c6811d049a064400e872f006200d4521911301ca387c03f92c103be015c0258693036201ea04cc0e70072003c08f80a3253600b40c89113004600c401a8a4301ce038c98980e502b20304382807f028a026413681770195028e007811f005a0644071876d0226047401a85ab0b661cbc0a5818900c605b4049877b250208ec1268baf0146040c1fe835703da34548a240a38062008c0d940a18072008c0188d55006a290c16780a30795003e0508153007201a40074115838606c4092930d018e3b4420181c481ab026c09a40a1806200d40119033028600e48b580e70072028488981de81431cdc0a1814f0ef6038c3bc80a101aa05ec0c2802d01ce00e488994b7031e16a40fa80ac81ab00c401a80232066050c07380e301ca00e400e91132c361a7c0ef8c8d25a9028639b8143029e1dec3bc8031006a008c819802d01ce038c07280390142444cb0d869f03be323496a81c11fa5028639b814f0ef6039c0f581ed0232514c88980fc805b00e407391130246046c08a80e701ca00d4018802301a600b4382814302b242c452d818700e100b601a80310046054c81981728027004c0168e27085a38ca016c40d084e424200ad037084640c2003c093002a03540c481870322004400a80930ef20354079815d004a072c003802c807b00f471c8d9e802b03540498189002a0354050817d1b91028600a8e2d01aa024c11380a109d6583c718821d1c5e08a40c38ddc843b38ac05b812d1bfd02861138e2d012637c410e8ddd01e6057405083751c2608a405a8e2e845316ec31b8b5c844f053401e95468447159c110417d82fa024a110c4b1251a035a10ec187012503160629306814b03140524095818a0252040c0c5010100b6062802c809703140254215818a45f2109c0c507490406062810080ef0314118400980ee0022065c0c5019508467258008841f031457341bd837a0022103c0c515d5028606280a080df031403740dd818a0372005c0c50015012606280488407592400441ff818a34c2038c009018a01c20fdc859001107e6062923483eb031490e41ef818a47aa0f2c0c525d50786927800883b30314a3341cf818a55ca0e6c0c51921071606286c6838703143cd41c1818a544a0ddc0c5275906e606290ec836b40f400441b1818a2a7a0d7ce53001106b60628a7a835703145c641a7818a46aa0d1c0c515c106860628a4e832f44c400441919b7a002200fc0c5003d06360628300830b0314b4b417fa81600220bdc0c5278d05d6062964a82e755540044171818a53920b6d435001105ae0628f0882d349fc0044167a26600220b0d1230011056687c800882a31da4004414f8ec600220a6c78b0011051e3b08008828b1d5c00441438eaa002209fc0c5161904e60628b38826f03144ab4135818a2a4a099c0c5081504c60628254825b03141a74121818a) (ReplayFast.packedGroup 6 0xe0008003279e001400480d9032e062401e872f005e16aa002c003279e0a3401f8005022e081c7318fc106a2009c45580290f66008c003800b1bc600349d987e11d123ef407f9210801b000c9e7828d000a398c08b8207000e002c6f18fc106a222ac3d98fa90105002e00084df2b55001e0008003000a081c9e78e63022e0a347e083511152200401f800709d6010ca3e818b0312060c7448f891de23c6c0e49302800f0004adb827309d1000e00180e1034a16ac03e804f000e002c2c3801f0095002e00085ab02be055c0c480f3002200940a390b11a95001e0008003034a16ac0708189029a033a001c001000603640cb81670116061c3978143001a01fc0c885ab13e214bc9cd4003800203cc0028b0116ee001c9df8bad0e7e092c58a810f16a617fc00140078516081c08b828d1cc63f0c0e592a0800b00040798631000a00fc00f8417277e001c3b685fd0496072c06480332a9e04a409c812f162d001e07081a50096052c00340058c62002c9e7802b082e005400380df000a052c0ee91a48017004c00e8117175e0104000863101e6002c39f8037029603842d985fd038e119c44a913910c2006402a8f3d0092068c15c8adf084100660358ba68017000414680f301aa026c5478a8900162a545488f3d1ae60b52009c01d0032004c9e78baf0062052c0238037013629ca023c013279e01063b580ee806f000431880f300b500c600c801d002600c407485ad0b461ccc39785b3090a11cc070814f0ef20522018c0010b5a168c39b872f01c203cc84c814f0ef605ea009c0010032007431880f30b0e105c003814b01c216cc2d6876d292e168401b801501be038c0738005196a4c4c6f0911300b228640c780bf0026123c09480710c1600c404080fa802b000420b86310b0e001c0a585b3003a03cc5208015196a04c40c74015803a105c3188587000e052c01b85ad0b42038407b9113002a063c10f8095006604340508012802b161c003814b0b5a168407b911301c216cc6f08117043202fc00980330146005201bc0010b5a168c2d980e101e64fc40fb918b013e063a00cc001003a18c4079803f082e007c00c8171012e4fc498f8023006a02240c7814b000e2a84878858f2132462c06640198002007c01f8417003a18c407980190b5616cc39b814b2c0e001c5508ef90efa05ea00cc03f082e00640a58273000d007e01f80b2803316b400e863100321dec0bf4019800216b4245803f2d3603cc00c8d53065e06140b580c524510076b02815d003a00dc1ec801f229a079c98f403780020074318803726ee0694145815d2c0a03cc0d581330082062c0c0805300ba00fc2448417008e183483f405d82ba30bc3bd821080a73e940bc80a48083350c76c81e8803b0004318803726ee0694145815d2c0a03cc9f8801d035604ccb868237031e43746a1401d8002025c3189377034a0a2c2d0873302ba581407983d90352010400e81bf00b2576c014805f26ae00cc2c380710c1a030c0094041839a04848eb833705dd00de0009377034a1cdc2c980f3022e00dc19e863105161b742fe876d00661834a798d8103b62c449d2941b033224c45854037800218c49bb81a505161b742fe815d01e6045c055860b006e03740058137027e1cfc0fe95a90272080c0824037815640ec20193cf051a068c7e1400f8ef61de4646805d064e237410a400182c202340ac804102a203043bd8731028a019401b84930b6e018c000800f0aba02d4988807b2b820864034400f80da0564007808f00a6409a031c065011a00dc2db85bd018205140ac82b3017202dc799403780c601b401b81590082156c11040658182051439681510ef201b40ac800f16c2083c037902114d60194366406f80da056434686890002285c814406d801e045a029caef067a0412020c15900c6058404980cb279e014c007811700660a3402081010252553c01f806d1f7253cc02a406d841e081c037870f02c5014e11085690ace0734535800f22f602340078033051a021402a81a31cc60fa431a90488083003c146808d022e18d47318fc701623ee2007c0cb001d00de01f80ba803700b4520801a801f040c0008053010e4fc4048803701ee15040fc92cb02ee0504a6e81f51c063dbc80e8ef7062604240208165040241242ae856b001d00de0488087020600040ac82d3015e01b405381ef034205dc01b84b103ea403c4df88ec814f01b4057809100a6018c081800105a607d4701901d201e0c4c084825d022101b60578091010e014c03181590206294c0368037287a05bc25881f505862af4053406d800201b40bb81f303de082c01981f51c06412c80e8f9b0dee036c08487b1010502be048808727e2018c1eb9637079a0d9c0144091810e4fc402981cd030a0e3c09980912239021e0298087039a061409983d700c251fc07c8195024233640c980af018a075c0f1815502b60c24181823f0dda2a6a057c3d7029a2c8c08587c90e5a0902043c159010e058403d86e900ca068402981030002064c0ca80af14164aa40f181b8815f06540c9931d03ea380c795901d1ede4104824831302121fb2043c159015e0884057805301ce03dc08981e1010d044e2b3855b035d02be081815924f201a2043c1312a9101a600080691c1606b2034cf2b137e4104057904680a7030402981590342))) (q (ReplayFast.packedGroup 5 0x149c280c30032001400b4019a1e6001c07085b30b5a05e400f8021001a0062010d07b2102177c7bb401f84125c3200cc34d114e468400c842320ee3cd44948efa8033385c6e289291b61004e00581330042007c03f80d9002609cc00c40218322007e0078b5c8017003c00493cf02d22d8400e800b03221aac68b400f801e0076004814f0e5e09cc2d5401b8516031c70b9081084641da00cd3830159004e0048fa501ae06f2007c1330012003c00280130ca2088c128800d0036005407e4013801e04cc00293850026005400bc0c3001a00b2009c0050b5616cc0d280790516088442e400f83222c040c88b2702665ac40098017001e00640cd819d033e2ddc30a809d21023e8483f8909106e019c054804d2426367200ccf771ef256c430a85b90b76213489e8c5c801f06440048199001e052c0bf85ac802f064410280e10332052c007401385161824019874b1072242441b81070151003e6a1839e8013000c00980090017005400385b28013004c3bc877b03b200a401c8023279e034c0078009007e0534005801900c207bca218075196a18b427581a706561a8c00b401980261de43bd81d90052008c004803f049a5844ac780bc8017004c3bc877b03b200a401c8023007e034c07380f7039a07e403a824d1996513c05e4009802600fc069877b0ef200241118a6b044210c407680e701ee07340fc855b0946497c0018029001600d4126807500324d2c1fe8015289d00263bd87790012076400140098006004c25384a5000a00fc9e780d3001200a40058669001e008c350801d003e039407a80bd196a5d8200fc0130052008c01f877b00121de4ac782c72a824b5409381a4803b00640118013007e034c3bd80090ef209340f78cb501e2063c2d495408033004c01f877b029a1de4b0285b309da073c3f7824c8027034c3bd80090ef2000c0ec8013003219a400e800f1f46586a009c0130ef21dec00181d902a6000404c90c300a100763bc877b01a6000c0ec8009003219a400786a480271de43bd80d3000607640a6801303ca161c01093bf263e5a6c00f800f049a163c298855f0d460e8200cc779279e54acb8d81fa802b120c2398485000e16b42d1800300ee00ec7898485000e16b42d184730906000c03b803b0e66038401f81270dd2464a000c0250001004eadb800080230624000400d83160002004c1470001001e0c38000800b050c0a780030ef61de40ec807301a6050c0a78003001e000400281870b6616b46d58071007e3c1a002c143029e1dec001877903b2034c002800f1d0a0342002c001030e000c0a1814f0ef61de40ec8181046e58cc0a1866719e9) (q (ReplayFast.packedGroup 2 0x34c0fa8001000a087c00586310266003400380e10b661db414580150186015c00d856d16c207540224001803a002c000800f0c620a2c070800902d2088c00884ea801f002c09981f5003a350a000c009029e1cbc0a185ad003a0002005c00b038a003c00e8190801f002c07581c4801704cc007800b0026) (ReplayFast.packedGroup 0 0x600040048a1c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38901 : (runProg 6 (evenMask 217) (s38901,get4 s38901 0) p38901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h56 h64 h76 h84 h90 h106 h107 h108 h110 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,Z7615,(R u1 Z3 1)⟩,⟨(R u7 Z720 7),Z4450,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R (R Z5388 u90 90) u107 107),Z1584,Z1584⟩,⟨(R u62 Z2358 62),(R Z6835 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3651,(R Z7791 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z884,(R (R Z4914 u20 20) u84 84),Z884,Z884⟩,⟨Z1751,Z5540,Z1751,Z1751⟩,⟨(R (R Z2610 u116 116) u122 122),Z6939,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1121,Z1121⟩,⟨(R u117 Z1903 117),Z5733,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),Z7153,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2069,Z6521,Z2069,Z2069⟩,⟨Z3231,Z7389,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨Z761,Z4523,Z761,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6863,Z2429,Z2429⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨(R Z942 u20 20),Z4953,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z6976,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4050 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R Z5103 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1950,(R (R Z5810 u107 107) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2940 57),Z7220,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z620,(R Z4263 u90 90),Z620,Z620⟩,⟨Z1391,Z5239,Z1391,Z1391⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6717,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨Z794,(R Z4616 u107 107),Z794,Z794⟩,⟨Z1655,Z5458,Z1655,Z1655⟩,⟨(R Z2477 u64 64),Z6889,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z297,Z3754,Z297,Z297⟩,⟨Z1051,Z5005,Z1051,Z1051⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨(R u117 Z2748 117),Z7017,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R (R Z5127 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1977,(R Z5868 u127 127),Z1977,Z1977⟩,⟨Z3018,Z7277,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4326,Z652,Z652⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2204,Z6751,Z2204,Z2204⟩,⟨Z3380,(R Z7518 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨(R u1 Z827 1),(R Z4671 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6916,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1092,(R (R Z5060 u20 20) u84 84),Z1092,Z1092⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,⟨(R u62 Z2790 62),Z7063,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1274 121),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),Z6099,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3104,Z7334,Z3104,Z3104⟩⟩,⟨⟨Z686,(R Z4387 u107 107),Z686,Z686⟩,⟨(R Z1547 u90 90),(R Z5346 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2316,Z6794,Z2316,Z2316⟩,⟨Z3427,(R Z7578 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7627 u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4471,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5392 u90 90),Z1600,Z1600⟩,⟨Z2401,(R Z6843 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R Z190 u84 84),Z3670,Z7818,(R Z190 u84 84)⟩,⟨Z909,(R Z4921 u90 90),Z909,Z909⟩,⟨(R u106 Z1755 106),Z5564,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 Z2619 52),Z6948,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1126,Z1126⟩,⟨Z1919,Z5741,Z1919,Z1919⟩,⟨(R u56 Z2882 56),(R Z7163 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u76 Z586 76),Z4211,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1376,(R Z5202 u90 90),Z1376,Z1376⟩,⟨Z2078,Z6581,Z2078,Z2078⟩,⟨(R Z3235 u64 64),Z7400,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7696 u28 28),(R u65 Z25 65)⟩,⟨Z773,Z4531,Z773,Z773⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨(R (R Z2450 u107 107) u127 127),Z6869,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z270,Z3727,Z270,Z270⟩,⟨Z958,Z4977,Z958,Z958⟩,⟨(R Z1813 u107 107),Z5602,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,(R Z6992 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5109 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1956,Z5821,Z1956,Z1956⟩,⟨(R u57 Z2947 57),Z7245,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4283 u90 90),Z628,Z628⟩,⟨Z1427,(R Z5257 u127 127),Z1427,Z1427⟩,⟨(R u106 Z2171 106),Z6725,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3339,Z7476,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7738 u28 28),(R u1 Z41 1)⟩,⟨Z798,Z4624,Z798,Z798⟩,⟨Z1659,(R Z5475 u107 107),Z1659,Z1659⟩,⟨Z2488,Z6893,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z304 7),Z3759,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),(R Z5023 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1829,Z5638,Z1829,Z1829⟩,⟨(R u117 Z2761 117),Z7024,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,(R (R (R Z4127 u20 20) u84 84) u90 90),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5132 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1987 7),Z6031,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z7287 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,Z4339,Z663,Z663⟩,⟨Z1490,(R Z5316 u90 90),Z1490,Z1490⟩,⟨Z2215,Z6759,Z2215,Z2215⟩,⟨Z3386,(R Z7526 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3619,(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4702,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1733 u42 42),Z5509,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u121 Z2547 121),Z6921,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3859,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1101 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5691,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7073,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4162 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5166 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z6247,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7344,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z700 u110 110),Z4402,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1560,(R Z5355 u90 90),Z1560,Z1560⟩,⟨Z2321,(R Z6802 u108 108),Z2321,Z2321⟩,⟨Z3443,(R Z7590 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4506,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R (R Z5402 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2407,Z6849,Z2407,Z2407⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3677,(R Z7827 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4938 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1761,(R Z5571 u127 127),Z1761,Z1761⟩,⟨Z2651,(R Z6961 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z344 7),Z3886,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5790 u107 107),Z1931,Z1931⟩,⟨(R u56 (R u52 Z2890 52) 56),Z7176,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4227,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1381,Z5214,Z1381,Z1381⟩,⟨(R Z2082 u120 120),Z6661,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7413 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7713,(R u65 Z29 65)⟩,⟨(R Z780 u12 12),(R Z4551 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1642,Z5437,Z1642,Z1642⟩,⟨Z2454,Z6877,Z2454,Z2454⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R Z967 u84 84),Z4985,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5618 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z6996 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4078,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5116 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R Z5827 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,(R Z4306 u90 90),Z638,Z638⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6739,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨(R u76 Z802 76),Z4644,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1675 1),Z5482,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6897 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z308 7),Z3778,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,Z5034,Z1070,Z1070⟩,⟨Z1833,(R Z5652 u127 127),Z1833,Z1833⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7031 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4135 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5140 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1995 7),Z6059,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7297 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z676 u30 30),Z4347,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1498 u125 125),(R Z5325 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2259,Z6774,Z2259,Z2259⟩,⟨Z3412,Z7536,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R Z7772 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4904 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u42 42),Z5514,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,Z6926,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5071 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1872,(R Z5719 u107 107),Z1872,Z1872⟩,⟨Z2825,Z7084,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4168 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5172 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u56 Z2042 56),Z6337,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z3181 62),(R Z7356 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4434 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1569,(R Z5361 u90 90),Z1569,Z1569⟩,⟨Z2339,Z6813,Z2339,Z2339⟩,⟨Z3451,(R Z7594 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,Z7657,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4511 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5419,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2418,Z6855,Z2418,Z2418⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3690,(R Z7837 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,(R Z4945 u90 90),Z935,Z935⟩,⟨Z1787,(R Z5586 u127 127),Z1787,Z1787⟩,⟨Z2657,Z6970,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z364 71),Z3907,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1940,(R Z5797 u107 107),Z1940,Z1940⟩,⟨(R (R u56 Z2902 56) u64 64),Z7199,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z599,(R Z4255 u90 90),Z599,Z599⟩,⟨Z1387,Z5222,Z1387,Z1387⟩,⟨(R u57 Z2099 57),Z6705,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7726,(R u65 Z33 65)⟩,⟨Z787,(R Z4595 u107 107),Z787,Z787⟩,⟨Z1650,Z5446,Z1650,Z1650⟩,⟨Z2463,Z6885,Z2463,Z2463⟩⟩,⟨⟨Z293,Z3741,Z293,Z293⟩,⟨Z1044,Z4995,Z1044,Z1044⟩,⟨(R u52 Z1821 52),Z5625,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2680 52),Z7003,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R Z5121 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z1972 u110 110),(R Z5846 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7262,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z647,Z4315,Z647,Z647⟩,⟨(R Z1470 u30 30),(R Z5283 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2195,(R Z6744 u108 108),Z2195,Z2195⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R (R Z7750 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),Z4651,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6908,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z3824,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5046 u127 127),Z1082,Z1082⟩,⟨(R u52 Z1837 52),(R Z5662 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7054,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4142 u20 20) u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1245 57),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2007 71),Z6081,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z7303 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4371,Z680,Z680⟩,⟨(R u126 Z1536 126),(R Z5338 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2267 u12 12),Z6780,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3420,Z7558,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7781,Z141⟩,⟨Z864,(R (R Z4909 u20 20) u84 84),Z864,Z864⟩,⟨Z1744,Z5521,Z1744,Z1744⟩,⟨Z2585,Z6931,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3874,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1114,Z1114⟩,⟨(R Z1897 u53 53),Z5727,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2834 56),(R Z7130 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4183 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1364 u28 28),(R (R Z5178 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2057,(R Z6411 u28 28),Z2057,Z2057⟩,⟨(R u126 Z3201 126),Z7367,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4440,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,(R Z5368 u90 90),Z1579,Z1579⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6829 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3456,(R Z7601 u108 108),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R Z7623 u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4462,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1585,Z1585⟩,⟨(R u62 Z2362 62),(R Z6839 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3661,Z7798,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z885 u20 20),(R (R Z4915 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5557 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2611 u122 122),Z6940,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1123,Z1123⟩,⟨(R u117 Z1905 117),Z5736,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),(R Z7154 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z580 76),Z4195,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1373,Z1373⟩,⟨Z2071,(R Z6549 u28 28),Z2071,Z2071⟩,⟨(R Z3232 u64 64),Z7391,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨Z762,Z4524,Z762,Z762⟩,⟨Z1633,Z5426,Z1633,Z1633⟩,⟨Z2431,Z6864,Z2431,Z2431⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨Z1792,Z5593,Z1792,Z1792⟩,⟨(R Z2662 u116 116),Z6979,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,(R (R Z5816 u107 107) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z7224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z621,(R Z4264 u90 90),Z621,Z621⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6719,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3328,(R Z7470 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z795 76),(R (R Z4618 u107 107) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1656,Z5459,Z1656,Z1656⟩,⟨(R Z2478 u64 64),Z6890,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨(R u117 Z1053 117),Z5006,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 Z1826 52),Z5633,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u117 Z2755 117),(R Z7018 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4119 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R Z6015 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7278,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,(R Z4334 u107 107),Z653,Z653⟩,⟨Z1481,Z5301,Z1481,Z1481⟩,⟨Z2207,(R Z6754 u28 28),Z2207,Z2207⟩,⟨Z3382,Z7519,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R Z7759 u28 28) u108 108),(R u65 Z70 65)⟩,⟨(R u1 Z828 1),Z4686,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R Z5498 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6918,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1095,(R (R Z5061 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨(R u62 Z2792 62),(R Z7064 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,(R (R (R Z4155 u20 20) u84 84) u107 107),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z6149,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z7338,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z689,Z4391,Z689,Z689⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨Z2318,Z6795,Z2318,Z2318⟩,⟨Z3428,Z7583,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7631,(R u1 Z9 1)⟩,⟨(R u71 Z736 71),(R Z4478 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u127 127),(R Z5395 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2402,(R (R Z6844 u28 28) u108 108),Z2402,Z2402⟩⟩,⟨⟨Z194,Z3671,(R Z7819 u108 108),Z194⟩,⟨(R (R Z911 u84 84) u90 90),Z4930,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 Z1756 106),(R Z5565 u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u52 Z2620 52),Z6950,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,(R (R Z5088 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1924,(R Z5742 u127 127),Z1924,Z1924⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7164,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4218 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1377,(R Z5206 u90 90),Z1377,Z1377⟩,⟨(R Z2079 u120 120),Z6633,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),Z7405,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,Z7699,(R u65 Z26 65)⟩,⟨Z774,Z4536,Z774,Z774⟩,⟨Z1638,(R Z5434 u107 107),Z1638,Z1638⟩,⟨(R Z2451 u127 127),(R Z6870 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z271,Z3729,Z271,Z271⟩,⟨Z961,(R Z4978 u127 127),Z961,Z961⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6993 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5113 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,(R Z5822 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z7248 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z631,(R Z4284 u90 90),Z631,Z631⟩,⟨(R u76 Z1430 76),Z5260,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6727 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3341,(R Z7479 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7740 u28 28),(R u1 Z42 1)⟩,⟨Z799,Z4627,Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z5479 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z6894,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),Z3760,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1062 117),(R Z5027 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u52 Z1830 52),Z5641,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u117 Z2764 117),Z7026,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,(R (R (R Z4128 u20 20) u84 84) u90 90),Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5133 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),Z6035,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z7289 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z665,Z4340,Z665,Z665⟩,⟨(R Z1495 u125 125),(R (R Z5318 u90 90) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2247,(R Z6760 u108 108),Z2247,Z2247⟩,⟨Z3388,(R Z7528 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),(R Z4706 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u42 42),Z5510,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1102 u30 30),(R (R Z5066 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5692 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 Z2815 126),Z7075,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4163 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5167 u20 20) u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u71 Z2023 71),Z6271,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7348,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z701 u110 110),Z4414,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1562,(R Z5356 u90 90),Z1562,Z1562⟩,⟨Z2332,Z6806,Z2332,Z2332⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R Z7647 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4508,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R Z5406 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2411,Z6851,Z2411,Z2411⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3679,(R Z7829 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z915 u90 90),(R Z4939 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2652,Z6964,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z3898,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1936,(R Z5791 u107 107),Z1936,Z1936⟩,⟨(R u56 (R u52 Z2891 52) 56),Z7179,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4248,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨Z2083,(R Z6673 u108 108),Z2083,Z2083⟩,⟨Z3317,(R Z7424 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R Z7714 u108 108),(R u65 Z30 65)⟩,⟨Z782,(R Z4590 u107 107),Z782,Z782⟩,⟨Z1643,Z5438,Z1643,Z1643⟩,⟨Z2455,(R Z6878 u108 108),Z2455,Z2455⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨(R Z968 u84 84),Z4989,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,(R Z5619 u107 107),Z1818,Z1818⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z6998 u28 28),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u1 Z401 1),Z4079,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,(R Z5831 u127 127),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4308 u90 90),Z641,Z641⟩,⟨Z1459,(R Z5267 u127 127),Z1459,Z1459⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6740,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3355,Z7496,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7744 u28 28) u108 108),(R u65 Z62 65)⟩,⟨(R u76 Z803 76),(R Z4646 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1689 65),Z5483,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6898,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z309 7),Z3780,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5036,Z1076,Z1076⟩,⟨(R u52 Z1834 52),Z5655,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7035,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4138 u20 20) u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1235,(R (R Z5141 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z6067,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7298,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4362,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5327 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6775 u108 108),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3413,(R Z7548 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3637,Z7777,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z854 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1740 106),Z5515,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2564 52),Z6927,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1108,Z1108⟩,⟨Z1893,(R Z5723 u107 107),Z1893,Z1893⟩,⟨(R u56 Z2830 56),Z7092,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4170 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R (R Z5173 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u56 Z2044 56),Z6357,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3182 62),(R Z7359 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z705,(R Z4435 u107 107),Z705,Z705⟩,⟨Z1574,(R (R Z5362 u90 90) u127 127),Z1574,Z1574⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6814 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3452,(R Z7596 u28 28),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7669 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4512 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5420,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z6856,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3691,(R Z7843 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),(R Z4946 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨Z2658,(R Z6972 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1945,(R Z5800 u107 107),Z1945,Z1945⟩,⟨(R u57 Z2936 57),Z7204,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,(R Z4258 u90 90),Z609,Z609⟩,⟨Z1388,Z5227,Z1388,Z1388⟩,⟨(R u57 Z2100 57),Z6713,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7727 u108 108),(R u65 Z34 65)⟩,⟨Z788,(R Z4598 u107 107),Z788,Z788⟩,⟨Z1652,Z5447,Z1652,Z1652⟩,⟨Z2467,Z6886,Z2467,Z2467⟩⟩,⟨⟨Z294,Z3750,Z294,Z294⟩,⟨(R Z1046 u53 53),Z5000,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1822,Z5626,Z1822,Z1822⟩,⟨(R u56 (R u52 Z2683 52) 56),Z7006,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4095,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1191 56),(R (R Z5122 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z1974 u110 110),(R Z5852 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7273,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z649,Z4318,Z649,Z649⟩,⟨(R Z1471 u30 30),Z5285,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2196,Z6745,Z2196,Z2196⟩,⟨Z3373,Z7513,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),Z4666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5492,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6911,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1083,(R Z5056 u127 127),Z1083,Z1083⟩,⟨(R u52 Z1838 52),(R Z5672 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7058 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4143 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2010 71),Z6083,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7316 u108 108),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z681,Z4375,Z681,Z681⟩,⟨(R u126 Z1541 126),(R Z5340 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6786,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3422,(R Z7561 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3645,(R Z7783 u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨Z873,(R (R Z4910 u20 20) u84 84),Z873,Z873⟩,⟨(R u106 Z1746 106),Z5530,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2605,Z6932,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1116,Z1116⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨Z2842,Z7138,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4184 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1368,(R (R Z5181 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2058,Z6471,Z2058,Z2058⟩,⟨(R u126 Z3203 126),Z7378,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4443,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1580,(R Z5371 u90 90),Z1580,Z1580⟩,⟨(R Z2347 u125 125),Z6830,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3458,Z7604,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,Z7624,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z4466 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,(R Z5390 u90 90),Z1590,Z1590⟩,⟨(R u62 Z2364 62),(R Z6840 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u76 Z182 76),Z3663,(R Z7799 u108 108),(R u76 Z182 76)⟩,⟨(R Z887 u20 20),(R (R Z4919 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1753 106),(R (R Z5558 u107 107) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6941,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z5737 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7155,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z583 76),Z4199,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1374,(R Z5197 u90 90),Z1374,Z1374⟩,⟨Z2074,(R Z6551 u28 28),Z2074,Z2074⟩,⟨(R Z3233 u64 64),(R Z7392 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7693 u28 28) u108 108),(R u65 Z23 65)⟩,⟨Z768,Z4527,Z768,Z768⟩,⟨Z1634,Z5429,Z1634,Z1634⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6865 u108 108),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨Z268,Z3719,Z268,Z268⟩,⟨Z954,(R Z4965 u127 127),Z954,Z954⟩,⟨Z1794,Z5596,Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z6981,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4058 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5107 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1953,Z5817,Z1953,Z1953⟩,⟨(R u57 Z2944 57),Z7241,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z625,(R (R Z4278 u90 90) u107 107),Z625,Z625⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z7471,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z796 76),(R (R Z4619 u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1657,Z5462,Z1657,Z1657⟩,⟨(R Z2479 u64 64),(R Z6891 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3757,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z5007,Z1054,Z1054⟩,⟨Z1827,Z5636,Z1827,Z1827⟩,⟨(R u117 Z2757 117),Z7019,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4122 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z5130 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u7 Z1984 7),Z6017,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z7283 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R Z4335 u107 107),Z654,Z654⟩,⟨Z1485,(R Z5312 u127 127),Z1485,Z1485⟩,⟨Z2210,Z6755,Z2210,Z2210⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5502 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6919,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1098 u30 30),(R (R Z5062 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5686 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7068,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4158 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),Z6151,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7339 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z692,Z4394,Z692,Z692⟩,⟨Z1554,(R Z5350 u90 90),Z1554,Z1554⟩,⟨Z2319,Z6799,Z2319,Z2319⟩,⟨Z3430,(R Z7588 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7634,(R u1 Z11 1)⟩,⟨(R u71 Z739 71),Z4482,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u127 127),(R (R Z5396 u90 90) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2404,(R Z6845 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3672,(R Z7823 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4935,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1757,Z5566,Z1757,Z1757⟩,⟨(R u52 Z2623 52),Z6956,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3884,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R (R Z5089 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1925,Z5745,Z1925,Z1925⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z7167 u108 108),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4219 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1378,Z5208,Z1378,Z1378⟩,⟨(R Z2080 u120 120),Z6641,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z7406,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7700,(R u65 Z27 65)⟩,⟨Z778,Z4546,Z778,Z778⟩,⟨Z1640,Z5435,Z1640,Z1640⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6874 u108 108),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z285,Z3732,Z285,Z285⟩,⟨(R Z964 u84 84),Z4983,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),Z5606,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2668 52),(R Z6994 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z392 1),Z4067,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,Z5823,Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z7250 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R Z4290 u90 90),Z632,Z632⟩,⟨(R u76 Z1439 76),Z5261,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6731,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3351,Z7482,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7741 u28 28),(R u1 Z43 1)⟩,⟨Z800,Z4641,Z800,Z800⟩,⟨(R u1 Z1666 1),(R (R Z5480 u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2490,Z6895,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z306 7),Z3762,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1064 117),Z5029,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1831,(R Z5642 u127 127),Z1831,Z1831⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7027 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z446,(R (R Z4130 u20 20) u84 84),Z446,Z446⟩,⟨(R Z1232 u120 120),(R (R Z5136 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1992 7),Z6039,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z7293,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4343,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1496 u125 125),(R Z5321 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨Z3390,(R Z7530 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,Z7769,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),(R Z4730 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5512 u107 107),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R (R Z5067 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5697 u127 127),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2816 126),Z7077,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z519,(R (R Z4166 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5170 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2030,Z6273,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7350,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4419 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1563,(R Z5357 u90 90),Z1563,Z1563⟩,⟨Z2334,(R Z6808 u28 28),Z2334,Z2334⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R Z7649 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4509 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R (R Z5407 u90 90) u127 127),Z1606,Z1606⟩,⟨Z2413,(R Z6852 u108 108),Z2413,Z2413⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3684,Z7831,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4941 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z5576 u127 127),Z1773,Z1773⟩,⟨Z2655,Z6965,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),Z3899,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,(R Z5794 u107 107),Z1937,Z1937⟩,⟨(R u56 Z2894 56),Z7183,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4251 u127 127),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1385,Z5220,Z1385,Z1385⟩,⟨(R u57 Z2095 57),Z6677,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7429,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7715,(R u65 Z31 65)⟩,⟨(R Z783 u12 12),(R Z4591 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1646,Z5441,Z1646,Z1646⟩,⟨Z2459,(R Z6880 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z291,Z3738,Z291,Z291⟩,⟨Z969,(R Z4990 u127 127),Z969,Z969⟩,⟨Z1819,(R Z5623 u107 107),Z1819,Z1819⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7000 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨Z410,(R Z4086 u107 107),Z410,Z410⟩,⟨(R u71 Z1174 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,(R Z5837 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7258,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R (R Z4310 u90 90) u127 127),Z644,Z644⟩,⟨Z1461,(R Z5277 u107 107),Z1461,Z1461⟩,⟨Z2191,Z6741,Z2191,Z2191⟩,⟨Z3357,(R Z7502 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,(R Z7745 u28 28),(R u65 Z63 65)⟩,⟨Z808,(R Z4647 u127 127),Z808,Z808⟩,⟨(R u65 Z1692 65),Z5486,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6900,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z312 7),Z3799,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,Z5040,Z1077,Z1077⟩,⟨(R u52 Z1835 52),Z5658,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7048,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4139 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),Z6075,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4366 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5328 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6776,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3415,Z7549,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3641,(R Z7778 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z4906 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5516,Z1741,Z1741⟩,⟨(R u52 Z2573 52),(R Z6928 u108 108),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1112,Z1112⟩,⟨(R Z1894 u53 53),Z5725,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u56 Z2832 56),(R Z7097 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z531,(R (R Z4171 u20 20) u84 84),Z531,Z531⟩,⟨Z1358,(R (R Z5176 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u56 Z2047 56),Z6359,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z3191 62),Z7365,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4437,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1577,(R Z5366 u90 90),Z1577,Z1577⟩,⟨(R (R Z2344 u110 110) u125 125),Z6815,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3454,Z7598,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7688 u28 28),(R u65 Z19 65)⟩,⟨Z754,(R Z4518 u107 107),Z754,Z754⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5422 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2425,Z6858,Z2425,Z2425⟩⟩,⟨⟨Z247,Z3692,(R Z7845 u108 108),Z247⟩,⟨(R Z940 u20 20),(R Z4950 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1789,(R Z5589 u107 107),Z1789,Z1789⟩,⟨Z2659,Z6973,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z366 71),Z3919,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1948,(R Z5805 u107 107),Z1948,Z1948⟩,⟨(R u57 Z2937 57),Z7210,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z615,(R Z4259 u90 90),Z615,Z615⟩,⟨Z1389,Z5233,Z1389,Z1389⟩,⟨(R u57 Z2102 57),Z6714,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7456,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3569,(R Z7729 u108 108),Z35⟩,⟨(R u76 Z790 76),(R Z4602 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1653,Z5448,Z1653,Z1653⟩,⟨Z2472,Z6887,Z2472,Z2472⟩⟩,⟨⟨Z295,Z3752,Z295,Z295⟩,⟨(R Z1047 u53 53),(R Z5001 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1823,Z5627,Z1823,Z1823⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7013,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4099,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1197 56),(R (R Z5125 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1975 u110 110),(R Z5856 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z650,Z4319,Z650,Z650⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2198,Z6749,Z2198,Z2198⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z4668,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5493 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6912,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3829,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5058 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1845,(R Z5673 u107 107),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7059,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4144 u20 20) u84 84),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u57 Z1253 57),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2012 71),(R Z6087 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7317,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4379,Z683,Z683⟩,⟨(R u126 Z1542 126),(R Z5341 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z6788,Z2295,Z2295⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3647,(R Z7787 u108 108),(R Z163 u12 12)⟩,⟨Z881,(R (R (R Z4912 u20 20) u84 84) u107 107),Z881,Z881⟩,⟨(R u106 Z1749 106),(R Z5531 u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6936 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1118,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1118,Z1118⟩,⟨(R u117 Z1900 117),(R Z5731 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2843,Z7142,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4186 u20 20) u84 84) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1369,Z1369⟩,⟨Z2061,Z6475,Z2061,Z2061⟩,⟨(R u126 Z3208 126),Z7380,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R (R Z5382 u90 90) u107 107),Z1581,Z1581⟩,⟨(R u62 Z2351 62),Z6832,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z7613,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z7626,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4467 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R Z5391 u90 90),Z1591,Z1591⟩,⟨(R u62 Z2368 62),(R Z6841 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u76 Z185 76),Z3665,(R Z7808 u108 108),(R u76 Z185 76)⟩,⟨Z897,(R (R (R Z4920 u20 20) u84 84) u127 127),Z897,Z897⟩,⟨Z1754,Z5560,Z1754,Z1754⟩,⟨Z2613,(R Z6942 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z5738,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u52 Z2879 52) 56),Z7158,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u76 Z584 76),Z4203,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1375,(R Z5200 u90 90),Z1375,Z1375⟩,⟨(R Z2077 u120 120),(R (R Z6555 u28 28) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3234 u64 64),Z7396,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7694 u28 28),(R u65 Z24 65)⟩,⟨Z772,Z4528,Z772,Z772⟩,⟨Z1635,Z5431,Z1635,Z1635⟩,⟨(R Z2449 u107 107),Z6866,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z269,Z3725,Z269,Z269⟩,⟨Z956,Z4966,Z956,Z956⟩,⟨Z1797,(R Z5597 u127 127),Z1797,Z1797⟩,⟨(R Z2664 u116 116),Z6983,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z386,(R Z4059 u90 90),Z386,Z386⟩,⟨(R u71 Z1161 71),(R (R Z5108 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,Z5818,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z626,(R Z4282 u90 90),Z626,Z626⟩,⟨(R u76 Z1426 76),(R Z5246 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2128 121),Z6724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z7475 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R (R Z7737 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u76 Z797 76),Z4623,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1658,(R Z5473 u107 107),Z1658,Z1658⟩,⟨(R Z2480 u64 64),Z6892,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z3758,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u117 Z1056 117),Z5010,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 Z1828 52),(R Z5637 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u117 Z2758 117),Z7021,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4123 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R Z5131 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,Z4337,Z657,Z657⟩,⟨Z1487,(R Z5314 u90 90),Z1487,Z1487⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,⟨Z3385,(R Z7524 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7762 u28 28),Z88⟩,⟨(R u65 Z843 65),(R Z4691 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5508 u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6920,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1866 u108 108),Z5688,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7072 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4159 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5165 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),Z6213,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7340,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z695,Z4399,Z695,Z695⟩,⟨Z1557,(R Z5352 u90 90),Z1557,Z1557⟩,⟨Z2320,Z6800,Z2320,Z2320⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7643 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4488,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u127 127),(R Z5397 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2406,Z6848,Z2406,Z2406⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3675,Z7824,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z913 u84 84),(R Z4937 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1758 106),Z5570,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2632,Z6959,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z343 7),Z3885,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R (R Z5090 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1928,(R Z5752 u127 127),Z1928,Z1928⟩,⟨(R u56 Z2888 56),Z7173,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4223,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1379,Z5209,Z1379,Z1379⟩,⟨(R Z2081 u120 120),Z6653,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),Z7408,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7702,(R u65 Z28 65)⟩,⟨(R Z779 u12 12),Z4548,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1641,Z5436,Z1641,Z1641⟩,⟨(R (R Z2453 u107 107) u127 127),Z6875,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z287,Z3733,Z287,Z287⟩,⟨(R Z966 u84 84),Z4984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1816 u107 107),(R Z5617 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u52 Z2669 52),(R Z6995 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u1 Z396 1),Z4071,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R (R Z5115 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,Z5826,Z1962,Z1962⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,(R Z4294 u90 90),Z635,Z635⟩,⟨(R (R Z1442 u84 84) u90 90),Z5262,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6733,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3352,(R Z7483 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z801 76),Z4642,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1672 1),Z5481,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,Z6896,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z307 7),Z3763,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u117 Z1067 117),Z5030,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u52 Z1832 52),(R Z5646 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7028,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z457,(R (R Z4131 u20 20) u84 84),Z457,Z457⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1993 7),Z6057,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7295,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z675 u30 30),Z4345,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1497 u125 125),(R Z5322 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2250,Z6772,Z2250,Z2250⟩,⟨Z3405,Z7534,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,Z7771,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),(R Z4732 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),Z5513,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6925,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R (R Z5068 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1871,(R Z5707 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z7078 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4167 u20 20) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5171 u20 20) u84 84) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u56 Z2033 56),Z6329,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),Z4427,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1566,(R Z5358 u90 90),Z1566,Z1566⟩,⟨Z2336,Z6811,Z2336,Z2336⟩,⟨Z3449,(R (R Z7593 u28 28) u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7654,(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4510 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R (R Z5417 u90 90) u127 127),Z1614,Z1614⟩,⟨Z2415,Z6853,Z2415,Z2415⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3689,(R Z7833 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z4944 u90 90),Z917,Z917⟩,⟨Z1776,(R Z5580 u127 127),Z1776,Z1776⟩,⟨Z2656,Z6968,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3903 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1939,(R Z5796 u107 107),Z1939,Z1939⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7193,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4254 u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1386,(R Z5221 u127 127),Z1386,Z1386⟩,⟨(R u57 Z2097 57),Z6685,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R Z7723 u108 108),(R u65 Z32 65)⟩,⟨(R u76 Z785 76),(R Z4594 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,(R Z5445 u107 107),Z1649,Z1649⟩,⟨Z2461,Z6884,Z2461,Z2461⟩⟩,⟨⟨Z292,Z3739,Z292,Z292⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨Z1820,(R (R Z5624 u107 107) u127 127),Z1820,Z1820⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7002,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4087 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u110 110),(R Z5842 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7261 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R (R Z4311 u90 90) u127 127),Z646,Z646⟩,⟨(R Z1469 u30 30),(R Z5279 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2194,Z6743,Z2194,Z2194⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨Z811,Z4650,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u110 110),Z6905,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2772,Z7050,Z2772,Z2772⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4140 u20 20) u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u57 Z1242 57),(R (R Z5146 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,Z6079,Z1998,Z1998⟩,⟨(R u121 Z3048 121),Z7302,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,(R Z4367 u127 127),Z679,Z679⟩,⟨(R u126 Z1535 126),(R Z5332 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6779,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3417,(R Z7557 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,Z7779,(R u71 (R u65 Z127 65) 71)⟩,⟨Z859,(R (R Z4907 u20 20) u84 84),Z859,Z859⟩,⟨(R u106 Z1743 106),Z5519,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2576 52),Z6929,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1113,Z1113⟩,⟨(R Z1895 u53 53),Z5726,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u56 Z2833 56),(R Z7128 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4182 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1363 u28 28),(R (R (R Z5177 u20 20) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2052,(R Z6409 u28 28),Z2052,Z2052⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7366 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4439,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,(R Z5367 u90 90),Z1578,Z1578⟩,⟨(R (R Z2345 u110 110) u125 125),Z6822,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3455,Z7600,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7689 u28 28),(R u65 Z20 65)⟩,⟨Z758,(R Z4519 u107 107),Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),Z5424,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2427,(R Z6859 u108 108),Z2427,Z2427⟩⟩,⟨⟨Z262,Z3696,Z262,Z262⟩,⟨(R Z941 u20 20),Z4952,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,Z5591,Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z6975,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3939 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R (R Z5102 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1949,(R (R Z5806 u107 107) u127 127),Z1949,Z1949⟩,⟨(R u57 Z2938 57),(R Z7217 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z618,(R Z4262 u90 90),Z618,Z618⟩,⟨Z1390,(R Z5234 u127 127),Z1390,Z1390⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6716,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3324,(R Z7457 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R Z7733 u28 28),(R u1 Z36 1)⟩,⟨(R u76 Z791 76),(R Z4614 u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1654,(R Z5453 u127 127),Z1654,Z1654⟩,⟨(R Z2475 u64 64),Z6888,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z296,Z3753,Z296,Z296⟩,⟨(R Z1049 u53 53),Z5004,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u52 Z1824 52),Z5630,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u117 Z2746 117),Z7016,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1202 56),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1976 u110 110),(R Z5862 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7275,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z651,Z4322,Z651,Z651⟩,⟨Z1475,Z5290,Z1475,Z1475⟩,⟨Z2202,Z6750,Z2202,Z2202⟩,⟨Z3378,Z7517,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨(R u1 Z825 1),(R Z4670 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z6914,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3830,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1089,(R (R Z5059 u20 20) u84 84),Z1089,Z1089⟩,⟨Z1848,(R (R Z5679 u107 107) u127 127),Z1848,Z1848⟩,⟨(R u62 Z2789 62),Z7061,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4146 u20 20) u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u57 Z1254 57),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2013 71),Z6089,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7322 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z684,(R Z4386 u107 107),Z684,Z684⟩,⟨(R u126 Z1546 126),(R Z5344 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z6789 u108 108),Z2310,Z2310⟩,⟨Z3425,Z7573,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,Z7788,(R Z164 u20 20)⟩,⟨Z882,(R (R Z4913 u20 20) u84 84),Z882,Z882⟩,⟨Z1750,Z5534,Z1750,Z1750⟩,⟨(R (R Z2608 u116 116) u122 122),Z6937,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1119,Z1119⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨(R Z2851 u53 53),(R Z7148 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1370,(R (R Z5185 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2067,(R Z6495 u28 28),Z2067,Z2067⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7383,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4448,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R (R Z5383 u90 90) u107 107),Z1582,Z1582⟩,⟨(R u62 Z2356 62),Z6834,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,(R Z7614 u108 108),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38901 ok38901)
