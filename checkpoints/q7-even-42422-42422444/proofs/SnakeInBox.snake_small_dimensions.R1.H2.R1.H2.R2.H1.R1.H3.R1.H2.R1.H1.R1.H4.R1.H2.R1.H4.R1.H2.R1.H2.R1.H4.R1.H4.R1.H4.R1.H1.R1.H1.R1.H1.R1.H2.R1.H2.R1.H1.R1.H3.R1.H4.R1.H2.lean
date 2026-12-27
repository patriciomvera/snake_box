import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 96218878664867) (lf 123152416636968) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714439) (lf 1008918473831350348) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 1103503968992739416) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 1008908577555300359) (lf 112710479093893) (lf 112710479093893)) (node (lf 12483715234) (lf 11543593004) (lf 12483715234) (lf 12483715234)) (node (lf 14564368585) (lf 1103469878763061256) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 8781623031379431981064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563942537) (lf 954848888547098652) (lf 14563942537) (lf 14563942537)) (node (lf 1728707) (lf 918844280247222326) (lf 1728707) (lf 1728707)) (node (lf 123710025212113) (lf 1130493676758532122) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244315) (lf 7969732111551181389844) (lf 3244315) (lf 3244315))) (node (node (lf 123705863938193) (lf 116553870114856) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027399305) (lf 1026922976736215098) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266394278) (lf 1130534359494672422) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 972878685588357156) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106663500660868) (lf 1008892087766876188) (lf 106663500660868) (lf 106663500660868)) (node (lf 7315234853) (lf 954857684640104492) (lf 7315234853) (lf 7315234853)) (node (lf 123709085524113) (lf 8486511196778003169364) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007715) (lf 6124985639985762959368) (lf 1007715) (lf 1007715))) (node (node (lf 1695919) (lf 1117009265149542484) (lf 1695919) (lf 1695919)) (node (lf 34638576115739) (lf 918839882200645684) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 1103496267042521096) (lf 16711885001) (lf 16711885001)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565))) (node (node (lf 119859250946186) (lf 8043645193033766928412) (lf 119859250946186) (lf 119859250946186)) (node (lf 14295834757) (lf 116555346772022) (lf 14295834757) (lf 14295834757)) (node (lf 9445746396616225063072) (lf 138001058627616) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227943) (lf 7010483408616565243930) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 136347495350312) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8412634137495366893632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258153) (lf 134703731900490) (lf 7047258153) (lf 7047258153)) (node (lf 3440987) (lf 8560226090190170095654) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 94567328546860) (lf 1220741) (lf 1220741)) (node (lf 385067) (lf 8043645201829859950636) (lf 385067) (lf 385067)) (node (lf 14698569923) (lf 1026940568922259546) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 16644137080) (lf 10805715081) (lf 10805715081)) (node (lf 12685107357) (lf 13690830900) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1130493675819008012) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 8560027917512914272268) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 116558702215196) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736542807803314182) (lf 7379562422871689527354) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418583777378) (lf 134702523777060) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3473717) (lf 7453340374375221149722) (lf 3473717) (lf 3473717))) (node (node (lf 125905692565637) (lf 1026926274868150312) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495254455284244492) (lf 1026926275271098432) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 136355080093896) (lf 1130517868430622782) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506533) (lf 972888582535184458) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 109960491499574) (lf 352267) (lf 352267)) (node (lf 1071961176664260774) (lf 8412670155297269645356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14967005383) (lf 1035953265735155812) (lf 14967005383) (lf 14967005383)) (node (lf 8121147495) (lf 1044936277747367944) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 774704901304713244) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362592289) (lf 15435874356) (lf 4362592289) (lf 4362592289)) (node (lf 1576312652513787934) (lf 1130534357749841932) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195149) (lf 8781695091172493295628) (lf 3195149) (lf 3195149))) (node (node (lf 35736342749213) (lf 10469851164) (lf 35736342749213) (lf 35736342749213)) (node (lf 57730333810761) (lf 8265060181606887161914) (lf 57730333810761) (lf 57730333810761)) (node (lf 65428391780423) (lf 1103512761596231716) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 7969849211738563002400) (lf 3408193) (lf 3408193))) (node (node (lf 2751782949) (lf 1117004865827602472) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 119860189937736) (lf 6376005711) (lf 6376005711)) (node (lf 893029) (lf 1130534361642156102) (lf 893029) (lf 893029)) (node (lf 3391859) (lf 8781695118660283990078) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 85764591550471) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 125351439925288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465225) (lf 9150611993433217990732) (lf 5436465225) (lf 5436465225)) (node (lf 909421) (lf 1130534363252768862) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 900825483422728199) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716796102272647188) (lf 116553870131252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950553) (lf 747672312786239496) (lf 16711950553) (lf 16711950553)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 1035913683047727132) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1117002666804314166) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 138001058578458) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440925) (lf 7969759133148945661972) (lf 3440925) (lf 3440925))) (node (node (lf 15101075617) (lf 126450682724392) (lf 15101075617) (lf 15101075617)) (node (lf 128107668971721) (lf 1116994970223198266) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 8781695104366632828964) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 11543150636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1026937270387376212) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 5903651732698609958920) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 1026926274868150324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 1130525561388253192) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 7305604284502109274124) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609349) (lf 1117012562409111606) (lf 15369609349) (lf 15369609349)) (node (lf 6778806339) (lf 1130512368859136032) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 828752501724708890) (lf 3162411) (lf 3162411))) (node (node (lf 15235113123) (lf 954865381221548072) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 8412670166292385923136) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032745) (lf 114361558327376) (lf 8121032745) (lf 8121032745)) (node (lf 3211615) (lf 972878685991010346) (lf 3211615) (lf 3211615)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7527172396562072010796) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 126458467762266) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 837755296490520604) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 14227767348) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1130507969470382092) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 7969759128750899150860) (lf 3449251) (lf 3449251))) (node (node (lf 8117288054694580748428) (lf 119857237147676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893181639) (lf 8265006138411358617658) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418583777316) (lf 1103490771363348516) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3408183) (lf 8560226083593100328986) (lf 3408183) (lf 3408183))) (node (node (lf 125355399856260) (lf 918844280247222312) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832738507) (lf 126456722931776) (lf 14832738507) (lf 14832738507)) (node (lf 59930564976683) (lf 1130531062570352702) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457383) (lf 1044949475108126800) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1400971) (lf 116557561364534) (lf 1400971) (lf 1400971)) (node (lf 532527) (lf 8265123224305089069100) (lf 532527) (lf 532527)) (node (lf 1827015) (lf 15301689444) (lf 1827015) (lf 1827015)) (node (lf 2040055) (lf 7969849198544423469064) (lf 2040055) (lf 2040055))) (node (node (lf 1777813) (lf 8412490002516081475612) (lf 1777813) (lf 1777813)) (node (lf 141300197744801) (lf 864793387331960886) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321423) (lf 1103473178103300116) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 864785690750451752) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098593320968) (lf 112162668904506) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 108203214755541699262988326) (lf 138001058676774) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 1026937269984591912) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 1130522267282505802) (lf 7315693613) (lf 7315693613)) (node (lf 3408249) (lf 8560262136579375169606) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 85771235524636) (lf 548899) (lf 548899)) (node (lf 837765199679471754) (lf 1117019159478976552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6510223433) (lf 13691076684) (lf 6510223433) (lf 6510223433)) (node (lf 893033) (lf 5682227753418909384712) (lf 893033) (lf 893033))) (node (node (lf 385055) (lf 12886040640) (lf 385055) (lf 385055)) (node (lf 1396149973036711974) (lf 126450682740788) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 2040025) (lf 134702523547656) (lf 2040025) (lf 2040025)) (node (lf 1007725) (lf 7010429357724455305228) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 7084387479601361141788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295834819) (lf 1008918473160097846) (lf 14295834819) (lf 14295834819)) (node (lf 123709622460577) (lf 1130517866014703642) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211553) (lf 1044936278552674324) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 109955995058216) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443769480) (lf 7822320312737077985344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 57731273498697) (lf 1103509463463952426) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 909828290939273254) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 3624206347) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1026915279751790636) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 126458065109076) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 6125039683181291503624) (lf 2056437) (lf 2056437))) (node (node (lf 139273) (lf 125353654567012) (lf 139273) (lf 139273)) (node (lf 102816351084699) (lf 918844280247222324) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388194831515674) (lf 1130534357481406472) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445858999802391134396) (lf 6125039685380314759180) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279038238836817932) (lf 9150485866255372320796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878649868420) (lf 123152416636982) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 7181459523) (lf 1103500666699710496) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 828755800259641370) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 1035930175722176552) (lf 29140078370853) (lf 29140078370853)) (node (lf 981896882577490058) (lf 8265123235300205346880) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835916005) (lf 138003608961118) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342687) (lf 909831590682116158) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787892) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 14564368533) (lf 1026943867457142880) (lf 14564368533) (lf 14564368533)) (node (lf 991349) (lf 828755799051681800) (lf 991349) (lf 991349))) (node (node (lf 29139004465157) (lf 954848888546983964) (lf 29139004465157) (lf 29139004465157)) (node (lf 11732412989545260630046) (lf 1117012562409111604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 1130514566540247052) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615890572) (lf 123155772080156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177416278210) (lf 9150449853951027707962) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15638241445) (lf 1103496268921569316) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 828755800662294560) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 1035937872303685672) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027432077) (lf 7822338331533634011208) (lf 14027432077) (lf 14027432077)) (node (lf 109412288176133265261609002) (lf 1103496271203270726) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 1044957171689521246) (lf 3391851) (lf 3391851)))) (node (node (node (lf 80999653353768227677749252) (lf 9329000502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532521) (lf 9150593961442522431532) (lf 532521) (lf 532521)) (node (lf 1777753) (lf 16643981418) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583272) (lf 8560181037701221892104) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1515657) (lf 864776894657495068) (lf 1515657) (lf 1515657)) (node (lf 1153027620231151776) (lf 1026922976333217846) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 53332690018385) (lf 1103490770289606676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 7969687075554907602964) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225564) (lf 1035922479140667432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490512009) (lf 116560715481146) (lf 13490512009) (lf 13490512009)) (node (lf 131407277777095) (lf 1103492970520854566) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 828753601907441700) (lf 3260743) (lf 3260743))) (node (node (lf 57727112224777) (lf 14227767336) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 126457259802696) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 1103512764146368586) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 8781623070961850581072) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 954848892238331932) (lf 1597573) (lf 1597573)) (node (lf 7315234859) (lf 16643981352) (lf 7315234859) (lf 7315234859)) (node (lf 123709085573321) (lf 8486484175180238897236) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007735) (lf 7969624018563054534664) (lf 1007735) (lf 1007735))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 1396180759832092710) (lf 981886979388424244) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 16711885013) (lf 1103490769484300296) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 7969660049559096819724) (lf 2056413) (lf 2056413))) (node (node (lf 120409073885339) (lf 8264979100320919928860) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674947) (lf 981901273039798326) (lf 15369674947) (lf 15369674947)) (node (lf 8302034753247350751392) (lf 1130534358689366042) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195173) (lf 8560226080294565445652) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 123151745204264) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9150485886046581620800) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274537) (lf 104465953677374) (lf 7047274537) (lf 7047274537)) (node (lf 3227993) (lf 1044936279760633894) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 7527109346167288709164) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698586323) (lf 8486511200076538052698) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 7969714090555602108424) (lf 2056439) (lf 2056439))) (node (node (lf 663569) (lf 15435874315) (lf 663569) (lf 663569)) (node (lf 9224218816401005428890) (lf 13422362676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1130484879725854732) (lf 122610245001371) (lf 122610245001371)) (node (lf 141303889002688) (lf 7674566187574735667212) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103914654638235) (lf 112160655638556) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630279) (lf 15301640246) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1130534359092019232) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 909828290133966874) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275589) (lf 918839882200645672) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928551710733) (lf 8412724209487914467392) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 891817187676307518) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 972886383511928902) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13490069641) (lf 9329000500) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 918828889097732140) (lf 16040452267) (lf 16040452267)) (node (lf 14967054535) (lf 9150621011627589025888) (lf 14967054535) (lf 14967054535)) (node (lf 2040053) (lf 891813890416492552) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 1035913683047612444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935583406) (lf 1117015860944044084) (lf 105565935583406) (lf 105565935583406)) (node (lf 1826911) (lf 1130525561656688652) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 8560181039900245147660) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1035913683316555804) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 8412616119798322495546) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1103503965503078436) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 909828290536620064) (lf 3244351) (lf 3244351))) (node (node (lf 126455515504802) (lf 954875276826345512) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132620) (lf 112163608428616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893035) (lf 1130525565549002822) (lf 893035) (lf 893035)) (node (lf 3408241) (lf 8560181067388035842110) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293082253) (lf 864793387331960843) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1130480481410842632) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 7969930263337716285448) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458901) (lf 10469408796) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 918839882200645686) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 1103509461987557396) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227925) (lf 7010483405318030360596) (lf 3227925) (lf 3227925))) (node (node (lf 10805813393) (lf 3624304680) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125705) (lf 119859250413626) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 1130522264866586662) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 828755800930730020) (lf 3195211) (lf 3195211))) (node (node (lf 90067113590792198824411146) (lf 1117012562409111592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 116561923440716) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 1130525566220091472) (lf 7449927727) (lf 7449927727)) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 1117015860944044072) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 9150593979034708475980) (lf 16040845519) (lf 16040845519)) (node (lf 16040706222) (lf 1103509466550960216) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552966797) (lf 1026922978950807610) (lf 112711552966797) (lf 112711552966797)) (node (lf 29140480991253) (lf 136350985551916) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 1130491476527284232) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 8781695088973470040072) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139169) (lf 981870486713974812) (lf 14564139169) (lf 14564139169)) (node (lf 1859779) (lf 954873077803057206) (lf 1859779) (lf 1859779)) (node (lf 123710025179345) (lf 1130494776270176282) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454621) (lf 119852807651368) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638143177) (lf 125356808634426) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 138001058709546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 1044936279626416164) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 85769020735499) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 1008900880973856812) (lf 7315234829) (lf 7315234829)) (node (lf 1008921229322191048) (lf 1008922871877861460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007699) (lf 7674512142180183867400) (lf 1007699) (lf 1007699))) (node (node (lf 113261375783050) (lf 14228217940) (lf 113261375783050) (lf 113261375783050)) (node (lf 34638576050203) (lf 954868679756480564) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 936823497538797576) (lf 1794139) (lf 1794139)) (node (lf 2105533) (lf 6125012663782550487052) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 15369576581) (lf 1117009263874179126) (lf 15369576581) (lf 15369576581)) (node (lf 1859683) (lf 855771898385514528) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 442408) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 918839884214009920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 138002266783818) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 8781695105466144456742) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 94567328563244) (lf 1351813) (lf 1351813)) (node (lf 385063) (lf 864785693569187884) (lf 385063) (lf 385063)) (node (lf 1744981) (lf 9150612001129799385178) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 6272640657369000624136) (lf 2056403) (lf 2056403))) (node (node (lf 14026940553) (lf 774704900767809564) (lf 14026940553) (lf 14026940553)) (node (lf 12953559213) (lf 1008922871206674484) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 1130494775330652172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 828753600296828940) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 8265123215508996046876) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106405347334) (lf 7527136375461634375738) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280612) (lf 138001058660388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 7969849208440028119066) (lf 3506485) (lf 3506485))) (node (node (lf 94569074278532) (lf 105560230330408) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027432139) (lf 9150611986836148224064) (lf 14027432139) (lf 14027432139)) (node (lf 136355080077512) (lf 972881980969123902) (lf 136355080077512) (lf 136355080077512)) (node (lf 3539301) (lf 1044946176573243466) (lf 3539301) (lf 3539301)))) (node (node (node (lf 614411) (lf 112155286749191) (lf 614411) (lf 614411)) (node (lf 3154485289) (lf 954857686116761644) (lf 3154485289) (lf 3154485289)) (node (lf 1827027) (lf 9150621013826612281444) (lf 1827027) (lf 1827027)) (node (lf 8121147447) (lf 1071957875511640072) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 774704901438930972) (lf 1319061) (lf 1319061)) (node (lf 175926223028256) (lf 136347495776308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1576312102422429726) (lf 1130488178797658132) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244301) (lf 5903651739295679725588) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793629) (lf 136349911810076) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852041) (lf 8412634134196832010298) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428391780391) (lf 1130534359360454692) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440961) (lf 7674737335355692335136) (lf 3440961) (lf 3440961))) (node (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 1008916274808094792) (lf 7449747535) (lf 7449747535)) (node (lf 893005) (lf 1103496271471706186) (lf 893005) (lf 893005)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 85764591550475) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 1117018059967332392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 125358016593996) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944145) (lf 1103512766159634536) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980976582794) (lf 981890281211904064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387172460461588500) (lf 119852807667764) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843417) (lf 1103473177297993736) (lf 1843417) (lf 1843417)) (node (lf 1007675) (lf 6124985642184786214924) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 85769020948508) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 13422362678) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1130507970409906202) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 855785094202769428) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 136347495333928) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119311039013001) (lf 12483117114) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1130517867088445482) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 828755801064947750) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 3489988615) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 900814488306368556) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322158224) (lf 9150611997831264501844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 679987) (lf 828747002958528520) (lf 679987) (lf 679987))) (node (node (lf 139277) (lf 123154631311456) (lf 139277) (lf 139277)) (node (lf 105015911276715) (lf 1035933474257109044) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844703002698) (lf 1103509461182251016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1941725) (lf 7674539165976971395084) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674885) (lf 14630469686) (lf 15369674885) (lf 15369674885)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 7969732114849716273178) (lf 3195179) (lf 3195179))) (node (node (lf 8338730055520019054755) (lf 981886979388424232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 954868681233039424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047028777) (lf 138002669437008) (lf 7047028777) (lf 7047028777)) (node (lf 3244383) (lf 1044936280029069354) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 7822320301741961707564) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685304852) (lf 1117012562409242714) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 864776894657396764) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1008926169741606964) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 1103490769752735756) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 8560054939110678544396) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 8486511165991677591580) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503794375) (lf 8412580091001303466042) (lf 15503794375) (lf 15503794375)) (node (lf 15638241507) (lf 1130512369127571492) (lf 15638241507) (lf 15638241507)) (node (lf 3424567) (lf 8560027928508030550048) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 1116998268758081600) (lf 13758980237) (lf 13758980237)) (node (lf 61030076801099) (lf 1130534361105285182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539303) (lf 1071971072872398928) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1663115) (lf 119856096297014) (lf 1663115) (lf 1663115)) (node (lf 368681) (lf 981879283881033772) (lf 368681) (lf 368681)) (node (lf 2023647) (lf 136354743648356) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 8560145008904202862600) (lf 2023655) (lf 2023655))) (node (node (lf 1319049) (lf 774704904928591900) (lf 1319049) (lf 1319049)) (node (lf 869299194305118368) (lf 900822184887795766) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14967070927) (lf 1130494775867523092) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7010456383720266088468) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 954857684640038952) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027399367) (lf 8043735281518988918842) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777123) (lf 1130507971215212582) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162439) (lf 8560226086891635212320) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241161) (lf 1035944469373550632) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 9150611991234194735176) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 1130525565817438282) (lf 7315497005) (lf 7315497005)) (node (lf 3424633) (lf 8191291228506517274698) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235541020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 136353133035596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893009) (lf 5903588682303826657288) (lf 893009) (lf 893009))) (node (node (lf 647199) (lf 1117002668079775816) (lf 647199) (lf 647199)) (node (lf 11437512784544503578662) (lf 7113982004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 138001058430984) (lf 136904298930389) (lf 136904298930389)) (node (lf 208915397509228) (lf 7305577262904345001996) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369576643) (lf 112157300195382) (lf 15369576643) (lf 15369576643)) (node (lf 141302345441441) (lf 1130522264061280282) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244321) (lf 7969849205141493235732) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 112155286749224) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1130531061228175402) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 936849888703545382) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 109960491499560) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 94565113970732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704933443) (lf 1117009263874359380) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 828750301493461000) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 1117018061242564708) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 954873077803057204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 666609718516678668) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018081) (lf 828750301761896460) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305586188) (lf 109961632350236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276696379524) (lf 1117015860944044086) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15504023779) (lf 1103503965234642976) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 7010528444612839030810) (lf 3211569) (lf 3211569))) (node (node (lf 55528357437477) (lf 102261695397928) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 8412697187890150195264) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 128108608659657) (lf 134705745166440) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408225) (lf 972881985465417790) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 116557561364532) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449600047) (lf 7822338316140471222316) (lf 7449600047) (lf 7449600047)) (node (lf 14832803989) (lf 9150612004428334268512) (lf 14832803989) (lf 14832803989)) (node (lf 958565) (lf 7305676339897124077576) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 981870486713860124) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 14630469684) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832804045) (lf 936825696159399948) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 1044936278015803404) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 1026906484061798428) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 105565599039546) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 936838890701586468) (lf 15906676901) (lf 15906676901)) (node (lf 3440955) (lf 8560054950105794822176) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 109958276907048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 8265060189303468556360) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 1130517868967493702) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441003) (lf 1071984267011932264) (lf 3441003) (lf 3441003)))) (node (node (node (lf 81000833945388945089052676) (lf 136348770959414) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908652483279650832) (lf 123156845821996) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53332287332425) (lf 138002266234954) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583256) (lf 8781541966586139164680) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1777801) (lf 1008892084880834588) (lf 1777801) (lf 1777801)) (node (lf 1153027620231119008) (lf 1035930175722176566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690018337) (lf 1130517865612050452) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 6051252713483388846100) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 94565113888808) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107132035271) (lf 8265123232001670463546) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777063) (lf 1130514568285077542) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 7674593222366639472676) (lf 3293511) (lf 3293511))) (node (node (lf 7046766601) (lf 1008926169741606952) (lf 7046766601) (lf 7046766601)) (node (lf 14027448519) (lf 13422641224) (lf 14027448519) (lf 14027448519)) (node (lf 130307430383788) (lf 1130534361910591562) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539321) (lf 8560289163674697580624) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335435) (lf 981870490002604060) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 94561624293420) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 981901274113589332) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 8559919828922833928200) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 13691347020) (lf 1695889) (lf 1695889)) (node (lf 16711688377) (lf 1008908577555300404) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 1130512367248523272) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056381) (lf 8191020978444014092300) (lf 2056381) (lf 2056381))) (node (node (lf 102265051635850) (lf 9150422815860589019164) (lf 102265051635850) (lf 102265051635850)) (node (lf 14295867593) (lf 1008922871206674486) (lf 14295867593) (lf 14295867593)) (node (lf 9445746397716005191840) (lf 1103472079396962336) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227941) (lf 6051252716781923729434) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 125351036895272) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 109964048269376) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500754985) (lf 138001461477438) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277145) (lf 1071957877524906022) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 9329000488) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1008926170412744794) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8560009900915381501960) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 9224227823600260169882) (lf 1008918473160097844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1130488178260787212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 7969714092754625363980) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151028807) (lf 15435874358) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 936849887898239002) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 954868679756480552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495254455284244554) (lf 1008911876761583680) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 136355080093924) (lf 1130512370872401982) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 1044943977549987910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960827576452) (lf 136348770959412) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 1827033) (lf 1117015860944126048) (lf 1827033) (lf 1827033)) (node (lf 2007269) (lf 909828288926007304) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 85769020833820) (lf 10537312389) (lf 10537312389)) (node (lf 12886466734) (lf 15033172020) (lf 12886466734) (lf 12886466734)) (node (lf 1576312652513886286) (lf 1103509461450686476) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3293449) (lf 7969903243938975268876) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 9150485882748046737466) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 1130525563267301412) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 936849888300892192) (lf 3277119) (lf 3277119))) (node (node (lf 15436406946) (lf 1008918473160097832) (lf 15436406946) (lf 15436406946)) (node (lf 1695823) (lf 8265096218100487585864) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 1103509465343000646) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 7969903271426765963326) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112710479126669) (lf 900822189384204346) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187603) (lf 1035922479409578028) (lf 3557187603) (lf 3557187603)) (node (lf 1549291054346960968) (lf 1103463281693196296) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136904835801273) (lf 8560226073697495678984) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416360585) (lf 864776894657511452) (lf 12416360585) (lf 12416360585)) (node (lf 5570617411) (lf 1008911876090232886) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457315872) (lf 1130531059751780372) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326229) (lf 7305631310497920057364) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 102258474123304) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 8412724206189379584058) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 1130525563401519142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391821) (lf 8560054952304818077732) (lf 3391821) (lf 3391821))) (node (node (lf 90068884478223274941366282) (lf 14630469672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8486484170782192386124) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 1103509466014089296) (lf 61030076833871) (lf 61030076833871)) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 15033172008) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 123158993305676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 1103512765085892696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 1116994971498381370) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461703204) (lf 109955995058228) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777877) (lf 1103472077786349576) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 5682263784414951669772) (lf 2056315) (lf 2056315))) (node (node (lf 14564139145) (lf 1008892084880850972) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 981894675969933366) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 1130496975293464602) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 7674593213570546450452) (lf 3375389) (lf 3375389))) (node (node (lf 12953329809) (lf 123151745187880) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 1035930175990972474) (lf 14564270217) (lf 14564270217)) (node (lf 9076843046387410583718) (lf 1130507971483648042) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 7674755351953225105444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 85771235967004) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 94565113954348) (lf 103915460059301) (lf 103915460059301)) (node (lf 8265082710607389065360) (lf 9150593983432754987092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007667) (lf 7969660047360073564168) (lf 1007667) (lf 1007667))) (node (node (lf 1187857) (lf 119856096428122) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 981890277923356724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 1130517864806744072) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007277) (lf 828747003226963980) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 8412580074508629049372) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674957) (lf 14227767350) (lf 15369674957) (lf 15369674957)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 864793387331960872) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 9150503900445091135552) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738601) (lf 114361558278224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490139) (lf 855785095679164458) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 837764092583575559) (lf 73735) (lf 73735)) (node (lf 516143) (lf 9150449846254446313516) (lf 516143) (lf 516143)) (node (lf 48933972369429) (lf 125358956118106) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 828753600028393480) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 85765396955164) (lf 14027071633) (lf 14027071633)) (node (lf 12953559197) (lf 1026937269984591924) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 1130496974353940492) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 981870487788011548) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 7822284280641524072506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604255219359170596) (lf 1103486373316771876) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522869) (lf 8191210137324945391642) (lf 3522869) (lf 3522869))) (node (node (lf 125355869642914) (lf 1116998268757737512) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301387) (lf 125357211287616) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030211084331) (lf 1130522266477199422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359079) (lf 972891881070067792) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155211) (lf 112155286749195) (lf 1155211) (lf 1155211)) (node (lf 4362461225) (lf 9150539918246993887276) (lf 4362461225) (lf 4362461225)) (node (lf 1728711) (lf 126459138850916) (lf 1728711) (lf 1728711)) (node (lf 7986798647) (lf 7305766411889671651336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 7084324429206577840156) (lf 1220745) (lf 1220745)) (node (lf 106115691389089) (lf 868404) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 1130491477332590612) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293663) (lf 94561490010152) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729796874249) (lf 918836585679126586) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 1130496976098770982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7969885240535582031904) (lf 3506497) (lf 3506497))) (node (node (lf 57727112241189) (lf 981901273039798312) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 1130517869235929162) (lf 892973) (lf 892973)) (node (lf 3252619) (lf 8560226107782356140102) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 85771235426332) (lf 286739) (lf 286739)) (node (lf 837765199746654346) (lf 15301640232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436448841) (lf 1035940071595622476) (lf 5436448841) (lf 5436448841)) (node (lf 909417) (lf 1130534363923857512) (lf 909417) (lf 909417))) (node (node (lf 7527046286980775231620) (lf 1008911876090232839) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307680295) (lf 123151745204276) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 1130494775062216712) (lf 16711885001) (lf 16711885001)) (node (lf 2056411) (lf 6272559594774731063308) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 1116978477548355612) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 954875276826345526) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 1130512368456482842) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 936849887495585812) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 426024) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 136351925076026) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274597) (lf 1130522265135022122) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 3489988619) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 918828887084285996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229187940496) (lf 125358553464916) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 1116998268757737524) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002650) (lf 1130531058946473992) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1941693) (lf 7969687071156861091852) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635348) (lf 7822320292945868685340) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276964864194) (lf 1026943867054456886) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 6913024067) (lf 1103496268653133856) (lf 6913024067) (lf 6913024067)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1008908577555300392) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 9150539929242110165056) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500509225) (lf 134704671424600) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277151) (lf 7969849217236121141290) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 9328574516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 8265042159511796252716) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650886656020) (lf 14630600794) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 9224480056518695862450) (lf 8560036922513145774088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004465171) (lf 900805692213231644) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576148511) (lf 1026940568519524404) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939724) (lf 1008892085552283676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503777987) (lf 8486367067296275890234) (lf 15503777987) (lf 15503777987)) (node (lf 15369789605) (lf 1103492970386636836) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 828753601639006240) (lf 3522871) (lf 3522871))) (node (node (lf 125355869642884) (lf 1008916274136809512) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832771277) (lf 12885770304) (lf 14832771277) (lf 14832771277)) (node (lf 61030076604459) (lf 1103492972668338246) (lf 61030076604459) (lf 61030076604459)) (node (lf 3228009) (lf 999917876880851032) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1155085) (lf 123154631229494) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 119858310889516) (lf 532525) (lf 532525)) (node (lf 2023623) (lf 15435907174) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 7674737322161552801800) (lf 2039929) (lf 2039929))) (node (node (lf 1515681) (lf 9150359765465805717532) (lf 1515681) (lf 1515681)) (node (lf 1153027620231151800) (lf 954865381221548086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123160269373646) (lf 1130496974890811412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808796176) (lf 1008900880973791272) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564270279) (lf 8265096210403906191418) (lf 14564270279) (lf 14564270279)) (node (lf 128108608643271) (lf 1103490771497566246) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 8560262115688654241824) (lf 3211591) (lf 3211591))) (node (node (lf 2751766537) (lf 116555346772008) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 125357748158536) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 1103509465611436106) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 8560226109981379395658) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 864776894657298439) (lf 1138821) (lf 1138821)) (node (lf 3020251173) (lf 136347495776296) (lf 3020251173) (lf 3020251173)) (node (lf 114912858317001) (lf 8265123246295321624660) (lf 114912858317001) (lf 114912858317001)) (node (lf 860241) (lf 6124949611188743929864) (lf 860241) (lf 860241))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1396180759832092722) (lf 442420) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15101272277) (lf 1130507969201946632) (lf 15101272277) (lf 15101272277)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957989897477251082) (lf 7822257242551085383708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295867587) (lf 1117004865827602486) (lf 14295867587) (lf 14295867587)) (node (lf 141302345375905) (lf 1130525562596212762) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277089) (lf 7674737328758622568468) (lf 3277089) (lf 3277089))) (node (node (lf 3422871587) (lf 116553870131240) (lf 3422871587) (lf 3422871587)) (node (lf 58829174317131) (lf 8412616123096857378880) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032807) (lf 1130534359763107882) (lf 8121032807) (lf 8121032807)) (node (lf 3539285) (lf 972878685722574886) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 112155286634507) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 11543167020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5704933395) (lf 14227947604) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 7305631303900850290696) (lf 2007251) (lf 2007251))) (node (node (lf 270353) (lf 126453166194790) (lf 270353) (lf 270353)) (node (lf 9224227824150620029082) (lf 1008916274136809524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 7010483400919983849484) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 918820093004709916) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964814980) (lf 15033172022) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15369789635) (lf 1130525562998865952) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 855785094605422618) (lf 3244337) (lf 3244337))) (node (node (lf 55528894308389) (lf 12482723880) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 981890278997311552) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 138004280049768) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 999903583229689918) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152083120300038) (lf 119856096297012) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 125359358771296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958549) (lf 7969759126551875895304) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 1008892084880736284) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935583406) (lf 1026943867054456884) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832803997) (lf 1103496267310956556) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 7969849200743446724620) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 7822320309438543102010) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003074085041039229092) (lf 1130517866685792292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 855785095008075808) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952419553286) (lf 1117002666804314152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738445) (lf 918844282260521032) (lf 14832738445) (lf 14832738445)) (node (lf 109412288167125515646877738) (lf 1103500669249847366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 7674737351848366751806) (lf 3457387) (lf 3457387)))) (node (node (node (lf 81000834017446539126980612) (lf 1138742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1026915280154820652) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138003608412254) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988130267224) (lf 7674755336560062316552) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777849) (lf 1026906483658752028) (lf 1777849) (lf 1777849)) (node (lf 1153027620096901280) (lf 12482723894) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 53332689952801) (lf 1130522263658627092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 6125039689778361270292) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225552) (lf 1116987273641295912) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912455614601) (lf 981886980462428218) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805324288199) (lf 1103496269055787046) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 8560036937906308562980) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 1026940568519524392) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 972891876976427088) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 1008892084880637959) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 900814488306352172) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724066449) (lf 119860995244116) (lf 114912724066449) (lf 114912724066449)) (node (lf 974931) (lf 5682263782215928414216) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 12482723892) (lf 16644571321) (lf 16644571321)) (node (lf 15101272265) (lf 1103492968507588616) (lf 15101272265) (lf 15101272265)) (node (lf 2105589) (lf 8559955859918876213260) (lf 2105589) (lf 2105589))) (node (node (lf 119857237680266) (lf 102265050841116) (lf 119857237680266) (lf 119857237680266)) (node (lf 15369609417) (lf 1026937269984591926) (lf 15369609417) (lf 15369609417)) (node (lf 9445746397716005126304) (lf 1130494776672829472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162407) (lf 6125039693076896153626) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 126450682740776) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 7822338327135587500096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 134703463465030) (lf 8121032805) (lf 8121032805)) (node (lf 3342681) (lf 8560145025396877279270) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 136348770959400) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 837764095804915756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794259) (lf 9150593986731289870426) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 828752500516749320) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 136348770959466) (lf 10805715085) (lf 10805715085)) (node (lf 12953559227) (lf 112157300195380) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 1130491476795719692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 8560009903114404757516) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 8412670146501176623132) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027628456416746422278) (lf 868406) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 972878684917268506) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 981890277923356712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531386380) (lf 9150593972437638709312) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 128108541542600) (lf 1130514569895690302) (lf 128108541542600) (lf 128108541542600)) (node (lf 3424613) (lf 1071965575314260038) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 1138740) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 112161729380396) (lf 16040452263) (lf 16040452263)) (node (lf 16577667271) (lf 15033253984) (lf 16577667271) (lf 16577667271)) (node (lf 2007253) (lf 936849886690279432) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 14295474325) (lf 14295474325)) (node (lf 12819316910) (lf 1117018059967332404) (lf 12819316910) (lf 12819316910)) (node (lf 12913153249393756454942) (lf 1044912087619141644) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 8560226075896518934540) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 109963645616186) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 1103509463061299236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935))) (node (node (lf 15436464295) (lf 1026932871938015272) (lf 15436464295) (lf 15436464295)) (node (lf 5436465227) (lf 954873079279550536) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 7969930293024530235454) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 918836587893719098) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956297288) (lf 1130484879457419272) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9445854497302812360920) (lf 8781587002582412951560) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139157) (lf 900805692213346332) (lf 14564139157) (lf 14564139157)) (node (lf 1630403) (lf 1026926274868150326) (lf 1630403) (lf 1630403)) (node (lf 1585320401457250336) (lf 1130534358286712852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162395) (lf 7674566191972782178324) (lf 3162395) (lf 3162395))) (node (node (lf 15100813469) (lf 109955995041832) (lf 15100813469) (lf 15100813469)) (node (lf 14564335817) (lf 9150593969139103825978) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 1103509463195516966) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 855785095276511268) (lf 3457357) (lf 3457357))) (node (node (lf 90068884532267570048622602) (lf 1026943867054456872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 981896876067078220) (lf 16040714443) (lf 16040714443)) (node (lf 16040902862) (lf 1103512764549021776) (lf 16040902862) (lf 16040902862)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 1035953265466703912) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1026932872340865100) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 1130534362850115672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 12483387450) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461703188) (lf 112155286749236) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272265) (lf 1130493675550572552) (lf 15101272265) (lf 15101272265)) (node (lf 1007723) (lf 5903624713299868942348) (lf 1007723) (lf 1007723))) (node (node (lf 972878685320413320) (lf 1026906483658768412) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161600707) (lf 1008916274136809526) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 134702523695130) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391773) (lf 8560036929110215540756) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 125351036878888) (lf 15100813457) (lf 15100813457)) (node (lf 15638012041) (lf 126456320278586) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 1130512369530224682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260753) (lf 8781623046772594769956) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 941365585509941392) (lf 123159530176596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 8559955857719852957704) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 1008911876090232884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 1103500665089097736) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 7010456379322219577356) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867525) (lf 1008926169741606966) (lf 14295867525) (lf 14295867525)) (node (lf 7181475939) (lf 1103490771094913056) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 7969714100451206758426) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 900822184887795752) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 8265096213702441074752) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121032777) (lf 134704134553680) (lf 8121032777) (lf 8121032777)) (node (lf 3162463) (lf 936849888971980842) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 94567328989228) (lf 319495) (lf 319495)) (node (lf 909359) (lf 105564659515436) (lf 909359) (lf 909359)) (node (lf 1531287650886656082) (lf 9150621008329054142554) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 1859795) (lf 7010510420318724866056) (lf 1859795) (lf 1859795))) (node (node (lf 936836693155217544) (lf 85765531172892) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12684992669) (lf 1117009263874179124) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 134702523580428) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 828755799320117260) (lf 3416479) (lf 3416479))) (node (node (lf 6936696433977169445004) (lf 9150566931048665137180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512067) (lf 8043645209526441345082) (lf 13490512067) (lf 13490512067)) (node (lf 13134604257418382426148) (lf 1130507971080994852) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359031) (lf 8781505947684724785178) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 9150620994035402981440) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930565173291) (lf 1130525565012131902) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408231) (lf 999913478834339920) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1269899) (lf 112159514787894) (lf 1269899) (lf 1269899)) (node (lf 385065) (lf 116559775957036) (lf 385065) (lf 385065)) (node (lf 16577716423) (lf 1117018059967381604) (lf 16577716423) (lf 16577716423)) (node (lf 16712130791) (lf 7674701293364533772296) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515669) (lf 7379472334386467536924) (lf 1515669) (lf 1515669)) (node (lf 141300197744825) (lf 16643981364) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 1103472078591655956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 6125012668180596998164) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777233) (lf 94561624227880) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333745161) (lf 9150503897146556252218) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214782563847118798886) (lf 134702523793446) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 7674755349754201849888) (lf 3522881) (lf 3522881))) (node (node (lf 2751782921) (lf 1008922871206674472) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 1103500669518282826) (lf 7315693645) (lf 7315693645)) (node (lf 3375481) (lf 8781587036667273412678) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 774704907143184412) (lf 548883) (lf 548883)) (node (lf 837764100167843978) (lf 126450951569448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223437) (lf 1117004865827848268) (lf 6510223437) (lf 6510223437)) (node (lf 909393) (lf 5460866824533992112136) (lf 909393) (lf 909393))) (node (node (lf 253969) (lf 1116998270033264704) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 125351036895284) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777865) (lf 1130496974085505032) (lf 1777865) (lf 1777865)) (node (lf 2056379) (lf 828743704692031500) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707987) (lf 10469425180) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758963907) (lf 981896874993221686) (lf 13758963907) (lf 13758963907)) (node (lf 141302345441489) (lf 1130514567479771162) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 972878684514615316) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 102258474139688) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906121) (lf 7527172407557188288576) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755045) (lf 1130525563669954602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 891813892429758502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 3624206343) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1008900880973873196) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1035944469642133588) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7969687068957837836296) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 15033524320) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 12885426228) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844702937114) (lf 1103512759717183496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1810621) (lf 6051252709085342334988) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 8265042150715703230492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 954875284611940484) (lf 1035951066443415606) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 6913024035) (lf 1130517866417356832) (lf 6913024035) (lf 6913024035)) (node (lf 3309867) (lf 7969741122048971030554) (lf 3309867) (lf 3309867))) (node (node (lf 55528894275619) (lf 1026922976333217832) (lf 55528894275619) (lf 55528894275619)) (node (lf 981897982156300426) (lf 116561118134336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 108807751456828358694338600) (lf 134705074077790) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 105562444922932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 136354072559706) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 8781397851398063046664) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 918820090991149084) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732417495893935505438) (lf 119853881704500) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 1103492968776024076) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 864793390150582330) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1130514568150859812) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 8560036935707285307424) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 1026930672914726952) (lf 1368103) (lf 1368103)) (node (lf 15906513101) (lf 136352327729216) (lf 15906513101) (lf 15906513101)) (node (lf 109412288176133265261609034) (lf 1130514570432561222) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 1044953873154637912) (lf 3359083) (lf 3359083)))) (node (node (node (lf 42334217805837) (lf 125353654517814) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362412049) (lf 1008900881645305900) (lf 4362412049) (lf 4362412049)) (node (lf 1108007568621060294) (lf 136354877866086) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 13872496543863466164312) (lf 7969885227341442498568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1777825) (lf 85765531271196) (lf 1777825) (lf 1777825)) (node (lf 9445602264933595545760) (lf 1008908577555300406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884652048) (lf 1026915279751708712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638012103) (lf 9150539925943575281722) (lf 15638012103) (lf 15638012103)) (node (lf 135805726957799) (lf 1130512369261789222) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 8560289137286418513952) (lf 3227975) (lf 3227975))) (node (node (lf 7046766629) (lf 1117009263874179112) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1130531063375659082) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 8560262142076933308496) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 864776899690758172) (lf 1335429) (lf 1335429)) (node (lf 3020251149) (lf 868392) (lf 3020251149) (lf 3020251149)) (node (lf 123709085573325) (lf 8412697198885266473044) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260479568) (lf 7453115184498247565320) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 1396180759362289702) (lf 864793387331960884) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14564368585) (lf 891787500862357512) (lf 14564368585) (lf 14564368585)) (node (lf 2056429) (lf 7674512144379207122956) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897410068490) (lf 8043618171436002656284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369609411) (lf 13690830902) (lf 15369609411) (lf 15369609411)) (node (lf 9445746397716005191888) (lf 1130531060154433562) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326241) (lf 7969930269934786052116) (lf 3326241) (lf 3326241))) (node (node (lf 6644097059) (lf 119852807667752) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 900825485704495168) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 134702926594110) (lf 7047274569) (lf 7047274569)) (node (lf 3178841) (lf 999900283486847014) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122437) (lf 125353654517800) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 7084387488397454164012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 136353669906516) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 7674566185375712411656) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1117019160754192486) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150619963546) (lf 1117002666804314164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 666609718919331852) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 7305631306099873546252) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397517) (lf 9150503880653881835548) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964864132) (lf 125351439925302) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15369789603) (lf 1103509462792863776) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 891813891624452122) (lf 3260721) (lf 3260721))) (node (node (lf 55528894341157) (lf 900825483422728232) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 119859653066816) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835899593) (lf 138004682702958) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731907717) (lf 123154631229492) (lf 9731907717) (lf 9731907717)) (node (lf 12819226795) (lf 8412634126500250615852) (lf 12819226795) (lf 12819226795)) (node (lf 14564352199) (lf 1035951066711900256) (lf 14564352199) (lf 14564352199)) (node (lf 958517) (lf 855785093397463048) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 1026906483658653724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886466746) (lf 1035951066443415604) (lf 12886466746) (lf 12886466746)) (node (lf 14832738461) (lf 1130517865075179532) (lf 14832738461) (lf 14832738461)) (node (lf 3227913) (lf 7453376395475658784780) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 8265042167208377647162) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1103500666968145956) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 891813892027105312) (lf 3522875) (lf 3522875))) (node (node (lf 11678310562) (lf 13422362664) (lf 11678310562) (lf 11678310562)) (node (lf 15906480269) (lf 9150503904843137646664) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 1103503967784779846) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 7969885257028256448574) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017453136398098442) (lf 864793387331960839) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1103458883646619656) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185305) (lf 8560199052099731406856) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805747849) (lf 1116978477548339228) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 900825483422728246) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1130525562193559572) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 10625756967207516209168) (lf 11543085096) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107668906183) (lf 9150566947541339553850) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608413863) (lf 1130517866820010022) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457353) (lf 8781397866791225835556) (lf 3457353) (lf 3457353))) (node (node (lf 58827831877675) (lf 119853881704488) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 954875278302806092) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 1103503968455868496) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 8560289168072744091736) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597603) (lf 1008892084880637963) (lf 1597603) (lf 1597603)) (node (lf 3020201997) (lf 918828887084269612) (lf 3020201997) (lf 3020201997)) (node (lf 123709085556881) (lf 8412724220483030745172) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 5903624711100845686792) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 116557561544788) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 900825483422728244) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1130514566271811592) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 8781316788803793485836) (lf 2105581) (lf 2105581))) (node (node (lf 981886983818403978) (lf 7379562406379015110684) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 15369674953) (lf 1035944469373550646) (lf 15369674953) (lf 15369674953)) (node (lf 9445746397715736690848) (lf 1130496975696117792) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211559) (lf 828750302701420570) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 7113981992) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258185) (lf 138001998348358) (lf 7047258185) (lf 7047258185)) (node (lf 3359067) (lf 7969930279830390702118) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 1138728) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 123159932829786) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 7453223270889304653832) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1138794) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 1117004865827602484) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1103472078054785036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 828752500785184780) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 16643981366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 1130496975964553252) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424565) (lf 1044936278955327514) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565667) (lf 1008911876090232872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254455082893324) (lf 123158187999296) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1117020816129425608) (lf 936853183950094398) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457381) (lf 936859785516154954) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 105562444922934) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 8265096202707324796972) (lf 16040583343) (lf 16040583343)) (node (lf 1777863) (lf 136354475212896) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 972878683709308936) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 10469310492) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 15301640244) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 1103512759985618956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 8560262104693537964044) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1116978477548781596) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 8043699252721969889338) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808365607) (lf 1044925281758674980) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375425) (lf 1044936279357980704) (lf 3375425) (lf 3375425))) (node (node (lf 126455515504802) (lf 112157300195368) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436465223) (lf 116561655005256) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 1103512763877933126) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 8191327250706466537534) (lf 3359091) (lf 3359091)))) (node (node (node (lf 95118293049477) (lf 981886982677020730) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 1116987273641803820) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1130488177992351752) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360888) (lf 8560262102494514708488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458889) (lf 918820090991263772) (lf 12416458889) (lf 12416458889)) (node (lf 1663171) (lf 12885426230) (lf 1663171) (lf 1663171)) (node (lf 1585320401054597152) (lf 1130491477735243802) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195163) (lf 7969714097152671875092) (lf 3195163) (lf 3195163))) (node (node (lf 106113677893777) (lf 112155286732840) (lf 106113677893777) (lf 106113677893777)) (node (lf 15638077641) (lf 123157785346106) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 1103512761730449446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490125) (lf 936849888569327652) (lf 3490125) (lf 3490125))) (node (node (lf 90068884532267569981440010) (lf 1035951066443415592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 119860458373196) (lf 14966972615) (lf 14966972615)) (node (lf 16040902830) (lf 1130534362313244752) (lf 16040902830) (lf 16040902830)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p34878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c68e82df02a603c40738c8d19d6011409290b6a26f183c6bb513580be1d34681512f816a44bc68e51338d1a0fa41f691319ae639bc6b7512f816244b607f8c8ca25702e404a5129850a41941535127900e1d3a892c68d00d639bc1d78ccd078e374a891c0b50162320a890c28520e619c288fc21519814476013804ca23735cc2b28dce8dc31fdc37051198d1a340c68785651cde3432807c62d0d26403c3ef51179ba611a46fc5115999a11a466c5113817e00ec04251118fee1caa887c18305e9443602390f2a217054c093809500e6442637487f50dbd441e0328031010944163478b86a2071a6c34c80eb01ca052a880c69b0d3200c4019814ea14b0fc485250df87d20fb46e746c58e3a1c9435d86c50da61dcc86f50ff8dda025287ec60f1b151b0604a86e90dda1aec36086d30ede437e86f8050a1f71f943b750f98e4a1ebc3b950f7808e01246b750f59a6a42746d850f38326074a878c56521dd4296032868d214943be17c8344a1db39bc6ec50eb9a1a39bc687502f806a40ba874c60f1b551cce3fb8732a1cf01ac872c3f10145438e3078ca48e731b1439c50e18c1e344286fc007067d437602f80611a09436e05c80b11949436612d9088a123019409f9090a1af06d451450d5809a425e04a90970da5434e12d81d68e071f5c38150d18d1e07dc4da50cf86d60cc2863c557068910263b5870e86770cec204869b0d2e1a3c11a909b84ae0b72849c243008e1a3c84c82df05ad0cee347833b19fb096c16e433b9b6e0cec84e8d388677431c20482271b2a36040238cfd0676048c01d908700ca021c120806104261a3c84d82d705be425484950cda15a1c7267ec33b024642cc68c90831b02079c6588db701fe03ec69c812519f942a609b90b286770cec69c868f21520b5a19dc33b1962057c07890ae8677431c20482271b2a422412d8d8103260904030868f05ae0b7c19d50cb8fea1c72864c7f70dfd431e20490c38d361a5c3478239047a01a412b90c2a18b08f4861c19b04211dae3fa876aa1830f7c024815b217f025437686c10ede0cf285ec7f70dd510262048db6a1771c3c0b750b9816a42da83fc69b0d2a1a3c83f50b782da025485ad0970e1d42ce347868d2163019c08f50af8d361a5434782f505ad422e35d86d300991026844908b214e3654030869b0d321a3c04c809d047e096c6c08193042a085c6b18ce10076021409182d705be0b9469c833b196203ec3a6814a8677079c05a909b008e05b438787130d761b04374871d0dae02540e980550aae0cec2048de1204a37fa856c7f50da51bde3fb86f6a1570ed41ce50a985ca36da853c68f039b01a40e650a5878e0eba81cc06b2071428e3628724a14303fc65847d18ffa1f4284fc725012a1b1437841cd84ae08320e2c1c5002e073284ec68f05ca0b5a84dc68f0d1a054c3688d18a13309cc04a8731212f1fd437450958d1a02e413987310d761ba404a83dd07be4232849c3d11bfd424601c8084a11f1a341f583e7211b37847378df2a117422412d8d8112ee079c65880f11b6d422634782dca10f1a3c842c09905b9420e12d90818332075a3edc19903b11b2e36587daa0ff026417a82d8a0fb006400f81c2a04300dc810507b8176016a3fcc7f90d251d36347868d0da3019c09046cf8d9e1d32363c2a70e9e1d4436886c70e761f9c3a482850ce207941495065a0ca1d3a83cc65d09061a0283bc1a3034a1932829c2c509ae414a366c6cd0fe141d6085812ca0e71fa439ec7fd0e7941a6062818a89fb1a4c27e90690ff541c60cf80208ebf1b443af82e2a0df0b8c14a906d8ebe1d1e4038746a0d71e34834c7fd0f65419e0b482e28e7f197421b848509aa037422a46c98e7e0b8c3648762a0cb201c39d5063850e40ee349903b0e7d19ce32886728fc71f8c316478f8fda1e3a3aac7a50f6e1d523c5c78b0f3f201c3cf50618f3e201c3f3505f8306148282ec6c90e960a5282dc68f056a0adc13f820aa0b31c2482bc7ed0e7d01ee26b807b0302053282ac1a904b2082a829c17f00f60532828c2c50d6110b612a820a8847108c04d842ca09f06740cd904a9cf30ad482580690336095c1054515860a1452737c06b07f20c141d94e6d9cda39e41ab8e6e9cdb15d473d835b1cd941363fa873085731a3c15f82b8a0971a3c15c5049813613b2823c6690d05411616186b08aeb0d841aa8e708adb0d442b685750c99410e04f8020a083178481fc6530a9240f634987bd20771fb43ff419f833a067c326503987f60eca81bc6690cf940d620180a2a067133c1ec50318cce1a0a3d3c7f50f4d2d4652282bf16a140be1c6805aa05b1a3c5c5502b870e016a814c4130ed61fd43c0451580d60fe41d5450d8d2a1a6429045058a2a143435845018a0a14043585027993e129c654501b80d60bfc80d502587e60dac811c2fd06a14086061838100b5407e283901d87ea13b280dc3c307e20eaa80cc4d7058e1ac280bc4d70d61405634483970bba404e25590118d261e7c807c8070ff1174e34485dd072e174a806c6510ce2150c805c7e90f771ff43dd50098c8618d42f89007899e1ac2802c689072e12c2801c4190842028a800c6510b5a11e433a4fff8ca2198c339443b88760082152c68b04fa0b2c1524ffd834209540ef4ffb8bc60eea337c6510cdd3fe620684111805) (ReplayFast.packedGroup 6 0x6340088193067e460c6b94b698246084c8dd86990d2e1a3c1ec8cd100de2da289fc4a702b6017c89f91e323af475c856513f8d1e37946c483e100d218c410891d5031a066c8f0510b842a28fa087c10f021a442c89f91391b8d44fe02f868f0546363c034863104b2478c1088d7b1bd606340cd824f1ab6078c014913f228a37e289fc04501660f7484f80950aae1bac30387f708021af489f8dd8a217129c885868d23b2479a8f4c3fd0c05479e89c8dbca217129c086805f0d1e0a8c88591c300d218c412c8211031a066c8f18dcf23c20fcc30151e5817e08f28f1c68f00d20964108801f0d1a0ff41d951e1808a373c6f28d731a9e100405983e1049e078c3038557213d442e15184a70216043402f80450d1a0fac88591d7080e03141fb91dd1b12472c03583af014e009405183b500e608fc88451d787d6129c02f868d23b24756022868f1b123794034863104b202cc8ea510b87d6129c02f80450d1a475c20383f723ba362468f91cb00d60ebc0578025076a442c8efc23f0c0547761fb91db84b2180a8ebc3eb094e017c34691d723b301ac1fe9184a183017c05983592181475e022868f1a5636246f280af00d218c412c91d584220d646b9819b049e353c8e9c09503c600a48e8c6ed0d7601428e7ccd9214a37e28e6cce1214a37fa8d4cdc71b82332425391a8a397363c6628d8b094e42946c451c98d1a1a3c8e3c2a316f11bce3798094a36b0a8c34791b4a38346248e0508d8d1a42328e2c68d1b76371c73784a71b79470e85684a71b1d47066c2824d1b9546fe27a84dea37b0ed41d751bb807a021283fc11f20fe34621d1c5cd074546e634684a7129146261259188a36f0f0c1d751b58b9a2e2a1cdc24b0546003c0088117073607fa8d9c1f306be1b0602286c0a3630a8c5a951af805207b402651ad84d609b44e350dfa1be37841f28df2a3571ba404a51a9a14a36f251bc2e1054628da8d3c241048a36128d2d0dd1a0a064c84f50eb8d1a0f9c1f590eaa3471a341f383eb1b7a39bc6dd51a1a34209441298d6aa34336041278dcaa1db43b46f5519f85c22eda8cac6d32329467625384e2a3371a346c484a7189146662e68b74a13f427c0e9517f8d1a0fa41f6917ea32f17346c2519586a20d4c02847e18ffa1f8431651818d1a1a3c8c082cb16f1464e3468bb6a32301140f1802900991cd635d8734a31f0f44290518d8aae181a8c5c57b0c0d44f6346913ca313094c6ca51878d1a461617f83b2a307155c0ec508f87de423a8c0c68d165545fe6958e6f1a5145f63eb875aa16b025485a8174a17b0f9c04a504da09a2d3a397c013012a42f435e46f18de207e43d7872ea2f345e468c517b814210aa8bcc2a31b2945de0cd82388eeb1d743ba5109a21202528bac03b044e45ce0cd81c2a2e31bac04a516f80d218c28b6c6d702d9339601f8ce4a2d701140538071009e45a635d86e2a2cf01840fc5163a2c60252318c68f0c611d463fe8750a2c315440e446e78f121d743734ce382f6052a3a7c1890a41190e3f587628c63068412a8210823f1a6c08f815f0d3245843a6814b12c2338c318864315ca034c3a78c34a2a719c4363c6930fd21ff43fd411f823e1d3467f411fa2c2047c3a68ce2823f1b1c45f904d22a61a34347811f0d8e458482691531a121a64318864302f625840818ae508aa45960698c34a2c71f5c37751618d8e0b2482691530d361a548afc0e722b7038c17746cd8d9a1e4a363c6c720591d3e24284548d8f2cf413e8a170d0a1d3c63886510cc61b1c572474f84fa2b9432b915b179a285c342868f054e1d3c403873b0536366c16e825b15ca35a40f08284a2bb198c33881e90525456e1388a168ebf1d7c3a7411f82f6047a3f5c7ed0fd545663a68d0a8f1b1ff43c651578cae09e4143504d85be454481647298e52413413951538d1e454a8aad01f21c1454e5a79151967a0b2c5e6514f83fe1cb43f28721229b43cc8a5c5570bf9452613c8284a28f36f41f48dcaa12302f4848514587ee180a51fca3f12ed41fe68285cd1a1d36d6218900e947f44e486c833b147e35a40f081e703d2350c6498db5228a030483f5145a05e43a28a1c25f05b9409e8138c7ea2830fdc051513f85f2004a89ec3eb07ce44c289dc25f0c0528fe51f8ceb2273097c8444ce58332070a65dcce5227232e40928cbaa27304ac0938ce299cb339467f8129197944a632b9128a26b1a3c14d82d6a25f0f6c301512984f244a2892c1fb2243025485e872aa23f1fd43944a3f8d1e25dc51f81e103d228d416b827d05362a0c51486510cc64482676cced223e331285bc3ed07d20f8c1ed912521be33446f2837520f700c483d50ad8d1a36247378d86a127424c8688a16a13b01a412b868f041a084c8494d3f816202ac63c4cf583c2079c6434ced843e085c69f471d8c1e34ba2fdc68f213a0b5c16e82df0142095c2fd80f1224517ee3a690dd0bf6347c3a68d0501e2039c07a8c8f19da1c7485b86d78e261aee3f286d68bf71d3435d80f101ce31fc2fd8ce3215a42da35dc0f101ce03d42fd86bb0da61c3c38e8c83216e339238ec68d02da05d409284ef19ea13b42798cf68bf7011c12386e90e3a02541f483ed223a079c87985fb142d44763468c9f1cde326a85bc04703ce4472675c33b048e43643479133225e44d43a6909d1a06)) (q (ReplayFast.packedGroup 6 0x361c03482590422079c0c681d285431a3420184ed008a075417c8345067a155c1ae83590c0e0964146cd8b0a0636320eacd8923ba4752087c68d021e0b3c0ea8e6f1bb20a342b1855f1b8e0a840a990f485433824150824d07da017c02281930aca172e0f3909e8abf158c02f81590abd158e05380b3239d157e704824d0d1a39bc6ec83ed00d6011404a86e90fea1b7c3078df9214a0fc46668cd8851b043c1678e090d1a07547378dd907da01ac02f8d8f0c6235ec128856501620a346e3815900d618c46bd855f0d1a39bc6ec81e70d81157e3468e6f1bb20d6480d8df883ab02c40ea44a98b120a3e2b28b8483ab043c1678e091bd607546e3828d1b1e173414782a1a1b235ea147c1e7142d0a36347909a83ab043c1678e0903aa45bc8da8d8e83ab0b3c6bd810f1c120fa402f8159008a094c04a86ef0fae1d6c2548c750d0a079c30481d505a240b4147828d0b96403a0eac60900be056412982a103aa158c2af900e8eb31f943b790f0894b15941a242cf821e1d6466082cf094a029c05990d9235112963ac810f094a33041678dcb049a01ac847815b00be011434680950dd21fd436f90d90c1e370484591a8999b085c66642cf82b6017c15180b1059d46ee1e583b0859f423c1258045012a1bbc3eb875b0d1e0b3c849c2711369422e10b83f1199b46f48ca4cc1894a422c0588759021e330434684a51cde423c0ad805f212646ec80d8ccca377423c02f815b1b96093402280950dda1f943b791c30aca46ea8e1cd6b231333ac6b450939b76424c6b74ccd8d1e0b746e04cc1821e18e434684a51cde19042c4875902b6017c34782a32396330405380b3239933066c0824b0c721a3473786410b12423c02280950dde1f5c3ad868f170e0b440e889b48eb31a3c3ac8cc122de33f46c24cc1894a01ac3468ccd2312043c3ac8dcb094a02c4123868d00d61a3c108801f07620ed41d983f1033608341098e6f211e056c02f8045012a1ba43fa86df232a0f2c6604dcb8676372a8c4c7591b0a4224252908b80d61a346664759894a01ac3468759199b02848c24759894a043c34680b10eb245bc8e1901b22de362c847805f02b601148c480950dda1f943b791830aae07723acc10f0592468431c868d094a39bc320858900d6423c0ad805f008a1a3c04a86e90fea1b7c3ac908b041a084400f819b07660ec41f88ccd0216472e5c585f7170d46560128074999b0ed41098045012a1ba43fa86df0c7219042c480771982020c4b085f712b9330666b8cc3199a33041ac856503c61b02845c10f211e017c0ad82c92342011404a86ed0fca1dbc37487f50dbe18e434684a51cde19042c4806b0d1e470c6b28565170e042c8c18d8b23960fc401291bd00e51d66035805f0d1a1a3c6ca820d0422084c00f819b0762358c1da83cb005201d467044a5894e043c847815b00be1d642528d89211636f412d80b123b1422e25384a51b121d6411f810f211e056c02f8045054602c404a86ef0fae1d6c8f044a58eb208fc08784a7211e056c02f804504ae36f405880950dde1f5c3ad91e1021e423c02f815b0eb208fc02284a7016202743188d7303ce37cc12b8dbd211631cc2528685054207542ab90252235075604a86ed0fca1c8484f81d5032e0a3c304900e8eb3043c2538df30eb23624126908f02b6017c0229195016202528cac10f094e1d646c4868f232a1bbc3eb875b1be609340ad82a323c30b3c1708d2b229f03b46d14759821e129c6f9908f02b6017c0588759229d47666b9909383ce424a8cac2dd1b79453e022868f00d218c41088d73003e06340cd82511a9e02540f180290dd2427c3fa8557232a446a845c10f094e37cc5b4c60f1bc91d6604f810f094e37cc847815b00be01143478631042235cc0cd82511a9e02540f1802921161ba2087c68d23b21d64087805f008a37ac5b483f723c208fc12e825f04b235ec6e38d8f0162064c0f3815923ca0e648a751e587ee01148eb51e1a28a2da28e2c0b107ca46ca5b4c7591bd6017c0228df901660f745b480a1047e097412f82591af6371c6c781e7032605648eb4b6996d2180a860c3dd008a0be486051b7808a43061ac833e96d31d646f58df916d242246e34b698eb210046ec835905f2027c1ee80b300be01140ac8b691b1e092c04a86ed0fca1dbc19f8d5b8aae17fa5b4c0450d1e18c41088d7b0336093c8e98d5a8eb31a342538b69013a028412f90c10eb246dc6de4759a1822da4050809d094e056c087805f0d1a46dc12c825d047e02840228d891ae6079c3ac513f81620fac2ae91b28eb3064c2fe855703a61c843f2872d0eb207e413682cea1832da412f823f01420274253868d227e47146de8dc107660bdc860513f96d2097411f80a1013a129c0ad805f0d1a44fc8c291e0a3a3474404a51e1808a37946b980b307c2064c0f391d7a296427a89fcb6904b2129c0ad91d696d3180c5b484a707fa479a5b4d14516d128de10b8a369bdf1a6c34b868f00d2083410880a3033647925b4c10f227e092c8f484a702b6017c0228de501660f8404a86ed0fca1dbc3908b690c0e155c8dd8dcf231615c46b98def03d643ca8ddc3e1230701141ac834296d3017c2538de50166056c02283e1012a1bb43f2876f0dd61fdc39586ff013e026c2008dcf06b2460c0fc8b690222003c19e5183808a) (ReplayFast.packedGroup 6 0x3652844c0a10d1e100c84491d385ba47ca844d1d3014242228f8c2a31355474e1fe80a1013e0d6402f80450d1e47c49008211033647f46b58d470486474a8fec35900be01148fe51f187fa028402f8045048247c404a520187fa47fe02f80451b0a47f612288e7012947ee1fb84011ba547e604a91e70dd54666346868f1bb2363c7048e6f054646646f5455f821e017c7048d8f0abe37ac8fbc2f9074547d66dd91c71b0d47ce0ac815b1b8d47c66ad91978dda1f943b786eb0fee1bfc86091b70bf636f2452c68d00d2465c45251ef9892372a8e5c68d21be406c6e94de98d1a13b40228dff18ea140c8e58de8a3db049c8dc4c498aca31228f3c7f70ef10ebe03583aea3cb01141ac8de8a3c31a341f083dd21d9446e02280950dd21fd43698051000a427a882c4e31af537a619c833d06860bdc17c91bd223637ca6cfc0452209239e02286eb0dda1fdc3f286ff0ede0cf42fdc159021e017c00782f9022e0a8c0ea410f8162043a146c3f50145043e8f391e511ce1a3408784d9051a37a488b901f08d217ea660c70f02e917ee6b78d2902a617ec6cf428d99820a348f08dcaa3d744ec6e551e7a1b237a28f2c28d235233048f0d13b1bd3239c087828d1b8b11a46dd48e7821e1a3466084ed051a017c0228de911ce1d6c6e590d907da37148ea824706ba054c8ecc0950dd21bb43fa87e50da61dbc882c04f1363001c19e48e79bd20ce4660828d021e017c022868d0c8218e434788e71b9616241f68d79048e1dbc3f286ed012a054c0869105203e34742b281e71361441631c83390c8216246bb85652209475634691d491cf37a4346810f198213b414691e1198237a48ef91d907ca043c34684ed051a042434d86990d2e180c04e825f04b237046de8d85214a407c1d78cc904720534692841b024e085c47351d99bd2043c3468cc109da0a348ec91e186ba44ec6e2cdc10a0637128eccde91982017c02291d9012a1ba437687f50fca1b4c3b7833d05ee001c17c91bd00a2079c6b951d9851a043c34681530c06097c8eacdc1203e34926f4ccc1051a37a43ad91a89bd3330414691a90f5f0d641ef80450c0608fc12f82591b0a35ac0c981e70e4a0cf417b82f9237a36f2392c7730f5e1c948a581d29af30fb419c868d09da01146bc82f705f246f488d8de9068546f634683b380d60eca6bcc3ed0d1a13b4022833d068a0d742b28d7899830a3408784031b9646f43078cc0a37b0a3408784031b960ffc1fa86410c7246f46e090d91aee16242b281e71425473e04a86ed0fca1dbc1ac91cd85f20cf28dec10f08060a348d4c60f1b95461e2348d2899830fd41ff8dd2851b02c414644a99bca37fc2e683390c8218e434784a91aed0a36346810f19820a328c2c06b230917160359186851b043c2e28d8d051a46f28c5c25d23150a36087828d0b8a363415183dd073211a4164869b0d1a1a543478dd3203e34a4178901385c22d3a6c6c68d07b613b42778159008a0ce41f283df21be37a46f2901f228a34ac12e8d7303ce0b84639c0550d0b1b5c0ba45c5851a043c2e28685236a46f2342c5c5021e1a1463a875b021e1a14146824b00be05648d7819318ea2da62fe85cb808a155c2e5468587fe100c6f045c5851a092c02f8159008a025437687e50ede1bac3fb82a3021e136434686851b1a46d46398b6909da37a42e2833c9bd30d741ac8de90a0637922e2c72b00be004417d81ff0b8a404a5b4c28d1b1a46d408783f516d136360878d8d235237cc8e1c4030eb546a6146824b00be056402280950dda1f943b786eb0fee1cac37f810f0d1a0e6c8e680a104ba13b419e835d06b246a26c6c28d05461a3c6c68d7303ce26d26c6c28d0496017c0ac8045012a1bb43f2876f0dd61fdc39586ff03ea0b24087839b1b1a40b48e1826122960d128e6c28d0496017c0ac8045012a1bb43f2876f0dd61fdc39586ff021e0e6c6c691c2a3970d7470351c3808a1a3481684ed067a0d141ae85570c0e46a66ff85031c0d40b61fa84031bfd3636022902c851b043c346828d198301ac6604d4b80d61a34660c3fb23090a3608782a11b1a33041298159021e017c02280950dda1f943b78d4b22de3624845916f008a0be48d480450d1a13b419e835d06b20a328d4c3f51b1640b61ac833c9a973304087902d2352352a8dec4691b9d352e087815900be352c8d7c4691add352e1298045012a11a403486e90fea1cc4369868f03ce46bc109820f033646446a551af84a61a3413982e10c1e34a480f8dd2a353094c02f8159008a025437687e50e421dbc19c91a91ae6446c0f381d300220d128d4c05f008a025437687e50ede1a3417c84a521ea0284276833d06ba0d646bccd790a0635da87ac0690dd21fd436980450d1e08440cd91af1a79129617c8045012a1bb43f2876f094940b6129805f02b2011404a86ed0fca1dbc6c48d65205a422e2348d86a05b01148784cc1821e0a846f98cc11b1b11a486f4cc19b2a01a431882c92342056402f8045012a1bb43f2876f170a31d62348de0970b1a3417c8b8506ba0d647038dff07ea140c2764b85808a0cf2150c40305421d6e12e86028543091415084690c12373c6c383dd23ba374a304c3e507be36248ee8de48543100c0ac805f008a025437687e50ede1c8415084691b0e0b3c2b1c25923190b3e022868f1ade))) (q (q (ReplayFast.packedGroup 6 0x37fc1f683e9239639bc6f24117811604546c28117215a0e4c1f382a11b1d045e1f586091a96363a08ac3db23b5022e087808b022a4364202868d13f5045689c808b8006043c02f80450d1a0b3c0ea916f234e025437587f70dfe1cac3bc8115022e157c8e48dc11b9636ec7378dbd114a17341d183a1001e00441da811303f6048c1098217199202fc045455f822e045400182cf00be01140ea916f234e025437587f70ef21ba43fa86df021e1a342af8dc11b9647dc6de806b214a0fc46668cc88abf045c08791c8822f045400182cf00be01140ea916f234e025437787d70f5a361408b810f2116138c8cc411783aa45bc0018d8b1b0a0454167805f008a469c04a86ef0fae1eb437587f70ef2043c34d868d0d2a46048c982f1203e138c2af411580060b3c02f804503aa45bc8d380950dd61fdc39586ff04ba172c08a8dc107ee181c8c585570ae636ec8d98dc8822b0974001810f00be1a3434782a310fe045c08a800d0192048c0fc8213042e08548a28cf319ae35543ad803f013602122e5c25d22de362c1fb86072316155c2b98d872366364a0eac5cb00060b3c02f804503aa468404a86ef0fae1eb408787af235e44123d7c10f0e631a340f389fa8bf701a404a86e90fea1cc4347909f031a4604107821304e5172e00182cf00be01140ea91a1012a1bb43f287210b9617ec1518d6b1b96079c2b290f28bf7043c346868f16f1172e31c81d50c820ce42c4810f0d1a172c8f78d6a8b97043c00181d5059e017c02291a1012a1bbc3eb87ad0dda1f943b785cb1b0235942fd8d79220917ee05090f48b97043c00181d50b9618e432083390b120b3c8d085fb0f5e37bc04c86390c820ce42c4810f0d1a312408780030b96017c02280950dda1f943b786eb0fee1de43468de91c12406c89f8df31c1a0be41bf8d6e8f5f1a346248d948bf7043c00181d50b9618e432083390b120b3c02f80452342025437587f70ef21a3c04f80a107ea0fc42fd89b1041917ee6ca855f0aca466a2e5c6390c820ce42c4868d1aee31246ff41d580060b3c02f81d523f6172c12085fb11ce1ebc6b548e780be011404a86eb0fee1cac37f800323f6043c346868f054621fc08b8115001a048c0fc8213042e08545b48d3c8bf7000c167805f0b9609040ea91fb0f5e35da2e5c003059e07548fd85cb23b636122e5cb8500060b3c0ea91fb048a476c8568d6511ce0d4c02f8045012a1bac3fb8779000647ec08786030bfa02642e58427002242aa167c15902a647548f941d583aa0b3c120810f00be0114346868f012a1bac3fb86ff0e5617ec6b582a310fe045c08a800d024607e41098217042a34f666191131a7917ee37687e50e420fdc02281e722990b3e001810f0d1a1a3c6bb82cf1b810756087805f008a1a345c283f723ba477c6c28159012a239c37583530fee1bfc3bc901b0bf6180c0ea80991adf0e741da8426970b000c3478d771b163704127806904b208340ac89b184264222001c00307be478423483df07ba47846a58dce859f079c8f84003859e26c4001440583ce4622001c60f059e000c8b791c100be011408784052352056404a86eb0fee1de439586ff0dd21fd436981091add000e1678405170a000c23491f280070b3c8d4860f1bc201a416791a100be011404a86e90fea1b4c2028b85211a36040f3800300a20d8c22f8e068007017c02280950dd61fdc3bc86ff021e008c0038003004a0e74089908919c20ed409182130119378616791a11bc1422602f8045021e079c8c090989bc3017c02280950dd61fdc3bc872b0dfe1ba43fa86d3059e101408781090c1e35be8468d9522f20e6c8dd840d07392e163078de0859f1a3c8a18405021e1a3434782cf22de1d6c20091f4859f101416781591b8a47ca167c405170a017c1678d6b23b6090c3d78d84859f017c0228405048a025437587f70ef21cac37f86e90fea1b4c5c2810f0d1a17f416782a32376045c007800d081a172c1ce9130859f10145c285fd0aae180c12c805f008a025437687e50e420b3c473857106ca364a5c2c05f008a0284201840123e635bc6dd824f03ce025437687e50e42356c6b7804521e60b3a3d7c19316d110163d784051363183c19d44058f5e2e143d7840522de4222202c7af080a017c02291a113622e1404a49b18dda1f943b791e48f5f101489d84050eb626c40ac87ae93630d6402f80452236090404a86e90dd61bb43fa87f70fca1b4c37f872b0ede46ec1518d6b03ce26c4028511ba23609141218d6aa23710141ac805f008a025447391e304b246348cb48e780be35940f3914b223510164738b85080a45bc47390d9211347041ac805f008a025437486eb0fea1fdc36986ff0e5642248dd82a3235146ee087805f008a045c001800d00a209ac0fc50898c1e3652473c0a10d1e100c8e980a10d1e0b741fe805f008a422412080950dda1f943b78359008a239c8e68dbca1130ff4202916f06b247fa202d089080a2e160ac91a8880b028434782dd21122e14202835903ea2e1408791bb239235aa8ddc05f008a025437587f70dfe1ba43fa86d3021e04240f3911b00a215940018dcb22f2045a5c2d1a1048e0cea202c6970d36028404f868f080e422487e820d0422066c11e801f0672017c02280950dda1f943b791bb080a183c5c28df2a3771a348dd50fda1fa) (ReplayFast.packedGroup 6 0x13b427786950d360bc4122868f1a3e0b8405a81d502e636565a78d93872e0f445a1417382b2017c08581730e2a1f5c377809507324542624c04702b2017c34d86990d2e1a3c11c814d1b260a8c0c98c491b2a32f410b80ab147a07e41cc91209b2b3654151869b0d32053434782e11222039465d4d9580061a3c6418a3718f1364e0ac805f0d1a331468f812701560b846c7c173124e248438a839922c5363637780948b971a5434d82f10542172c25380f11b61172e34a869b0b9535e625381d491cf1a6c34c86970d1e08e40a688e7054631242538d35146e3362624c68d0d1e2d1c51d82e1042e32f2473c68d198a347c6c7812705c2129c49042a180061a343478c8f1906409c15182a0914b22944738c4901fe35a267bcd791af531264738d6505461a6c34c868d0d2a1a3c1788d1d05c22d1c2538c491af5239e45280eb11cd33ce2c285fc94730e5c51c47af808e09140ac87af19e60a8c0c98d791bf20f74060805f0172025437587f70dfe1cac0fc8213220e42440918cf701920442679cd791b1d1ebe34d86990d1a1a5c347823907b21ebc1518d8b19e637e410b84a71475362e66c8d79894e35be07f8d4b8d361a5417681d499e71a3c1db821714711ebe3468cc51b1e362c25387ae91cf2294122869b0d321a3434a82f111ce31246794d3d89161482679c04702b2017c66682a3032634bc37587f70e5607e41098cf29a5f344c6978df9016a42f2689c3dd225533ce05d8cd7a206441a666c6950d3214743468d1f1b1e362c63ec2e116bf129c27a8bb091cf1a5434d82f10d321a3434b83d9029a312434d869704721a6434686950d1e147463e82a311ce129c48b8b5f16e62d1c51d806f02d232f263ec6950d3214746628d1f1b1e362c1db82e109ea2e7a452c24502b2017c0018c8d194a323c02380b907ba0a8c0c980950dd61fdc37f872b03f2084c10b821518f2321c032803b114a424405e8c7d010a03240918110914b0a8c34c868d0d2a2294624c403170b13b422d852096d3173482649b1a3da31e2489c49d0a41239e3478cd91a6a37e409383b71225229634a86990a3a000c346868f204e32a46528c8309ea2dca41cc0fb029517162e28d8e8f5f0edc5ff4779a21201d2398d1b51b0118c601b805a851f000c34686410c721a3c6468c95193e32c415185cd16ea409c2348589051e326a304c0eb195110166c48d9507d2359402386ed0dde1f943eb876f0f5a18242028d8e8c1336246ca83e9233a34122e2c6410c72361c2c48731233510162348d8705f21cc41a24121894e36c2087c4a7237d000e347810f19fa1d3408780030d1e048484d8d048243000c68181e70d1a10147378d0d07260484049808f0122043c08f80450c8218e42e2833b0b124464868897121e6430c36290a506b234422e2c10f04be47a2202c68d0d1e1b44087868f2136043c34785c48243043c05890d90c1201ac346868f024218243468e6f021e000c02286410c72340c68681e70486101419d858907da15948d288392139182608790d901621d3408782c90006343c681860907b60fa48f5460983ce000c6878063021e1a3c84e85c5a2861de2087c003021e4562252c3db07ca462c6dd410f821e1294304874d0b8a000c68c83f121c118261fe875a894b1a340878e6f00061824087874d080a171400183f107f618c4688440587fa1712087c4050f5e129420291a10e9a000c68c87791a1e3434681806307d22294234810e914b02c402280950dd21fd436981e7016201a4001804523220134680802303360bf401044a5880a12943d7d16f0e9a1de2392c2e102d9129620291a10e9a0ce486f80030d1a34646878d03094a0554087915519fd129603180b109491016202875b0e4a10143a682450006343c6868d0308d2000c8ed8d050326018c058810f1a2a43ac5b447258e9a10140018d0f0eb60be41f28003048a340c0f3860304b234140c987af0e4a116c6894725808a0d74392833c8f5f000c68181e70c060964682819307ca018c12280b1008a043c8eb44058e9a000c201810f07ee101420083db008a343c6888d0d048a018c8e74779800641fa398cd950aca3592318c0031a32340c2b283390c7219042c4825301660f6c022810f1172025437687e50ede460a304c74d1a19101600180af014e02cc6978cd72152344208bc76b0da5043e0ae874d1a29000e05880028117097c8a04003821e022c0018117067643643989132822f000c04583db2275000e087868d0d1e045c8e3800285430b845a3400381160a84001868d228e372c73783ed23950a8604582a104ba44ba150c08b080a0a848d18dc51b8d157e2ab902485430a84087869b0d1a1a542af901f0b970bc40ea455f8abe1a3c346810f022e0a8c6bd81e71355157e045913d03ce045c151868f021e1a344d544058542045c045868d07ca101480d8dbc880b022c1f583e5021e0a8c2028d4b1b1910160fa869b0d1a1a5c3478deb214a08e466c82cf842e28ea150c08b00061a341508dd31cde37941f391168543022c00183e507d637946a58df883ab46048c941178116000c087869b0d1a1a5408b908f03aa0a841f683e9059e407c8e582f122fe39bc6de83a385c2464a167c68d21d90a8634d868d0d2a372c6ca8e0900d218c480f8d8105e234e40f382e11379075604580030d1a)) (q (ReplayFast.packedGroup 6 0x372c202c60d1b910836061869b0d2e1a3c1c6902f00b6005c018823d041d07e66e5860f1b8105ce6928d6b000632540b981f90bf608341f28dc4841b000c64a80c30b96351c0c78405080602d40a98243008e017c84f85630419182612c8606841b361405a81530486011c02f820d012917ee20188a48b9700d402d4405800632540f0805b006a351a106c6ed0fca1c8437487f50e1e100c05a81530d1a08343ac41f988061a643468695170905ce69281530d2a1a6c178805f1b8e0f9c253817323ba0fdc05a80470486025437687e50e4236140fc820d8486011c138914c83f336140018c950186090c023869b0d1a1a5c3478b47176a07dc5209099046a07a48178dc882e734940a9805f016a011c1218dc707ce025437787d70f5a129c8df8dc0822b04543468173041a407c0fc90e9022a05cc346820d203e1012167d01f059d171634782a316d107e60fc8db6880b07e407f82cf8006438a147c3ff0b1108360b9914f041a05cc0018d790c1109860018c8f204e4722106c17300061a6c34a82ed041a03fc64f420d8d2a1a6c1768173022a000c106912d03f2011c13080ff0006409c34689fb22ea33d2130c3e9048a056402f80ff0006409c6548d3f012a1bbc3eb87ad09c5083634a869b05da05cc001820d19ee3232106c11502e607e40b983e9041a02f4032811504c21a3434780a3059e0a3c15185cd0f5e21145ba42cf8006323c2e283f30f5d08360238173022a09140ac805f059e33140558405012907e600190a082e71a5434d82f1022a09140ac805f00061a340fc8c9f1ae637cc695804705c202d437885cb1bd605cc036820d09da1cc438a87d70dde42dc04a420d87b608320b9cd2b0d361a64668814d02e5172e695815900be1a34347908f012a2edc5a986e902161fd4387816c83f31a5434d82f1022a07e42e585fb0e3a348400180f119051c76122815900be1a3417080b50e3a3604899881509da1cc438a87d70dde025423490f6902b36041fa91368e3b02d4170815900be1a34023871d07d2025437487f50e1e08343acc73109d9083602380690d1e02841fa820d0426089c307909903c2355238ec047016a0b840ac805f0d1a1c7427687310e2a1f5c377809507ca31d2398c4ef02e91c7602380690d1e0284816820d0426089c84a81e11ac517ee26c824502b2017c34d86990d1a053425480a109da13bc2fd8d1d1a7245fc65e80470156025437687e508d21dbc8788d288bf7056402f82e1016a1c746618127102a17ea38ec15900be011c2fd812719c20fa404a86ed0eb244522fdc68d1b1d172e34a869b05e204542e5871d0e6217ec6bc8d7a8e631a5434d82f11af234d22fdc0bb00621a5434d82f10e62056402f80b5008e09141f480950dda1f943b786950d360bc46bc89b119ae17ea4d8c3e9008e43c46ec47319c12129c1d1471d80061a346419027233d172e34a869b05e21a640a6871d0d361a640a685cb1a6a129c8dc8d4b01f632ea38ec2e11af205cc66c45fb8d2a1a6c17886990a3a17ec38e8d388bf70b842fd8d790c1e37e22fdc68d1bfe2d7c70445cb8006320c4d88ca8895301a434d86970d1e431410641f98d2a1a6c1788115048a056402f82610b9604840fc80650176028c1fa83ff21ee43f415184a91a261bac3fb872b0bf6064c39845fb817600c40ff85cd2056185470641f98d2a1a6c17886990d2e1a3c11c814d0bf628dc2e586950d360bc4122868d03f20fd427684ef189107e608a86950d360bc434c814d0bf6172c3468b850326011c151824502b2017c1ff81f90fee1bac68984a98952374a0fcc2a300be1cac8da81f9042e33822fdcd1f198a0b840b9c12712550486001868f1962323c64185cd0546404a08ac00318fa04546608c9e822b1a5c34d817300d20964347820d0422066c11e8c7d017a09140ac805f022a028c1fb8403080243dc2fd80ff0242352a2fdc68f04b201a4108819b0006323481390db19ea356c2fd4c7d82e61a3c12c80690422066c1068213048a056402f8c7d1ae6353c695804703c20b8405a8115213131f60b986970d3601a412c868f041a08440cd823d031a084c122815900be045463e8403014602ec6794c7d8d2a1a6c178824502b2017c34c868d19e602ec05183f70802147487b8d431aee347463e8d7a9a87017c0ac82451a5e1bb43f287211ab6074c0f080f11a8533ce0018c8d1906448c67a804705c2426266bc37500b528de68e8a37198505ce0018173193e1bc4660c0ff1b451bc66c482a30d361a541788d2b05c21bc2452c6410c720dd41c68cf28de31a3c5a94173914a05cc3788d6f108b1a3480f84a701fe36c2378c68d203e000c81380ed1a950b3e151824502b2017c34d868d0d2e1a3c11c81d51b16085c0558a3b108a28f425383991af602540c986f083ab000c346868f204e0b3c63c4173914a0fdc122815900be1a6c34686950d1e0bc40b98d651a3a0a8c17080b510ee2d3c5a38399094e02546bd86e909da1fd42778cc082e71a5434d82f1114a0fdc122868d0d1e011c2e584ed09de312405f81730546364c01881d51b9e378466b8d9504de26d26f0c3e5230d373e34782e1169e0e5c5a1841b00b5364e001868d0d1e320c1708b4f1b262d1a6cac68f1b29335e0c982a3008e056402f80950dd61fdc39581f90426335a0b9c68d07ee) (q (ReplayFast.packedGroup 6 0x201e3bf87de900b10c422348038cf61702400d0f9067d0e660228398880b0904202477980ba1de23ffc047213d1ff603191c48d8b012436247fb80ba45aa3fbc659206d1fd632c90468fdb162c73647e58d1e39e23f1c3df236d1f7602e91948faf1a2c894457586c615d2028c04500a10136022804c80a70114029404f808a013a02ac04500a9175634385d48ba31a1c2e845cf8d0e173a257c689095d12ae34484aa8a8b194c2a245478ca6151a088c05f022101d602e807483f701840fd411380be044a1a0c04906810cfe024833e80e30174038439f80c60e7a19ec04906790d160248344868701241a141d3808e074a1cec06307390e8603183a080e70174039407780ba01da3eac40f1ff50a2632b8288850f195c143428b8cae0a2a226c6550899112e32a844a8893195422442858cae0a120ffc06103fd19c6328867089631a2425844ad8d1212b2154c68b05510a9e34582a68ceb194433a44478caa111a0fec06103f9152632985488a83194c2a045438ca6150a175c65905d51f363f687e28e971fb43a547bd8fda1ef23d7c7fd0f5d1dee3fe877a8e0f1ff438346bf8fca1afa3dbc7e50f991e663f287988e371f9438d46f98fca1be23b4c7f523551d9e3b487668eaf1da43ab47458ed21d12386c7690e191ed63db87b48f4b1edc3d247938f6e1e4a3bfc7b70efd1c2e3db870a8f9f1f743ea47c98fba1f223bec7dd0ef91dde3ee87768f7f1f743df462d900e18b23e2c8070f9d1ec640387c48ebb1d743d8479d8eba1e723c4c75d0f111eb63eb87ac8f371f5c3cd47158fae1c5235ec7f70d791c663fb87188d27201434947df90061a4a3d7c7fb0d251dbe40086928d871ffc349462d8fbe18b2009c6c300251afe35f80128d7b1af400943a3815e01141d1439b82a60e6a3adc65722911d6633490788e6701a482a442d80d210b2398c65920611cae021902a875701ac1d5408d80ca0232044c0650111155632d8554875b01ac1d643b180d60ec2108c069042108260348208841701a410542b58d1e0ad233ec6590cf9115632e8454897b1a3425e44bf8d1a12fa260c68d098112ee34684ba810f0194043408580ca021233fc6590cfd1a0e32c86828d03196434042bb8d1e0aea15bc68f056d0ace34782b2823b019c08e411b80ce046a261c68d09851ca6001911c8e43030c817471d800632c237fc00319511bf60018ca48de3000c64f46ef8006326a376c003191d1bae0018c8c8dd3000c64345fb8006320a2e2c00318f1158e0018c7e894b000c65644058e5207ea1d1d16d00990e6e02f80c9024a04421ccc4f706c631ca0a4c6b90d61051e0a486af028d0bce2f8823485d7123481b42618e661caa0eac0990c0905ce276843d0981048617986a305d5047e3fa86fc822b0174055821f005a01c2087c003192502563a6811522de043c687907f023e34341f282f902e645bc86e8d0b19fe055408f8d0d0092341412580b5012a1bb43f2876f05c21a5434d82f104ba04840cc90c703b1048612e916f1a0a1a6c34b8d01046a08544b485ff03de15cc68b410f8242366c0908563021d048608780eb02420a8c087811522de075413042cf833208320eac1d502290986001868d19620b3c13041d5a2de075405e806500061a6c34686970d1e09741068199190e08d410a8a3b206a409a106c25d03ad07560018c9f0d361a6434686970d1e08e463c81d5042e407c51e8a3b07b228e20fcc01f0669048608a810f000645bc64780ff1b05043e08a916f21ba000c34d8697024232546de8d85021e372c2e681f90186083402d8033006a00c4880823519da32ec475420d9b96000c64a838d080907e60908dbd022a45bc86e81f9021f09748a284a51a4a054c05a916f234e047c6dd8049012a1bbc3eb87ad1b821d6c201810f1b8d048634a869b05e204548b7868f024234ac6c482e12361048608a86950d360bc4090902104190a860cc81c8841b045434a869b05e20484106916f0d2a1a6c17890fd01e217146db420d822a09748a28115023e097434a869b05e204840ac916f234e43743ad809b0806239c666820d006234bc37586ed0fee1f9437f872b0ede0e6c2ff916f023e08342ab857305420d4c02d42a187320cfc6e986151bb904868b782a1238604821ccc3e507ba374a107c0950dde1f5c3d684dc841b1a5434c851d0d1e01246c38dd91ba634a415184f51101047e200918a822b047c08a81739a12000c07f8c7e823f045468180471a1e018c6858245023e1a6c34a868f05e233fc0aa82e1016a05cc106907f1a3201a41f483990bf6426410985f7041e063484f4399a1c23462106cd0b1a06047c10683990745083605a8155008e018c04a86ed0fca1dbc1068d110bf61bc2106c4030c2a17f468b85570ae243bc6864173822a342c681824519fe02d4687806302aa011c68a90eb012a1ba43fa870f05c2000c63f81730bf61bc483f8d1900d208343068d168de3011c1fb86030bfa09642ab91a48bf7000c63f80c303c207a4680902f1a2d05ce68a8cff016a344427a8174822b04540b98d9b0ac7000c07f8c9482e704546de805f1a4a054c0b991470ac6366c69280b51ad6011c12180950dd61fdc3958dcb000632540fc80c3071a17ec02d8d85002a08322fdc2430006325434d8699032617340fd8213042e332441c91068ac7) (ReplayFast.packedGroup 6 0x204440b8b6985962112427c27d0ca21a2c8689063109d2286328868b109a21be13c906290db038c073814710d621b440d4869802a1974070485390a621a2436d0d1111521a607180e7028e21d441490d111221adc457486780d6019c430c43d0981216640c84751f51214e42e806b00ce051c00a80e1086e130407280e301ce032c4438fa908f222a413c86510d16019403488530cc6211416582cd050e1cec3a287470fe61a4c14b8671043a0a8c7638e511ea207ac65e421d80d6019403480671e3e3ce47528f311c560ee4054821d10ab009402791690fb9214e13c868b00ca01a4409886102160c6c18f886710de179c3ef86c30e16415c098828900de06b411d8842828f221c032806716d2228488181471f4a1a843519100828f2284328873f110e027c04e806500ce0b2416a82c502f6358c87c8147029a032c265885310d221b4433886b086211d42248793220a21c2429c651108a214c428885710aa10c423a84490f262164882c68b0bba1f7a422c66304fa0a1c42282949f4b3e94162817b05dd440e03280670d561ab4880c14d01c6053a7d2c06500d23e941638238a1fb21a423a886ca1f3019403390f189a205f40a64fa590ea2244331827d00ca01a403382cb114e3e94766829502be1d240a3873d01960a1c10b88409f5301a40338f3d1f520a8c7d948a78cc609f4165906e91432da48788887013a228435182c7058a0b544534b6980ca019c07680e7028d229e03490f310e6223c42482cb1f4a07dc45e48a1a1e21cfc443868b013a01ac0328067114e057c0bd80e301da0b540a786a109ae43cc44c88731142223c32a82cb1d9a3ec417183b916d1229e878873f00ca019c0a3814d0196039c35084cb21e6229c450885b21ef10c48ab90f58e861e4c22550f38cd21a02878c06500ce03a407781469d5704ac0928eaa9b7b36f436150ef9bd2111a876c06500ce431a875c66909221ad434050e98fe619c2871ceeb02563a9a870c125024e3a4286fc1291d75436e79a8ecd02523c2a868c06521b6434486ececd024e3d5286dc0671e6a43461658886a18f3c3c79e81291da1431601e8088a17b1a7434a90bb834e06a432650b78c9a06a482550ad9bf20b1c04350ab860210dc19a85b3065d33ce17e8cf2a15315941a150a580c60f9c3b450a383e63e62850c2af0235427e1f98426a13b066c104509b8bc23fea84ac431095942462ce85492017402c338508f8a4e151a846c65121171b1c7ff50898d961fba83fc2f907ca0d7469ccd2506790a661ef83591a720d0a148c2910c3e0a6283cc025076e01ca82ac4a7073941363da87dea08f01a412b80a2a06f13bc23d503580864582130c24104e609848b350318482064410a81faa05f0fb42ac833ea05b028404d81d9002e016a6ffc3f91bfd40ae82b8762a04f135c0418150a03f261c4c585a115b9261e2d4859d130d404e0c482f49ff714942a14e79893e134428d4e6d8b6e0baa704c25705b5381e32a876e8927124c6f24dff860a0d4219bc6570edd0cb61968019066d37e605f80889be700f41e58def85fe0cba6f5c2770e8a0a126f4c7930fbd3796263843908a937863c687bb0a82189c2234ddd886e11fc22a4dd98232053a6e9c76f0f9e17526e7c6470aaa010c180832e9b9310dc22a4dc78996046425e4dc58a6e00826e0c7930fe219ca6dec78f08910b6612b82d89b771fa43394db78fd6112430e86728a6b14dc29a80209b6311d42234da3887212ea6cdc1191b2b10f425e4d93857e1ac2321c64305c5363e0c080a29b17037422a4d898f9e1dba07ec0fd0295361e34986190ce536163fc8279224e0aa26c1c6c70cdd36063be87a29af709e41544d798336082a6bbc6c70ce504be0b4812e9ae7149c2ea4d6f886212c23b9c257055e0b72004c0470ee643ec85190ff0012074a6b5c06307d21da26b2c065017a028a6b1c4d720a60b1405180650299356e26484c09aab00f40434d4f807e07226a5c6e10ed9351e0f98d4385f20d7c69fc33f1a73045c0284d35818a0a32697c12b00e134ae32d81c89a5313440a84d25822e013a690c031010d347e275843d0975347625b811c9a2f026c04c86028a3f127428cc51f0d42146268ac071198205ba689c0372055344621e84c509ca12ea685c45b020d0c260148050860f0c24183864c9a130c0c1974d0187e60d4267fc431095533de82781c899e70dbc1a84ced87c21da2670c5510b8533668b4807299af093487f4cd18086070a666c4d30d61332615181590221331627b84129987010c1974cc18dc21c4265ec025024e0e8a65dc403189132c612f9034995b0d8c27b80550dae05ba654c37f084d32962698454993f00940264c9b803e072264ac4f702dd324e0cf81c8991f0fcc2124c8d8aae1702643c2fd065d320e00f833098ff1da437986d30eea014463ec0070679035e3eb80d698f31da485d4c75a09e070a639c12301c1312612f8604976b0a7c0884b85833e072a5bac6bb00a12da63b38692846f10040514233846e1ab41194b5f85fa0dbc1994a41a07a151a51cc07114721b8a51dc6bb00a928e635d804c946f02fc1e8808893630bf4199440580c208540c8840492d31a4c3b382e286070c0c180864c91cf056c3b448a5807608c41eb80889103097c16d48458e8e1cea41cc7df0f6a13e240ac0c50849))))) (q (q (q (ReplayFast.packedGroup 6 0x1d04142512d8c06161a813c2c7204d44ae2658119029538c60f48e30a253132c35851218d0a455a88ec5330b09367e36c877106b2367a88dc2430ffd1b1636281d2a0df05648375119a0da0b8a88bc18f222b09440e94b7588262dd43c25113a0860d42884c40106a1441e2bb87da9e9f079c7a7510587960eba25bc4b70da1440e83b81d6a02f0b0480b4d1f812e0bfc0208020874f13241d38d1ea20343b432650fd890e400c28b50ed87fa0c341d650e98f9e1e8a871c1d90036028a870c7e90f76150286ec68f057a1ac2822c6b72089436e2938540902f187430f8816a1a3134428e505d8bc211cc2cf8de09f531ab4355814d029600e40444def8aaa010c6f74fa58bd601bc403c76f0efa0f023eac8070fa93d462fb852b0b9d3d1e16385f1010608e27a2c313064600827a0c03d0119222e32b888a9e7f3e2c7c885cd1f353ce60e88f989e6f22dc2cc883c9e671ad41754f318b5220fa790c5331df30d2c2c24ef78d6a19fa775c6c320ae0a12774cfab042e3b4a771c6650a56403a763c21f1d8d3b2620686169d6b1494329900e9d4f006c0eb4e2ba09a13ea6eec48921e536de3c984469a87135c1ec4cbd9dee3ba40938e8e917f057c09648ab863610aa454c2870e8a1fcc33948a781962142451c06500d208e411985ef10891d063df8740914309dc143489d80ca019c26a80dd029d214e162806500ce214a43ac1b104ee21d4142489b899a377244acef3024e3a22445d03b0eb5221e3f4873d0eb521d63a287f310ad21c6331885f8ca2217a436c7eb10ad21ae293854290d3027403582dd0129217e36388578b5219c2429c4d103060532428c65108ea1f7c36187931b6d20a63448692904b0e5c2e748218b42150a255c3970955206e218844885ab01ac03384c705a917561cb85d4902f112414386858e8a1e5216ac43909810b3600a801b038508662d0883c828f02740a382190d0a0b5416e881721d6209c0328067059a3cd407190dc902f0a6c40b882685ab1a1410c8147110e027416a881b102e20a22b5c56b0c99206e460809f013a025c24890f30d421acc43384ed0316180c40d8829021622a240dc06b00d2019c7998f411e863d147908f4709e61734455481781da039c40d4685910e1a1410c8821102e124446048218d6a230240bc219102d20663b786cb0c2d205e460821b853643ca10cc147110e086c10c8829104220941648685102e2062420c76f0f7e1502412c6510d16210445f88250d261d5c15481f710952066035806702162062427c7cf0ba11a1634288749043019410d86ab0d5e01a411c48199152208440c843d08b6130a410c06b1a22131c41088ae909b0f946a14845802a204e00d81c8901b36242e84219828e221c10c88130cc609f440685a9052a203e43486708433086410d809d05ba203a421c68b0f5d21062ec85e5108d203e40788178d5e1a848af480f903603b4166c06500ce436a10cc21b028e221c04e82d50432204c42f86510d16019403382cd0f5e1d84171815f1036039c177d0dd1e690b3635786ab00ca01a417782391085086610d86af0d5619440a388870d160194034827d0cc60b3440b82950e921d443d782a5043208e440742cd813a0b540a38887012e01ac0328853059a34440c5881b01ce43740338f349037019403385c78b8e2112166c86d0599086e0a38829110e086c07480f5103603bc65e482584fa09e4426421b8436206e43388a89033019403482a31d9204a478445c7a1c23be40948eb4859b221c0a3881b10d6198c13e809d00ca0b5444582cb114e0a5487082a70ea21d2210dc21b1b92051c443809d059a0b5443a85c70d0b0b2c44845c78b8e042c03280671dd63a9c09588a71121171e331827d0ca21a2c40c881708620b2c14a87490ea21f843d782a50b8e2092166c21b1b92051c44382cd0d6e0624290851b09b220a408588410d0a228a422d0e31e411a1608586510d1610c423b84ad0f4a225420d889b0bc61f7a166c21b028e221c1668dc901da1a1445080ed1b9243b4410c47511451a164098821103211d434282c91f511a16331827d10e10b3610d8dc9028e221c166881321fa042c42042cd85be3724032806710a203c4715810b1082213c44e885708ee034c7428e1d108a3b8c01280a7009e0b34342484f8216198c6e4884f11453ca63a290e89083019403388411de1213e23a8dc1109d38ae41088191ac710c423a8fff10b31fa43c6844690a3214416488a110b232f6085806500ce3c7c752812b1dd122860338821113a215c08580d31dd12146331827d1142214441048a184fa214c331881908ea21c614a867310d31b3c3f948538cc609f4428c10b054e41743a9484f80ca019c218847508922106793812b1d59086e04e82dd043508763f88ffe8437219c454821b110e051c409810b043a032c450421d828e21a407280e301ce221c00a801b0502038421b821c85df177c438421b81c6039c0a3888710524344085889101ce038c443827d05de051c43480e501961944345801500360b0c14080e1086e0874831806700d23cc40328ea5002a006c420806f0436214479483250395204621583d8843b01ac04a809f003a019c7d4821d1c560d4c1b3835d1e7e15b479b42ef85de1a7c42942ef80d602540a3886901c6039c06588870d620bbc2eb88a1109e) (ReplayFast.packedGroup 6 0x6d44bb52678f621f9a6e2c55506523712932c1b512d5498e3a0828aa4c316944f847f789221fda877c65521dd387e70f8ffe917f1c2c45f525f8cd60d2c237458f8cc2163a92ec03b0119496e23a9232a4b306dc92bc277050946de26582c1236d45568aa8692a4ab494462a4a578bb6295a50fc5df0bba287a929cdeb0d25301e60385e90bce2962603ca750bd6301a52bc5df0bba295a8d4c06f2351494623a80d32405493e01d8086a47f09dc91f524d82d225a2925c1b5143149263e087c30e8a1e4c9218288a48f11d4901524587e21472901c8172405490e315844aa48302fc0435073a0e619ba91fc1ad050948f61f883aca47701b411e458f8b1e19c291cc7430e8a1e4c3498623089548de2f390e0a46b472422552338cae35da6f4cde9089948c618283f9075948be01b8390a45b1a1c29385db245740f42a14e1f84ee387a914c533244f19ac3264d938d1e364a578d157050e09dc578522580d60bfc0105061a0c212c2911c6510ca62b72910c2cb23c5487e0659156a43b11d48fec5e123f936c623a8db10ce921b643687d2a437032c1435219882216ac30b521784ee0a2290ac15f05c5484e32c86b30d6135ce2ed8d72a423169450b4db18fd21e346d8520f8cd611ba906c66b0b11482e334846ea4131a2c437c65710dd481e3c987c097c711d423b8be28c77191c31d846ea40b169c33752038ce6472e3f4873d0f1a472a900ce1f0ce947fe20d8516a3fb16748dc51fb8fd219d27f1c7af0d861fa482b8fe30ce147b62d8853323d947de0b48132a3eb14942c685e1108147ce6f4844aa3e31f6430b51ef8cd2123423751ed8cce15fa2c3d057051515d62c387e8832f065c2ba478b886235bc3c58446a3d700640e451e984ee3b8a8f2c5f7186118b63168ffea3c7190c7ff51e1a0ae0a1a8efc6510caa2b1a8eed0571141476e021823c9ba71a1c6e951d988e611d449851d78fd219ba8eac44d0d0a0a2a8e9c1690259473e0d08255042147361b985890b7534ce0cd81c89a6334c427884f71a65471e34385db238d472e22491c98c560a1a6c2c68b1b09471e2938dd2a38b178463351b98d8e19d28bac663152938067ff8a949a6334c427a8e00a2df11cc23a8ab6a2d71a1c572515f82d24132898c58d22612dd60598b749a8f0f946a34d1581523452656c0b319590e660598398a1c3163c8704f4f816a45d26cfc0b31b3d3ce60f98f4e8b37166c79c5159815e05ba14cc0b3053120862f088208e67192439950ad8192457a854c02d22b1426e2ed90da9cf305f473c508f87da42a2697c02b1a5d1fee01287fa9ea3132c8dc4d9b805645aa68cc5db211d343e2ec8f509a1b163484d4d05817e42b2681c4cb1b351f7605387dc9173017c34680631a1e39bc68680611a0a45bc68191e31a32190431c88b89bbb1acc6ee50eb853643aa434c68f10d146fe8d991bf0111470617f83aca37f005c00c820b01420eb28ddc5650d8946e608c84bea36f046425e91b58c96412a8d9c0990136082c00f83aca363100c8d7c259014538fe0f081e71c7d22e62b28589117146ae20784f8a3531dbc3be83bea34f122c8d2c1890a35468e0c190d0a343195c6c44821836a20828cfc0e30a3534e68ec8001001634e28cec68f05760acc83b82c1087a0472399c2b505760afc399519b8332076a8ccc00b0679465e2f08540a32b19242c24fd381621b1269fc3fd0c111b1669f86c49f8700fc0704fab9f863f4c2e68faaa32317642f185e1180d437e2f28a629d5b3ab486f8f26a297133422a4e7f8b3e464273dc59f0b2e169c63149d197e217dc5f947ed8b2a16a44e84197832e1fb22bac1971cf615d473f4197a296065a8c9d19117d616a44e751918b56169c5054bef8b1a167c2ce8bee97d32fac2ca8be891eb009447a4d21817634820e3c19b038d463621c84bca21319341818eb78a76008251cc2dd05b60af4825442d8ae24422114c1a1085908962a88043038e170c11282290cee142c35883cd084523d60538a3891d30fec75b48e1a31a23d447081b511d123d60d881b311e9463646188d7036e23122ffc66b0afd17f62fe80a10bfd462e87d833ca313179c2a050e18cc214948708670a30f14942c786710fd21eec3f086910a8144562b29114a307135c0a85175825645d28c0c6d300991c6e371871b0379446e0c7911aa2ff032c44d504da09a13fa287c4b90239142e285850f0d613ab609581251d5945e61e1901b1bca0cba8bac21f00e105060a086b0a2db344408e516b825602a4039516389aa37228afc02b025203628acc21f00e91b363668674a2ab1d1414551518ce241cc143514f86b23f128a6c3631f6d452e1ae835906be3fba8a4c1930ffd4436124910ca237078488d51479e52228289fc5d92075442e88586ec9fd3078c7bf4fe586a6170a7f1c61f050d18b63f4873d1141065e0cb836306ca3fa20cbcfe306ce3f920cac197032a18b289ec5270bb6150a791c5330aa93ade25c84ec8b0f1cf414545838b0e18ec2c14ea989a63722714ce291e4604a475b4e2982560494754439d85f20e7270fc7e91c3b1cf41424e13836a1d6a708ce111c3e383c0938e1c9c23384470981291c51384609581251c2144e60db85e90a9134fe00880051a7d44ae160912aa26f1b4c3b5833c9a97352c03951338bde1ac2898d09b225f)) (q (ReplayFast.packedGroup 6 0x1a2451286570d121f7c3d28431200a017c36190570ff21d1c091829f115a2cd413b8663052e0a148318195005e004a512c65718361b0c82b8a5525be2c423e6c2c10416005c32b86c30fd619c4831858b0196289470046c78e7e294c344865714ce2c9413b86c320ae0a140d889f08a631cfc61340138d1240543e6900502b614c40648012843b0b9c62d8a1f0e7e2acc561821d157e2adc5638ad115c610c41cb9324843b316c173873f1586287c5598acf23be1b1c10e908b1515087650f8acf23be370410e908b150908762189325100a0e5c3c9821d1525370650f908b150d1b1e62d82e70e7e287c5598acf23be1b1c7ff8a8895872acc5468ad9158637045654c5b85ce316a989d313088d4c96205844707764c4e3be8790a5a31a1c9664dc18cc6370262dc73f2626316c98f8a5b189e4b445fa531fa5764c7a991c7e926431e34402531f88ea31d49668b2b263311d49654c5b8e7e4c4c60d8c5a9b8337044024c5b98b6317a009c1110e06004a989cc2714a630dc9918c75259a2c92529ca530bd617745314a5397ee177c5295011a022425255eca1f25952896355930c943f287c55e8a24a62335bc560839715c94c360a5814f017a0222982cd6f18260e5c63852e5802e007c19752d78d121a1c61d51fb8b4e2f7a8b7c61d21dd380698787e50aa9361e23c91fa98eb1a1c96b4c5b97ce30fc23b92ca98b3361c3a282850c4a187c6bb4c1b983617742ef8a54983730042f58a6e94071894142459b85824c3c2f68555062e413c01042e98d121a1c60d42e7863a4c4417382c109ae4b6c39f859b087a13041d48329261a0ba46f9814c8b3717b426b931110220b9c160930f25b61cfc1948c750aaa0c5c2e0930d0cd60ba40a580cb260a10bc2cd92c325de4c9432a91f28b37135c2f682c105ce4c3c408832918ea0c5c2aa85c10cd64c14217858b26321cfc98f42e782320c7439f82e715ce2acc62d8ac885cf17b4988811906524c4c501855505824c7484182d31c020c7439f82e725864bbc61b8c59189e10c499390ee85cf17b4988811906524c4c501855505824c7484182d31c024b6c173831d0b36195c980916f08ea19cc3f4878d100a111c97286231aed45be8b785a90b2a27fa8b7d319086230fa2cdc73f0b36380633585850b020d3c301459b964a27c42cd8c3098b738043f4878d100a2b4a62cd2ef0cae2ccc62c916f23d2316a501c067062e0c742c5873f0b8219ac982842f14062acc56484470f261fc433a8ae69407046403383170cd64c14217831d0e7e4c8496192ef264a43bc98d8a03264f11cc5fa4a0384ee195c5018a7103623baa992c9ef04d62992990c067062e19ac982831d0e7e4c8498bd317184e4c8e23c8bdea64310bc42c931f93e209ac53350df8bb2437a98ed173038609fc159531b966611cc584531990b24c5e23a847717cd216642c8674a62b09dc3318292a627019c29a53118d724b6a987c6490a6e082a5c8cb91174d4c3616092f6a2df30f42188c2495672acc55b8ad908e62b1a559d30d22de11e4559530d956a11dc5614b9188f22e42985cb1b08ee2c1a408c06500d6025c04f88109fef019c97b4f6d9fde3db427a8ff6a6134bcc15953078356081c05153058cb64422981c0670036082a980c6630cc22cea97fc40f08222ac297ec6510f5d174629585f70ba12b3e3448687159d360e3318d82a5f7103c30b52f98b4e16a44be51b98ca246e255ec5eb15794bde15a82b700d24bca97ac06700d20ada979c27f00414bc60338065029d418e32b9062a5df1a243438c4a9b0f1fcc6c352ed8ff21e7c80252eb881e20e2974c65b0d1e09fc29b864ca583176496052e78b4e19d28e4d1c909594b962ec85e514d54b0e2ec92c294b74b942ee85df14b54b9653f85eb181d4b8e2d88682a577176495d52e18bca28ca942c0dd25094b7e13b89db25bb06c414252db8cb617b480b4d899b12343a96cc19f03854b5e3448c4ca5ab032c0af814a99c7032c67152d389421cc2968c47325954b3e0d89256a59b198c91952cb8d124a02964cbcd04da2a02963c169255604ca962d25112c14b0e2f28a7ea583179454052bfa52a052a884c68f004209fc88452bd843e0a2a95dc5e30bca2962905c43724154ae63318b3ca56f091c84c52b585fe0ec28f0d1e10c3218944544e1da01a1fa43148e1ca27306dc2ce85e5212244e4959c61f225d4ac601c80848aeb15d433a52af82d213ea956ca810bd231a2955c6570e121c3482b86930c4a0a1a905c48324154aa613b8b3ea51f06dc94752a7836e06d44ba52a58d0e1b0a105d04b056a095c10551e18ca24782951c6511aed4a8620584f8a53f3e4c0f38e5c936f168c4db4d838ca2360a94ed22d0366263294dc5a511bd4a6617f929780820cc294ac0cb1141478691986c30c3e4782949c0cb24c63462948c66b2211446e05a911aa51f195c929528d8cae30b493a8a66a51718fc2c2526b8bbe1eba86dc1b724d5402e2ed900b21b54a2686d8db79b6e1f02943d03d21b54a160bd815090a3034c428527b8e8a49ea80bc68f202d4a0e2399281886243ba6ddc2770fc236ea93fc1b3201949f682b927b8c3e0a121dfc129077d49e60378132a4ef11d45965275836e48b2939c0bd010949c631786330afd49be08e926d85b60ada935c1b113d135ce0fa8d72a4d3) (q (ReplayFast.packedGroup 6 0x2b223e7c6530f9d46d634392ec9dc74acc2a14eb78a723ada433c86718ba46d44338ee28b37176c343859a9dc7176c343865314e61b0c3de8ee2a38f169450251b590ce2b6a55bc5270bb62ada897c65323f9414e160811915793d468978d1890cf1cfc4334d8389023722433c22900263d44829886718ea360c5408dbb967a4a3c5724d8398ea11d432885271b7646d493a8d83152946d663a91b49b7729b42188dba90cf219c0d4c2c1260606a26ddc651145236ec51a51b58b4a26344d1928f12ed414e2ed92ac9ea308a40098c35159249849464ab78b4a49fa433c2290ca2219c63a921d156d3be616d825f04b6160a55bc65114ce30d4564926124e9219e114865100262adc23a886715024ab48da8ae490cf08a455b84750582046482581f50996194434385db0d86471c3c7839309823d4421784d91df108a6433801324d231aa0d4c11920961f9410582290582046482581a9003e132c681843d09d613049839053075949a6433926915054a0e5739259167d49a64338c7110ce486653f8dcf15ce166e0db859a94ff17a42ed8a7ea3e3167460351e98c9217fa8dac1b718b142de3cf90949b6b09dc6da4dbb8cc636ea845c0cb1f5135ce265811905820ea46b94867a1d6219a82dc0cb20c53bae0db8eeaa05704240a54fff8e8220827d4c4831b913bde2da82ea9dd749a45144e2b8caa38aa771c1b71a313826207904c90cf219c0098e01978a09b453c4def89064a4c6e44ce3891a1a0a433c653002612644338c7519c62a0451485270ede1efc410897699c7194c24c8c750d261d1467181b724ae2cf42cdc6530b35338e3298ae5253a16844c644998bb24ab206ec0dd09321152435c1b510d5219e16081190996338c4338d03087a13ac26083ad003237bc98680990112038c0a64ce38996046432c82c10cd2219c21e8d5b0752338c6b9c08125e5338e34790b70415301e34392868103036c040814e90d7495c3a0886a97e31a243438a6a90db21b41714ac384ee06dc53ed12f10d5295e34486871881294e8818582914f41748f8484f8ede149c427486da0560a1a42ec52b0cca17dc2b3c1d10acd1f3e0db8eea87770e5c1dd479189e20eea3c5c397100a1e2c3c881090f9e35cc82547d994ae301a3e6c6870caa166e81e8d1885cf10341dd410384ba440a009c10305ce004c96d86b50b35004e00982c10232132c6818e0121d60b9a1dec66110da343a10ec5a91321004e009810315a5004e1de831d0026040c39f8ac9077a16dc95d8c7502060b0432a885d0ff21e7c98882eb02121a7c10e467f87f60eba2cdca2904da2aba1dec10315b6040c39f8ac902062b4c1de847325824b2a1decab902070ef487581028a630a6c77b410385ce1cfc16087d90a62132c08c859b157a192c31f84c100d6294c34f87cd0cfe040c33e453198ea1f64453865705ce1cfc9648a7d1c124aec34987450a622cac5369257036227ea298c5330cae31d495d86930e8a2b0c5f88b1724ae06b429885549587195c5618bf1872e1f52561cbf925062f6253ed2c918ea195c39f8bf125761fe43e28ce31f524aec2188ac314fa09b45e44ac38cae1fe43e28ee304ee2b0a771c7f90f8a3b8c561cac3162d2fc696488a7063a1cfc2ec8c7517e23ea6536826d176d2fc632b8ab708624b2c2398b0b23d22fc277cc44925aa38aa704c2e70cce14cc16085ed09ae0ca418e855510220c5c010931d033222042c04e01957a192c2608dc187f64702671cbf9183a30c4561c3971a1d2af68258e0905691f6617392c90b6216dc45385d90d0e195c3d787d9158629444bb8abd14f92b0e34386570f5e1f6413689c717362f2455ec5f7243103f608180fc94a74c3c10e8a528b37135c2f6831d065220442cd48a785ce43ac56145318d3e0baa173c3bd15ce14c439f82c10026046417383bd23be132c68184d922d64aec56488a722d62b24457c4751c551f36160814d1f520194700453195b60ef617380131a0613642988c5f1b9e195c95d82c10232132c3ef877f1826103c27e815f029a10f403684c107260ef2298c013157a340c26c82e70a620b0408c86572576132c39f87cd08ea22bc3438e2b114f057c453814a915f11d4160811909964ae459e827719c622a23e6c65717f230d434386c320ae103c27e8b2502be4afa298c01302320b9c95d853118ba1a1c59a88af04ee198c96687cd08ee09fc7a28be6957b195c55e8dc105ce004c6818dcf0cb60b0434784cb0d721ac408c84d914b6304c20784fd02be3ea404b8e01813237be16d905a9b9f1a1c6384dc1957a317a62dc3fb07592af600982c10232132c1738abd158611d490180cb18374c34568c03d029d2b3e34387ae95872efc1368a72957b1cfc55bca6704da2eba529cdef1b9e1302009c01314a62b4a549c7ef0f92159a529c01314a62b9a0cac5330329294e009873f15b62b2423a873f05ce004c55e8ac8843b380413f8f44805f19ac77c401385ce0874009802f189d289610685fe915b0d2c1c846c784ee418a017d2ef0d8e22b463884710862195c52d87df0f4a0b0498281091826405495484d9005e2cfa456c6c714b64b2a017cee3005e31ba363c73f186d004e1738013187e4c7c39f8c1c80270b9c363801325764c620cac34b0bfd00be98785b3069619ac2c2846f045246d2009cc5d1836) (ReplayFast.packedGroup 6 0x155299dc1a104aa075a005c00b00221ffa662c3551989200e1c1880289f30fbc1f184f8a673011c14b4ee384ba077270ec2bd097a13041fd82ff03524bda0fcc1f90c363b8a0fcce1d0ce1072e02181f903954cde02181caa5671acc9594ce38cd2338a1d5c3fb07554cd626e811321921ea2999c49d1b754396021922489371acc24d867c8eab1d54256484f8ca6213a7e9c2431fa5277e2ec85e313bd34d669a83f308dd050e03380c521c905060a18140a3a301148e85331a0ee076a997c57719e54cb601380c9024a02bc08992d1009d4cae061828ca65301a412a80a2a64f0f9417c833ca64b03240a98112a63f13cc0ab9158a63b02fc1f883c7010e00641d55317a62e1d828c6c4c72319229e20885e1114d4c360aa930c8fab178c3ea40fd8996046416080fca6370b2c9874d8b89aa362a98bc751261d4c4606988a0a61f09e4153530d815e05b4985c6d7009d4c1e26384baa60b09f416582929e9f00ac7a74d9f87be367a959c6692609037626a80dca3471adc8d150a9815642a273cc6b31cf134be0548d2ea55b131495652238bde4aca8cec657244508961bf8224a2bb19448ae518784fe467288ac653230d41be0a9906ea0271adc80948018aca200488a47238e461b64026800503a54af611186c320ae4af26f4c6551bd14c16244867ca607034c8ab449f893e1a02976c041065d46962458518a297080c15b5059a0b2455a611c4952295190e321867097c712548d24bdd97c62f7423c8c22981f17642f18c0ea5bf01e411e52d580ce01ac2604ff78582027416d8ff6a5a3432436a52c9858a060c6944b2387e21092581cb0316454afe1d88094a56714dc0df8554a4ff49fc5e750339cbe3e0481981e31f29174e0fb85d2a55b13946ca52a992fa11e44c24a3f886e4a422e2ca3f0b894a76345868717152de6344868b16f14a4e2f585df17454a3e033806920953de635181509d8f3b1c7bc41cd812a0734374528d85962a52853d2890d6105ce0b984be947f429c51f82170dd933460ce8cd0a5131d340a64b5596aa2d5c23b8b6c96ab11d45aa510b84ae08420e6c1cd221507ee2e681faa37b46f404a4b03a61611e458146c98d920a12943ce5f03ce3e528efc65723bd4a0e09b813b020d4a061708f26a4ff2e341658b3e9613316c2604b0396062c1c23a8b08a4eb17ac4f1526988160f02932c02905314866013804ea307268c4da82cb138d414e8298e3d03ce3dc25aac47916a9292e5268475149535de32893011aed28de01e8a36a2730a7408350f987ea10927cece6b03ce3e72874c40b09fd414e0f681e11c8940e673081e71f31053e368814ea0234c5c8084d438106350a819ce5f11ea3b426c2c6571b092c8e98d8b2297232e445cc8bad08e62ef25c8cb9108ee11d45c9501197ea30dc2398c5e9b7705f428c4db585020c0a69cc0491a7135ce2689212989705e40514aef84f209dc5774ac384e2263253fc079029928a60f481f31c891f3e2f1885e8a3f06fc01041a985a6028a040c1a90102004c26884710d6e060c290885305820bc4169841687a744e457243a5a06646141d2903881031cfc6258499010229fc54086530d0e149c5338a29146a29b43318db48103312c0d484990f9e020463a8dba810302041e9859d08ee2ae45618b0a81030b0400990f902fa134420d851f09b21f3c1e98d7302122af4040830f25e535ce343865320222cac6b98ad287a716741e94d738b3a2b0a625c49920a62a0c6e7865318951f3e00984d10582046455e864b1ae601ac3e75053a1d212640d49053150144be141844aa1d3004c3598499035211c4619866918ea19f42c5905315ca06dc81f505388e2004c35986690cfa162c8c14d738232130269ec21f11e906a639f81a89a07026416d41a994fe06a463a912e94ff30cc009478b8d0e30d20d4c1a90f16004c6198a7f2431312e349874525051f3e32581191ae613023c5c0130582134434792130bae30cc3e78c750f1630d23e7c013091230cc16084d10d1e484c2eb86b30c7e19f42c58275189634f468187cf14d934f65698d0388624a22625c58b159229f40db92648f174a0462643d395922b0c59241a98ca6004c0d483d31866340c977878b189620143c787d90d851e2e0d483d31a06004c61982c10f15340e0d483d3186d30ce2728d0287a7004c26882c10d1e17cc90941a987a629fc82981a91a7a49a46194d3da0a606a453f8013186e34f420d8c4f086243a45fa4d3d80261adc0c184d11a79414e53f9053243330dc90c9269a596312a8c1c653180d0f4e0098ddd0d1e0b04268921324d20f4c0be80e7230549a6009926189a21acc244921d82fa14823c5cc4f0f16304a90cd219150543a62cf9288922716d433e441f8836244a20bc41f082e028a55bc4d508a9166e21b8866845343a480240138b36004c62a80130b3631a439f82290b36004c90e8ab70ca22b7c53c8c590362283290ec5df14f12ade23a8c2c90cf09dc90e92cc8b37219c62e8ab70b3629cc433c8670c96498426a926908e2362a930d261045249a423a8c34a4d349841149269150206dc70f8b3ca4d32b94930c73f156e08a4930847514ce176c343928f1649498655b822910ce09d43e7926114691f3e2ed86870f9d2ade5148a950452198c55b898ca4c3176c968521d88e2416c22a51fd88ea)))) (q (q (ReplayFast.packedGroup 6 0x261456a81b3144515a60d584711442273c32d86590cba15a40e28c851a36357401380af11e62acc1a9836f06fe013c6a48d510da61b7427b83df0ed61e2456c8ad5068648dc66248f38d4e1a74290837f275515a623880cb1442041c4e786a70d3a196414e93870ad2146c234865b0cba193c9d58d5d0086326c199464f8d3a1aa487e82f08ad311c40658a210cb2041c0d590db139e196c2b4864f15b22b5454686632121193e0918475273a1964327922d15c51f2e64084f706fe32822b4c6590ad223cc23a88f68ad3196414e80cb0d4e196c354865d02a24d9c813807f19fa009c6428c9b06690a460d584710196288486d89cf0cb21974559836b1a5a2a3456c86630cb62b5419c8107053a1aa434e8c4b06962b5c17881d10a4a0b242b487cb052134b62348d2c901f409c03f8347066906ae86d84710196288408389cf0d4e1aa432c80d301aa0a7416f880f02a24d9c98681ab2762409c03f8cfd85be196c354865d0d4a0cd4196801f06a6072467e8d44a763196c32e81c5190a346c6ae80af146e00f46a88b5f09ee35240bb87151b3d06ae23893670d521a9c0a88659020e0a7434e81ab05e133f63b98234835706b49c386330c6e1aa432c865d0d4a1dcc11a801305ba33f404c81ab007a4314010830f20214c369c38659053a1a9c34e85210a364c3405f84e9271713940d486d0901f4e2c51090db139e09dc06984710196041c9d88663101e0a54164930ca76319644b150918bc242428c7c6a70d3a463a9c5d0db1442273c32c80cb08e2041c14e86a90d3a4e2c178530d8d3a1aa432c82f1053935166428d1b261a35129c5c659271611d459f53ad8c520a129c5c0cb08e2041c0698659053a0b7c9c380d50d4e1a7459a851b08d243f49d58d371956376c057835d270b013c36b8176a1fb1a74353851b0a420d4c9c2938b196208fc87e825b1a6e32ac6ed8d7d1c1602bc0f391ba8faf06d43eb50dba1b6197459250db8cba2b2486d86590cba30da86dc27708e2032c5108659020e0a744e786a90d3a4eb2501d0db0cb61974501896aa75f196c32c85baa1b7196c32e90daa75b198c407829505920bc23e5c6cf0f954736057804ea1fb1aa434e82f10cb618cc317865921fa096c8e64a21939e28841c393aa925f196432e8ab301a647644a78477125d4eae32d86590b8529863b58796944303c46d94a03836a29823e1c1b3144115260da85e10a921f0c3a28a0320814ea6353862f0d3a18d4237836b0a2d4e9e08b932683f317a40fc53a58306146a9c7c6a70d3a4e3c05150fd8d4e1a74658825f21f94e8e02193909bef063c698c24303a524be5ed80d3125d34b62388d311bee34b2814d029264d37de27984f71bed4e861e58334a71b0e449c6939f87a235526a5c0ad264e0edc6a5539d8cb6196456e80d312a94e6e1b78caaa73317849cbc52510814e561b78db2980f176c60346438cc6190a69ac62f0c6a34d40515393806e26c29c8c65b0cba26c29c7c4e921f94e2e353869d200614829c3c6370d524a3c0a34beb8bce201a4e7c471270e2fac9c58477139e4e1c32d8659271e034c80f538f8cb6167446b4c4b930a034c46a49cf939e032c35386a925e2162c32d8659189628424e7c65b0b3a273a9c5cbeb0cb61964508865908e24e1c4c580d311ba20f42c5865b189639fc4ea4c4b81961a9c319862f0d5218d41a58c4b08dd2fae2d0865b0cb239fc23893870b16032c353865b0c6618bc35486590c6a16a456e8beb1166034c4aa938b08de4e24625c57f0b0a100c12e8ea7271a312c0a8538d817e02ec1c8538b86964e2632d865914214e1e32d86590cba4e1c2d085a918554e1e32d86590cba27a42ce89eea70b1a9c34e8421030e14829c1c27903ee0aa22b3c6650acd1ec63d8873aa7030a940fa8234a3af096c8814d5b8236356a0fcc1b703f137866f091d6a6ff081415c4c83802e320a9bec03901194dee0208dc8a6f306d40fc53778d121b0a9bac5ef0aa93dd60f381ed1ee9073634d8697046a07329b9c045016209046c653718d561ab40a6536fa69607b439a536d8d561abc11c536b807637e28ded1bd05fe02529b4c0e71b914d96020889a9d4b198c42b4c63880644ea294d36518c63a920dec21f0022001c38f8719037a17842948840a6cf1aa4353814aa6cb04ac7524ea38256049475153639f5e15747c651bb87da46ea9b0c0a700a11bce0aa80b70de54c1612c82109e3f19940e893049df73bec7c181e11f313bee0f781e91ee13bd632a87ae9ddb3bb47494ee79dce3a2a778ce991de2049c77f4eed9df6049c7764ee79dce049c77a4ea59d6604947524c6382523c7a508ca0718c6282c2c68a10a6bf282c4c581b712e94d760d881b315b9281e2d4859d0b2a281a96cc03525b1318e2d0859918c53306054812b1b3633040bb471b805a087c38d90a89d4f3a9c0514ec583ce3b129a5c02926954d6e0f98054a6b300a402747378e2a1cda9abc02500e1362e44d8451089e362a6a7c19f1a9d4d56162814ca6a742ec104535187f612e41d7534f8946047239ac73504e54d3612290b4a69707b40265349a166158a9a3c71502e94d1617c83e5067d4d0e012804ea6174c2c0ba534187e24702130c27d054d06460c8821504c1101674484051d1936d600f8db4a67f40842904c95816e325299ec5330b62) (ReplayFast.packedGroup 6 0x79c74e8e891c1e183c3908e969c973a640828e8e9c8702e412881e706b246ea71ec3c326811dce3b98e8e9c633a3c716c0f101ea383c1ae8e988ee71dcc7164d258c1e3a7a3b9c15302ae05547428e9b1d22118c2358cb9196a1dcc8eb8e8a90030a7c8b3477388d21dcc7468e9301e2383c07a8e9906ba019c4008e9f1a2e32c2400c801211e001c692480187da064c0f388009c5b03b47434e2981e23a3a2b5c56f0ad532f61b7842c8a5314a465e4e2783622b7a5c3cbc9170e0b2c59d4e2196722f141658b829c2b117422b864c94e71184233907694cf2a0c539847514cd371623a8aa708ea034c4914daf975a24a40698aac9b431a2c8314d979a5a3272677c0e519de36b26adc65b0541351600c835093fb49444fe4d4180860cd242ac0a710a934de01c80e09a5b00f432d865d1a5934d602080e09a5b0bfc9d04cef82f233ba683c17919e133f6653817918f507ae01e939083cb07947c18f9903c639820f2ccfd03d6079471e4cfd9ee207c47224cc7998e07cc0f48e14998f3b1470d4cc1945240e264dcf391c6238ea64bc1e503d63902644c4ed02e6028a56acad51c4e079c7834ad583e607a47104ac5964a2dc41658bae896719a4241867c87930f24259867e9567007c99b48bd81a6490c83148bb8bba46d245bc16920e922d621b922684333cc410c48958bce1774458488f881e13fa43fc5d9107f034c83146839d5a3bc224dc6890d1621fa10cc219107d05ce346809f00d6019c0b942198432027400e801500d2006c2c5888f2226123417586950d461ad424d88930cd21a0a447c8950b16199c341c4910e7e19f434186a10d46223c9784895a1d6199c04e806b00d2019c2c584910cfa1a843518861112749bc0a3489180ca01a434f86a30475223e032801500ce038407c814c910b17c480c483f9e6e08641a588930b5620f210cc83f043121a644a8ee490973abc78d81291de520fe0f9883e906f43ec99348118bda0c7440845318aba39ca15dc1291d6108662c582190a620aea399ce291dd914c604e8097002a016c16d8f3311810aee15d8219013a01a4033858b05b628e4448863f0a6222da15dc219013a006c2c581d7013a01a40338c9b1471086610c858b10d220dc45d82bb028e02740348067056e1ccc356884a8577086445e8687111e21cc04e80690036019c2c588b703be2acc45a888505760adc56b885b0c921ab442485550bbe06b492948b5916a0b2c2ae8e469567325c2ae8c889177086441b8ac51176224604e809f0c0e006c0ef889115652b1604f809d0c0647b245ac06900ce394c5628e2c9123157445a484ba1023c8a41bc8371122162c4258097002a0bac02d484b80ca01a434f86a3047209b4425489190d2224241bc869106e223a434cad5028d20de41e88730cb6162c16f8869110a0b2c41b4869813e025c04e8ea710d201a403382bb15ae0a74325863f25b23bea41bc2df013e025c04e8ea70b1620dc45b829d26c520de04b809f013a3a9c3018582843320dc10c4c9b8c7e4652399c58300d2019c15d8733251520de04f809d012e3a9c660858b193620da24dc09f00d6019c334849b0cfa1a840b94cc18cce20de41b88ba916b027404f8605013a006c0ef806b1c9601a46608e4f0ab222d2660ce430b9a393a64dc09f013a44b2625c12702dd2b8e2ab834495bb11441994ad980d2019c0a382b701ea1a8c33e4ad580d2019c56a4ad780d2019c15f82b695ab0af415b4219843222ca562c2a31cc920de2c68599106d2ace739855b1c9128862f68dc494071a1c2ee87ae939f11046ad498b8b4a4de2497c2bf0042081498448f385621932407c6870bb24a8a148ccab052237ea3e1c3fd18911cd68b487dc85db0d649d18dda85230d646ed41ab8cb619642e18db282f306ac4e780ed1b6628840d580ed01d6324401381791b4e02cc02786d30ed6273c4794179835605e40bd89cf01da36cc14882ed06fe24ba176c1ab02f2061407680eb1922009c238865b0cba4e1c69a82ed038a350450189810f862b12176c23f05be1aa434e821305da096c0588d67009e079c39a4179a70e06ac07680eb1922009c4e78db30522203c0bc898a9443196c32c8fe49317196c32c8fe51b66262c6d380b3009e1b4c3b588f39b66196c32c88f30b85262e2388d3506fe45ea407c1ab01da03ac6488027139e36cc148865b0cb2062c05280bd018a331c6d38363009e1b4c36a86d90ed61bdc3cd880f125e23ce9ca8d9d07be0d0c2ab85ba901f06ac07680eb19220d8c856847b1a0e13c408e8daf097211a46d093271b391f2e10182b28c9f255c0da88de8ad3198c7949256852306ac07580ed03123244238817d030e273c9c38db30c6e1aa49d58353272a4e3c9d4837f1b3a08fc2728da707be04740598d391a0e2af40ac82d71b2d06ae4e7847101961a9c32d869d0cb219745108107035613bc28d829d270e0b7c234864f275634dc19683b5231e330466d41aba1b606ac2b488f30cb2197455981ad08e2032c51081070c5e1aa434e86a50c6a0a74148836b08de0fd41788235047a02fc82342918196196486d81ab0ad223cc32e8ab30d4e196c35487cb0522203c0a847cba1b606ac3e5847515b51f2e2388659035619745598a21072215a456c898b03da1f2a479c65b0cb223cc23a8add131606cc51348f38cb6)) (q (ReplayFast.packedGroup 6 0x3a4c2348e9b08be3a6400280a5018a3a1c0ab84f302ea0b7c1708d031d21002e0048e8b048638a470781e700161b4c3b590cb1c62024c19c81d300220d02049ce29000a3bec063400b9c52383c0048e8b03ce00140528e3100a900260028099197232d40048e9308ca11b48814009800a029404c8e291c1e0024369934b1d5d00260028e290ed63a3c0768e2d018e4c9c3ed4005800a3a5c0048cb31d25001600580091d26040474582431c52383c0f3903907e600140ea82190146096474680930abe3a9a049c00500123a4c1f981d50432028c12f8254800b0024749855f01263a5474f80091d260fcc1b9800504aa411c74685cd02023a2c0c9800b048638a470781e7221a1c7c88891e703fe0a7c21383b50742128c0868e84800b024c74a8063000a00242af8e92800b002c0808e8b048638a470781e720720114002425584aa3a421b9ce9f00123a4c1b98e7284ab11a40ae8e9a81273a7c0048e9307e618347988e9c8017024c0048e931c52383c0808e8b2072117c2348e991d360f841f78e971d3e07548898367011628ec74887131d1e03b48c78e868013002c0808e8b04aa3a5c19c82431c52383c0f390390d8a0d7474c800908b603bc65e8e9a867315941ed40098012002e1f283eb1d2a0ce474d400984aa3a5c0808e8b048638a470781e72072002400583db8aba075474f433984aa3a5c1fa8e291c1e439c19c83531e360f0c212433984aa3a5c0808e8b048638a470781e7207246ec74f81d504b21574746910d0e4e432c3ba86d30682001c8a44255867204047458e291c1e079c72183db1d3e09547468069235d09560808e8b00c20f7c7148e0f06b2090c0f39039008a31fc81c87728203040412e8e9f1dda040412a825d1d3e18341bf8e9c84ab040412e8e9f1ce6040412a8e8d04ba3a7c2028e930aee37fc74a85cd23363a347148e0f1d1208cc0f686c0880b10143edce3d1d29101608082551d1a097474f85cd04b63a4405090391c52383c3ed87ff1d12101441982e11dca3a1a3edce291c1e07b43ff8e888d8308544b941019c52383c0808e9721ce3a543ed8e930d8207b475747db82023a5c1f980a3003a086474e857706e63402360c1011d2e1b0474d83f52652028c746821903aa20ea360c1011d2e38a470786c106be0d740ea8e991d3e1f6c0ab80ef1d0d1f6e12382f907ca018c81c8e291c1e011487f90fb068a091c81c8e291c1e01146b586d30aae1f6c9a58e888d830f9403181011d2e40e47148e0f0ffa3a740ea8e9f048e2b8c36091d10aae00a43ed8e8895c738a4707815d1d222b8c84747fda07238a4707821901460fdc74f8559048e1dcc3fe41018202185474e4101820215cc6924101996e3a4c30781d90202438a65bc577196e15dc20090e290773a7c2e6883a9e630dfc8484ee59c52383c1a9835d0856144474c4ec586b23b92725d3a700a138560148f309a8b016c8168d4487b73a4c7458243009240641ed860f1d3e0ff42018e951d36018c17c8e4b217e055c7438ec51c1e4c9c3ba86dd00a932f60ab8e8682033a7c1fe8e9508063a6c72582f900c6012480c83db033206847448e8d0482040485f4cb79c2a3ce251dc1e7207228ea659c2fd0c2a3a743078cbd1d3d22061ae8e9307e633ca419c02920720144369911f048e40c48dd8e8d26523a2a0eac8330186383c74e83f71d1e436c74581e7048640e40ea855711023a641c4867b0b861544744818f03a6432c369934a91033a7441980c31c1e0fdc74780ed21b63a2c0f382431d0e40e42fa8407196632dc87e80550db61ce486682df05c2220474841d590660fdc0ea50db813215cc302483387ee3a748da82431d3a44b474780ed1d0e40e41fb88331d320e2433d842b0b82140c2ab85711d363a4c86d8157001120ce74e8e8f225a408470780ed1d0e40e41fb90fd00aa1b6438a837f106543368668272906740e41fb842b106613bc051825f1d2205548c0512d87ee45ec74581e7225a383a8dace8b22f709742b990e2a1fb0d7487e8e92a20f0bf465e4ae3a23e096c8bd8e8d0b9a2b8c749910720623a228bdc3e91ffa1dac2ab857722f63a4a571c25b05f21dac88f83e90b9a40c47448ae30fb53a163688e84a32b0d7c81750a582ae42928c7c4f323030b840ba50db87d63a4c1b990daa227006c00a801d00d6086474a8e9d07ca3a4c2b883732225394e25c901a8017159472980098012002c1a2517b85f20d12725c3591c96383a70accb9196a068c0d28e151d32005c9978e9f01360d248bd805b1c1d45ee1b189d0a293079c029512d83c207a474487211d3907ee12681faa1fb15c46795019816602dc80c50db87d63a4c1f783e71d3e3a54182842ca19b179440c50ada1760842848c3c3084d423e3698054a07302d405890199d0e3b147074fe581624d2a79cc57703b11ffe0cc9034800b1ffc3b4800523013cde05991d09e670f0c1d64f31a19a0142080c1571d0e03ac0808e0e9e530dec2bb902d06a13c6e1ac835d1d2e140c74c4f0782aa09143b44efb81da3a3a725c3551c95040608080b903da00a402886d30ed6183c74f83fd264e3a52779c37100b53bc604d805a9ddb183c74b4ee581660142762c0ff1d1d04061ac83551c1e040474c4eb187da0d0a757d0811d113ab61b886309d4f01848a44e738c1a3a72729c1e903c2) (q (ReplayFast.packedGroup 6 0xb1c15f8aef11f2482448e4aef95de2b0a676c68b059625a2577c2bf19da2dfc5778da099db05a4955813300da08ca5a7c47120b63792555c4851bc92aa616382bf02352a8e4b18ae7171a30dc437c68b10dd29f650c8271179d273e165826089fb0b2c48743a7858e0afc82a82bf058e0e9c12782c309fa2a7416182bf058e093c1d384fd0d461abc7488b7109fa2474435c86b01a6189477d828690d7195c3d9c7df0f2622f227ec6a30d5e3a4427e88f90d162b0c5508aa7154619543b787bf0f662a7c7368ef705d62aa4555858b19d91ece77a87b30caa102c2398de909fe04ac40344fd9d2213f2327c91f08e6248a27ec6570d161fdc27e888b0ff21d1c495864f11be243c2d88f1f12b913f613c86570d1620fc34990630ece36f4224d091158a0b8a1d3c6a30fee0b0c15f82c7049e124443586af074e16c48168b8b09b211245618aae8893162c94e89cf089209c450644498892258448e864f04f229f2224d29d089213f462e8a05184e06d46f744fd8cae05a427e8cb50822275a4e7c9c7196a2f121d3c6a30d5e2e2c43583a7139e19a421e83511d1e11bc26c811b10c24a745a78aaf175e11244954b4fa53a2d3c55c88f915922b6c23981691c552d3e1c98657253a2d3c8488ac512d12d3e32b929d089225846c4895c8893195c06987df20c61e4c315827908922d742398b7e90df034c437486b8d460bac77b886b04e2285c74a8a1290d72abc175858b1cda2bfc94e89c7178a21ac0da888b169d42fe2ec8bf6a15b301449c925117f1428e2ce8a0ca123309c0b48940a11f034c4a8506da0b209ea436c91d16e249445c6424f8586093c2ec8bcc849f0afc163824f0d5e40b427285d910d9417e1b78554a0bb1764572505582364ab25c5c4e5205921b65728c5d12c22e2c59e8c3504ee05a406982cb10d9093e12785e10bb231a2127c6af058e0afc18c83251102316c816424b849e092c7c55041a01a157a81ccd55046540b608d8d94a057039c3ac5019985a49544ab50178c7e18dc322864b2159403606f80209897054c6254be3899a2f8a718c4cf1c613ffe0a9932c916b197445a49cf8752273a7bac1f31ee9073634781cc9ff701849b94ff781624d6a7bdc2c525bd020629e80809ef3079c851439d87ca0e7238cc6b70e31390e35b8e428b8b430c2e24f77814e4d0a79cc02526c13cc609293249d9700747654da3898e368a41dc13f107504d609a811c880318e432085fd0b0a10043468e6f2276025278dc0bf273d28fe32e8a3e844b066c1124a7d8bb629f262cc65718b11f362f387cc9df7195491c41a18342461a776c66122293b9634d92889a8f02c46a34ecb802a3fda20fc4cf083d3abe0e281c903364db2753c0bd1aa9323e1b58c8e9d3f10dc39f930702393a7601f9070989702a46254e9b842e4d5a74cc03d05fe0f2c1984e9787e2424212cc2591af13a562db8a0d0d0e162c329939883bb096c0ee4e9385fa433a2a0c6510ede1ebc3df87e90ce2186c2a04de188ea37820a4c68d09960522748c4831d1f4da43ac4e8d802617c480b4e8b8cce47b488e82cf1e453a262f192fa9d0f14cc88e91c30afd3a16268905e9cf7032c8154e73869619ac21b846e9c8713449d24e31893a47fa5f1c49517c538b623b88049c5317c46c94e0f8bca1b0a704c65b22652f8e8cf889a8e3313345f146bd8b6a4b4a226c0d3089909ee069812c837b313c0858962837731bc2fb8c70819b0fdc215402d83c2063c023821f005a017438f81bd0dc21c6435e8115215206ec13d85e3019a418a6decbaf01a624aa6b5c5e11249205603091248a23144440a4add80822b726a1c89b08fe13946888e3d0a33038c28c485d8b322172686d2631ff5173e9318d0c84530e5c11485ce9a4b178c7044ced8a4a462265ec6551b790a4e836829284371ad410d4cb98cc632de3289152992f06d48204c7f992e31fa65ac1b517d1325e64b8cb384e225da64bd0eb148d31fe2778a6697df1e3432b912f0fc12fa632b876f0d261efc3a293ad0a852b8e18d8b4294c3124487948a78fee0a72397c59f0b3a2fd21c4c3890845182603682171d8d10d600f92e514420cca219c6b721b90a8e1f584f3067a298423d4191816a0b841518190880b0f9c82a4039829a00e40a541f7812e062a0dcc1f7080906be36186210a8105ae3048c49056505962398657082217842cf905d114e40fc877904d0f6613e40d781b9086610d40b5816504d21cba51dc5e70bba31a2440c11b10c1213e01c9240907702f4043c039010d040673d810090671a2c95147ff8bb6213a0f8c1f11f463e240f18e8283e3325c72781f11eed1ff6310900c8fb70b1c0a5477393f606d47ff82848e47198c59546c58bc2262a360c4cd0a4107fe0ff8ec1042a3b2a2e8c5f1084d0cee631833a8abf12146e444e18bd646a2202c5d90ba10f6e81d92ce878f07b41b443a1a38e31521b9c5f11a850d061f0815d0ed1097e12f80a286730f2c95a4255858a0bc20ffc21f042e3dea0eac6a11ef1074e1e38df9003248f2086c0b719d904065f78be8812700f4912401187964312005c09903ad002627a84e0800b002c749845f1d32002474582431c52383c0f38005014a024c1b183671d2e3a7400888810e2a155c391409380163a4c7148e0f00123a2c51d8713002232cc74b40118016) (ReplayFast.packedGroup 6 0x418c39d87430f3e449c3858d7b025a057c28d84d9095e172459e42a7822211c412782c7057e0b0c35786a315862bd4595890f152a042c2569157054e1d0c45f851a895b032c44d87ac854f136454a8279121e2cac08591570e761e7c89384ad054e10c47478ac4958709ec12782c7169e2b0c13e827111be27ec085931b0ea6415c14393030196226c4f84a9f84fa1cf43a8828704c2032c085889b153d2d3e13d8aef857e424a571c5d91de9265e1388996955b2f7c4998ab90a2e2f82554c06504652a8e13888dc953f30740698ad29383250423b8932937307d411949b78c224542495c59d2325168e2f085e316c509ee16182bf04f622bc4db86a30d5e0b1c127811108e23a3c44d80cb0b462d4c5e782870e861c2c39d879f12562edc83a810b02be146c26c84ad0c3a45424dbc27704f22ba22d1c8af057e0b0c4db85a304ee2ba22d1c2c30d461abc15f824f022211c413d8e8f042626dc5a8889b019622bc5bc9063153e2d2c2d185e715c62d024dbc2c3022211c413d86a30d5e3a3c5e7827b1136032c16182bf049e22bc13c8b7920c62a7c4db831b138216942f389b89383178c5d049b7936e16942d68b94936f26dc4e04a9f8432162c13d889b24460c64806491f8bc6418a457c2c3155d229e2d887a59752325c4dd427b85862ebc08888af08e21abc351851b114e0b0c15f82c7049e04444578bb708e21abc351851b02be084c13d891f0f4a2d445568daf20ea1c2482b93028f4b11dc5a08a9f0a2f042c069906c84f722bc3518e31057e051c08884710586093c5db86a30d5e145c16382bf058609ec1bf83a7a4463d1213dc6890caa1abc351851b02be46443ef870b0f4a2d4c495810b04f635bc1d38ae4923f24a423b891e915f093c15f84d9058e0b0c4574aa1821610c43aa48af95fe24ac5a98aaf176e2ebc6de8431021612b48ee87a08eab1d54130422f95d24c4454b411189161abc35181110a420afc12782c7058608bc453c0ed1bb921be54e891d01a62dc23d6ca95121e034c5924705808615445af422f8d460b5c24586af0a42057c28b84d9216208bc5a98af5153a2e3448e827723c6198c45480cb0f5908be0af848b045e1c1416591e3037a3d0a382c15f09162cac54a890f02163d0c79e870501f21eb6069889b158908be245822f01f2226c39bcbb7155e2ebc6de8448845f3cf47d984fd02162eda088c48b057e093c16390b1022213bc16182d71e863cf411780ed250108be12282c30d46084c11788a70e6e03c4717473785860a7410980b126de079c7958f2f210209748cd81990aee47b402181c8845f091411780ed1e4d08be0aa839a82230afc16182d709161abc35181110a3613bc12782c7045e4c74115873701da03ac7e0824502b2397c02280b11f9a017c25383e7041d1cde7ef8fdb1f5a056c25383e709ba1eb47fd80eb1cd108be351848b0d5e044428d822f01da3eca117c6a309161abc088851b0212093c16382bf058608bc39b80e31f9a431c25384fd122d1cde245822f049e406c7e0422f8d46122c3578111032303b428d4111891604440c88ed1091621bc2838191058e1a8c457822e873702d4139873702e908be69b810683230444283848b058e064478d8eba832313bc245850702222a841cd82bf0586039c16b80051e2608ac1178f091e0207b40c8439b858e0afc16182d715520494551871121920e6c27e8f1b1da92aa675d82c71e352a8e0a9812522b12a86554848b0a0e044455080c9057e0b0c38890c91546049407882d71c3239a41158cc91ca92aa6277848b0a0e2a845518153024a02d40b74aa381e238e2457cd21083e41ea088c50710de122c27782c7057e0b0c10988af0222049c0a98d1500560094550c0e701e23892088c06d0a0e042424582d71ec2056407386831dfe032401580f11c72029c03886df023e044427ec4fd125522be16382131eba049c0a98d15004600ac0708f0e90df122c16382bf0d5e1aa434d86a3042610dc44d8be30236141c78d936901ca11ac0a38db5201a3a7483b8f3d1eba3b44093903290a3029c64f4833876e0f743bc4705825a1c2438290570f3e4722224d12110350e9e1cb8aa0849f0afc12782c720a9093e16182bf058e093c1d3844910a221bc32f88af15b620cc5bf48af858622bc5548aae915f1abc16182bf058e10f412783a710a221bc4578aa31553112416182bf058e19ac357843d049e0e9c32f885110de22bc5c3883315ea09dc43386230abe032c44080df22a24894776858b24463882419c68b04f22d3c4194aa3a51a2a72457c65105ae2a8c47c88af155d2a8e5548b5315462bfa554c65105ae22bc48e890f15471a2c43348af82d249346cc8d2301f2157a437c96318be2b9c5e78b8d167e05a432b8cec90db032c2af485185860afc163824f074e112432f866b10a221bc56d48519546477c428868b10da2a72428c8af12562abc4288bae915f22bc47c925b128122be0b48d7712d211d45624449874e0b0c15f82c7049e10f43578aa9097a13645778aa323be112456d88f9155e2a7456481690d1622ba224c44910df25445bf886f184d1126436868b1b121ebc3b0885108922eba6d0c1ef0ce1362648e89410d1611d48b7925a95df0b0c15f824f0d5e2aa4430843d0d521a6c2af80df0196489485d819f15de2abc9048b5295df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e434581bd0222093c8ab873b0f3e449c24d83b90a7e454430e87230216418c6bd84b10b92317229fc5a702610ee68ab87450fe60ee224dc111058e254413081bd054e455c3a287f302620ee623c92e68263098415382790d1606f412782c7093604c45b483b90a7e23f418f831b20c623fc2f389068a7f455c3a1870b04f21a2c45b906317c20c7c2f08c44877309840de82a70262455c3a1870b0936093c29f88b7077114fe0de8261093604c41639247054e2da448043b9a48e3072098c49b04c20a9c13c868b037a0b0c29f9063248e0ee409884af8bc22ea21dcc5e1172904c613081bd054e093c16182790d16418c18d854122ae1d0c385873b0f3e09e43459063058e0b0c33188a90bc224945d98ba1021641d409884f3077212ba2a0cafd0bce2be229fc2c30936098415382790d1606f4831853f063e0c942f18b8e8a7f491c5d7449b84c20a9c0de8111049e0b0c24d853f17262ec418f90f7174d14fe0888261054e06f4127853f0a82042c5b48b268a8309840de82a702220b1c5b489048a7f044416385410a7e25422a0c261037a0a9c8ab873b224e273c088824f164d14fe13081bd054e455c39d82790e861c2c3cf849b0d160444831813117ce0c7c29f83b91ade309a29fc26102220b1c18f831d2159126e0888c550bc2098415381bd24110a9e24d8261057e0444153824f16e61a240de853f16ae169c2a08b7b0b46178c1928b608b4719447f145418bc2150229fc31b063e168c5bd859d0a81126e13082bf02220a9c1278b730d120b1c48c81bd16da480c5aa849b0bc2178c5bd831d16c1126e32887b2854f093c15f8261037a0a9c29f849b08ea2dac3448aed0cc609dc4db906289370b1c15f92030936245229fc2a7057e09840de82c3248e2d12153c24f057e09840de82c30d5e0a9c5a386890a7e18b4574453f886e11e45a0831b063e2d0c5a585e710ce2ba2153c2bf058e247413081bd054e126e8f0861102d2478433a87f10f6a184a153c26108f2126c23882bf08f205a413081bd0ca20a9c83387610ec61cf43f588a1050e0a2c312861f249a19c429f8aeb063e2bc224dc24f057e01a40328219093621ec119831b063e06b443e88830bce2fa2153c4370d5e372412782bf04c206f416182a7026601b43d6866b16f22d7418f87651c42219c8708af28f5b0afc354869b1b6a3a7480690bb04651d9615f87ac854f1c2495590570fd62284143828b15d6187c18f86710a7e2bc2130c2bf153a0a9c088824f0eca2b2c08582c3154e20cc13087490fd22a3413e915d130909863a88261151920ce1658a8c8ecb093c56982c3037a0a9c3b28169115d1d9683a870b0eca2abc94682e2854f0b1c47c41bd854e06f454a42a98d5e21b2153c0cb0d5e157c15382c7058636f2153c2a701961944088824f0d5e0aa46c1883301a6210c42c89170d92042c60b898b13c9245e41980cb037a0aa43578d8301a6210c437c5e1163921663458c1f10b2279a421c83301a6044435780cb0552360c0de8b1b0d5a0aa4153868b049e1abc0658d8310de222c0d688bf1066194442187e901a61b240858c190cc236844f248bf8b663c8a437c83301a6032c15486af1b06178c138831d13b121662d28c9690670b1c0de890e900f4a6c4ab42a9849e0b1c40382a901a624cc4a488330b5a237a419d3230ce90aa635780cb0abe0b1c4a0824f0d5e032c2af8c1d100e0a9c4198169049e0b1c35780cb0abe042c15485a715590aa613c867524021fa40d687070ea204bc154806d137120ce08882c7211e044435780cb0abe309a403c66d02221abc065855f20211d5605688328d9f4c5c17146c98d16222c3498d85035a1c340fa823300da04ba309c61309fd19ce208915e8c8717648dc42a781961abc2af82bf153a0afc16382a7049e190c0698917086223242d488588c870afc16386af058609ec15f8642854f1abc16182bf058e09ec08880cb08e23724153864384e226a2153c4751232034c54d41bd8d5e032c2af81bd057e0b1c437427b8196244454b80d30abe2d120dec2c3058e04440de827b1b8a093c33186730fd21e3415380d3100a2a92153c2c705862014490427b849e0b0c16381bd0d16032c357827b0abe1cda13dc6af058619b4088865108e237245c8827b0fd23a944dd427b8f5e178c2f08b9d063a2ea20dec27d0cc60b2c0de86510d161ebc14a86cf0fe6184433841bd859609f4331812d8e920a52088c24f058e0afc1618213022209ec153812d169e06f435186af08e22de4065889b23be22fc5508663059609f416b86ad153e25244e0894108620354858875520de201c290815f0c860b8c36489690b161d840d68bef0a7e148c2aa8956900f13bc203841b1272178c4b48d15100d1d563aa8f3509b2064254fc0cb11362a84165827d153e034c3a487e922ba27c2550c2cb08e21abc35188f915a62b240858aa104c213643a8851b0ec2485245fc0cb11362b9c61b80d312c506f6096827b169e0b2c13e82a7049e0b1c45f8ae7050e1cec89381bd04c122fe096827b169e093c15f8b79058e19445b488bf059623e4569810b04c21d5c3088692917f198c16586710fd21d4413088f902162b4a3d6c31f0636168a274c4e90a3512b621890f4825b0afc163824f02222bd435186af08e21a2c595890f152a12b4085827922ae) (ReplayFast.packedGroup 6 0x139c25f404d804e02bc02642a180860a8213dc061048243fa130cc7f14bd093e4cc89a108ea2652117c6ab0d3e48720b2c63f0c921602098c5e30ff104b62c985448223168465a40cf858e0afc357813102ca12c411780cf025a246c4ad8279022224fc2af80cb22ae1cec3a3890d0cca0b2c14a4111819e0afc1638131025a246c345816512b612c4130811112aa23742c98cb48223033c15f82c7026204b448d868b0222093c2588657129e09843ef877f128e10c413d89372596257c149d015072e1e4213dc0cf02620b1c088812d129e093c1308947063a47649654261819e0b1c098849b025b0444098824f019e08bc25882bf025a2df435782610b3e032c2574261987a042c06993030e861c2c29f412d825a0afc0678131171904b60b280cf045e05a4098824f096209e40968c4713f22ca433281d105960a4a096c22f021605a409880cf0b922cfa067c22f09620afc35786a31d22033c130812d04f60a9c5b8429385260b8a153c6a305860afc258822f0d5e3a440678261025a09ec0b4810b158a1b3a13dc1690a2e034c21890f501a62284138898e825b0984344822f058e1a8c35781651d2212c43fb858b025a09ec15388c711fa39b41dc427b84f62342153c2770d1210c413888cd11b239b4332861311ad04b6351822f058e1abc15f81651d2212c422488c911a22364463827905960a9c332812c889309c411742a7819e11cc990826084f724b41758e6d0b16325c49e4261845e093c16382a7019e1a8c35782bf02ca3a44117824f04c22dac60c89e502d2112458c4261819e08bc0b4824f057e12c430893030e7a1d842a082e2819f093c08882c70d461abc15f81651d2208bc25880cf18722dcc4f98943182a4c0c39d87471e3e2c9a067c6a30d5e3a445bf868904c224ec4a58431019e24148ab88d50e761d1c78f40cf903e207413c865701aa033c482866511aa3c7c3a4873d0ea21f8492b82a50a5e14b429586bf0e5a40c2130c10b04c2308458d931b0ea6279c3a58f1e845f12c40988111049e0b1c15f82c30d5e1a8c1178b491762248c5de8e91174e098698180d3095908be117824f05862eda117c2c3026209840b28bc70d1212c432b822f23ea2f0a117c2c3026205941178261175a2f1c34484b10cae0c7c5cc8597082209ec40c85f7179509ee2f183251749098611782c30d461abc391422f88621a2408882c3058e12c40b282bf0d4608bc238847304f619a433e858b0ce618b43278e6d04c119ce5a68b411cda2ba45a582770cca184a316c10b0a2e4c0c27990b70e7509ee09882c3179d08be16182c7049e0afc357822f08861cda117c91104f608bc342881a89630b0c2588aae8c27178475a44b1857e044412784b104e225e44c2898312f605a408585c889630b1c25844498596446478f42a98ca6301a0b2c13108922b9c161813108922f3c0988449057e2e34098824f0892313c0b2824f022204c422482a90b3e416445b459f987a042c59988a120ca273a29fd1d318bd0aa6098844902ca034c1548c36895f157c612444982ca19ac08882c30d5e1a8c29f86890c26167c22484710cfa162c2d884af0c5a032c0698fa90ce6307c64b89e68ce71abc161811102ca14fc309859f0d46112423884af0c5a032c7d480d30cd619f42d8810b0cae1b242f08c2c8c5b042c31644af8cd611c433e85b10b16042c13c86890ce6455c39d87430f3e1c2c83a84af137e325c5dc44af88e243cc34484f320c642549b484ae8ce7032c0698fa90f4911262cf861302ca14fc34482c30d5e1a8c33984490196034c7d487f70b16229a224c4490e473a445d746738a7e05942cf810b0c260444339862d8c5a41648e9462d8d461fdc08586890b62195c8ab873b20ae449c4e7862d165919ce29f81650b3e042c30981110d5e1a8c06580d31f5219cc3fb8b1b0b62279c16587d7183d19ce35780cb1f52184c0b280d30a7e167c085865702d219cc2d886c90b9221ba339c6a30fed167e30981650a7e044416382bf05861abc35186ad04261d7c2cf86730d121fdc2c585b10e4519ce34487f71dee162c2d886570ec619cc13885e1135d1d8e4d38c9716b1167e13d8b490d123bdc5a0841110ee21e432b87631696167c2f08c970fbe413440c87b502c6059c3b2c24709f242623b1c5b1267a12cc0d691d516891d7e309853f0d1219ac15f82c30d4611c433e858b0b622bbc5a58c9713491c8e4d68c9716f5184e15f82c30c262a5c138897a8c2714fc0b281110586184c557462d8bc21b0a309c271021626140b489790b930b2c3af89ce8a7f093c15f82c30d4614fc5a38aa5137a1a2c3fb858b0b62325c5d9453f8d460594088824f057e14fc3fb85b10b9209c44f945c98b9209c44fa45c98cae17842e4861184e226aa2e4c68b249a150616589968a7f1a8c54c8acb0d161fdc54585b105962b342f0865324990596161824f058e059449082a784e2234a0b2c6a305860b1c0888131054e059413888d482cb1a8c16182c702620a9c0b284b184e223120b2c165058e04c435182c315460a9a24dc5d912bd059635186af05860afc1638131054e1a2477b87f70b6209c4464827902c90ee664b890682cb2334405880911ae17840b2906321162342153c68911e224a43fb858b0b6209864658d6b196a24920dec66322a104c60988261054e)) (q (ReplayFast.packedGroup 6 0x28c42ed8a328bd3177c2f48b368a7738842d2853b14960b2c4d143a18a760e84496816908ea292c9108876949726d42d28b8294931a1c59e49a78cd63c82499c27720c6235c06989e891f3197410c858b086e0d2c1908103252121de4d185a516711fb634392111245087610e87ec8b37269c11a427d84ee20fa10ec58b043a2a8413e832b2446086443b421d84fa1cfc47c821d0b4e09f42668ab904fa169c4378ac30b3523e62d3886f04fa23e4192865117ce24cc528891517b108762d3821c8bd717ac52485dd149d17ae2ef85eb17a92706335843726ca0c6439d488385ba239a3a4c35b1cc915064b78a0911ae27743438fa484fb2a84299827d0b164be42d3886f26ea06b432885a91322274c89f925684fb47ec2d38ab9155a11c455085410b4e2b0c4e0886f0ca2162c3d786c30e92415c13e8b0b04ee495c83181ad01963c8c117c6ad02fa08bc51b8d2884fb19b45818b91002609f444149c1957221bc32887df0f2622f44994447888e229a2a0caad08ee2b0c550858b0a82087452592f9247e2702525c47710de194481d49c19e46175c34f86ab0bda0b1423b886f08e2194434986c30e8a1d5c3c792350196306c0848ac51382292a562ce85146e4b224e0c66d17ba004c9c188828a832ab4550858b25f211dc32889c1035a1504561c5d90bca293a2a0c86f0a821a4c6f588fc938311dc43786511e46175c361878f117a2702556caad0b4e2ae40d68e1f04392ab6550858b1e46175c2d3886f114d2a9e0698004954b268c311ce1f1319111e311844695470e5c2704aa18cda0d4254fc68b0d0e28f254ec2c71c112a6e2f190be931316a44c44a998b52231254bc59514bd26a62d489a89527134435b9050951717bc8224a7f8bb2179453d4a5f8bb2178c60649ff8d0e31b24dbc43b136d26e62ca89ea8a3b27fc1be8f230d561a7c29089b90a3927fe79186ab0d3e148428d836b1d0d26262ca8988928716a42ca894313fd27163438a16935316544d489fe937f026405084288fdb169c3f649bda4ea25da4dcc4591d0d26de8068c22935f171404a49ab84323d12005c371001644724d4c98911b249444f549a7a49e08e24d2c2190b1615541958534932f192466885549317026c0c5497b81a632f24b4c497124a37924add21f1705254685d823492971314358494388ea27aa490c68b1241250616292848d8346341fd8880892b12540c486c09103131c440493f807a054249ec4811ce524ee32e864d0d321152496c9f10b4a30b2495c0cf047514ee4e385a517890c9e1938455062a4032193c327087514e629d86470a72403422a4187846a061c11c4929a6ca0cc2492c3112019248e3438c6892431a1c5c0491f8b521764504491d8b52235a48cc5a913d1245e21f929090f721ec5e84915881e3e92488c4d30abd243616389018106135c0a648f997da2ae42f0898b13ad239e35b818304a91cbe5fa886f17da2c2c39785e119711cbe3978bec91a708e40cf8186919b194c4204307860e15b243ec6d126a91d06163887c825b1d0409647d18fa21f1a464c6c320ae230e92b88b7835a202a457c5a1192d22a643791b8914f43bc30e92a2910f1f8430d861d1b6e4622441cb5516b521f62f88083047509f613e82cb0cc60a5243dc40f17b521e623a91b890ef0c64010486f8d0e2fca434c2c1225121662e0855490970b046ec4847a36e371c10286108e9748142d390890e95209635b82c5221d05de2ee882482e30784645408f82ee023c0b8484384ee247a419cc9b0256331a40fc3df0679207632d85ef0a090a9610a82a4837b09dc0de480b858e020c2f8823c90130b1c2f78d728fc3179c6f047d782ae05ba3d6c52515251e962ec85f70c2d05fe0bf8a7e8f23010456847638ca647d23b0c64d05624d4a3afc1bb1fc1040e324863f0c8a192c2c2810323d11d4e12b9016850f3bec14386250c5647ca3a5c5e31d911cee9748020889f19742278e9c8e6f14dc0cc85548e470edc3ee46cf8066016a35fc6bf10d11b263648129024e3bf2364c005024a3ae235fc84b02560494750457d86a236ca1bdced302563d7a1a8c92b1cfe464c2d089d4859f3dbc27b8ff283bf436404a410586f6002c01b837105fa077c02d809b01f60414167835083bf0dc42be8371006e4e4417e837b00160d442368465013e028407281df086a41dc34c855e8d0b085475f457d806e0dec0058ef105fa00d42be857b272210dc3429077004248940348065043208cc0ff8fab108d1a1686c91bc859f00d46e48ea90d563c8c198403586660cbc2f68f22801700d40cc82cf00150ace15f82b28ce70f741db84130dce01d2327c27104da230a316c2390d3e1482309c68d0c9a18462208020859f0e1c167454d92ea09b44e242cf859e06648cd8371006a07242a685fe8b9300d40e44191898a1acc6ee84e503210cee19d80948b3f1a249cc43d587aa35520c3c03b0391031e0c380c68a8b1a2c5c6404d9e624b4402645418cae034c8aa453f87fa0eb21bdc37b1e5215dc00f8d4501320762297c069236114b602f88e68a2f0ab408d44fd86b23f4a258c4fd123904b629281b5025912be443866e895b1974666449b89363dac2788f6c8017002c02d41b3940a06cc62a449b89e63db2224c6690b750ee6775898d036706cc86b42e385ae4bcc55e42a7898a) (ReplayFast.packedGroup 6 0x9fe13f8205023a412a4bdc439161246324b6d29515c925ae1548b3892d3002c434c6870bb232e2165c20509f50a9692b82a510d24b3c16542a592e60a944d9495d94124b3c53a4943949e30a2499cc2913da24be0da9256924b194448fc5d9159d247632886c2923314cc45a4869a4ae078498a453b8b6614ea35cc6b910d1245600586438d0e190a483c6871971236603788d891f329bc8748a588933496424c4887801630ec620888717f9236620683c08bbf177c2ee8a2c9097194c42548d78cae280a434c68f10d1221e23a888682ff0b0c0bf41918912064246ac0a71d351a4630c8690886b006c21a400987c20022176c35305d91b0605b86c091a30c5c51041958b66065245ec5b3134d22b635b8e84914f0b544b444958d6e12523a9c6991dc9053e155875280671a6c34c868f0d1a00c4019814e9117195c95e480d8d0e20320d7c653035d21fe02290d490cf4b5470e484b8bb647c2423c15b26691ffe2d88e8a8453177411447fd8d0e1ffa348c6910ff910d600b8434907302d4783410d82ae0432004c15700110bb61b282ec8f9702c49b746c187be33122e9d2f500411656345888a8a472b5c49744fba5ea4c2224cc2a517010b2e1658a3c890f22041d6811b0d811116020833484fb0d342c441a1899644ac425815f00fe13ec26c8846801716542d4800b133a09f410e858b045e160c0d0427d890e08742d4822f088a002c3368995133e093c13e44878e7e0682005c00b045f16a485141d7890e1f2a005c5ff0a4608742d48445045e075c005821d0b16292c29d801283af0874291831d0b1616a4222822f0cb6086432887f90f8a002c41c89a70696065429d825d020617d400981d7002e1cdc34b9291087a174c23a89ed13b212644f245d393b625b450089ad0ba627ca41cc5a9043a1114846420d934e08340ca4523843a16542d48445045e283c343831f1071111618e89de845f087411781a10b16160a117c1a10b52165410e8a0f0d0e08bc18f89b8845f262413b86630b16194424e92cd0d261b1c3a280cb088a495c80781ad0a464dd411785549073198c10e8839063a2a5a41cc9432545203e34f86a30469160e2c1866b06963a1c99948078efe4b243d9c06d078112b62eb84ad232106863d989890f662a6410e87b30cda407c18e8ae50cb61a1c0d086510b1616a44bf853b100e259455189828fdb12743a747b3801616a410e87b3138a16742668651063e266c48f8a0911ae1b1c433831b0ff21f7c217843913ba1e7c3bf89f5072e0efc80247b38f6616a44dc85a90b2a2364507899d04ee1a1c43f47b38fda14cc10e831d00160684328858b093a16a44ef87b3138a1a4c36187450f1e495c0d688bf26ea1aac3a7880f117a193c465480f92d609b44dd47b3843a1fb418e85a913be19444638995133e1a1c3d9474f8d6e1d3a3f6c5a90b3a27a450488d71336247c06986870d8d1f2e21e84e524bd150635b8189083d002e10e800b063e261c005821d063e281c2a0821d063e002a2a0c21d00160c6c10e800b0b3a16a48c88a0913361a1c36380cb11f21a646c14499872e1f52005c00b0932002c2d4898508ea260224ccae50b5215044bc400b8016087418e87ec801726a43f6865b0b52068410e82190b16277c3e58277093211c429d866b069622b41918103001622fc34b9291087a203c4f388d525ae20fa407c65108ea23444b589d905d224523e5c9df0cda19444cc8993133e231c1278995081e1a1c41c897b09b210bc3e5449989324b323f6c5a90b3a235c4fe89e88c8f2a3423a8a8884fb1a1c45341a184fa087418e827d034217fe18f821c834309f410e858b0342160c4c441a18b5216540d092bb04fa0874328858b0b0617fc4ff86930e8a257498889ea8bff162c10e827d0b06165459d4583832a269c12e91448a83198c40744998d0e1e2c20dd2c518b909f610e827d0636068420386510b5216742a0427d8cda407c0d0859d09321fb42d489331671068610e81a10b06162c18f841b0b2a16a44ef89c50bfe14ec4f588d904fa26722ffc5a9131906862c1821d090e068435b82c30bfe13345f1850726d20bd22ffc59d0b521fb410e858308364644336901f123a27a413e899a8b0708742c585830a760c7c4d44583843a17fc18d89bf0cda45142c18a108bff19b42d4859d203e24644fe891c8b070d2c335858b0bfe49c42c186470c82440a3e5c48f24bd10765968b1d151e494448341a18cda068410e858b1422488c4d541a1843a068418d821d0342197410c858b090210dc335834b1ce6040c1fa8ef9083a4d948de8a3e883b26fc80e91450d1a294a1d0c1172689068610e858b069614ec0d08415083610743e583a08343162c10e81a10a770d2c9118533144a269a0d0c21d069619b414e82130b16068421084190f960b5c29d8381091e0d2c1a98e3d271a395c69a8d111d9a42c478587fb02523cd20d0c21d069619ac2c589bf0742451493885831df206840eb47cb8b16040c15f82190b163be43e580a282cb192c31f910302c9125e24b892508a9293e2f38bf68c6f1a1c524878b22d64c444b041038c6e040a15dcee71d460aec78e4a4b8d161a1c4d944ab886212aa518cb2f08ea2c7a496c8ff0bba242a43bcb3508ea2c92403c68d0432162c1a5843d091e040c917929087430e8440345e98bd2))) (q (q (ReplayFast.packedGroup 6 0x32da085c149167a0524099800b025e052434385d90266002c137810b054a093c2d98582825f1764343812e84df46e459284771615093e2ec868700164c0465b41338292042c343800b1136032c2ec85a3152904be65b861f121e2a5441f8b24821704cc097810b0292002c3368643063a2c0a099c12f02921a1c005866d02660f4c32385db196a093a099c12f02160524343800b0ca219d43f4873d0f5e176c2f48b2d151e107458e8db10c5622dc142412f82160c94152410b854a1a1c0a4810b122a12642ee81490ca21dbc365866d1606002c65b86611462065412785f51d1209c457d410b80160524152873f0d0e042c2ef8cb723721874238812f0266032c6f2831f04de0a4e5808479162109be3438651052624145178aa3164d04ce32887df0e16168c5468a8711de111c50d410b80160524152873f021609bc0998b1108f20c7c580413388e2379434386510bba1f7c65b81330efe187418f8293120a2c9c1cb83bf11750a4e34386510bba1f7c3bf847905262c12137c68701961764099ccb70b4619845468a9108f214ec542412f95f611e418f8af68217084c00581490e7e1a1c8dc86750bba24b43f487f10fe62be4588886510c62a1c38387b50ece05a4957906709fe13641f0899302ba09141378d8d068245f436f813301a21de40978109231a2c3c08582d0826719d43f487070aea42a40994499961a11d4588444782d249e21e9d27716390a960a4800b12d507e643b91b8829325a4572800b0ad205240d8866304ee454415281f911b6034c4f641f992d22b9413b800b0cc64544065889b03f105264b48ae504ee002c331814922a2032c15281f911d6034c31b42a592d22b940a481f90cc6002c1e986710fd21f9c39e87510e8e0a94331800b04ee4544065817d225631d49608cb887a7290c331800b0ce21fa439e83d283f307e44b4814915ca198c00586710fd21cf43f387470ea20a9452183d3a59e270a0fcc969029207e45728663001619c43f4877b0e7a495c00983d30fe21ed4223822114de23ac928816914c60c9418f85eb08f223e2223c96902922b94331800b0ce209dc8a880cb0fd21cf40098cb9088e4b3c24c86b912d205245728663001619c43f4873d04ee45440658cb9088e4b3c46d46b9a62227b224cc66312d2002c33887e90e7a2b940a4827722a2032c0098cb9088e4b3c34489f712d22b9413b800b0cc645440658aaa888f29bc4758bf124a22aac53143d394862eec493925117560c945d1929300de0c7c9348b9683f3198c1e9800b0ce21fa439e814912d22b9413b91510196111c24c81f912a64c4444d8c2883f309dc005866322a2032c33887e90e7a07e447593110c6f226c5314499893209dc005866322a2032c33887e90e7a1fac0be912b12ba002c32881f9010229ac3ec9376888f25a40a483d315ca126413b800b0cc6454406586710fd21cf422380130c6e254c9888911185118de00581f914de23ac928891114c51266331800b0ce21fa439e87510fce1d1c152444792d2052457283d30fb21264009844689331f6400585690cc619c43f487510e7a12640058a9f19710f4e4b483d3178106be33887e90fd61eec0d743d392d205241e98a428c4f01a403282388293189c0a489690cc6002c57282770c6e0c948a8916512c118de4b48ae504ee05243138663001619c48a887e90e7a1ae431b80d3126518de4a98663001619c43f4873d0c6e2b9235cc66300162b9413b91510196244231bc92f11b5189e4b481490c6e198c00586710fd21cf457286b90bc6198c00586710fd21cf431346378c6e033c2428663001619c43f485ef12d22b942b481ad0e7a228406581490cda08f43f0cd211d4e44e235cc93526222fda31bc14912d24644223c663001619c43f4873d15ca228406584470c4f18dc65c44478cc6002c33887e90f761fac5558cb9035e295a0d0c627089505264b48663001619c43f4873d0292230c572414992d230442f1800b029232e463a8c33253905264b4899d0cc6002c33887e90ea20b1c336873f034217bc0a48c0117ee2b942b481ad2702358c5b286b917f905262f184470342002c3368cb902924b5a223c73f0cc61f8423a8663001619c43f4878d088d1f86005889e83431cfc4b4899d0cc6002c33887e90e7a25b40d08bf70fc22b942eb8c0108ea225c331800b0ce21fc43da87e90ea20b1c2b481ad1ac64e044d447e192d20684600873f17ee11d4331800b0ce21fa439e896d135506864b48663001619c43f487bb0fd6068462885e7035d06864ce89690fc2198c00586710fd21cf44b6873f12862b942f38475112a175c331800b0ce21fc43da87e90ea20b1c2b481ad27022e040d08d63110d1f8639f866300161f8423a889f8f1632da3f0c9690cc6002c33887e90e7a25b43f887b5113e1f84458892124662b9244fc73f0cc6002c33887e90e7a25b4572889f0cc6269a4d5cae51802225c331800b0ce21fc43da92cd26321a2c4d4c88703422d92490c9210342295a4d3c00b0ce21fc43da9233253a31d40d08c5c933b25a45e6488f9d12223c8d584f9048e055c85c499b80d2019411d4995a0f63912106c5b30419074e2458d1109ca074c6dd49898bb24bf20a4c5ef019e196c0a446b98bde196c35c49879cb6398c2e68e50930741ec11e427f857e09fa4c0c68724d5) (ReplayFast.packedGroup 6 0x2c945248133077a002c54a80d30b450ef652481330016194448588ef11fe231c1de88e30d8632dc0d8927c877b042c32d82c30bde22dc4818431072e190c1de89088c8717bc45f88fd08ee4c4c173416789f204cc068800b0cda19440b38b1b16422c3420786871032218c8dc85f5032a2c0a099c5d90265059e0b384f90016190c546916b10f1190e06992510b461a1c598416789f2042c005890b11fe24142ec8475081e19d40b387e9058617bc3bd816289f3034400586510cc619c43f584f915361e2c36144f98016198c33887e90e7a185c98886430c2e002c33186710fd21cf498887eb0ca213e495288da89f3185c00586630ce21fa439e9311021613e435b87eb04ee196c32892dd0e9623ac16185ef0efe4ddc4a2474b8016241a27cc00b0cc6034427c8a9b113d13e600586630ce21fa439e8617262213e4321c5d90bc624d227cc6170016198c33887e90e7a4c4449c86170016198c33887e90e7a4c4413b87e70e8e4ce43f887b50fde1b2c3f5810b05be1944952894d104613e230bcae50bb2002c331916b196d17a606990f5262113e623a888e878f10340b140d1863e0342149c64315c9059e95d86510cea1fa40b3829312da28cc46b8a2c8527286c4c08ae482cf259c4c0899e81a323642f7895d0216059c0688293058619442f18b3508f2103c437876f0efa058a068c16712ba0344602847917b1034646c80d10bc6002c33186710fd21dec2f7810b0586058c206886f10bd059e46c85ef02160b0c11a933b12ba108c068800b0cea1fbc3bb84f902ce2c4430b8b0082cf13e40b380d1078e17a230bc41106d207b40f38f72878f2f6400586750fd21cf492b87ef0eee10441e345e989f2257460244f9801619d43f4877b11b217bc08582c312ba185c2f485e3115219d43f4877b09f117a6583840d0bd1185e2f181670c2e21bc966461782ce002c33a87e90fde1ddc39e80d124ae10341e3416781a2042c46c82c312ba059c5438a8d150a400420587e90ef617bc2f4416792ba042c46c82c30016198c33887e90ef6059c4a985ef12f617a62f1816282cf2b0446c81670016198c08585e3115217bc00586710fd21dec16184f98816058a0b3c00b0cc619c44ae88d902160b0c55d87e90ef617bc4b4897b02c71ecc11e40d191b21d2c3b2821312ba042c16f800b09f211e433a80d10fde1fc44c98831118e20bc36587b521d24a84744816302ce0fbc95b44f990de27242f1896481a3002c33186710fe21ed43f786cb0fd21cf43a5895d084623643b285ef02160b0c11e806d20f6277c2f489c9119e20d420886171142034496684ff016a13e41238ca302c621fa2f4c00b0cc619c43f4877b115217a41e0476592ba002c4cc89db0cc619c43f488d714011d2e4ae88d90426042c16f800b25522614415882d12fa23144bc897f0cea198c3f887b521d2058c0b386750fe21ed43b2874a92d7198c83992ce91b323644ae800b090a4aec4b5898704d6264423c886f197228aa4c8ca2f0cc6451c65c80cb0d1237945344987884625b44c388a9082237d48dc4987945e293452a92cd081a37d24b5c96b04d6287423c8a2292f7103497f8ab492db06c462c496b801619d450f87ef0eee108c45491b912d6002c97f83c71aa525ae1358a2292d3178c55d48d9890a25744de8423001623644b286890c32189443791510bd2032c6fa8de508f227ca4b2d1b91972266423c899091b326f4005898512fa361c3bd88d892c33e040f68e5e92bb0c7c0c4c10b092a1c641fa84271136026407381892026048415e82dc91b325fc4b2897d11b223124aaccb91649254e55d847915611cd639a885087370914170839a929741ec11949438d5e08f2499c9c1171524be7be81e11f1924b632889bd26ee27ea494c235010e026410848b1916228d245bc6b70efd15362ec92e083b322dc2a641a5834a14d404e81d8924f2d9c1cb8b769243168489e491780d22aa207fc0ff267d245646e89e100de25d245bc271116d24466048c43072e319a487c5a113c123e62d08a14918727bc2d08c2a90c746e44318cb68fa30e5c3e848b784d629123e8cd0f0fa22172458cea524ce217244bcc5312aa05a45e148958bb24712443c653148121de01b922490cb00a476247678c361d9a431c6610cc628c241fc653272d20ce1bf85208c6f18dc28d47f381420b6a3afc09901361812309c019003e01ac30983ae8b73479461a41018b7204043af47df99722ce235fc3470d7d177e7fc85de8f77178c2f08c088eff1a344a547799fba39a41ac8fd68ecf194c915470b8bee3192383d3010ce11b7e17e8928887310e479f46bf81d211ba35cc34d0205191e3358eb70b11158e0a9874d0ac518de1fa842685770aec70842d185a2285230ec83315a917ae48b80208bd3104420689da8bbf2f5c2078be48b074ad404a90c3210e493a15dc6bf03c60aea1e9c3d30b0515d62ba8e448abb3cdc8e880a71d9d156e2ef855b0aba3ef22efcf8f0ab23e6a24cc4991c92156472745839f72453c72f45759f1e0d647c94531a1a60bc21e2c3c5164512662ad8530888f02a485a443983ce261a002c027004a001220ec0af02e90f4e1e98e5d06aa39621e9c35d22990efe192842285a327841cb89f8854b028416e424f8d1a132c7044149887225ec17f84c08267178c589412f8bca)) (q (ReplayFast.packedGroup 6 0x3d8c71a83631ec90b961b1835d1fa9094606481cd894e211a0c9c673144d043e9af810f26ba4a9c513410f94164d7453b4019803217ac08780190d1e007c0c991430d71064e00c85eb10ea1bac38e8251008e1a3c00f8879012a1bc416b910b05ca0fa437681cd0bf6448c0c985cd20fa158c109881490f3006400f922490eb006400f90d30d73489404a45eb8d1e016c04d90852379007600e86b90bd5127e359849e90db199c97148678d2649ec65b484b8b5215a228fc1c10a3d187630e884a90bf067c8724857815e0152425cf9d03e607a472348418092018c1f290fe86070c0c74e418f8b16338a016c18f005a078469847a38b624dd22b6c4610ad91e862458e428453149c2ec900504521e843d187bd0efa465c30583ba906b10dc18c832b0e7504b60968e1290670b5c04a48038d6e196c40148318cae45523d8c85d0f622282417c46308d6067a118c46708c2067a01dc03b1a0a4dac1188500905b320c81a482b815609ea411c4910fe916be1af85ae902f1cfc7548d54901b0ab436848059cca0d54733461d8c3a12c2401c5ed200d1fae70886c906b21cca201c04500923962147c403051d1f3e7c783eb1f2d125e329849689ff05a427f47b3862e1dfa3c5c2c70be2020c26b90a68d931b2479286c91d563bba3bfd223004207044684767833e25423b2cc671222343a3b0c52b10191d4619280d08d8b255c3628ade837306e44bb474b8caa1d2a3a6c5e50bb225ca3a5c65715911b160698c2c8d230bd411c467394ca034c47642f58d3e1ab417a466f994a0cc2153c4c509ce491415346438a4a221a24bc2a9207e4e5c57281b714f510ee21d84968baf1cf43a885d68c3745a479c41b9942606e44da4617879e0f443a98a928c23007c8f545d7a2ae39ec98745b3838a08ba0dec86d037906be2ce85e1035d1696475816714c5168e494823c835f19440d7861b0c3221022cfc5a30c3218948a8448783ce121a28ec5e325d513f6329859e89f319545f5449b8e9a1d82243c3df09f9108626c849a877b09dc13c898e845f03441178421077a212c50b43bd877a1b14210c0d1181628ec49187de878f464465b431395be26342d28ae506262b7a1decae501a2212c56f4313a2ea402a180c6910ece32da063c59d0b5225ba02cc42100b2031a174c6b7234d093e163824e852b02b433940db81b624fa137cdbd155d06e60dc8a1683f30e1c2aa41d391020bfc243416389aa25020a4d2b5012903fe0c184d110f903f61c1883281a3034439f8149026603f40058a4903f103f6068810b0016196c26886b7030603f40b185ef208a3dec6c992b50c8202549ba82c92286372c68980ff021e1bc437485fb1006018c1f48563078e33aa0b1d2bb0292034408581831492002c1378cb70cbe4c042d9851c81fb034408582c50d6e093c32d88b701fa175c346818302922924005854f05d24b240208cb70cbe4c046da851d006905260b181490cc6002c32886710fd2277c3d786890d0e27da0b9c5d90ec9052614a80d10216074c0a4929d02c6198c00589df196d05262f784cb1ef60b1c08c81730f220524197830110cd0a5606881d30026058c331800b2576292c65b41d381a2196c268829508e2074c2f7810b208a3dec72188ad0c820fd4654937483a7002c0e981630cc619c43f5892c852b034426886630016196c33787e70e8e0c4c2f783bd02164ad482280950592190c13b8294878f155c88d43bd8e960c4e95d800b0cc619bc3f58651062631d436143138016198c33787eb01a2042c27c80fd253a4aec48e42e9a18a02644414163877a184433182e902c61844068810b062617bc32d8617256a3dec33188570fce1d1c3bf8a930cda0f1c45f9010878f034408583130bde196c30b8611256a3dec33188570fce1d1c3bf8a9302c611d496b8277052e074452f885e81ff134435b8a93104a390c45680ff07ea109c1bf84a485d32a6c174885e82c71844068810b062617bc32d8617256a3dec00586630cde1f9c3a3877f152631d40b18f23244617f40ed83c70b723e240f08fa2878f198c33787ef0f921fa43c68805078e2fec42e8bfc878f198c3e74163801619bc3f4877b0bde03440858f7b058e344c3c58a9b0f6622fc5fc8163078e21ea3d9c66d0b8217f42dc83831d0207b47c3478b801619bc3f4878d100a2ffc63a87ce8eff190404a93750592344c67a93148c230c4c06886630016194433887eb0e96042c308929d0d8617642f18c108ecb178c5b24611899617bc7bd82c7049e224408c817325ca1e4430888668e970344265868d0bde196c822810a86271d2c1898b79257621c23a5c6170cc621d40e9866d0c2e0c4c53392bb153e4b320e9c0d10c2e198c00586710fd21cf408588a10196074c96443138c2e198c43a80d10026042c1898471115a1a3c32d8a9301fa390c33f88530c2e198c00586710fce1d1c53688e705920b4c98a932b1c7e29741cb8a808627196c068810b00261a3c54980fd2576185c005896b17e24b3207ec01303061344162811926e200e46fc882501fa22b20b9c4cb02e6046419183131e8a148c979820505a628e2321c5ef1ef62b94162865b152622dc32092b515a64dd468986f1072e2b0227cc183058a196c54988b7256a02543a9908721890ef639f80d082cf034c40b91cb0cdd034606884f902ce) (q (ReplayFast.packedGroup 6 0xf7c0608f4d052a3e5403b80c50d821e143c190fb23ce1b8463e80bb1d8603047a680a500e60c5c11243779ee215e48b490a8860f3cb49a88f90844b0294039839d04490a5622d8077806a3e4c04d8d671ad23e5c03b84f11f2a09647c7829506ee117422b8306852b00d47c982638c2a3e6212cc0351f263e5c2078099013600d47c984f51e9a359476182630426087c10b8f711f16096419442638132026c01a8f9309ea3d346b28ec3018239142788f9507c203143ee86e321f61aec21685790686155c2a883830b7905ae04c8213043e085c7b88d791f1501de01a8f931f2e0f8406283891f1e05ac76180771e9a03047228025038e3e441db8361052a098c5ba41c78182391401281c7006a3e4c1f080c5014a124c2098b750f06414c37087dd0426085c1f6449381360ed48e0407780ba012401a8f9307c20314052809b00ee04343c08413076a0edc8e08f9080ef071c01a8f9307c2031412282411f1a3e2c2b787850f0643ec3708077264e3e4203bc0a5013214fc8548f71033635e49828213055e124c03b453f876a0bfc29f456f818a00d47c980a50136359c2098615076a0edc7cc856f1f2108ae06286bb1eed071e0e38f9a82d70e247c78f9702d63e5c7c882f9017a3d340ab8049006a3e4c1f080c5014a08ac7c5918b04f508ae7c880bb006a3e4c04c822b0af2089c6bc45799c8a414c4328f7084570be401a8f9307c2031489b416b806a3e4c1f080c5014a05ac36986dd0ed61e2411584130c1e0bdc1da853f1f3505ae05e8f4d02ae012401a8f9307c20314052809b1ace05ac20986150c1e0ed47cc8f9b0ade3e2c13d857921f608aa2b7d0ed0a7e34fc2b786128af302f47a680bb1c8a0314254c007239908ae06280351f260f8419e416b817a3d3402480351f260f8406287850f0243ec0b59199021905ae05d8e45006a3e4c04d824704823e6c7c583cb075a46cc00f82f704564c143f1855702d5124e0938f2c885b3de479c440588be3e521d9c0450f0a1e0435d810d0002013a1c4c0351f26183c30a8f9b220e3e621b0ce45004a011402e80351f260f8406280a501320edc14a841316ea084c10b878120a63e2c2968341213a3cb41578f8c818b00d47c980c51f2a0d541b08f8f1f32441c194c60f1f3508963778f90818b117c06241c7806a05863078f92818b00d40798574806b02946b38d69017e03140618ec31e9a391402e8025008a05847cd80351fca013c4288f7106a6101437f8f79250e071c7c783290aa2089437085c31f16124c1208f9107ca45c20e3c1611f36030c72280bf1d8600d44288f79004a029402786ff250e0d4c2b884910b8100d60b08f9b018639140628f4d017e3b0c05280971ace35a436986d50d761b841d98353080a1bfc7ca842d1e060e240e38451204a0bf488380410af200d422b8e9c838f0d4c7228045004a01747c787cf06be1144020883910563e647c68f8b038e3dc42548114838f17ec2a883b5038e084c03a43899c8a1bfc7ca80250a061c347c7835f00823e641c483b5215201d47b88213042e1544394c1c71f151c3637f84591f291bfe1b3835d1f32441c7c7440582ae10147cb8f950dfb0d7437843b382c23e6c0628f4d0766055c0aa8f9718c63e32378c4691f1d0ece71e83b28ddf048c093850f1e59191e42a90a90426085c1f68f7087673e449d38f8f06d63e449d38f8f07661b6438a81611f36030c72280c51e9a02fc76186ef0c8e13bc62591591e5a048c8b646efa20e3de2323c0c51f2a3d344e6846909e63e5a1d9c45f076512a6091812721423cb2216c6d50dc204ac7a78d2f11aa3dc410983ed84b23e2a1d9cf8f02c23e6c1d9845b0f9d0ece369876b067a4c9c17b8f91078614fa107c2af1f15058612380c31c8a011405f8ec3004a01740628f4d014a359c6b4820f1f1e0fb41d98f9506ba473436986d50db61dac3b486e10e72055c7cb842d1ee2045410f816120a609ca216c0c3018a342c04b846b08c60cf417b8e9c8653010c0128f790aa20ca4559821300ea34bc1da8f0308a217ea1d9c0c51e9a0ecc202c15707df116c7cb43b3841e3e3c1f682470bea030c72280bf1d86009402e80a510fe0df40618e45012e3de482985510086191c2de432986622b741da8d9b1e05083e22f8469018639140628f4d1f2a091c02280bf1d8601740528f9709e60fbc0ab8c79041e0c5e091812709460bce08e8f2c84871c3c05884f704e205d205cccfb19f21ac203ec6670cf9011e19485ef008e0c5c18e807d07a241ec37e8615094901f634d807d00b60264254823880fb1a343208639094a26bc1c98e6f07860ecc39486fd07fa0d5c2bf89d10e39011e2a882f30dda42cc45c869b0bde0c7418b8983269208f434791cf0dd6011c034868d076a0ce403e83d1012a1bc437e83dd0172090c307871d085a32c437786ff05f210140ad91f885e71a6c2a882f28ddb1bb4163890100ce202c18b851e8ddb1bb418b817d0efe135c40846ed8aa2202a15fc70d247647da144c31509a60afc9bd92f6850f195414341a1851249243a185470f260682249c3c320363a5c2118c83065a347c24946b9815e31e2339c0af270919863e080cb100d17ee2a8832c85cb1de417288048b9b12e41d5458f8cc21eb42c7456380c2335a1acc56306b238dc1aa8e3886b30d641ae8f688ac7) (ReplayFast.packedGroup 6 0xed4183410d8246391405e8f97030a3e547c9813b1e5a054c64a871508d2367c7c740bd830a3e547c98009017a048c0728e4501c63d34278835302ae4c7c65687130e2a1e646cf847d1f1e16a40b540bd821a02f20b5c36f1f3104360ab8f93016e0f840c28f9509e200241a9800101ca391402281c708260ed46aa8ec300ba00947bb816b0da609a408641c782ae02dc3c2878707661aec38a805504ca10720c2c48f0011053e72286bb1982015203bc5c306a23e62004c0e9029e3e3c7ca80771c8a00241da81851f2602f41ef835d0d821e1487d86bb09520cf20c2c3d107863b0c03a8f908013053c7c7835d0012000497682ff1f2201d49938ec30ee220ec6aa813b0e2a3d340918f2d263e054c7cb8c9521f23e4a0b0c409264d053e0048d350012010417e832f1362135c4088009008226c417e832f00020084074805b029e10d48838f9b031a14f47b883b520a61c6c76183d102c1053e7ca80010e0a3e643188e4506ce33044e589cd08ea1fd44ea41358db2049e7f28f7080ef0004367400981ca39142428f9500ee3e4c1b181271f1e110c2348f9709e211ec07187971e9a1e9c0044127890a3e5403b8f93018a12147ca80771f260d54221847b01ca1e6c6cf8e44818b13dc05ec0e31e9902969938f8e80ef01dc00080a501770fc421440a5814a0e04722835300ee00046478f8f08a23e542218f9101763e5c1fa842881770be415180751e9a20ec76140a5884601de00080771f1e0fcc4554091843e1cd203bc4851f2a0f441e18ec31f220394722807586ba018617c83e5226e3dda02cc3b7205100d61db8412800301d476180bb1c8a01140008f9700b23d340ab80351f2613d403083e100ee031405280bd1f160244109822720a6215c1cd86d30db23e3438a880d02ea3cb4134852c817b01140ab84f507c23fec13d87150d7605d41388856812301d476180bb1c8a01140008f9700b23d340ab80351f2613d41f080770c9218fc32580a50132359c0d3820909360aac7968f8d00be0b849a6407580023e5c02c8f4d02ae00d47c984f507c20314052807508261e1c38a816f00b23d340308123024e0bca03ac061006a3e4c04d83b5076e0ebc7c8405980023e5c03b809b0132359476180911e0602f438080750426085c02c8f8b1e5a056c0d38209025203245da4075817a1b8c04c809b1aca3b0c0608e45004a018401a8f93014a1c8c03a8f91076a0eba05ec0990136359476180c104563912048c0c100c200047cb8077026a3cb40ad80410122067405e9161198102f603b809901363594761805d0182391401280351f2600047cb83e1018a157412282411f1a053c7c540918132026c6b28ec300ba03047228025006a3e4c0008f9707c2031405290531ee23ce42ae821f0daa091c3708f9b0e4601d429f8f9080c3128c04880611e5a02f476181291e060104251809100c23cb405e8ec302523c0c000918d18e502f600084a300c246347968091024602f47a681251a6e3c0a030c091024600d47c980011f2e0f8403b851702363e34158815d1f16018476180bb017a39147a68ffb09ea0b8438a841c80c301dc048812302360ac47c580610a2e3e3412580011f2e057401a8f93014a085c0c28e4501823d3427a82252301061601a8f9300023e5c1f080770c7e192c0628d671ad2012c02280251e6e1d54829885f1f21024601a8f9300023e5c04884f104b204867ca845f1f1d02460908f4d0182061476180011f2e0a540488361038e3e4214ac0a5006a3e4c06280011f2e0f840c28ec302423d340608e4509ba00943d587a90d761b8479c826b00e1048601a8f9300023e5c1f080a5024108960008f9702ae00d47c984f507c21c3c3d384de830b00d47c980011f2e0f8405280bd1e9a048627a815709ba1d7438b816e80b301dc324863f0c9602646b38213042e0162000c0351f2600041ef86f080b3126c7c54001844a000402c80c11e9a02ec761803700ee031401a8f93012e11a47c780e51e0604ac0158d4b1f220bfc979908480b3000403b80c5006a3e4c72280591e9a13dc2348d0b1f1e01046cf87150f3611ec221812102a63cb41569084824331cc64a4059830a340a000c0770c7e192c06280351f26359c6b48f8d00023b0c02c8f4d01823914122812102b23cb42348f8f1eee1b4c3b5881f264e0bdc7c885cd10be0ed41bb41219c8a009402e8077018a02948e88f7920a6067481a40599f1a057c0908059044b116c7ca405985c209140aa80011d86031401a8f9309ee0174223888d00b22222000c0c5006a3e4c05280bb017a39147a682e102aa116c7ca839902d60004121416b89ee4c2a03bc0c5006a3e4c0528077052a3e541128e4502d63b0c05e8f4d09ee0fb41818317239a3e3436c82e102aa4d1a1f6cd671ad20f8c1ef83dd1f363e3c7c8846108ce0f2c880431782d63b0c01e82951f2a089472280bd1e9a00d47c984f700ee03140528d671ad20c0c8e686dd0c1e18543c48f9b1f32104c65d83b5215615aa181c2251c8a01dc04b8d671ad2009c0148f031ee211ac2318302848701140aa8839048505ae18b82251c8a03140b5885487130f747c84317876a01dc01a83171f2508961128f8f00ee00d47c9809b1ace35a417e83710ada098a112c0bb1d8601dc01a8f93044a0ed418bc3b71b823e42112c0351f26))))) (q (q (q (ReplayFast.packedGroup 6 0x3554003916300020f2c6aa80e909960ce2074c001000e051401e83cb05fe0cd40358d55218a03a419c85ef000e10f425e851f0a6a04dc0fc810681d30f2c6e04093812612146f94093807a0f2c00090c505fe0e0c24083352446024a02ec06b00020174074835306da0e141be83831f1e39142018f931f3202cc7bb83df0da61dac1a1855b07fa116c0ac8f9681d3117c09d8f9307e20f0c07485111e9904ee09d8e45090a04f209dcf8f027602b40038f030056013c369845b1f2e012402e806b00020ca41fe81598146097c11f83411f1905161e58d5522c637ca09ecdf31d860bfc7c780071e0600dc19783b501e63e540758f4d1b361b9c360413b880e3e3c09ac3550aea03cc7ca411386a6000409a8631022504d61a982ff000204d428a84b502763a5c7c9413b880e0d4c003845f0176372401b832e826b0d4c00083c30c6202ea089ce4502260d4c09a83c3017504d66ff82ff00021454956918d1b2a323c197832d0d563e4c021933d01a2177a089c353000211647ca83631f26406c1e184b9255a43e207bc0071e0604a406486d30daa047c3708113000e3c0c094800102b605647cb8f8d07f60612074c3f1000203a4722838b084d03a60038f03015e03a436c871501ee049e091812b1e363b0a07bc3f1000210a4277850302de055c7cb40e9815e001c781802707e200040278353084d02f638890c9017901660038f03024a3e5402c80771c8902f601d811280ef0bfc01b838122f101660038f0302a632547c9931f1f2e11a480d8f8f09460d747ff404b816a1c9201dc4a3203500261da83b7065e00f47614007800e114c01d8d34800f01647c980071f1e012c7ca90211c8a0d7402c8f932042391401d8f1b1d8601047bb86d90f36002422180e08013012c7ca9037001101660038f8f00963e5401d800106aa01643c286bb024e3e4405e8ec31eee01da05ec3cb010d01660038f8f00b202f40258f9506aa0f7c2038041001213bc0728e45016603a42098ec3076a3ddc97683350db20e443cd8551045e11f205ec04b1f2a0d541ef803b00020bfc7c881270f0a04d4722863101ee0c3c7a68d55017a1b0209ac00909de02cc07480bd0825049e0258f9506aa20da02ccf8f00963e541aa83df007600242778001024e0bfc18a8f911aaa3b0c0568058824f110c7c7804b1f2a0d541ef8407001213bc23d87970f321dac3c293271f22146427283fb075644141da8ec3015a104a003c00700ef03947224007807600240038f9306d6377469a8127064a01da093c36b07e600042134007800e3b0c020803b0012049c1da83b71f2201ac1fc92250a2a04d47cd860b1f320dbc6798d351266320a09ad10704c5049e0258f9506c63ddc36e87890daa1b84053800909de104c1f186471f35001e0258f950076000495880871e360f2c1da8f931f220f740938e4501660d8c07487850f061aec8f39359009e01547b88007044e0e7c66091070871049e02080011de503a601d8f1b1f260004043804b1f2a002427780b306c60432062c35306e20dbc7228f99016604343c286bb14520152025c48b001100ee0628ec3027e3d3409d8f2d02a6048c004800100960f440b0803b00bf4084722403b89de02bc0b787130e2a1aec0938a3707a2359c6b4822700763e2c3e78ffa80970314761813f1e9a04ec796815300be048c00484ef1f2602dc0b787130d76012c7c7804907be31e40728e450aea099c42b404b8002012c7568e4480970314761813f1e9a04ec7968153001213bc0918f93016e05bc38986bb028a13440008d69009603a442b93591ee222949098cc106de3382086c3b507960e2420940e9818a3b0c09f8f4d02763cb40a9800909de048c7c980b702de1c541b283631f323e54228870502690316004812309de039472280c51e9a03a47c9810d06c6122c7ca410d814e3ddc0b586d91f2e1c543eb40e981d23cb409e80c51e9a039472280a70012048c27780011ace35a40868f9508a20df4281850b1f2e0f3c0ab8161065a05bc7c7853d0a9e154c38984271f32002c0f287b707ee156c2d7410d814e048c2778001021a05847c7835d1eee1b5436c86e10e2a05bc98f81551f2e3e341fa8185a08e23547c5416186d6427a086c025014e359c6b483b5079e01cc28086e51f2e1c5498f40e9818a3d340728e45004a029c036800909a2048c27780010212312c0a687130e221a8c35d86e11eee01cc1a983b5021a03a431b410d89a2148486884590ae903160be800881773e4c7228363080a15d2030cf77014e336201ac23f0145002601a800100120f0c05d4009801200d41b58f8f070239141a98f91018a043409d8060818b3e44004803506d63e3c1c08e4506a60314086cf1b00c3018476140c58002002401a837f1f3208640718f4d1e5a054c1b58f8f1f220f941c08e45015e0df47ca8353024603147cb83f5014608fc69c40c582c24c7a01acf93030a3e5406280e3006902f61db8ec2806b03947c98f4d016e02f47cb81851f2a00241a98e45021a071c7618f7702d61b743c486ef1f220f7401a41c7816e000403292b1010e0ed41e58f9100c60f7420987850f061aec8f391cd00aa4d640038f71073e089c79f8cb104863e32086ce451f263d3405e8f9700120d4c091816b021a3b0a0b5c0b7004a3ddc36a86d90dc21c5403990791896) (ReplayFast.packedGroup 6 0x340158f9309ea02dc01d8f9107ce055c03180071e0600d487f917118f2444409181251e5a012417e800100560164761803d010a084c032811b0042148c14f82af031a459c7c54035805601647618065000208fc01a8049046e0172024c02b1f263e3c09a803b1f220be487d802b103e3e4a01ac02b001a3e4c27a80b702ae1c4c1348174806301247c7835300560164761800d1f2613d40ab80071e0600041b88e450062031401a404986a600ac02c8ec3001a3e4c27a80b702ae00ec7c8800105f201247ca881f0ee243ec38a878500ee3252024c35300560164761800d1f2613d405b815700020e141c1814f0e261e1403b816e806b048c6aa402b80920d4c015803b1f2200341f3815700c6359c8108e45008a02bc0258f2d00ce01347cc80351f2a117c02f8f8f09460be408e86d100c21ae442084ef21f60d142ab85c10cee3a34211406180ce000411f80a307ee3e6c129824d041e3e3201ac0af008a00ec7c8800d07ce055c031800109e601cc01a86b880bf117c7c7902100963cb402f803b1f2201248108e45015e01141a9802b001a0f9c0ab80630d7245c427791e7073a0ed4211405f80ce000411f80a307ee01761238f9a809b0d9c1af81208097391405780071e060114015803b1f2200341f3815700c6129c0268f310e06047c6c6870f04ca05b2024c0491f2a01747968067009600ec7c8800d000e3c0c0008045004e02bc02786d30ed6429411f80a307e6029202ec0491f2a003401d8f91000e3c0c2538fff009703cc7224049805600340ab80071e0613cc02f8031804e473436b91588057001c0938f02801b3e5c01d8f91001a0f94378400d87de3e5c006802b00ba3e4a015c02b1f360fbc7ca800d0dfe017a006c02b1f3600347c681551f2e00ec7c88063000e3c0c00080311c8a009c057804b014d00c60158f9b001a3e347cb8001016a0124018804b8a5e092a024cf9700921bc2018c00d1f1a05541f78f9500763e4403180010ed21c3c0258ec300620b840ba84f700b60e047c9404b82aa001c781812b009500ae0068f8d02aa00ec7c88063000e3c0c12980931d8600ac054805900c2017c053c045017501861f78f951f2e018437e8e4480c3024c7618059000e3c0c054800d1f1a094c0aa83ef1f2a3e5c01d8f9100c611a47c7804906b645c47cc86e10e420184697409387de3e5c0008d671ad2024c1a9805d1f260fd451b8f1b07a2029a049c00d1f1a094c0aa803b1f22018c0038f03012639140228027015e02ee84b91cc812700347c6825307de3e547cb80011ace35a42348f8f0092024c7c983f5146e3c6c1e88381014f0b1c2e885010849024e0aa803b1f22018c00080b709ee1bcc63c878900ef048c0868d54801b01dc02f8f9707de3e5437e80071e06009c7cb800100ee0fd48238f8b239a1b54370800d1d8604ac46a400d8daa1bdc369911f0d7602bc0038f03004e011400083f5208e3e2c164803b1f22019451b8f1b19620a3410981231f363cfc11f81fb0ac607f4818800d02a6035a03bcf9700023e4c02c8ec300ca32c4194405d9f2a0d543784059800e3c0c095800e807700ec049805d1d8500ee01d80931d8500ee0038f0300763d340958077001e3e5c02c8e531e59016601d8f4d000e3c0c095800f0192054c05e805880773e540038f0301d6391405d8f8f06ba3ddc0538f2d025203dc01d800e814f03ac1c980a71f2e12e480d839301d6029c0748f9681770e4c07580a71f2e391405d8f2d01b203a600781230a1d036628388e881770c140038f030252044c09d40ad80023ab203bc393014e001c781812b00ee003a053ce45014e3e547c880071e06391401380451c7a3e4c1b1804f0da61b643cd80ad0f4e1dac1f084f11f220fe41fe8f8f1f36182c7588561103e11f42fc867109b60bec2969060815b3e5471e8f9309e239141b183e1000e3c0c013804f0dba1e2420983b5075e128c7228f951f260d8c0038f03004e013c36987a709e20f8426d4073800e3c0c01383f107e63e4483f8f8e80c3087c7b8400f801e010c0308e4500e6330447a8213027901ce0308e45001e010c2a880bb0ff6084c10b872880c3003c7c980010e56098a007cf71043e3e4c05680071e0600ac03886e321f601cc7cc80e9006e01840648f2d00ce003c000805b01d60d4c1c283711e9a3e547c784f71a2a0f7c19f815502ae156c7c68cb11f2d01ce07480011a2501867c980071e0600ac0a28f9502b20bfc0ad80731c8a01847bb87fb076a1b5410986f701b2110c0b080e90086072c1978551072105860038f0300563e4c0a28f9502b2056c0398e4500c20ed4918413d842e45cc7c5407380023ab47c981451f2a05640ad80071e0600ac03983b5027a036437a86fb023e1e740b08f9709e211ea0b0c2ff000e3c0c2e6867f1e5a128c79880eb1e9904f67c9815905fe01cc1da80370886058419740739f26056405680071e0600ac03986e30df20364221813d02c30e1c131415b86aa044c7c74159828a3e547c980071e0600ac0008f91076e0564722815b06a618c20adc0071e0600ac7c98f951f220edc0ac8e450002352c7568f8e82b30d8c03041459f26001c781802b01e6391402e8f91076e018422f85748277001c781802b1eee01841da85150b9a128c07b8f2c81d339147b890531a79024e04983cb0002)) (q (ReplayFast.packedGroup 6 0x4d43dd8168811749fc14e8ae71f620b44488812d011505a6335866918de0c7c3218c6a826b2de400583c680bf0084979937e80571cfc18d81a100560a9409a402b8622120401581a100be1cfc18d822f063e033c0ec801b00d2027404f928f03a6180c324821b21a620f49068c6f10e622cc0b4885a83b3114c24083110e7e0c6c067900d040a08d49b480e305ea074e681903880bf0c840678d830d56266c11a825700be0b720d0c311063e10dc190873f010e19740d0866b033e229c01081f1028d068618883210e7e033c0ec81d311362aac276809f03420a920e9c1d903a60dfc18f83210e7e07740f882a505ae125427641f184fe07220eec1d306220c7c04384370cba0b542248e9c83b3074c015831f241616ea0ead085054a0b5c6aa90470d2106860d0802083a70c7c190873f0636033c0e98d8315561aac08e81c919ee066c842859a83a7039418f8437090200ac32e80871a9e18fc1c88e3d063e0c840e4819b108a0c44043831b019e19744178e9f05c628e438c89be8057074c1b8836f06960c7c18d843706423a4c91883110e7e021c24080cf0cba204c0ea819d033e08c40cc819b0cd23a7c6d1904b05c631d484284951aaa3abc8c88a111b0600ac6608a1901f306bc506402b819603e40158b350d8e2b6a0eac3210041074e48b831b0e7e0d2409a834b18920c44190802106960c6c19080cf06de0c44979822f06e248c4043865d040a08d415c869f1d3e12cc53981bb03e2286209ad0851aaa411c119408789020c6c06784370d2e18e432086450d1a24ec95a8095210e1cfc09a808704790736635859117e9072e0678d830d560c844cd8020838f25442d141b9a17624aa0dbd06315cd06a644e81f6834b225460786ed2585068608e904e830b4cec11a4177a5e60a020bac1b50b2634320b7c1b50bce06820b6c1dd04a905ae97a814682d3074413b86650a4a20843dc8747052d00ce37580330bd505862ce8c6e82bb027c75b828e82b73fa472e415998ea46448ce822f18de20fc3fc87c50ec90556333891282a70c6c0e9414f836216520a2c5e5009905067d486a10eb104f62688a9c827706b43a841398d3e08f209bc5330f4504062fe8100826b1a342c1412b8b1a13f2093c387129504962f182e6824317741dd411f85362092089c21f04424b1a00cc68d00324afa088cfa90d4212ca086c5dd01ef194443340ef87261f52074c28b035a0afa06cc6571c1e06c42c340d78a5605da064c5d910e103162ee85d4817b195c46440bb836e09e47a840b79a3a23ca05ac5e30b3d02ce85e823a800f16dc00340af899a3a4203ec5b100f902b62678e28802b006c00a88a30385029e0d4810a814b257c4a38397126d024e93f808480ef171c03b895f128e24dc1cb8fda8117249c5c440859f663ebc1ae8e5680ef01dc1b3835d1fb101de3a48e6a80e7196c9144063877228347138a7880c32f3c62f816912c5017e102802080bb0c7406840598cb62a2a027c2bd04060b4c15b404d8cae0f6a024c5e1036a04443129130808b0124700804503b21784180404987723802022c1d90b3a380201dc5d90bca29ba01ac0351d0607b47c4403583e607bc72040318432019403481ff109100ae21082cf1ed9003e2b48a488013042c0ec400785d61a7c334848d0fea001c39b800921062b647a24009a67a155419181a4800f12343fa80f1091a1fd407680e7000e1234959866905d61a7c34a800906460c741c8865b07ea10a404b8f450a6a118c0cf85548013001c2468391063a0c8c17586a30d3e18ec8f785550012192c21e8df903aa04743f2848d000e0e4445e92b3063a26fc63a82eb0d6a0c8c6fc81d525760c7c3a587f90f8a0b7430e81b8800f001c17583470d461ad4334832308ca4ba47a2800d8ba6027416d400785d61a5434f866906460d1c32d8465028e00840cf80068013189c1d340078a6e417a000c00100620dac7c9836f04c50006018845f000e00340008f9300763e440188045220e3e6c1f482fd006a39147ca8363001e3e5c2788bd300561cfc004400f88d200c2003c0351c8a00047c980b300763e440188045220e3e6c1f480071e06009c1da800f1f2a0d8c02786dd0f12104c27884691f2d003e22f8030801b000401d80071e0634440068ec3001e048c09482f2801b001c44d8049099e13bc0008f9300763e440188045220e3e6c1f4800d1e9a3c0c6b38d69007a0f5c4d8804d0246050409b85091e5a09447cb404d89de00d4722800d1e9a35a4939802b019e0d8c70485131f2901260008f930062011417e803b1f22001c44d8ddd00121c1419680d118250006018800107e6109c6b48d67000200c40248ec307e600ec7c88045220e3e6c1f4800d1e9a001c78183cd079e11a42328f97097610ac277850500963cb409c811c8097032409481cc808b098c0228f9280930f4484f404580620fcc7cc8219000e3c0c01a8e45004e00ec7c88063000211a402680a31f2e08fc1f380451f1a057466080b110fd011601883f31f32086401a803b0002022c8238f3f1982274a01ac0ad006300347a680eb001a3d347c78e4500620d740778f948063001c781803b1f223e3c99387750dba02c490c402b801a3d3401d8f91000e3c0c01380b3009e1b743c48413076a0edc7538ec2801b00ac02c8ec3006200340228994801b) (q (ReplayFast.packedGroup 6 0x42a20fdc557142107e60c381c483ef196c32c835083e3196c32e82ff07860cd2045c0430cb61aa432e86a5038a1844695833507a2022a0f2c5851421077624780f119dd07662fb8c6883ab1c2c630413d827a43ac5cd827113ad074e08c80b4839b149c46641cb8f7e0cda0e3d2ff15b504f65fa813d17e504ee09d8568827b002c43785d9196e198c58540c18d6e093c060813c815702ac10f8272837325349888b30836f002c23a9251052505be23b816e82e706b43d7905d0eb605ca0d8cec70c121a1201dc03b08ea437a0d0d05d0bb206c42d2419da0ba387c2a641078932041a0c5c64b1579053e2f2814e830b418c3158cbc82ef0c648068537089e1552023c4cf008e01620b7c479184d05ae0d6800f801e03da0b4c6151b4d05662a88f7e82a746b46598a46829306d42f3816f0c5218ac2a39207089503ae2f18657081e03aa092d19b0309043626284e505d103060238148816b02d40928c4e816b2b4c05a85a913f502d605a8be10182311418e80c1188a03440d68bff18ea043462640b5824a313c05a81af188902d64fd8125189e16b405a86750fd21cf45958153035a495c5694153965627ec0928c4f0b5a02d433a87e90e7a034456992cf0ea229b460e86ed02ce2522096c5bd104504964fd90eb024902d64fd812d189e11dc2d68479183a30fc44d8ad3019606bc6228325016a2ffa096c9fb08e2086c092c271176d030656989fb115e1884312877280af03943188057025a03047af80c320f63c44092837b1da63c4469786e50e2a3f240798fcf192a055c2348fd0825b3eec31880c31f92030483d805701e63f3c1aa89d701ca3d7c27b8ed31e2204941bd8d2f0dca1c54138808e824b3b4c109821f1dd245cc7c1411d81161722083ce4d1ce21594741410191ba09ac47640eb8b2a07bc40c40af81064b22052cabf11ee01bc51340938c7219042528401001616040dd871c80ef1acc05740618912086a016c5650059012e23f889b00c2146423f804b064a00ac6a192b500ea042c18c936511361cfc06784cd109e2074072811d01ce01dc07592f701262fd203bc3190bde033c21b865d204a11b403987670c4e05da030c4cd0096033c23f83250056350c95a80751c120c642f793650e7e10dc32e85010a12047403084670ece189c01040618216373c60780cf00c203ac97b927f17ea01dc3b7877d1826313c6388085872e049203bcdc31b7e0d546dc40618216019469082e325ee49fc1728bf48097012c6a185f1113611fc01580611d320f0c1d2851880c300ac39f804b1a86018408e847f019e4d9418a806505c60a2403a85f1099a042c93f81010a72054a030c075009617c406784cd0cba0f64280810b00c101d6347883280c3133439f8d4326ca226c23f80cf233e047434a806100d20274449406180960c542f8802b086e1974193805f05ae49fc080866b033e06e2025c04b01c60a74025873f005601d422880a52532018408587bb010a01dc39740859a22033c04240eb819e1fcc6818427208e18b2042d2ef0196047455e8275036d01de16b927f01ca0212030c73f0216018203ac04b00ea00ac94c407582d23acc025802b1eb201d47ad83b700ee02947ab8355090a3d72052c2fd252d01d601580751eae1b7c21140759eb200ac21181691d66012c23f8f5d01ca01d4719407797da06bc5eb404b890a00ac39f8de5086e05a444d80a5023a115464180cf01d6262c0ac846f241e18fc55e8077009621dc08340778e5e1fcc4c5809b01e204b41e2810b24fe16fc03b415985fa0d3c1988043045e4bbc63787bb039a0562075c29d01d504b616b87eb09620b92075cde5075e00ac21b873f02d2226c052804b20d203ac096816b0cdd012e015873f1bca047406784370a52041c01b866f05fa11bc31f8abd03aa12c479a8fb31eaa3ed47d88f0b1d9a13cc1f3804a814b379444d84ed07fe412439f818b0056047487c843708aa0f240b4810b014a03c45fa810b06b21fac0cb889712be162c15440a58a5202944988937129e102c7df416982d2039c39f884f1a4200ac242929702d70bf41e9872e82d31cfc6908065005610dc44d84851556205c6418f1b007a412401082fd241e1cbc2df819682a7033c21b865d0cd622d4140819d12a104d64698234825b1214067937b0d56476a045d1770479021e508883e80570c7c190873f010e120418d80cf005604b4117808b0436054c0b5813502d21aac0d0823482d3360c2409369019e0c6c39f8321025a054c18f802b045e022c240821b02d604d40438169034307d40d38a3f18d631c40dd87fc82d3033c11a869f22b5056641f8c6a826b10ec35581350469054e01583110642148a045c02b06220c84067816905961cfc24081530636068495a8169003604b4015831f086e021c067865d011642ec83b82350d3e1aac9b4875902b224f429c828f09d905665088158811708bc334866b011506860b4812d00561cfc0e3866b0341071e44d80e71bba1cfc18d812d045e10dc07180e5099a021c067865d038e41dc34f80fd03ca28620d0c31b02a64ad4117831f0cd2022e0458c6e82d304b41888169122e41020b4c12d0622114c0e541358d5608f4108809907a904b60158311063e0c84067812d1a6613ea096c087063e10dc190865d192619a432f831b0e7e054c5bc81ad063e) (ReplayFast.packedGroup 6 0x19743528037065a0ccc17f907b07b1014606180cc8083005c32d865d0082369c028813d00a60d5c9c98d9c80a706ac028c01700a236cc1c78cef002d01460b48041802e196c319862f0cb200941c683751b66079400b8025071a36cc10c825d2005009632d86590b86196432d857c802f1964045809100a6155c02080250cb61aa43528051038a061c0c680b90162005c6ba8d3121961b4c02a83531cfe170c6fd40178162038409e86150d4a1aa432d81c5030e063400b82390c22155c02a86d3219634c405540e18cb619641a985c305d902e604886a50d52196c02881c5030e063411c86590116014c2ab8041004a328464586150c1e34c46558caf0e4e170c2b8877506a602e2045c09100a6155c02080250cb61aa432c86a50116071411c80e11942322c64881e91956170c1a98cab0cb6184432e939b070634b46a08c99194e32741da934521f61e1407686c11901038635286a90cb607140c380170472184432c80b103e6079c6ba8d7d0b8602ae1a98d7d0aae196c32e87051a5a35046b68d7101064304070877519d21b7490c409180a2066c0218d2a80a31964020808b00a6155c012865b0d521a9404880ab1942322c30a860f1bee32ac65787270b8601442b8877506a608f405ccc99268a365a055c0530cb2010404580910aae009432d86a90d4a02c40558d750c2a183c6be8d7f0b8601442b88353047a35b418486d30ed643046968d708157014c32c80410116024401485570cb637dc38f90cb0dc21b4c8a483531cfe02ac2e181eb017102462ab8041004a321469d8d51090e18543078d491aba15c46b0408b811632140f38d3a811707b40b8405180a6155c32d86590b860d4c04580410aae183c0288c851a76358424385711a91022e0208025194235d46a880b103ce38546fb4053804a196432d8a110b7637ec30785fd1c150106012865b0d52196435281cf008216ec5088ffd195637ec029808b1aba08d40f6810f12e225bc307858e8117196c35486a5033207e2029c65b042607146ae82151b21010602080250122010408a80ab0116009402940ab804a196c32c83530b860a42029c65b038a155c02985731bf6376c6ae81ed24c9014e32c865b008a0b7c0e2855700a6183c6b081ed00520a646ef40539bfa37446a8824703da00a402986d30db61dac39c93450156378c6968cd4822b010401285770af6031e6fd860f1c15022e0208025011602466558573195e183c650408b808200940458dd11bb615cc3078dde811701042ab80250d521a9406385731bf60a44045823d1aba34b40148053012237b2063c557004a196c319862f0cb215fc2e183530d521a94045823d1a5a031c6a88de300520e8402940c78c1e35846f8802900a6024608b90c080a3196c03140418aae0094020860d0c2a37f42bd8dd100a2022e0218d5a80a307cc058865b0d5219643528d51005221346f18d2d19aa08f410f80c7021d010601286151941009e2c68160804b08240128e3d1bce07dc1048025194e022c6ab802906d637540208d470aae0242012c08b004a01042c581f706d608249c6814302a2014410883530432009c014805303e21b6438a8d07024602fc09f8d27263e0a346eb4027824602fc1b5821106a608646a481f1004e339c09f8d1b1fee1b6438a828d263e3562012c1ef02860544045804103ee0dac08a8d49197e00940f841158d4a1aa411e865d06a6196401480530daa1b840f88ccb043e04540918d35045e064c67841f18cb619640fd8d4683df050c0a8808b008207dc1b5805104220d4c1da841507a202c40f981ef1a9232fc0128e4a83df00a402986d50dc242a46658d470aae15643038cde828705440fb83530116050c1da83c307a235340fe8cce82870544045804103ee0dac028821106a6086432d865d028602fc696803d1b9a353419a802900a60bdc369876b232a45046f8414382a2022c02081f706d6014410883530286022c11786a50d5208f432d865903de043c65f41ef808207cc045822f0cb224520a1c0b10246050c6a68ccf03de0c248b4811482871a9c32d86a90cba0bfc0f8844502850546045804103ee0dac02882110d4e196c354865d041e327417f8d2d078607c4222821702871e440a181508423162c319862f04ba15fc9c4420f808207dc104836b0422086410780bf0145083e10781f706d632640458c8506a6010432d865918ee085c09181150dc643ec0fd9344842f321463b821f0d4a1aa411e865d0cb234d4117819318f5083e0fb836b19320be4104821101163214028835300820ed41e88c7721521b8c87d902f268a32bc2ab825d0c0107de0fb80408413010432d8659091e0d420bcc65b0c6618bc32c857f142102469c4804080a301042c5865b0c6618bc32c81e4808302441be80910412083c048808b008205e41bf805080a707b4029405186a635746ed81ed016200a402886d30ed64d1471e8dec82f30dac048404181220dac02040b99aba196c35486590d4a08f466d810f0b660ed48544041841e02441a9808b0d4e1aa434e86a5042e35746ed81ed016200a40bc8e4b017237b402081f0842f155c9d742118c5e18d41fa846e841f33f40738c908123022c32d8659041e170c6ae81ed0cb6197419683d1076a024466d420f8cb619642e18caa84130dfc70141ff82f202e20fec1ed0c36)))) (q (q (ReplayFast.packedGroup 6 0x24601280ab008e010400586510dda024438387e9123e25640db8c56804b02ac01d929d008e0104005802501ee1bb404887070fd2262420d8ae481ef03dc07c8a8081ef4a74980800b025d02ae01d804100161c1c3f4929d0ca21cf4055403ba6020104005803b01ee1bb406881ad019204cc2b4905c81ef002c02387070fd21cf40488651123e2b9496281b88077011c00580250e0e1fa4009800b0ca203dc3d7803b034203f207bc73d01ed03e613588b08193002c65b800f22d50246592800b0e0e1fbc3e487e70e8e1fa49808025124a0244617862903a20a5a055c17301a1011e0648041064a010402392c10192009432880ab0fd21cf43d780f78c4a1a1c54092dd22d502ae00586710cea0c7430c80aa808f0324020804702150326064810d0215032602080d1035a009463a80c90bc603dc4388a9481ef178c07b40c9962e032460840f7801603da020c1af18d206bc0b14025804a03e409e84790082025207cc9a301f201740d68025063e27c423a8622808306b455240258216041c0128a050d6e060c005874d131a03fc20f816b045d0096083810b140a263401280ff0a82010411740ff827a02542d380fe820f041c0858a0501f2292c023822f035a263432883bd050a1d144ef8692820f04540858a050d1e05841178107131904560858115140a009415e868f100608bc4c6804193c649744bb89a311be01bc0208fc3154e27c208ac10b140a263408a8025804a15042d941158d6e4b6c1178107801603fe0d68569134503f601d819c8187075c05a40c1908a245a047c4bb016902168c680b480b330c40e889f080472dbc9048ac68007008c0018d8b010a0cb2011c0030d6e060c26885ef00b21bb4127811501fe030403c82a5084e122c28640038d6e047c268849d0fda106472180030b16002c0118059049e4614911833b041a06ea011c11f09a21fb42a08d8b0006002c0d28407203e230c63588f9121e28640da81490cc23462001c6b70a8213440c183531b1613bc162812305be030c04787130d76041c001867310ae016401180fd066a007c30885311ee9041e09184ef05be030c047871321f613443f6835303061adc26890211c7a03f41b58e711cee4d142ab816d0bfa041a061c4d10fda1adc0c180c3204203f471d40c38d6e15046c5818309a20b1416f800301860164091821306a61fec26880db01fa0cd475e8611045a3d2c7a982410f9505960be890c8227044c44592c68227088c8fb870920ae044c14541638016176434387de8107058c0418c6a82c71a1c61b86550dda258c2ec8ae70d261d149888b3e81072b9c2ed86870396492c0418a1882c317c426780c282a3237c2f48431032202d209ac6ab128501463438050802f005c09a4143802e1d9a05bc017016d007600b801c827f005c417413b802e059208cc0171525045e00b8e9c822b005c21940fb802e4a4207ac0171a9d03ce00b888481c3005c99840cd802e3422063c0172211030e00b90448173005c83b40b1802e440a057c017033d02b600b86b0814f005c3264083924231c202bc017005610dc5c24015812a0054012800b01e2154402b4015804a0c9404a8025027a029c18c85510312108c00580ad010611c40cb9369086e12943578015002e11b48384083815a009404a85510312002c211808301ea3fba041c095035a071c00586750fd21cf470f8083149204cc65b40ad804a02542a881890016108c09e8e611f920d8c2428fce814f0cac0124095804a1d4401280d1014e1bb4005813d012a004c0b7929d258246e204ac01702160b1406884d70bda002c2198a93030622dc31c8641016a1d4c30b80ad0672468c4568095067611648a185b903be1622056c4770d9a38b2055c13d08ee437c4aa40a7804a03441928025001604f405380ab0d0e11dc33a8ae30fd102ae592813d004a002c43480a795ca30d400592b90ce21f9c3a387ef0eee1fa439e810b01a211dc0b3890b11b64b3c13b85a5008e2534208884b06d2078c14b4091964227b461785b90acd022e26480b48107187c3318285152900960858025062619b41a881af1672018c2b44025862606bc09e8025010608bc0d6808b08f22cb410e8568811708bc0d681af1c3e2ce2041c083035e0094189813d0116134c59c8a0d0b5a06f2045c1af2031020e0128313035e04f459c8c55141a11e480087e90e7a022c041816302f630b4813890d2642032c05a915702322e0a045c13d141a315480087f10f6a1fa43c6873d0b5a11e4331822f181606b487484af242e057c5c180cb0e7e44ac6168e2d0169021600b81830d6e1e2a012c02500161adc18981af027a2ce433186710fd21cf40428c0b006e256c0574085835e2ce4331800b0ce21fa43bd8c6909a2060c42986b70586239c16485d71706021405a811902fe0a9c05340258d6e0b0c18981af00162ce413b86630ad245440d680cb0d8a009411740558b2e04f2029c40d027901462ec8184808317fc09d4037802e02b2012d0091845005e020865b0cb24eac1a88025002e03ec01b86a70d521a7435281fe806f196c32c80370b8600dc00b838f01e236b201bc03700a601540288e0480ab005c1c58037018e00dc00b837902f1014e00b80f30cb619641a88e0280a318347014037802e03c401b804183ba005a01bc041002e014400b86a70cb6) (ReplayFast.packedGroup 6 0xc01381d3030a033405581091d96194c45d85270ca6374c1c9811f082e0dca01bc02703a6033400e802703a606ac01b80ab0ca6176c9bb4037803a011c01382b104ea074c08481ab0ca6415c0558285117606b43a0811e804f020c268801d03560b040138037056e0ad40fa804704ea02ac293816501461f4c82b817d24361f6a01bc08300f2016c01b85091219016e041805b09a20b043c8405b810600740018079030a318c0138ecb0582017c55e82db0c7e192412d804704fa016c055407981060594041817d0106000c26882c1029a01e43f9807f084e4692051c0c5023d01fe04184d10fb60b0401c807f00063b2c55e82e30c7e1afa03fc43f0106000c76582c121e201fc02f4027810613440138095839e02d2013c08300063b2c16084d1012a05340518181004e062c0f540a389a20b0415b82b50406192c6c781e30169025604180031d961344160807f00f2028c0f18095010613440018ecb00fe028c03c82c1004e087417140a3816a076402f40278106000c765801d01b606740d582c103c6316c63180ab031248c418680a3157a096c31f8589004e073206dc1750107020c08f8115003a06ac32980db0242075c0c481cf01de07aa090c083022a02ac08f8397003a06ac344811f0ca61f5206dc1d30212020c00e81ab01561cfc06bc11f042e0432041c73f010602aa02dc1a50322047c34391a101ad013e160926c803b064c001801d03a6075c113804f02fe077c644401d80061bb400e81c1023d007637680ab02c2007439f86ed09b2016c05540cd8862043202dc11f021a00a667f8d810241007639f80030dda0074014853b015608a40d240298cd606940c885fd04590076376822f25ca1bb4001822f033e108c11581a5003a0b7c05585ef0582048c347817b01b648940668f7b00b6047c1cb8f851fd63d9c73a8157005207b41d140cd819a321c2a88102845f08ac29d81a4845b108c0cf85570b8201547fa401d803a08ae05586ed0453047c0a487d101210076350868f034a007411441c1881e045200ec53b038206fc3768551003a330a114c1a50dda17bc160868f117e05ec11a823d05e201fc15580cc814b02947df422783ae074c16081ef016a01ac185879100bd07be0e981d703dd05d60e98164805f061c0174161872e047a030c0610b7628441138161032217f47064061835606740a481a500c205d4023422780c206ac0d2810f0b9e011a110c3970155087e42e8148843b07640f541838bca017205fc04701a603fa030c0bf00c203fc030818301a6011a0c1d17f021902fe3d080cb0916060c16286b705e24b2445680bf0d6e13440c184e9058a052c429938a82773b3c10f8f7e814b3f1c2538f3a8013162c00484830fea039c088400980120c841958350805f20c4052400984420c9418f802f2042002438c83f5084e04ec05f85c5003104ee110831f064a0024017871907ea109c04c821d0a66162c45a8d17027500261108319005e08642c589b724460022110c1ab0b420522017c22106a2089c10e8321062208642c58437127a19ac0fc81cb1d6e008405c802e844f08741fa893d04420d42112c11f01fe01bc02e4223835606d402341339f4a04ca110c31f077d087610e831f044231942cc8a0c844316842c68a12843b01540fd8a12811f073c0474217886208a210ac353067908461a98342827b0d7409e420f86b604f2106c411027908261b1813c83ff0d9c09e41fd88e604f20fdc5ab027907e625184ec83ef128c1d841f389461b420f8c4a3216102d625e80b483df12fc05a41eb898202d20f3c4c3016907961d480b483c7139c05a41df89d602d20eec4e50169076622080b483af132c05a41d5898e02d20e7c43d0169072e34680b4838f154441641bd87e23cca0ddc86109d902de34780b68277191409d41b9890a205a0dbc657014a334a0b6c6c702d905464f889a302a226320d8c2a9015506be0d8905301f1008e205813c8017002c01141ab801631aa041c00b0105029600580a48203002c0804031801600c20d2c00b18dd043e005810e8343002c48a419f8016177a0cec00b0f75065e00585448327002c53e4191801606ea0c4c00b1b9d061e0058a5a830b002c44a4179801622620b9c00b10b505c6005882682df002c460416d80162c520b5c00b157d05a60058c0282cf002c49b41638016253a0a4c00b143104ce0058a70825f002c424411f8016304a08ec00b171904560058c5e821b002c61b410b80162dba083c00b123503fe005896281fb002c4f040f9801625d207bc00b11ed034600589a08193002c60740818016020496d8c6a8157002c6384095a296028a048c00b167d01760058a82808f002c5734041855e0b6201dc1d903a900961388afe802b41ec08e400f858e0a140d681388017002c00a802b001e4c04020800b002a0c6c06881ad25760322007c0410016005418d809101a1002e0208047004a00ec04a86870016003c82e8adb23fa46e2007c041004a00ec04a85ef00ba06b400585d9001d02562f7805d035a002c95c8ae50ce21fa439e800f0ad20a2c590813301a61bb4485405d917e025201dc041004a011c01d805d012a2b940d6800b01fa003a01dc68700820094023800b0bb200ec02ec05d012308340cc88bc807719b480891b8804b011c005803b253a00940488a7f10c5)) (q (ReplayFast.packedGroup 6 0x157c35589a48063388c78b81ff1e3100ae00b855f0aa200ac1928005023d00ae01f803100560014004801703aa1a2444d8325033e00d456d8657026a012a01ac0050012005c0ea84d511360c940cf8423026a1a240db8034807f001426a80fe8057001435784d50d321a843558325086e3d047538d55046a011c17881f50cae42141558073005500c6002801703aa135444d8325090a00fc3f08030807f1a2407b816702c6195c01ac2210fa900c60028017113600241928423033e00c426a8035007e06943358835023500fe0028009191900d600b800511360024192819f08460a747678f3b02523c32018c4d50d5e019c032817103521b22017c13f208607e200bc017000a0c64017816f0a3d00be21b80050012005c01f873f064a154c2a881ad019649744cb80310b9617ac04c809b00e618140d28189032201540178ee08063005c2a88553086e0014004873f064a0c644cb8ce524ba12140d680cb012601cc0d28055009a00bc70d8edf041204f476e8d011db1006e3638090802f1cfc00b831901be039424283250d1e002400284370036019c979873b00e611ac2368e9f075a06f41fe81910a32067c7f38e7d027a3fc200dc0050156114c00b831901be039424283250196002421b803100364ba402f846b08da3d040c3808503ee00d4022804101fd0116343816d02d501061cb806f1db6385c09e8ed6806b001402e40318d0e0c64002843720824894034817902e207ac1cb8031025e17bc0678234806305cc32b84e0802f039c00b869b065600c40a38319004210dc33580b901ca001482981488063001400b86ad028e002429a8858802f051c0718009000a10dc192832b0632008400b80e70e7e0394018937d008201cc0d285c100aa06442fe8ee1006a0682020d0af003100c600480050bde08d491182010b820b7400c8918805703240204017886e0cac0a383190042191431f80170bde050a00bc005064a051c19583190e7e039407380210346069c9be81ae801b4d3c8274009800a005c18f800900c200ac0224009802e0c7c266800d01961204015831b000a1cfc061937d0d12011408781c50e9e00bc1bf80091d81005e18f800d086e00c407280df069600ac002810f038a1ba4027858b0432005a027c437006219ac00680df127a039401581c5000a043c374806b035600c4002802b001a10dc06f893d0cd60c6c0c381f903aa016c18880c7032e40fa018c00500560c6c0c381a5063e06ac2dd8a110a4a00c2026c22519b900c600281ab0ca6043c0e285431abe40f2006c4811b920754344802b0636001418f8187001a0714018804d0356021c0d2404d8902372434c8321086e0d2c00bc10301f500362408dc903aa1a24002831f035600ac18d81870b16043c81f4005886e120c10d8669001a005c7d4811102822adc754869903aa1a24027802b0b6a0c841b7837f070e015c7a087d901c203b49a7804d11c20aec70886c90e66001414c87631c0101362c5804c809f005c088800d0b7a005c21b848300ee483c44d8ea902223ea434c81c703aa1abc350800d043607e404d81b9095a04d40274077802e120c754800d02223ea434c81c703aa1abc35086ab086e086c17e866f007a12b411e804f8d12162c031804da07e380200bc07700f2033c06f843701ba013400686690906013c0608017241e039c879869f0d2a03d4035807f00f6489474c80b280ff3adc0678669023602dc11a407b83f207540dd40178906003403c804f01820d3480680cf086e19a407390f30d3e1a5485e8016809f01340068669090616f4027812c80f3120c10d815280d70284058815c80b7019c03581ba809f19f43509368809b40ac07386950056003433481c5090610dc18d87d90d7a1fd4070858b070e414c4e28497141900363348483001a01f42d885330d3e1a54351811102ee155431382cc801b10dc334848300b6157c9bd831901ce43cc3fa869f0d2a1a8c2a8804d0906086c02d807b063210dc06e855f26f619a407390f30d461fd42a58695014e0034070855101ca038c192937d009e414c03c400da0820034140407980364ba4171918305dd013e02d807b009e01e203dc319086e0374334806720824ba408d407980b6157c18c843709064dec06e86690436072c0f580e100d6489408b92e905ae12c4073892f11bd013e344843701ba120c10d804e80b710dc06e8325063e19a4241821b0d561a8434c86af099a07543ac84b308461a24076832b0632154422980f1269e0134046804f0d06384410486c8809f193c46588f111f60514472404d9336050c0104041834a0104055404b826605a201cc10701a6042a008c1490072024400e818300221a240268046808306443b04037803a004c01b8041003a17ca01bc68f023200da020c69f003a020201cc01d00b900460e9868f03ae00440358097013a027c76581ef02323222008c1d70022073c0f540118082012c34781190582075c056801d002202d4284814d0072016c825804f25e602640f2808880b70b048df807b03ca411c97b40118082012c0eb801d0582192c0ec904b04160eb4103807b1b1e00440a6404b83ae078c04a4041803a004a01bc01d0089009e0fe92ca803b02ac0138083000600dc02081d3021200740d58f470096035a01bc0830006012c01b82b303ea080c00e81ab0106) (q (ReplayFast.packedGroup 6 0x1eca006c005001a00942118fef1f4207f402c40038bde0074001805500961a8c17e86270a3d002e005800e8053001c0fd4021841a014c0184001808a000200fc03f000100260108001803a003c000803900a2010c014801f007a00340028271041a00d400481fd2042015a009c271002500060008013008f09c40074001801e00048cd8ffd0046203c0234001800207440054057a50e0a844b04025841a0032005c00b0049000e03e800280ab04dc001405190da000a027c00b04dd0136404800280971ffc0014047a1e6000a022d1350005010e3988002808319f4001403f8cf2000a01ec6b3000500ee33480028073199c001403780162be201ac00b175d00c60058b9e805f002c557402d80162eea015c5b1000500a62da8002804319ec001401f8d02000a00dc00b15f5005e0058bc4802b002c5e6401380162f22003c0070005004695980028013000c00980110b6e16d40048f7f001e00547e58017036a00ea00bc003002a3f2c00980110b6a2b842fb8ae4802b000c0078013002216d40048f7f03c23b8c00040118006338c00940098006004c35e80030012019c00980151f9216dc0e28213002e3f1c00d8fb7008647bc1f581c9039e06340cd819903e63e9c000829f002209248b3872d21f6085410882f90aca3efc3e18fca8037004c00a836f1f91005e00180131bba19a42db800911d23efc23481c5042600240098dab1f6e010c1f282f9039208540c6819b033202bc3b68fa7000212dc888824910010056001818f0025002600188230006004c2db80151efe018c00a8013001e0024000838702b5002600180130d7a002406781248013000c00a8f7f002616dc25086bd0d3e1aac2f886810bfa18f47e581db0076007c0da802b00122b9200ac003002616dc4228611008600840cc8015253e003a00ac3870027000c24880030026199c43686810d3e1a8c00b907b002a08f4001801310da005c33386810d3e1a8c00a8f7f20f6127c7e281b3027607f40028260802b00540e24017800a000c00987311f8a397409e8fb70aee00048838fcb10da155c38289b11efe056c01e91171d9e432c36988508027000c7e28017000a37fc00d8e5d03fe3f24811870507fe2984350808f014a000c53086a31bba4d3c0f992830272004a00dc0170c62026c81140179f8a3edc09e8e5d20f63f14107813d1cba3b3c318800b1f9236946d4875f0b7a3f2c0ac8551005a00047fe812702a5004600f92f3040a0aca007c017131a003c0088a0d0bc221aa008c003131a003c0698011140a001c0fe8051142d003e00589c7001e033c1368976801f000c46f8011131a285c00d8007141a003c4bb8013017626d2007c003142e0044502898d11be27142ec801b000e283432b86c30f7a415c01489e3081e1f3484d84f9050e0a0c2c5806d001e1fda014c98d017a268a00dc00b138e0044502801b11be27144c68657142e1764349875703fa0834028904d0196057c0a581091346273c4da802703a5008e00581528037006c01488de8037002c001801d0d42008c0aa8a13131a034c35786ab002228144e386571cda28342e785e100360ee40d689e3057e20a404540238016263406986af0d56004450289c703fa008c4f1808b0d12206c089879512ee1d14074402383fa008c226906b09fd00a60088a0509ae075c4f180290bc6009a014c00303ae007435081551cda284c0958a0c803b12440014011805e283401489e3131a0074008873f13e10046001802f141a00a44f1898d003a285c9308e79080e136400881dc805f000c003801700061acc017807d142600a44f185e300622714703403180aa014c36587a5142d00be24480028053000c00586b3000a054493083c300ea03cc0a9401d91be005c00dc5e710d5005e00289f0801b002c5df82711409002e875800280132a54570898d0fa22b02001c005008e002400680030072002a006c0170019002614f80030012002a001c031003a04740a48031003a065c0c980030cae006c2ca82230dda043408a811f0122070407585f5015600a40ca802e8017006c143800a8063003402e8149029e0472017c68b0ff2449c361878f0ede1df401381fd1a4a14746f4844d0faa0f0487781570152136406a8393072a138c21787a903ce1b84084938300e100ae0f58c5b016900a6055891f0f8e087c0d24017802e00140864017802e006e2ec80aa802f062400e804701fe034c00d4011872e00a2006c047001a004c32b80ab006e00442f686ab0d3e1a1c002848b02fa043408f851b026213640ee879f095500360c480470cae005c2f286c320ae00344508090802f03e40c4800d008e036402e400d800a002605f810c800b0014006800906a2001400681b1035500360048005002e226c1928423033e00ac2af86ab03aa0cac18c800d0aaa00d405581f71fda14d41cb8178801b00fc00b83190656157c0ea86990e7e00ac002800911360c940cf8423001a06fc9a7802f244a3d247f984a71fd9003601f8031002e0cac2af81d50d5e1cfc01580050012226c192819f08463d0476e81c3001a07c408081291e9100fe01f80170abe1a64355802b0012001402a81a5132e246201fc2190632147a018c0170abe07543448005090a00ac004889b064a067c2118f1900623c5c1078f15020a3c140f4804701fa210c0684035802e) (ReplayFast.packedGroup 3 0x5000600ac00780010025001602380170006162c0068549001d00060238011002e0074011800b0dda001c0028a9d00020062002c005001e001c023802300161bb40048037006a178c26881d7004e006a004c01d000a000c00486ed0bde001c16380350aae07440928033009a2a74010842303ae3e7c0fe80310fa200b2005c005001e002c023800d009e1ec400a401d803e000a008c00d0092003a001c003001b003c138802e8007011c00186870029000e00788af001e000c1388016800700440078029000e00ec011800b003a000c91181db001a17bc02086a30c4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34878 : (runProg 6 (evenMask 217) (s34878,get4 s34878 0) p34878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h75 h76 h84 h90 h98 h107 h117 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s34878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1050,(R (R Z5174 u84 84) u117 117),Z1050,Z1050⟩,⟨(R u71 Z2022 71),(R Z5734 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6690,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z291,Z4393,Z291,Z291⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u107 Z2270 107),Z5970,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3120,Z6880,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z590 76),(R Z4956 u91 91),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5443 u91 91),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2482,Z6240,Z2482,Z2482⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩,⟨⟨Z799,(R (R Z5078 u84 84) u90 90),Z799,Z799⟩,⟨(R u98 Z1857 98),(R Z5573 u117 117),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2661,Z6448,Z2661,Z2661⟩,⟨Z3689,(R Z7527 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4096,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u24 Z1089 24),(R Z5198 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2074,Z5769,Z2074,Z2074⟩,⟨(R u57 Z2942 57),Z6735,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4584,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1459,(R Z5341 u90 90),Z1459,Z1459⟩,⟨(R u76 Z2288 76),Z6010,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3202 126),Z6918,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z4983,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u98 Z1753 98),(R (R Z5469 u91 91) u117 117),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2506,(R Z6312 u28 28),Z2506,Z2506⟩,⟨Z3501,Z7298,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5100 u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5602,Z1895,Z1895⟩,⟨(R u56 Z2679 56),(R Z6546 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3737,Z7625,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4192 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5239,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u121 Z2126 121),(R Z5824 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z6805,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4732 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1536 126),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2346,Z6048,Z2346,Z2346⟩,⟨Z3322,Z6957,Z3322,Z3322⟩⟩,⟨⟨Z692,(R (R Z5020 u63 63) u127 127),Z692,Z692⟩,⟨(R Z1789 u43 43),Z5509,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2581 u34 34),(R Z6362 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3568,Z7364,Z3568,Z3568⟩⟩,⟨⟨Z909,(R Z5121 u84 84),Z909,Z909⟩,⟨(R (R Z1950 u34 34) u46 46),(R Z5639 u117 117),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6584,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3782,(R Z7755 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4324 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1177 u88 88),Z5271,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u107 Z2226 107),(R Z5853 u117 117),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3020 57),(R Z6846 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R Z4921 u90 90),(R (R Z491 u73 73) u90 90),(R (R Z491 u73 73) u90 90)⟩,⟨(R u24 Z1614 24),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6100,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3373,Z7036,Z3373,Z3373⟩⟩,⟨⟨Z761,(R (R (R Z5053 u63 63) u117 117) u127 127),Z761,Z761⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨Z2630,Z6398,Z2630,Z2630⟩,⟨Z3615,Z7457,Z3615,Z3615⟩⟩,⟨⟨(R u24 Z971 24),(R Z5146 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u7 Z1986 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6652,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3835,Z7796,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4049 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R (R Z5179 u84 84) u117 117),Z1070,Z1070⟩,⟨(R u56 Z2036 56),Z5741,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6708,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨Z296,Z4421,Z296,Z296⟩,⟨(R Z1312 u28 28),(R (R Z5317 u90 90) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2274 107),Z5977,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6887,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R Z4961 u91 91),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5452 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,(R Z6256 u28 28),Z2490,Z2490⟩,⟨Z3454,Z7114,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5083 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1861,(R Z5582 u117 117),Z1861,Z1861⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3696,Z7566,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4120 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1109,Z1109⟩,⟨(R Z2080 u120 120),(R Z5775 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2946 57),Z6764,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4648 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u30 30),(R Z5346 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,Z6020,Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6925,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,Z4989,Z657,Z657⟩,⟨(R u98 Z1757 98),(R Z5486 u91 91),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2515 57),Z6324,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7310 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z856 65),(R Z5105 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5611,Z1902,Z1902⟩,⟨(R u56 Z2684 56),(R Z6551 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3752,(R Z7648 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5247,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),(R (R Z5831 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4907 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6068,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3333,Z6978,Z3333,Z3333⟩⟩,⟨⟨Z700,(R (R Z5035 u63 63) u127 127),Z700,Z700⟩,⟨(R u107 Z1796 107),Z5514,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2586 u34 34),Z6374,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3574,Z7390,Z3574,Z3574⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5127 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1955 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2729,Z6596,Z2729,Z2729⟩,⟨Z3789,(R Z7761 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4332 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5285,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6852,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),Z4931,(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1642,(R Z5418 u91 91),Z1642,Z1642⟩,⟨(R u107 Z2432 107),Z6118,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z774,(R Z5060 u84 84),Z774,Z774⟩,⟨(R Z1844 u34 34),(R (R Z5541 u63 63) u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2637,(R Z6412 u28 28),Z2637,Z2637⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩,⟨⟨(R u24 Z977 24),(R Z5151 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6660,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3859,Z7828,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4060 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1075 u117 117),(R Z5185 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u56 Z2047 56),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6715,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4468 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5322 u90 90) u91 91),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5990 u28 28),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u62 Z3181 62),Z6892,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,Z4966,Z620,Z620⟩,⟨(R u98 Z1740 98),(R Z5457 u91 91),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2498,Z6276,Z2498,Z2498⟩,⟨Z3470,(R Z7135 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5090 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1869,Z5588,Z1869,Z1869⟩,⟨Z2669,Z6486,Z2669,Z2669⟩,⟨Z3712,(R Z7591 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u84 84) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5216 u91 91),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R (R Z5782 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),Z6780,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4680 u117 117),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1490,(R Z5352 u90 90),Z1490,Z1490⟩,⟨(R Z2320 u46 46),Z6028,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3210 126),Z6933,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5000,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1761 98),(R (R Z5490 u91 91) u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u57 Z2524 57),Z6334,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,(R Z7333 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z875,(R Z5110 u84 84),Z875,Z875⟩,⟨(R Z1922 u117 117),Z5625,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2694,(R Z6560 u28 28),Z2694,Z2694⟩,⟨Z3757,(R Z7735 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z164,(R Z4272 u90 90),Z164,Z164⟩,⟨(R u7 Z1148 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2177 98),(R Z5839 u117 117),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6819 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z457,(R Z4911 u84 84),Z457,Z457⟩,⟨(R Z1579 u63 63),(R Z5395 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),Z6080,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z704,(R (R Z5041 u63 63) u127 127),Z704,Z704⟩,⟨(R Z1814 u67 67),Z5519,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u98 Z2602 98),Z6382,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3591,(R Z7424 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z926,(R Z5133 u84 84),Z926,Z926⟩,⟨(R u98 Z1963 98),Z5653,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2741,Z6634,Z2741,Z2741⟩,⟨Z3803,(R Z7766 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4356 u91 91) u117 117),Z268,Z268⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5296,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2242,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2242,Z2242⟩,⟨(R (R Z3093 u28 28) u64 64),Z6867,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4939 u90 90),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨(R Z1656 u88 88),(R Z5425 u91 91),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2459,Z6142,Z2459,Z2459⟩,⟨Z3388,Z7064,Z3388,Z3388⟩⟩,⟨⟨(R Z781 u12 12),(R Z5068 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u98 Z1848 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3647,(R Z7491 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z986,(R (R (R Z5156 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨(R u71 Z2007 71),(R (R Z5701 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z6670,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,Z7845,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1080 24),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2061,Z5763,Z2061,Z2061⟩,⟨(R u57 Z2938 57),Z6727,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5332 u90 90),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u76 Z2284 76),Z6002,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),Z6897,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z635,Z4972,Z635,Z635⟩,⟨(R u98 Z1746 98),(R Z5465 u91 91),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2502,Z6292,Z2502,Z2502⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5095 u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨(R u56 Z2673 56),(R Z6535 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3727,(R Z7595 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u88 88),Z5224,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2115 121),Z5818,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z6789,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R Z4707 u63 63) u127 127),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1498,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1498,Z1498⟩,⟨Z2336,Z6032,Z2336,Z2336⟩,⟨(R (R Z3315 u120 120) u127 127),Z6941,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z681,(R (R Z5011 u63 63) u127 127),Z681,Z681⟩,⟨Z1765,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6348,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7356 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z884,(R Z5116 u84 84),Z884,Z884⟩,⟨Z1934,Z5632,Z1934,Z1934⟩,⟨(R Z2713 u120 120),Z6573,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3775,(R Z7750 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4300 u90 90) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),(R Z5264 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2220 107),Z5845,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4916 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5401 u90 90),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2401,Z6092,Z2401,Z2401⟩,⟨Z3355,Z7020,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R Z5047 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨Z2619,Z6390,Z2619,Z2619⟩,⟨Z3609,(R Z7447 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5138 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1974,(R (R Z5662 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6644,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3827,Z7780,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z287,Z4371,Z287,Z287⟩,⟨(R u57 Z1242 57),(R (R Z5302 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z5956,Z2259,Z2259⟩,⟨Z3115,Z6874,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),(R Z5432 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6162,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3415,Z7073,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1853,(R (R Z5565 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2656,Z6436,Z2656,Z2656⟩,⟨Z3663,(R Z7502 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z1044,(R Z5170 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5716 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2832 56),Z6680,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1051,(R Z5176 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z5736,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6694,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z293,Z4400,Z293,Z293⟩,⟨Z1296,(R (R Z5312 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u107 Z2271 107),Z5972,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3121,Z6883,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z591 76),(R Z4958 u91 91),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5444 u91 91),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2485,Z6244,Z2485,Z2485⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z800,(R (R Z5080 u84 84) u90 90),Z800,Z800⟩,⟨(R u98 Z1858 98),(R (R Z5576 u63 63) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2662,(R Z6456 u28 28),Z2662,Z2662⟩,⟨Z3690,(R Z7529 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4107 u117 117),Z35,Z35⟩,⟨(R u24 Z1092 24),(R Z5201 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2077 u120 120),(R Z5770 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2943 57),Z6743,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4588 u63 63) u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1461,(R Z5342 u90 90),Z1461,Z1461⟩,⟨Z2295,Z6011,Z2295,Z2295⟩,⟨(R u126 Z3203 126),Z6919,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,Z4984,Z652,Z652⟩,⟨(R u98 Z1754 98),(R Z5471 u91 91),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2507,Z6315,Z2507,Z2507⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5604 u117 117),Z1897,Z1897⟩,⟨Z2680,(R Z6548 u28 28),Z2680,Z2680⟩,⟨Z3738,Z7632,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4196 u91 91),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5243 u117 117),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2136,Z5826,Z2136,Z2136⟩,⟨(R u121 Z2959 121),Z6806,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4904 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1541 126),(R Z5375 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,Z6052,Z2347,Z2347⟩,⟨Z3323,(R Z6961 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z693,Z5029,Z693,Z693⟩,⟨(R Z1790 u43 43),Z5510,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2582,(R Z6364 u28 28),Z2582,Z2582⟩,⟨Z3569,Z7366,Z3569,Z3569⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5123 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1951 98),Z5641,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6585,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3783,(R Z7757 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4325 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1183 24),(R Z5273 u117 117),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5855,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u57 Z3022 57),(R Z6847 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4922 u91 91),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6108,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3375,Z7053,Z3375,Z3375⟩⟩,⟨⟨Z762,(R (R Z5056 u63 63) u127 127),Z762,Z762⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨Z2631,Z6400,Z2631,Z2631⟩,⟨Z3616,Z7469,Z3616,Z3616⟩⟩,⟨⟨Z973,(R (R (R Z5147 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R u7 Z1987 7),(R Z5689 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6654,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3837,Z7823,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4051 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1072 u117 117),(R Z5181 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R (R Z5742 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u56 Z2884 56),Z6710,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z297,Z4440,Z297,Z297⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5319 u90 90) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5978,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6888,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4962 u91 91) u117 117),Z609,Z609⟩,⟨(R u65 Z1703 65),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6260,Z2491,Z2491⟩,⟨Z3456,(R Z7128 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5086 u84 84) u90 90),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1862,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1862,Z1862⟩,⟨Z2666,Z6476,Z2666,Z2666⟩,⟨Z3707,(R Z7568 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4125 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,(R Z5210 u91 91),Z1110,Z1110⟩,⟨(R Z2081 u120 120),Z5777,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6769 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4660 u117 117),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1484,(R Z5347 u90 90),Z1484,Z1484⟩,⟨(R Z2316 u46 46),Z6022,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3207 126),Z6927,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,(R (R Z4990 u63 63) u127 127),Z663,Z663⟩,⟨(R u98 Z1758 98),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,Z7316,Z3519,Z3519⟩⟩,⟨⟨Z859,(R Z5107 u84 84),Z859,Z859⟩,⟨Z1919,(R Z5613 u117 117),Z1919,Z1919⟩,⟨(R u56 Z2685 56),(R Z6552 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3753,(R Z7650 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4252 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5248,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z5833 u117 117),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4908 u84 84),Z440,Z440⟩,⟨Z1554,(R Z5390 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z6074,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6980,Z3335,Z3335⟩⟩,⟨⟨Z701,Z5037,Z701,Z701⟩,⟨(R u107 Z1799 107),Z5515,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u98 Z2589 98),Z6376,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3575,Z7409,Z3575,Z3575⟩⟩,⟨⟨(R Z915 u90 90),(R Z5128 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1957 98),(R Z5648 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2731,Z6600,Z2731,Z2731⟩,⟨Z3792,(R Z7762 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5288 u117 117),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R (R Z5862 u63 63) u127 127),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6854,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4933 u117 117),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R Z1653 u88 88),(R Z5419 u91 91),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u107 Z2438 107),Z6120,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3384,Z7059,Z3384,Z3384⟩⟩,⟨⟨Z778,(R Z5063 u84 84),Z778,Z778⟩,⟨(R u98 Z1845 98),Z5543,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2640,Z6416,Z2640,Z2640⟩,⟨Z3642,Z7481,Z3642,Z3642⟩⟩,⟨⟨Z980,(R Z5152 u84 84),Z980,Z980⟩,⟨(R u7 Z1995 7),Z5696,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z6664,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3860,Z7834,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2052,(R (R Z5752 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u56 (R u24 Z2894 24) 56),Z6716,(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4508,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z5992 u28 28),Z2280,Z2280⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6894,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z621,Z4968,Z621,Z621⟩,⟨(R u98 Z1741 98),(R (R Z5460 u91 91) u117 117),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2499,Z6280,Z2499,Z2499⟩,⟨Z3471,Z7141,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5091 u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨Z2670,Z6488,Z2670,Z2670⟩,⟨Z3713,(R Z7592 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4144 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1123 u88 88),(R (R Z5218 u91 91) u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u57 Z2091 57),(R Z5784 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),(R Z6783 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4688,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1495,(R Z5353 u90 90),Z1495,Z1495⟩,⟨Z2323,Z6029,Z2323,Z2323⟩,⟨(R u126 Z3302 126),(R Z6936 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5001 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1762 98),(R Z5492 u91 91),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2535 121),Z6338,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,Z7334,Z3546,Z3546⟩⟩,⟨⟨Z877,(R (R Z5111 u84 84) u117 117),Z877,Z877⟩,⟨(R Z1923 u117 117),Z5626,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2695,(R Z6562 u28 28),Z2695,Z2695⟩,⟨Z3759,(R Z7737 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4276 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1149 7),Z5258,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2180 98),Z5841,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6822,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,(R Z4913 u84 84),Z459,Z459⟩,⟨Z1581,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1581,Z1581⟩,⟨(R u126 Z2391 126),Z6081,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3351,(R Z6999 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z5043 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R (R Z5520 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u98 Z2605 98),Z6383,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3593,Z7432,Z3593,Z3593⟩⟩,⟨⟨Z940,(R (R Z5134 u84 84) u117 117),Z940,Z940⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨Z2743,Z6636,Z2743,Z2743⟩,⟨Z3805,(R Z7768 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z269,(R Z4364 u91 91),Z269,Z269⟩,⟨(R u24 Z1203 24),(R (R Z5297 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2253,Z5930,Z2253,Z2253⟩,⟨(R (R Z3094 u28 28) u64 64),Z6868,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4945 u90 90),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R Z1657 u88 88),(R Z5426 u91 91),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2461,Z6152,Z2461,Z2461⟩,⟨Z3390,Z7068,Z3390,Z3390⟩⟩,⟨⟨Z782,(R (R Z5069 u84 84) u117 117),Z782,Z782⟩,⟨Z1850,Z5559,Z1850,Z1850⟩,⟨Z2646,Z6428,Z2646,Z2646⟩,⟨Z3649,Z7496,Z3649,Z3649⟩⟩,⟨⟨(R u24 Z989 24),(R Z5165 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u71 Z2010 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6672,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3864,Z7846,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5193 u90 90) u91 91),Z1082,Z1082⟩,⟨Z2067,(R Z5764 u117 117),Z2067,Z2067⟩,⟨(R u57 Z2939 57),Z6729,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4552 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u76 Z1439 76),(R Z5333 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2285,Z6004,Z2285,Z2285⟩,⟨(R u126 Z3199 126),Z6898,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),Z4977,(R (R Z646 u73 73) u79 79),(R (R Z646 u73 73) u79 79)⟩,⟨(R u98 Z1749 98),(R Z5466 u91 91),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2503,Z6294,Z2503,Z2503⟩,⟨Z3491,Z7293,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5096 u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R (R Z5597 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2675,(R Z6536 u28 28),Z2675,Z2675⟩,⟨Z3729,(R Z7596 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4176 u84 84) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5227,Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z5819 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6791,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4708 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1499,(R Z5366 u90 90),Z1499,Z1499⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨Z3318,Z6942,Z3318,Z3318⟩⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨Z1771,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7357 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z885,(R Z5117 u84 84),Z885,Z885⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5634 u117 117),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6576,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R Z7752 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4308 u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z5848 u117 117),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4917 u84 84) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6094,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3357,Z7023,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,Z5530,Z1826,Z1826⟩,⟨Z2620,Z6392,Z2620,Z2620⟩,⟨Z3610,(R Z7448 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5141 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1977,Z5665,Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z6646,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,Z7783,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z288,Z4376,Z288,Z288⟩,⟨(R u57 Z1245 57),(R Z5303 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2264 u12 12) u43 43),Z5958,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3117,Z6876,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z586 76),(R Z4953 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1674 1),(R Z5436 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6164,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3420,Z7075,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5074 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1854,Z5566,Z1854,Z1854⟩,⟨Z2658,Z6440,Z2658,Z2658⟩,⟨Z3672,Z7510,Z3672,Z3672⟩⟩,⟨⟨Z1046,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z6682,Z2837,Z2837⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1054,Z1054⟩,⟨Z2024,(R (R Z5737 u63 63) u127 127),Z2024,Z2024⟩,⟨(R (R Z2876 u120 120) u127 127),Z6698,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,Z4416,Z294,Z294⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5315 u90 90) u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5974,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3124,Z6885,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z592 76),(R Z4959 u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z5446 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z6248,Z2488,Z2488⟩,⟨Z3451,Z7102,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5081 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1859 98),(R Z5577 u117 117),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2663,Z6460,Z2663,Z2663⟩,⟨Z3691,Z7552,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z5204 u90 90) u117 117),Z1107,Z1107⟩,⟨Z2078,Z5772,Z2078,Z2078⟩,⟨(R u57 Z2944 57),Z6744,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z334,(R Z4636 u117 117),Z334,Z334⟩,⟨(R Z1469 u30 30),(R Z5344 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,Z6012,Z2308,Z2308⟩,⟨(R u126 Z3204 126),(R Z6922 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,Z4985,Z653,Z653⟩,⟨(R u98 Z1755 98),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7302,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z5102 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5606,Z1898,Z1898⟩,⟨Z2681,(R Z6549 u28 28),Z2681,Z2681⟩,⟨Z3739,(R Z7643 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4197,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5245,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2140,(R (R Z5827 u63 63) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2960 121),(R Z6808 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4905 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1542 126),(R Z5376 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),Z6056,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,Z6969,Z3326,Z3326⟩⟩,⟨⟨Z695,(R Z5032 u117 117),Z695,Z695⟩,⟨(R Z1791 u43 43),Z5511,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2584 u34 34),Z6366,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3570,Z7367,Z3570,Z3570⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5125 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1952,(R (R Z5642 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2723,Z6588,Z2723,Z2723⟩,⟨Z3784,(R Z7759 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4327 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u24 Z1187 24),Z5275,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R (R Z5856 u63 63) u127 127),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u57 Z3033 57),Z6849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4924,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1638,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z6112,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨Z768,(R (R Z5057 u84 84) u90 90),Z768,Z768⟩,⟨Z1837,(R Z5538 u117 117),Z1837,Z1837⟩,⟨Z2632,Z6404,Z2632,Z2632⟩,⟨Z3618,Z7470,Z3618,Z3618⟩⟩,⟨⟨Z974,(R Z5149 u84 84),Z974,Z974⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6656,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3854,Z7825,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4052 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u56 Z2042 56),(R Z5743 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6712,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨Z298,Z4441,Z298,Z298⟩,⟨Z1352,(R (R Z5320 u90 90) u91 91),Z1352,Z1352⟩,⟨(R u107 Z2276 107),Z5980,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6889,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,(R Z4964 u91 91),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5454 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6268,Z2495,Z2495⟩,⟨Z3458,(R Z7132 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z811,Z811⟩,⟨Z1863,(R (R Z5586 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u56 Z2667 56),Z6480,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5211 u91 91),Z1112,Z1112⟩,⟨(R Z2082 u120 120),(R (R Z5778 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2948 57),Z6772,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4669 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,(R Z5350 u90 90),Z1485,Z1485⟩,⟨(R Z2318 u46 46),Z6024,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3208 126),Z6928,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4992,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1759 98),(R Z5488 u91 91),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u57 Z2521 57),Z6330,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z5108 u84 84),Z864,Z864⟩,⟨(R Z1920 u117 117),Z5615,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2686,(R Z6554 u28 28),Z2686,Z2686⟩,⟨Z3754,Z7656,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4256 u90 90) u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),Z5251,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u34 34) u46 46),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u121 Z2964 121),Z6816,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z446,(R Z4909 u84 84),Z446,Z446⟩,⟨Z1565,(R Z5391 u90 90),Z1565,Z1565⟩,⟨(R u126 Z2386 126),Z6076,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z702,(R Z5038 u117 117),Z702,Z702⟩,⟨(R u107 Z1805 107),Z5516,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u98 Z2596 98),Z6378,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3579,(R Z7413 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5131 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1961 98),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2735,Z6630,Z2735,Z2735⟩,⟨Z3795,(R Z7763 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z247,(R Z4344 u91 91),Z247,Z247⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5291 u63 63) u127 127),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3071,Z6864,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z4935,(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R Z1654 u88 88),(R Z5421 u91 91),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6124,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u12 12),(R Z5066 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1846 98),Z5544,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2642,Z6422,Z2642,Z2642⟩,⟨Z3644,Z7484,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z5153 u84 84) u117 117),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u7 Z1996 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z6666,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,Z7835,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4069,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1077 24),(R (R Z5188 u84 84) u117 117),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2057,Z5761,Z2057,Z2057⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6718,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4512 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u76 Z2281 76),Z5996,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3195 126),Z6895,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z623,Z4969,Z623,Z623⟩,⟨(R u98 Z1743 98),(R Z5462 u91 91),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2500,Z6284,Z2500,Z2500⟩,⟨Z3472,Z7153,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5092 u84 84) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1874,Z5592,Z1874,Z1874⟩,⟨(R u56 Z2671 56),Z6492,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3715,(R Z7593 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4147 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1124 u88 88),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u57 Z2093 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2952 121),Z6786,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4696 u117 117),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1496,(R Z5356 u90 90),Z1496,Z1496⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨(R u126 Z3303 126),Z6937,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,(R Z5008 u117 117),Z679,Z679⟩,⟨(R u98 Z1763 98),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2541 121),Z6340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R Z7353 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z879,(R (R (R Z5114 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1924,(R Z5628 u117 117),Z1924,Z1924⟩,⟨Z2700,(R Z6564 u28 28),Z2700,Z2700⟩,⟨Z3762,(R Z7738 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4284 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R (R Z5842 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6825,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,(R Z4914 u84 84),Z460,Z460⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5397 u90 90),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u126 Z2393 126),Z6082,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3352,Z7005,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,Z5522,Z1823,Z1823⟩,⟨Z2608,Z6384,Z2608,Z2608⟩,⟨Z3595,(R Z7444 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z942,(R Z5136 u84 84),Z942,Z942⟩,⟨(R u98 Z1968 98),(R Z5659 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2744,Z6638,Z2744,Z2744⟩,⟨Z3806,Z7777,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4368 u63 63) u91 91) u127 127),Z270,Z270⟩,⟨Z1235,(R Z5299 u117 117),Z1235,Z1235⟩,⟨Z2254,Z5942,Z2254,Z2254⟩,⟨(R (R Z3097 u28 28) u64 64),Z6869,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4946 u90 90),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R Z1658 u88 88),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2463,Z6156,Z2463,Z2463⟩,⟨Z3412,Z7069,Z3412,Z3412⟩⟩,⟨⟨(R Z783 u12 12),(R Z5071 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1851,(R Z5562 u117 117),Z1851,Z1851⟩,⟨Z2647,Z6430,Z2647,Z2647⟩,⟨Z3651,Z7499,Z3651,Z3651⟩⟩,⟨⟨Z1023,(R Z5166 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z6675,Z2825,Z2825⟩,⟨Z3866,Z7848,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4093,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,(R Z5196 u90 90),Z1086,Z1086⟩,⟨Z2069,(R (R Z5767 u63 63) u127 127),Z2069,Z2069⟩,⟨(R u57 Z2940 57),Z6732,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2286 76),Z6006,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3200 126),Z6899,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),(R (R Z4978 u63 63) u127 127),(R (R Z647 u73 73) u79 79),(R (R Z647 u73 73) u79 79)⟩,⟨(R u98 Z1750 98),(R Z5467 u91 91),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2504,Z6300,Z2504,Z2504⟩,⟨Z3498,Z7294,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5097 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5598,Z1893,Z1893⟩,⟨(R u56 Z2677 56),(R Z6542 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3732,Z7603,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4184 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1128 u88 88),(R Z5231 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5821,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6796 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4716 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1530 126),(R (R Z5369 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2344,Z6044,Z2344,Z2344⟩,⟨Z3319,Z6944,Z3319,Z3319⟩⟩,⟨⟨Z684,Z5015,Z684,Z684⟩,⟨(R Z1787 u43 43),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z6352,Z2560,Z2560⟩,⟨Z3564,(R Z7358 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z887,(R Z5119 u84 84),Z887,Z887⟩,⟨(R Z1948 u46 46),Z5636,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6580,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3778,(R Z7753 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2223 107),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4919 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5406 u90 90),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R Z2423 u43 43),Z6095,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5050 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R (R Z5531 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2623,Z6394,Z2623,Z2623⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5142 u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5668 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),Z6648,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z7787,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z289,Z4380,Z289,Z289⟩,⟨(R u57 Z1248 57),(R (R Z5306 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5960,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3118,Z6877,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z588 76),(R Z4954 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5437 u91 91),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6168,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3441,Z7077,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5076 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1855 98),Z5570,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2659,Z6442,Z2659,Z2659⟩,⟨Z3675,(R Z7522 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z1047,(R Z5172 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z5728 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6686,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1060,(R Z5178 u84 84),Z1060,Z1060⟩,⟨Z2030,(R Z5739 u117 117),Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),Z6700,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4420 u63 63) u127 127),Z295,Z295⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5316 u90 90) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2273 107),Z5976,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6886,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4960 u91 91),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1700 65),(R Z5447 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z6254 u28 28),Z2489,Z2489⟩,⟨Z3452,Z7105,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5082 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1860 98),(R (R Z5580 u63 63) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2664,Z6468,Z2664,Z2664⟩,⟨Z3692,Z7563,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨(R Z2079 u120 120),(R (R Z5773 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2945 57),Z6746,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R Z5345 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z6014,Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6923,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R u98 Z1756 98),(R Z5481 u91 91),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u57 Z2512 57),Z6322,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,Z7303,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R Z5103 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z5610,Z1899,Z1899⟩,⟨(R u56 Z2683 56),(R Z6550 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3750,(R Z7647 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5246 u63 63) u127 127),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R (R Z2157 u34 34) u46 46),Z5830,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u121 Z2961 121),Z6809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u88 88),(R (R Z4906 u84 84) u91 91),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u126 Z1546 126),(R Z5380 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2380 126),(R Z6062 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3331,(R Z6972 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z699,Z5034,Z699,Z699⟩,⟨(R u107 Z1793 107),Z5513,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2585 u34 34),Z6368,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3572,Z7369,Z3572,Z3572⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨Z2726,Z6592,Z2726,Z2726⟩,⟨Z3786,(R Z7760 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4328 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R (R Z5276 u63 63) u127 127),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R u107 Z2232 107),(R Z5858 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3046 121),Z6851,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z4925,(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1639,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1639,Z1639⟩,⟨Z2429,Z6114,Z2429,Z2429⟩,⟨Z3380,Z7055,Z3380,Z3380⟩⟩,⟨⟨Z773,(R (R Z5058 u84 84) u91 91),Z773,Z773⟩,⟨Z1838,Z5540,Z1838,Z1838⟩,⟨Z2635,(R Z6410 u28 28),Z2635,Z2635⟩,⟨Z3619,Z7474,Z3619,Z3619⟩⟩,⟨⟨(R u24 Z976 24),(R Z5150 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u7 Z1992 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),Z6658,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3858,Z7826,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4056,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1074 u117 117),(R (R Z5183 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u56 Z2044 56),(R Z5748 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6713,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4464,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,(R (R Z5321 u90 90) u91 91),Z1359,Z1359⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5984,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z618,(R (R (R Z4965 u63 63) u91 91) u127 127),Z618,Z618⟩,⟨(R u98 Z1739 98),(R Z5456 u91 91),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2497,Z6272,Z2497,Z2497⟩,⟨Z3469,(R Z7133 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5088 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1864,Z5587,Z1864,Z1864⟩,⟨Z2668,Z6484,Z2668,Z2668⟩,⟨Z3710,(R Z7590 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4129 u84 84) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R Z5215 u91 91),Z1119,Z1119⟩,⟨Z2083,(R Z5779 u117 117),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6775,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4672 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1487,Z1487⟩,⟨(R Z2319 u46 46),Z6026,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3209 126),Z6932,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4995,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1760 98),(R Z5489 u91 91),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u57 Z2522 57),Z6332,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3524,Z7328,Z3524,Z3524⟩⟩,⟨⟨Z873,(R Z5109 u84 84),Z873,Z873⟩,⟨(R Z1921 u117 117),(R (R Z5616 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2690,(R Z6558 u28 28),Z2690,Z2690⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4264 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2171 98),(R (R Z5837 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2965,Z6817,Z2965,Z2965⟩⟩,⟨⟨Z450,(R Z4910 u84 84),Z450,Z450⟩,⟨(R Z1577 u63 63),(R (R Z5393 u90 90) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2388 126),Z6078,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z6996 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨(R u107 Z1808 107),(R Z5517 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2598 98),Z6380,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3589,Z7421,Z3589,Z3589⟩⟩,⟨⟨Z917,(R Z5132 u84 84),Z917,Z917⟩,⟨(R u98 Z1962 98),(R (R Z5652 u63 63) u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2740,Z6632,Z2740,Z2740⟩,⟨Z3801,(R Z7764 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z267,(R Z4348 u91 91),Z267,Z267⟩,⟨(R u24 Z1199 24),(R Z5294 u117 117),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u107 Z2236 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3092 u64 64),Z6865,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R Z4937 u90 90) u91 91),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1655,(R Z5424 u91 91),Z1655,Z1655⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3386,Z7063,Z3386,Z3386⟩⟩,⟨⟨(R Z780 u12 12),(R Z5067 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1847 98),Z5549,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2644,Z6424,Z2644,Z2644⟩,⟨Z3645,Z7486,Z3645,Z3645⟩⟩,⟨⟨(R u24 Z983 24),(R Z5155 u84 84),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z6668,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,Z7844,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1079 24),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2058,Z5762,Z2058,Z2058⟩,⟨(R (R u56 Z2899 56) u64 64),Z6725,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5327 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u76 Z2283 76),Z6001,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3197 126),Z6896,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z625,Z4971,Z625,Z625⟩,⟨(R u98 Z1744 98),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2501,Z6288,Z2501,Z2501⟩,⟨Z3475,Z7163,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5094 u84 84) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R Z5594 u117 117),Z1879,Z1879⟩,⟨(R u56 Z2672 56),(R Z6534 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3725,(R Z7594 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4168 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1125 u88 88),Z5222,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5788 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2953 121),Z6788,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4704,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1497,(R Z5361 u90 90),Z1497,Z1497⟩,⟨Z2334,Z6031,Z2334,Z2334⟩,⟨(R u126 Z3306 126),Z6939,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z680,Z5010,Z680,Z680⟩,⟨(R u98 Z1764 98),(R (R Z5495 u91 91) u117 117),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2542 121),Z6342,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,(R Z7355 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z882,(R Z5115 u84 84),Z882,Z882⟩,⟨Z1928,(R (R Z5631 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2706,(R Z6568 u28 28),Z2706,Z2706⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4288 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1169 71),Z5262,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2217 107),(R Z5843 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4915 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5398 u90 90),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2394 126),Z6084,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3353,Z7016,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5046 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨Z2613,Z6386,Z2613,Z2613⟩,⟨Z3596,(R Z7446 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u98 Z1969 98),Z5661,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2772,Z6642,Z2772,Z2772⟩,⟨Z3823,Z7778,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z271,Z4369,Z271,Z271⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z5954,Z2256,Z2256⟩,⟨Z3114,Z6872,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z583 76),(R Z4950 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1659,(R Z5431 u91 91),Z1659,Z1659⟩,⟨Z2472,Z6160,Z2472,Z2472⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1852,Z5564,Z1852,Z1852⟩,⟨Z2649,Z6432,Z2649,Z2649⟩,⟨Z3656,Z7500,Z3656,Z3656⟩⟩,⟨⟨Z1032,(R (R Z5168 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z5713 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2826 56),Z6678,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3868,Z7849,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1088 24),(R Z5197 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2071,Z5768,Z2071,Z2071⟩,⟨(R u57 Z2941 57),Z6733,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,(R Z5340 u90 90),Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6008,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3201 126),Z6900,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z649 u79 79),Z4979,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u98 Z1752 98),(R Z5468 u91 91),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2505,Z6304,Z2505,Z2505⟩,⟨Z3500,(R Z7297 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨(R u56 Z2678 56),(R Z6544 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3733,Z7623,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5234 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5822 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6800,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1535 126),(R Z5371 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2345,Z6046,Z2345,Z2345⟩,⟨Z3321,(R Z6949 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z689,Z5019,Z689,Z689⟩,⟨Z1788,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1788,Z1788⟩,⟨Z2573,Z6356,Z2573,Z2573⟩,⟨Z3566,(R Z7360 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z897,(R Z5120 u84 84),Z897,Z897⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5637 u63 63) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R Z2716 u84 84),Z6581,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3780,(R Z7754 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4320 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5270,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R (R Z5852 u63 63) u127 127),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3018,(R Z6844 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1606,Z1606⟩,⟨(R Z2425 u63 63),Z6098,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3372,Z7032,Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z5052 u117 117),Z758,Z758⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨Z2626,Z6395,Z2626,Z2626⟩,⟨Z3614,(R Z7451 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5144 u84 84) u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z6650,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7791,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z290,Z4392,Z290,Z290⟩,⟨(R u121 Z1279 121),(R Z5308 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2269 107),Z5968,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3119,Z6879,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z589 76),(R Z4955 u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6236,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3443,Z7078,Z3443,Z3443⟩⟩,⟨⟨Z798,(R (R Z5077 u84 84) u90 90),Z798,Z798⟩,⟨(R u98 Z1856 98),(R (R Z5571 u63 63) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2660,Z6446,Z2660,Z2660⟩,⟨Z3677,(R Z7526 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z1049,(R Z5173 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R (R Z5731 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6688,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34878 ok34878)
