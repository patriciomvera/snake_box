import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39334 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 828743704692031500) (lf 90117)) (node (lf 125355399856260) (lf 9371846792941266337816) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 1008922871206674484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 96765278027798) (lf 15906726117) (lf 15906726117))) (node (node (lf 79791760605864921497911300) (lf 327691) (lf 8191102047635353419796) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9371954901322555981888) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253))) (node (node (lf 10805715081) (lf 136348770959400) (lf 999900283084193824) (lf 10805715081)) (node (lf 1126003273486450842) (lf 1008900880973791272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 9371981933915436531796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 138003608961118) (lf 3318163) (lf 3318163))) (node (node (lf 981886983952621706) (lf 1117004867103031372) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161633475) (lf 1144042956669141032) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1130514566271811592) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 6051225685288554807304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3309935) (lf 6493992581253686394892) (lf 1138823)) (node (lf 26940786663433) (lf 9150638986443679940632) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688525) (lf 7527136375461634375738) (lf 51132458688525) (lf 51132458688525)) (node (lf 13503584176538449985582) (lf 1130491477735243802) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1663115) (lf 13422362635) (lf 891800691847462934) (lf 1663115)) (node (lf 11879702701) (lf 119860189937736) (lf 11879702701) (lf 11879702701)) (node (lf 14832804037) (lf 8412670170690432434248) (lf 14832804037) (lf 14832804037)) (node (lf 2056379) (lf 134702523793446) (lf 2056379) (lf 2056379))) (node (node (lf 945853788618653843) (lf 125353654517812) (lf 1071957877390688292) (lf 945853788618653843)) (node (lf 106115691405487) (lf 954865381221548072) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034767) (lf 8634103170363527299168) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293453) (lf 1130514570432561222) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 1053968765702455398) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 7822320301741961707564) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927719) (lf 1130494775330652172) (lf 7449927719) (lf 7449927719)) (node (lf 3309887) (lf 738665108498317320) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 8781541968785162420236) (lf 1409392645)) (node (lf 1417261) (lf 11543150636) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8486421110491804434490) (lf 5302214727) (lf 5302214727)) (node (lf 1941681) (lf 1103472079396962336) (lf 1941681) (lf 1941681))) (node (node (lf 647185) (lf 15301640203) (lf 108863999754262) (lf 647185)) (node (lf 1387172460461703204) (lf 125358553464916) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2040009) (lf 9150639012831959007304) (lf 2040009) (lf 2040009)) (node (lf 1810621) (lf 138000520839210) (lf 1810621) (lf 1810621))) (node (node (lf 10256524826167014998022) (lf 1053944576446644282) (lf 8191246172719034187814) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 1026930672914726952) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 16845283370) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 6493884492663606050824) (lf 3408153) (lf 3408153))) (node (node (lf 123708011454623) (lf 119856968712216) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 9150566939844758159404) (lf 1630279) (lf 1630279)) (node (lf 8121016361) (lf 1103512759985618956) (lf 8121016361) (lf 8121016361)) (node (lf 3342663) (lf 101164196904968) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 10200743947) (lf 6493974571253223391252) (lf 7231862348606289805445)) (node (lf 1062952877965025444) (lf 13690830900) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695949) (lf 9150639005135377612858) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 1103492970118201376) (lf 2007251) (lf 2007251))) (node (node (lf 1695879) (lf 9328558120) (lf 7305793443383040573466) (lf 1695879)) (node (lf 136352328261784) (lf 126459138850916) (lf 136352328261784) (lf 136352328261784)) (node (lf 50033349713947) (lf 9371981929517390020684) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249067233) (lf 1103489672657010736) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805780617) (lf 1008916276754251848) (lf 10805780617) (lf 10805780617)) (node (lf 9445602264933595480224) (lf 1008926169741606952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843421) (lf 1130493675550572552) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 7305577260705321746440) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 9371720692151699734552) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1116994970222805044) (lf 13490512069) (lf 13490512069)) (node (lf 109412288167125515646877738) (lf 1130507970007253012) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440987) (lf 1071957875511640072) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 7453151215494289850380) (lf 155659)) (node (lf 10846892702916925472774) (lf 8633995044390051610648) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 134702925594646) (lf 1941709) (lf 1941709))) (node (node (lf 684626317392527492) (lf 425991) (lf 855785094202769428) (lf 684626317392527492)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 9150639008433912496192) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 1103492970386636836) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 837764098019508268) (lf 6494001601647080685604) (lf 1319057)) (node (lf 12953559213) (lf 1144008871808172072) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 8486511200076538052698) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1130512370872401982) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181763) (lf 1008900880973856812) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315693637) (lf 1130534357481406472) (lf 7315693637) (lf 7315693637)) (node (lf 3473717) (lf 6051252706886319079432) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3391859) (lf 7231871351402665394188) (lf 1204363)) (node (lf 3288670245) (lf 12482723880) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285601153036) (lf 9150449853951027707962) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 137999044395034) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 13691347020) (lf 792724797103849494) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 128656283091016) (lf 11879686289) (lf 11879686289)) (node (lf 1827027) (lf 9371900862525073948744) (lf 1827027) (lf 1827027)) (node (lf 2056429) (lf 1103489671985922086) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 136348770959412) (lf 7010555472807673069606) (lf 46732801122309)) (node (lf 17114341567) (lf 1035930175722176552) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451407) (lf 9150621011627589025888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1130534361642156102) (lf 3260687) (lf 3260687))) (node (node (lf 999903581619609754) (lf 1144040758518464614) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377215173) (lf 9150485875051465343020) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 1130500272888872972) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 7305649318299359805448) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 792714901499068436) (lf 4630683653)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8634031091878768312378) (lf 7449731143) (lf 7449731143)) (node (lf 958515) (lf 134700912164896) (lf 958515) (lf 958515))) (node (node (lf 647215) (lf 15436177510) (lf 909831583300042774) (lf 647215)) (node (lf 12819308723) (lf 139652204838996) (lf 12819308723) (lf 12819308723)) (node (lf 15101239449) (lf 8265096220299510841420) (lf 15101239449) (lf 15101239449)) (node (lf 69826438225983) (lf 134703328297002) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 900825487650652224) (lf 909831583300042794) (lf 1253401)) (node (lf 106115691389105) (lf 1144024264971190312) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 1130480481410842632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 7305541231908302716936) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079184) (lf 128653061865496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347334) (lf 9150593961442522431532) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6778593321) (lf 1130488178797658132) (lf 6778593321) (lf 6778593321)) (node (lf 3260747) (lf 909801896485928968) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 83571943833624) (lf 7305631310497920057364) (lf 319495)) (node (lf 8707709976289488437388) (lf 15301640244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173961) (lf 8486403099391829803072) (lf 15101173961) (lf 15101173961)) (node (lf 2056371) (lf 1103512761327796256) (lf 2056371) (lf 2056371))) (node (node (lf 7600842271574581133446) (lf 105562444922920) (lf 7305649331493499338784) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 128658296356966) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 8265123246295321624660) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018049) (lf 1130514568956166192) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 1053952273028038728) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1144034160575987752) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 137997836435464) (lf 17248821409) (lf 17248821409)) (node (lf 3260715) (lf 720650709317632008) (lf 3260715) (lf 3260715))) (node (node (lf 29139809902627) (lf 8412553050711841521688) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490512009) (lf 1053947873035026484) (lf 13490512009) (lf 13490512009)) (node (lf 1126030764565946594) (lf 134700509380630) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244383) (lf 7453367386077380771848) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 76968632696844) (lf 548883)) (node (lf 10847144907794593103878) (lf 8412697165899917639704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 1035953265466703924) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 134703462531094) (lf 15906480301) (lf 15906480301))) (node (node (lf 900803498022609030) (lf 12482723847) (lf 8191246162823429537812) (lf 900803498022609030)) (node (lf 35737416622125) (lf 123158187999296) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8265060189303468556360) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1103512761596231716) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 792723697592254500) (lf 1812111379)) (node (lf 69823350956091) (lf 123151745187880) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 8634103167064992415834) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 1103490773510832196) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 7379535393577343860780) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 137998104707084) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 828750301493461000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3408249) (lf 7231916387398939181068) (lf 1597587)) (node (lf 32438747504683) (lf 14227767336) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 8265042167208377647162) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 138001058578458) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 14228217940) (lf 999890383049900054) (lf 774698310208405636)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 14899888326) (lf 8412724213885960978504) (lf 14899888326) (lf 14899888326)) (node (lf 2105581) (lf 1103492970520854566) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235077) (lf 918836587625283642) (lf 882806693175001126) (lf 117108257235077)) (node (lf 140200551866543) (lf 954868679756480552) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357382577569822) (lf 9150621013826612281444) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 1130534361910591562) (lf 3195157) (lf 3195157))) (node (node (lf 35736342700049) (lf 10200875032) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840311429) (lf 8633995055385167888428) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857387704486) (lf 1130507969470382092) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178821) (lf 828753600028393480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 891794094777614356) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827023) (lf 9371927876426256826426) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 134702523744288) (lf 1007699) (lf 1007699))) (node (node (lf 1302673) (lf 16643981319) (lf 828750302701420570) (lf 1302673)) (node (lf 104465954128038) (lf 128657491050586) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711950537) (lf 8265123241897275113548) (lf 16711950537) (lf 16711950537)) (node (lf 14093884496544365527102) (lf 138002265882666) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619751945) (lf 1026926277217255488) (lf 1071964475802632260) (lf 18143619751945)) (node (lf 106115557171377) (lf 1117004865827602472) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348640) (lf 137997836271624) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 5682263782215928414216) (lf 3211553) (lf 3211553))) (node (node (lf 2617548835) (lf 900803493189976088) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 9150620983040286703660) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 738671711003901972) (lf 1925227) (lf 1925227)) (node (lf 3375445) (lf 7305703361494888349704) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 954846692946640920) (lf 738671705568083988) (lf 1630343)) (node (lf 4228259887) (lf 17046683700) (lf 4228259887) (lf 4228259887)) (node (lf 1843401) (lf 8043735284817523802176) (lf 1843401) (lf 1843401)) (node (lf 1126034062429536434) (lf 134701180600356) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3288473613) (lf 116557561364520) (lf 828753601639006240) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 139653681234026) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 8412724220483030745172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 1130534360165761072) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033136959498) (lf 1144024265575612488) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6644392003) (lf 1117015860944044072) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 138001058430984) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 792708304429301768) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 8633941001194523066392) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646729) (lf 1008916274136809524) (lf 1646729) (lf 1646729)) (node (lf 1941613) (lf 134701180551190) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 8781541966586139164680) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 891789696731103244) (lf 1138821)) (node (lf 1035923583015338118) (lf 8634103130781108699160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1117021358502264884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324303) (lf 134705073340438) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 352267) (lf 12886007872) (lf 999883785980035094) (lf 352267)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 9150503904843137646664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 137999849701414) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 102263909990452) (lf 7010555471708161441828) (lf 10403094675)) (node (lf 11732417495893935505438) (lf 139646432870440) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305037) (lf 9371981937213971415130) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 1103503967650562116) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 9371783753541599313964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1130491476795719692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162431) (lf 7453205256490795139080) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 3539321) (lf 999900281742016524) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 9371846811632964010042) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 1130512368456482842) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918828891447050372) (lf 15033491552) (lf 909823886718533654) (lf 918828891447050372)) (node (lf 1466515) (lf 136353133035596) (lf 1466515) (lf 1466515)) (node (lf 1745049) (lf 8486529204579442917448) (lf 1745049) (lf 1745049)) (node (lf 2007261) (lf 1071947979034574886) (lf 2007261) (lf 2007261))) (node (node (lf 954846693886673028) (lf 1026922976333217799) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 9371810785588751483038) (lf 1116998268757737512) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114603743) (lf 9372063008604333998182) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 5903588682303826657288) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 105563317338136) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 9150539918246993887276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016421) (lf 1103492968776024076) (lf 8121016421) (lf 8121016421)) (node (lf 3211591) (lf 7453232278088559411208) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 112159246352395) (lf 7010456383720266088468) (lf 13221601413)) (node (lf 130304007577741) (lf 139649520484396) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 9150611983537613340730) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1103489671583268896) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 17046683659) (lf 7453232287984164061210) (lf 1433739)) (node (lf 12752142502) (lf 126458870415456) (lf 12752142502) (lf 12752142502)) (node (lf 52233044189211) (lf 8486529206778466173004) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061709118423230) (lf 138004682096682) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 101715094446217) (lf 1116998270033264704) (lf 8781541999571487998020) (lf 101715094446217)) (node (lf 141300197630113) (lf 1035944469373550632) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843423) (lf 1103469878763061256) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 6493920521460625080328) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 8264916047727113371672) (lf 6644129827) (lf 6644129827)) (node (lf 40136939708425) (lf 954865381221548084) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 134700106858516) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490133) (lf 882806691161735176) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 1053925882802143239) (lf 8781388850795878055956) (lf 40134926016521)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 9371900858127027437632) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958549) (lf 134702523777060) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 126452897726504) (lf 7231916398394055458848) (lf 9731940489)) (node (lf 105015911276699) (lf 864785690750451752) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 9371954912317672259668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 134703463465030) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 1026932874555457612) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235326147) (lf 1117018059967332392) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130511267736879112) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 891787497707847688) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 8265042148516679974936) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1144024264971190324) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 16442015766) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 7010429357724455305228) (lf 155653)) (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 1026937269984591924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726093) (lf 138000520839190) (lf 15906726093) (lf 15906726093))) (node (node (lf 79791760605869319544422404) (lf 1138728) (lf 792714901499232276) (lf 79791760605869319544422404)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8486529200181396406336) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1103489671851704356) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 139646432772107) (lf 1071957877122252832) (lf 11879456905)) (node (lf 1126004372998078618) (lf 1035922479140667432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 9371999948313946046548) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 138004682702958) (lf 3350935) (lf 3350935))) (node (node (lf 981886983751221386) (lf 1035944471588290644) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 1144050653250650152) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1103503963624030216) (lf 15772442787) (lf 15772442787)) (node (lf 3375413) (lf 6125012661583527231496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7453223273088327909388) (lf 1204359)) (node (lf 3288670247) (lf 9371999915328597213208) (lf 3288670247) (lf 3288670247)) (node (lf 59928551710733) (lf 8043645209526441345082) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 1103472078994309146) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 13422911560) (lf 90162772344854) (lf 1155085)) (node (lf 12953460911) (lf 123158724870216) (lf 12953460911) (lf 12953460911)) (node (lf 14832803989) (lf 8486457146985404858440) (lf 14832803989) (lf 14832803989)) (node (lf 893021) (lf 101166210834470) (lf 893021) (lf 893021))) (node (node (lf 1220629) (lf 126452897726516) (lf 101166210170918) (lf 1220629)) (node (lf 106115691405471) (lf 981886979388424232) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 1103503967784779846) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 1053968765970890854) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 8043681230626878980140) (lf 125908377182403) (lf 125908377182403)) (node (lf 6912794663) (lf 134699569987596) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 6493992579054663139336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 693635708220522516) (lf 2483134469)) (node (lf 26941055131685) (lf 102266124582956) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8633995063081749282874) (lf 6375989323) (lf 6375989323)) (node (lf 2105521) (lf 1130493677161185312) (lf 2105521) (lf 2105521))) (node (node (lf 253963) (lf 15301959780) (lf 122058139484182) (lf 253963)) (node (lf 1387172460461703188) (lf 126458065109076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1646745) (lf 9371999941716876279880) (lf 1646745) (lf 1646745)) (node (lf 9445858999802391134396) (lf 16443179050) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1252013892092182534) (lf 1116994971498381370) (lf 8781559997477323096102) (lf 1252013892092182534)) (node (lf 1441187619047604256) (lf 1035937872303685672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070879) (lf 138000521404464) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 828739306377019400) (lf 3522841) (lf 3522841))) (node (node (lf 864779649745617040) (lf 123155503644696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027628456416746422278) (lf 9371927868729675431980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6912811049) (lf 1130534357749841932) (lf 6912811049) (lf 6912811049)) (node (lf 3162443) (lf 855758700152176648) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 10201686040) (lf 828750302298767380) (lf 1105927)) (node (lf 1062946280693858444) (lf 14227767348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101190345) (lf 9371999934020294885434) (lf 15101190345) (lf 15101190345)) (node (lf 2007219) (lf 1130514567882424352) (lf 2007219) (lf 2007219))) (node (node (lf 1433759) (lf 102258474024967) (lf 6125057710773940551712) (lf 1433759)) (node (lf 1531963) (lf 128658162139236) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 9150639015030982262860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249067201) (lf 1103490772168654896) (lf 17249067201) (lf 17249067201))) (node (node (lf 12416458905) (lf 1008916277022687304) (lf 12416458905) (lf 12416458905)) (node (lf 9445602264933327044768) (lf 1026940568519524392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101304993) (lf 1103473177297993736) (lf 15101304993) (lf 15101304993)) (node (lf 3162411) (lf 7453151213295266594824) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 918817891967991832) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 900825483422728244) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176132714901618730) (lf 1103489670777962516) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3490139) (lf 7231979435594699227144) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 8191020978444014092300) (lf 286731)) (node (lf 88859811084653856798556166) (lf 9150503878454858579992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 1026943867054456884) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941677) (lf 138001460477974) (lf 1941677) (lf 1941677))) (node (node (lf 7379382255801213173892) (lf 1105972) (lf 891813891221798932) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 112163071557696) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 9371999937318829768768) (lf 1728659) (lf 1728659)) (node (lf 206716307161204) (lf 1130514568150859812) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1450129) (lf 900814492802809900) (lf 828753601907441700) (lf 1450129)) (node (lf 105565801365676) (lf 105557411659816) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321749) (lf 8634085152666482901082) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 1130514569895690302) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 1026915279751774252) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315693605) (lf 1103463281961631756) (lf 7315693605) (lf 7315693605)) (node (lf 3506485) (lf 6125039683181291503624) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3506547) (lf 7305658327697637818380) (lf 1335435)) (node (lf 2751766537) (lf 12885426216) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939107644646129676) (lf 9371810782835944980538) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 1103478676064174106) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797121270128132100) (lf 14227767303) (lf 101166210138134) (lf 9887797121270128132100)) (node (lf 12953460881) (lf 136352864600136) (lf 12953460881) (lf 12953460881)) (node (lf 1728711) (lf 8265123239698251857992) (lf 1728711) (lf 1728711)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413))) (node (node (lf 10182836929063844724740) (lf 139647305891892) (lf 7305703377987562766374) (lf 10182836929063844724740)) (node (lf 12819325103) (lf 1053944574500093992) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451359) (lf 9371999954911015813216) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 1103503968053215306) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1117021359777448042) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 9371846803936382615596) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 134702523580428) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 8781388844198808289288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 101165002047508) (lf 4630814725)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8486484160886587736122) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 137999447048224) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 15704580202) (lf 999903577189629974) (lf 81605370723245044590002182)) (node (lf 12416606375) (lf 123159932829786) (lf 12416606375) (lf 12416606375)) (node (lf 16711852233) (lf 8486457149184428113996) (lf 16711852233) (lf 16711852233)) (node (lf 14093884496544902529118) (lf 138001863180330) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768341) (lf 900825487919087680) (lf 882809992917844030) (lf 18143619768341)) (node (lf 106115691389089) (lf 954875276826345512) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 1103463281693196296) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7453115184498247565320) (lf 3277083) (lf 3277083))) (node (node (lf 8265006124671624741008) (lf 136349643374616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 9371954890327439704108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8120770601) (lf 1103469879568367636) (lf 8120770601) (lf 8120770601)) (node (lf 3293515) (lf 828759097586614280) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 837753102903230488) (lf 7453205263087864905748) (lf 581639)) (node (lf 1433647) (lf 15435874356) (lf 1433647) (lf 1433647)) (node (lf 1679561) (lf 9150485886046581620800) (lf 1679561) (lf 1679561)) (node (lf 1859795) (lf 1130534359092019232) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 109960223064104) (lf 8191093047033168429088) (lf 1187857)) (node (lf 11585104751532957909034) (lf 136354877866086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350227) (lf 8412697198885266473044) (lf 122610379350227) (lf 122610379350227)) (node (lf 2105569) (lf 1103503966308384816) (lf 2105569) (lf 2105569))) (node (node (lf 50031738740763) (lf 1053952273296474184) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1026943867054456872) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103478674856214536) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 738665108095549448) (lf 3309867) (lf 3309867))) (node (node (lf 29140078338083) (lf 8633913979596758794264) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646789) (lf 918844280247222324) (lf 1646789) (lf 1646789)) (node (lf 1126030764565946570) (lf 137999044263958) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3277151) (lf 8191237149027105013768) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 792710503452557324) (lf 548899)) (node (lf 11745419427) (lf 8634058094784834912280) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 1053967664244621364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 138001997414422) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 12483354682) (lf 8781541973183208931348) (lf 1138699)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 8412634141893413404744) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040507) (lf 1071946879522947108) (lf 1040507) (lf 1040507))) (node (node (lf 3422724115) (lf 1035922481624170540) (lf 101166075953188) (lf 3422724115)) (node (lf 69823350956063) (lf 125351036878888) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 9150612001129799385178) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 1130512371275055172) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 8043618180232095678508) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 1103466580496564236) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 7010483398720960593928) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3424633) (lf 7305703363693911605260) (lf 1597603)) (node (lf 32438613270563) (lf 14630469672) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 8412616119798322495546) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 1130507970409906202) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 14630469639) (lf 96760244813846) (lf 918813498284261508)) (node (lf 3557187619) (lf 125358016593996) (lf 3557187619) (lf 3557187619)) (node (lf 1843413) (lf 8486511190180933402696) (lf 1843413) (lf 1843413)) (node (lf 2105565) (lf 1130514568285077542) (lf 2105565) (lf 2105565))) (node (node (lf 83572884127876) (lf 981886982408585274) (lf 891813892429758502) (lf 83572884127876)) (node (lf 140200551866527) (lf 1026926274868150312) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321435) (lf 9150639028225121796196) (lf 15101321435) (lf 15101321435)) (node (lf 3227925) (lf 1130534363252768862) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 94568200896536) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 9150503889449974857772) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008761233574) (lf 1103489670241091596) (lf 127008761233574) (lf 127008761233574)) (node (lf 3195205) (lf 7010510420318724866056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 909808493555531796) (lf 13221568645)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958095) (lf 8412724206189379584058) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 138001058627616) (lf 1007667) (lf 1007667))) (node (node (lf 1433745) (lf 16644104312) (lf 8191075029336124031002) (lf 1433745)) (node (lf 12752191666) (lf 136354072559706) (lf 12752191666) (lf 12752191666)) (node (lf 16711753881) (lf 8412697194487219961932) (lf 16711753881) (lf 16711753881)) (node (lf 140203773386943) (lf 138003608223786) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1261025489527668744) (lf 1026926277485690944) (lf 1071965575314260038) (lf 1261025489527668744)) (node (lf 106115557105825) (lf 1144026463994478632) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556818464) (lf 1103466580228128776) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 5903624711100845686792) (lf 3244321) (lf 3244321))) (node (node (lf 2885984291) (lf 918817891967893528) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 9150638997438796218412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 1130493676355878932) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391829) (lf 8191147077034557440008) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 6493992585651732906004) (lf 1122313)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (node (lf 15101141137) (lf 8265096213702441074752) (lf 15101141137) (lf 15101141137)) (node (lf 2007157) (lf 137999715483684) (lf 2007157) (lf 2007157))) (node (node (lf 2214731785) (lf 119856096297000) (lf 7231871362397781671968) (lf 2214731785)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 8486511196778003169364) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 138001461477438) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426501148682) (lf 981896878281670732) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 13356277955) (lf 1144037459110920232) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1103486371437723656) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 101164196741128) (lf 3440941) (lf 3440941))) (node (node (lf 55528894308389) (lf 7527172385566955733016) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1026930672914726964) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 137999715434518) (lf 7315742821) (lf 7315742821)) (node (lf 3408225) (lf 666609712141336588) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 828750301761896460) (lf 1204357)) (node (lf 26940786663461) (lf 9150611964845915668504) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1144042956669141044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291535) (lf 138003608223766) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 614411) (lf 12885426187) (lf 747685501624123414) (lf 614411)) (node (lf 11215841098488869093392) (lf 139650862661696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 9371864833728054919240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 792724802137096230) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 105562444922932) (lf 7305703376888051138596) (lf 12013707411)) (node (lf 11732696719620923834398) (lf 864793387331960872) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832804045) (lf 9150639022727563657306) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 1130525565414785092) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 1117018061242564708) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 7379562415175108132908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 1103472078054785036) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211583) (lf 8191075019440519381000) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1071957875780075532) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 15704342568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 8043699252721969889338) (lf 15906480269) (lf 15906480269)) (node (lf 1958125) (lf 1130514567479771162) (lf 1958125) (lf 1958125))) (node (node (lf 139271) (lf 15033171979) (lf 1071953475719790614) (lf 139271)) (node (lf 12550824099) (lf 139651667968076) (lf 12550824099) (lf 12550824099)) (node (lf 1843401) (lf 9150611991234194735176) (lf 1843401) (lf 1843401)) (node (lf 2007229) (lf 1130534359494672422) (lf 2007229) (lf 2007229))) (node (node (lf 116558232961156) (lf 1026922978950807610) (lf 7305766428382346068006) (lf 116558232961156)) (node (lf 1581121) (lf 1144019866924613672) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 9372063010803357253738) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 6051162634893771505672) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 109961363914776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670170696942895236) (lf 8412697176895033917484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040457) (lf 1130514566540247052) (lf 6913040457) (lf 6913040457)) (node (lf 3227975) (lf 8191102041038283653128) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 116557292929035) (lf 6051252713483388846100) (lf 11074183301)) (node (lf 103915460010125) (lf 12482723892) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 9371972912422530613306) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 1130511269347491872) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 94560953106439) (lf 855768595756826650) (lf 1695883)) (node (lf 12953526425) (lf 128657893703776) (lf 12953526425) (lf 12953526425)) (node (lf 51133398212635) (lf 8634103159368411021388) (lf 51133398212635) (lf 51133398212635)) (node (lf 1148555359906676926) (lf 134702523875376) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10268876937) (lf 918844284475113544) (lf 8781560015069509140550) (lf 10268876937)) (node (lf 7121298999747529801888) (lf 1053958868151468072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321377) (lf 720650715424620552) (lf 15101321377) (lf 15101321377)) (node (lf 3227943) (lf 828743704423596040) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 8412490000317058220056) (lf 11208532131) (lf 11208532131)) (node (lf 4899528713) (lf 1008908577555300404) (lf 4899528713) (lf 4899528713)) (node (lf 61030076604459) (lf 1103478675661520916) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 891813890416492552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 1053925882802143243) (lf 6494001592850987663380) (lf 40134926082057)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8634058116775067467840) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 101166076616740) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 126453166161960) (lf 855785095008075808) (lf 10805715085)) (node (lf 1126004373065261234) (lf 900814488306286632) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 8634103163766457532500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 138001998348358) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 1035940073810214988) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 1144039658134208552) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1103490769484300296) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 909801896485765128) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 8412616101106624823320) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 954875276826345524) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 8254734358) (lf 7315693613) (lf 7315693613)) (node (lf 3539297) (lf 6124985642184786214924) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7231790286609372577804) (lf 286725)) (node (lf 125355869642884) (lf 8412634115505134338072) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1117009263874179124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 16443179030) (lf 15906726061) (lf 15906726061))) (node (node (lf 79791760605869320014209030) (lf 11543085067) (lf 7231916391796985692180) (lf 79791760605869320014209030)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 9150611986836148224064) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1103490771363348516) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 139647305891880) (lf 7231979448788838760480) (lf 1187977)) (node (lf 12953559227) (lf 1053936877918584872) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 9372062998708729348180) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 1103489673596534846) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1117009265149542484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 837764092583641132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 1130525561388253192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 828747002958528520) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3482023) (lf 6494001588452941152268) (lf 1335431)) (node (lf 2751782921) (lf 11543085096) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 8412580091001303466042) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943847) (lf 1130493676758532122) (lf 16040943847) (lf 16040943847))) (node (node (lf 9887652990688889487364) (lf 13691314252) (lf 792723697592205334) (lf 9887652990688889487364)) (node (lf 106114751766673) (lf 125357748158536) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 8634031099575349706824) (lf 14295802005) (lf 14295802005)) (node (lf 1711434936395595868) (lf 138001058676774) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801122323) (lf 126453166161972) (lf 909818389160345638) (lf 46732801122323)) (node (lf 12953575599) (lf 1008908577555300392) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701903) (lf 9371972933313251541088) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 137998104870924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 828752500516749320) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 747678904554274836) (lf 4630618117)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150503897146556252218) (lf 7449731147) (lf 7449731147)) (node (lf 140753462198448) (lf 1103473178908606496) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 385055) (lf 15436144742) (lf 130854232637462) (lf 385055)) (node (lf 11363716796102272647188) (lf 128657088397396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2039961) (lf 9372062992111659581512) (lf 2039961) (lf 2039961)) (node (lf 2089087) (lf 16845832234) (lf 2089087) (lf 2089087))) (node (node (lf 1252017190694215686) (lf 1144016568994218042) (lf 8781650069469870669862) (lf 1252017190694215686)) (node (lf 175926222913568) (lf 1053952271081603112) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587343) (lf 134703328747588) (lf 17114587343) (lf 17114587343)) (node (lf 3162395) (lf 7010393326728413020168) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821472912) (lf 125354526933016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 8412724198492798189612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 134700106694676) (lf 8121000009) (lf 8121000009)) (node (lf 3195211) (lf 882780298319052808) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 83572212170776) (lf 7010483405318030360596) (lf 73735)) (node (lf 1062952877965025420) (lf 14630469684) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695945) (lf 9372062984415078187066) (lf 1695945) (lf 1695945)) (node (lf 2056419) (lf 1103503965234642976) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 102263641554984) (lf 6493992592248802672672) (lf 1695903)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961242) (lf 9371999943915899535436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 1130512369932877872) (lf 2105593) (lf 2105593))) (node (node (lf 12416393353) (lf 1026930672914726923) (lf 12416393353) (lf 12416393353)) (node (lf 9445602263833815416992) (lf 1035947767908483112) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2105569) (lf 1130494775062216712) (lf 2105569) (lf 2105569)) (node (lf 3195179) (lf 8191020976244990836744) (lf 3195179) (lf 3195179))) (node (node (lf 1017911383462019235) (lf 1026904284635496472) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646791) (lf 918839882200645684) (lf 1646791) (lf 1646791)) (node (lf 131407411962059) (lf 1130512368053829652) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162463) (lf 7305766411889671651336) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 8781316788803793485836) (lf 548875)) (node (lf 10847144904496058220550) (lf 9371864807339775852568) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129207314784459) (lf 1117015860944044084) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 134703328296982) (lf 15906676941) (lf 15906676941))) (node (node (lf 900799099506311300) (lf 425995) (lf 7305793440084505690132) (lf 900799099506311300)) (node (lf 1071961176731410598) (lf 116561118134336) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569923) (lf 9372062987713613070400) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 1103503965503078436) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 918828887084204043) (lf 7305658340891777351716) (lf 1204243)) (node (lf 1564735) (lf 109955995041832) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9150593986731289870426) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 1130525565012131902) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1144034161448697946) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128323) (lf 1116987273641361452) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778560549) (lf 1130484879725854732) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 720650709988802568) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7453232280287582666764) (lf 1597579)) (node (lf 3288670217) (lf 13422362664) (lf 3288670217) (lf 3288670217)) (node (lf 13758980293) (lf 7822320309438543102010) (lf 13758980293) (lf 13758980293)) (node (lf 17114718439) (lf 1130500273828397082) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 14228185172) (lf 882796790993436694) (lf 112711552868493)) (node (lf 864788446912544912) (lf 139651399532616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827015) (lf 8634058121173113978952) (lf 1827015) (lf 1827015)) (node (lf 2056381) (lf 1103490771497566246) (lf 2056381) (lf 2056381))) (node (node (lf 10182981044251920580612) (lf 864793392365174842) (lf 8191147093527231856678) (lf 10182981044251920580612)) (node (lf 12819325087) (lf 1116994970222805032) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756454942) (lf 9372063005305799114848) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 1130525565817438282) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749209) (lf 1144042957541720170) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377247941) (lf 8412634126500250615852) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 138001058463756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 747672307753074696) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 855765297221779476) (lf 9463472261)) (node (lf 11068262641749675245580) (lf 119858310889516) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695947) (lf 8634058113476532584506) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 1103478676466827296) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 15704342539) (lf 891820483057057814) (lf 1187979)) (node (lf 12819308711) (lf 125358956118106) (lf 12819308711) (lf 12819308711)) (node (lf 14295834777) (lf 9150539935839179931724) (lf 14295834777) (lf 14295834777)) (node (lf 14093884496544902529086) (lf 138001997414442) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13745439023113) (lf 918839886428602432) (lf 891820490707484740) (lf 13745439023113)) (node (lf 141300197744825) (lf 1026932871938015272) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690051105) (lf 1130484879457419272) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 8190984947447971807240) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453030032) (lf 139648178307096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503794375) (lf 8634103141776224976940) (lf 15503794375) (lf 15503794375)) (node (lf 1621351947657871400) (lf 1130491477332590612) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3457357) (lf 7010555456314998652936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 864774700399067160) (lf 8191075026037589147668) (lf 1122439)) (node (lf 3288719403) (lf 15704342580) (lf 3288719403) (lf 3288719403)) (node (lf 1843405) (lf 8412634137495366893632) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 1103473179177041956) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 109960491499560) (lf 747685501892608032) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 139653412798566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350219) (lf 8486484175180238897236) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105537) (lf 1130525564072607792) (lf 2105537) (lf 2105537))) (node (node (lf 50031738707987) (lf 1117002667811340360) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1035951066443415592) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 747672307484508168) (lf 3326251) (lf 3326251))) (node (node (lf 55528894275619) (lf 7822284261949826400280) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495625) (lf 954873077803057204) (lf 13490495625) (lf 13490495625)) (node (lf 1126029664987136202) (lf 134700912082966) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 101164465176588) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 9371927857734559154200) (lf 15503515811) (lf 15503515811)) (node (lf 8634004080183119200394) (lf 1117018059967332404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 134703730999318) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 12482723851) (lf 720660604922314774) (lf 106507)) (node (lf 35737416605737) (lf 126456722931776) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879364) (lf 8486421118188385828936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 1130534359360454692) (lf 1007723) (lf 1007723))) (node (node (lf 5570207763) (lf 1053936880133685292) (lf 909817289648717860) (lf 5570207763)) (node (lf 69823216705583) (lf 126450682724392) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 9371972930014716657754) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 1103492972534120516) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 8633913990591875072044) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 1130488178260787212) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473723) (lf 7231844327605877866504) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 855785093665898508) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 15033172008) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738501) (lf 8633977048683239768122) (lf 14832738501) (lf 14832738501)) (node (lf 17114718383) (lf 1103489671180615706) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 14630469643) (lf 882802288551657494) (lf 7527046280383705464964)) (node (lf 1532083) (lf 126457528238156) (lf 1532083) (lf 1532083)) (node (lf 1745097) (lf 8634085142770878251080) (lf 1745097) (lf 1745097)) (node (lf 2105533) (lf 1130525563401519142) (lf 2105533) (lf 2105533))) (node (node (lf 954846693886673028) (lf 981886982677020730) (lf 909828290939273254) (lf 954846693886673028)) (node (lf 17114325167) (lf 1035933474257109032) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 9371999957110039068772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 5460866824533992112136) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 10200973336) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 8412670155297269645356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387475110) (lf 1103490769752735756) (lf 130857387475110) (lf 130857387475110)) (node (lf 3342661) (lf 7231871349203642138632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 999880487445118996) (lf 10000375941)) (node (lf 97318390243469) (lf 128654404042796) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 8486529196882861523002) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 1103486373048336416) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 16643981323) (lf 6493992588950267789338) (lf 1695889)) (node (lf 12349489318) (lf 139652607492186) (lf 12349489318) (lf 12349489318)) (node (lf 1117015867118911640) (lf 8412724216084984234060) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1153061709118554334) (lf 134706147213354) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 101715631349909) (lf 1035933476472012864) (lf 7305793463174249873470) (lf 101715631349909)) (node (lf 106115288670369) (lf 1008922871206674472) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556802080) (lf 1130488177992351752) (lf 193520556802080) (lf 193520556802080)) (node (lf 3277089) (lf 6124985639985762959368) (lf 3277089) (lf 3277089))) (node (node (lf 2886000675) (lf 1026904284635398168) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 9371999926323713490988) (lf 1646665) (lf 1646665)) (node (lf 59930565173291) (lf 1103473178103300116) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424597) (lf 8781442887394336833544) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 1026904286984699928) (lf 7231862348601457147924) (lf 22541666230281)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (node (lf 1646737) (lf 8412670166292385923136) (lf 1646737) (lf 1646737)) (node (lf 991349) (lf 1103478676735262756) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 125351036780555) (lf 7305658338692754096160) (lf 3288473609)) (node (lf 105016045559963) (lf 94561490010152) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 8634085149367948017748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 134703329247300) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 1008918476045942860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 1035953265466703912) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1130507969201946632) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 855758700152012808) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 7822320290746845429784) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1035937872303685684) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742797) (lf 134701314785302) (lf 7315742797) (lf 7315742797)) (node (lf 3440993) (lf 5682263784414951669772) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3260783) (lf 7305631306099873546252) (lf 1335429)) (node (lf 22542605918217) (lf 9371972893730832941080) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1144050653250650164) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 134706147213334) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155211) (lf 12886040640) (lf 101165807435798) (lf 1155211)) (node (lf 11215908654132681342992) (lf 112163608428616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262509764628) (lf 8043735289215570313288) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056427) (lf 1130500274633703462) (lf 2056427) (lf 2056427))) (node (node (lf 12013756563) (lf 109960223064116) (lf 7453277329477995986980) (lf 12013756563)) (node (lf 11732696719070832476190) (lf 900822184887795752) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1008927827197329612) (lf 9371999951612480929882) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244301) (lf 1103512763743715396) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 1144039658134208519) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 8486367059599694495788) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 8781370829800298774536) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 7305793435686459179020) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 16643981352) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 8265060181606887161914) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105583) (lf 1130525562596212762) (lf 2105583) (lf 2105583))) (node (node (lf 253969) (lf 15033524320) (lf 104465953177622) (lf 253969)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (node (lf 2040033) (lf 9371972920119112007752) (lf 2040033) (lf 2040033)) (node (lf 1941725) (lf 134701985955882) (lf 1941725) (lf 1941725))) (node (node (lf 116558434312324) (lf 1035930178205564986) (lf 7305793449980110340134) (lf 116558434312324)) (node (lf 35738356162593) (lf 918844280247222312) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 137998105485324) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293463) (lf 6124949611188743929864) (lf 3293463) (lf 3293463))) (node (node (lf 106113677910169) (lf 112160387203096) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172895966150788) (lf 8486484153190006341676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040425) (lf 1103503963892465676) (lf 6913040425) (lf 6913040425)) (node (lf 3260743) (lf 8781397851398063046664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 10200743943) (lf 6125039689778361270292) (lf 13221666949)) (node (lf 130303739076749) (lf 12885426228) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8634112156672061128762) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 1103490771094913056) (lf 2056437) (lf 2056437))) (node (node (lf 1302663) (lf 94560953106443) (lf 7453340374375221149722) (lf 1302663)) (node (lf 16711688377) (lf 136354475212896) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 9150611993433217990732) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067257) (lf 138001058758704) (lf 17249067257) (lf 17249067257))) (node (node (lf 12416393365) (lf 954873081225707592) (lf 8781650087062056714310) (lf 12416393365)) (node (lf 9445602264933595545776) (lf 1117009263874179112) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1130491476527284232) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 7010429355525432049672) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 8486276976612030644248) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 1026922976333217844) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261609034) (lf 134702523645972) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359067) (lf 909828288926007304) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79790579942186610048679940) (lf 1116976279532273688) (lf 828753600833699860) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 128652189450280) (lf 882806692772347936) (lf 11879456909)) (node (lf 9224227824150620029082) (lf 918828887084204072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 9150611997831264501844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 134703731900490) (lf 3285391) (lf 3285391))) (node (node (lf 837756402512576650) (lf 1053954470104891403) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161600707) (lf 1053968763756265512) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130512367248523272) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 999873890375352328) (lf 3244337) (lf 3244337))) (node (node (lf 94569074278532) (lf 8486403077401597247512) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 1008918473160097844) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 16844668950) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 666609713483513868) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 7305577262904345001996) (lf 548869)) (node (lf 1368103) (lf 8486421091800106762264) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1008926169741606964) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941733) (lf 16845832214) (lf 1941733) (lf 1941733))) (node (node (lf 110510650499205) (lf 11543863340) (lf 7305703368091958116372) (lf 110510650499205)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 9371972915721065496640) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 1130512369127571492) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 837764092583575559) (lf 7305793446681575456800) (lf 11879587985)) (node (lf 12685107373) (lf 1116987273641295912) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 8412724223781565628506) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 1130511271360757822) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1008926172627337306) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 900814488306352172) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1103512759717183496) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7453178234893030866952) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3359091) (lf 828753600296828940) (lf 1597575)) (node (lf 26940786647049) (lf 426024) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601153092) (lf 8633941019886220738618) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718443) (lf 1130494776270176282) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797105876965343236) (lf 13690830859) (lf 101166075904022) (lf 9887797105876965343236)) (node (lf 12953460909) (lf 126457259802696) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 9150539933640156676168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 1130507971215212582) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 128652189450292) (lf 828759099599880230) (lf 46732801155093)) (node (lf 12953575583) (lf 1026922976333217832) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701855) (lf 8634112177562782056544) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 1103512763877933126) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 1117019160754192486) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 8633977040986658373676) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 1103478675124649996) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408193) (lf 7010501413119470108680) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 81366679207956) (lf 2483200005)) (node (lf 59926672416811) (lf 109962706092076) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 8412670162993851039802) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 1130494776672829472) (lf 958547) (lf 958547))) (node (node (lf 647199) (lf 15435874315) (lf 882809985133166614) (lf 647199)) (node (lf 1387172460461588500) (lf 136353669906516) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950549) (lf 8043735291414593568844) (lf 16711950549) (lf 16711950549)) (node (lf 69826975227967) (lf 138001460477994) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1252017190627065862) (lf 1144016569262653498) (lf 909823886718533674) (lf 1252017190627065862)) (node (lf 106115691421881) (lf 1117002666804314152) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587295) (lf 1103458883646619656) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 7231754255613330292744) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079192) (lf 126454038577176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027736542807803314182) (lf 8486511174787770613804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8120999977) (lf 137998641578004) (lf 8120999977) (lf 8120999977)) (node (lf 3244363) (lf 891787497708011528) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 774702708119928856) (lf 7231844334202947633172) (lf 188423)) (node (lf 1062952877763625100) (lf 15033172020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843407) (lf 8043681241621995257920) (lf 1843407) (lf 1843407)) (node (lf 2056403) (lf 1130525562998865952) (lf 2056403) (lf 2056403))) (node (node (lf 1695919) (lf 102263909990440) (lf 828752502127362080) (lf 1695919)) (node (lf 34638576050203) (lf 139653278580836) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 9372062994310682837068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018081) (lf 1103492971191943216) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302635262088) (lf 1035937874786959432) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1597507) (lf 1053962166686400552) (lf 1597507) (lf 1597507)) (node (lf 1843361) (lf 134699301552136) (lf 1843361) (lf 1843361)) (node (lf 3244331) (lf 693629111150755848) (lf 3244331) (lf 3244331))) (node (node (lf 1351717) (lf 1053925882802372632) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1026926274868150324) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234498250) (lf 1130534358286712852) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3211615) (lf 7305793433487435923464) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 738667307118805004) (lf 286739)) (node (lf 10847144907794660253702) (lf 9371900836136794882072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314800843) (lf 1144037459110920244) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 138001863180310) (lf 15906676909) (lf 15906676909))) (node (node (lf 900803497552822404) (lf 1138740) (lf 7453376399873705295892) (lf 900803497552822404)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7822338331533634011208) (lf 14698569875) (lf 14698569875)) (node (lf 140754200461496) (lf 1130525563267301412) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 8781397866791225835556) (lf 1543675923)) (node (lf 35738356244527) (lf 119852807651368) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 9371954915616207143002) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 1130534361105285182) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1026943869403299936) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 134699569823756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 6493974564656153624584) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3375481) (lf 909804095509184524) (lf 1335443)) (node (lf 25841543503907) (lf 13690830888) (lf 25841543503907) (lf 25841543503907)) (node (lf 14832738507) (lf 8043681238323460374586) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 134702523695130) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 14227767307) (lf 891803990382395414) (lf 112711552835717)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 9371927884122838220872) (lf 14967005383) (lf 14967005383)) (node (lf 2105589) (lf 1130512369261789222) (lf 2105589) (lf 2105589))) (node (node (lf 10182981059645284720644) (lf 900822189384204346) (lf 855785095410728998) (lf 10182981059645284720644)) (node (lf 17114325179) (lf 1144016568389681192) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 8634112179761805312100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178773) (lf 1103512764146368586) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293663) (lf 1144050654123114616) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 8486421102795223040044) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387704518) (lf 1103486371706159116) (lf 130857387704518) (lf 130857387704518)) (node (lf 3547567) (lf 6494001586253917896712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 882786895388655636) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 123156845821996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695943) (lf 9150566947541339553850) (lf 1695943) (lf 1695943)) (node (lf 974899) (lf 1130500274231050272) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 15704612970) (lf 999907975236206614) (lf 1187975)) (node (lf 12819259559) (lf 126458467762266) (lf 12819259559) (lf 12819259559)) (node (lf 16711852185) (lf 9371900864724097204300) (lf 16711852185) (lf 16711852185)) (node (lf 14093884496544902398014) (lf 134703730999338) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619768329) (lf 954868683447631936) (lf 999906881764573252) (lf 18143619768329)) (node (lf 106115691323553) (lf 1035940071326973992) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818524) (lf 134699301388296) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178785) (lf 666607513118081032) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 774702701744554008) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 9150611975841031946284) (lf 15503777987) (lf 15503777987)) (node (lf 1621361843262521384) (lf 1103472078591655956) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3490125) (lf 7231916385199915925512) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 900803497418096664) (lf 6125057704176870785044) (lf 1368199)) (node (lf 3288719399) (lf 16643981364) (lf 3288719399) (lf 3288719399)) (node (lf 1679505) (lf 9150503900445091135552) (lf 1679505) (lf 1679505)) (node (lf 1728691) (lf 1130494776941264932) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 112159514787880) (lf 6494001599448057430048) (lf 2214731789)) (node (lf 11585104751532957843482) (lf 136355146301546) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350171) (lf 9150566961834990714964) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 1071953476592713776) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845061103626) (lf 1117002668079775816) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5570650179) (lf 1053965465221333032) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 134702523547656) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 74769609441288) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 8412580072309605793816) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 981894675969933364) (lf 13490495625) (lf 13490495625)) (node (lf 1126030764498763978) (lf 137999446966294) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3342687) (lf 7453376393276635529224) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 882782497342144524) (lf 1106053)) (node (lf 15503581351) (lf 8634085116382599184408) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478226456714) (lf 1144039658134208564) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833871) (lf 138002265882646) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 221195) (lf 12483387450) (lf 855768595756695574) (lf 221195)) (node (lf 35737416605713) (lf 128655746220096) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308438262509879316) (lf 8633995070778330677320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007707) (lf 134701314818086) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 828759099465662500) (lf 1812127763)) (node (lf 69823216705567) (lf 136347495333928) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 8634112174264247173210) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 1130514570298343492) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 1035953267681312868) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9150422824656682041388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 1103469879031496716) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522875) (lf 7305631303900850290696) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3506553) (lf 891813890684928012) (lf 1089541)) (node (lf 58827831894059) (lf 15301640232) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758931085) (lf 9150485882748046737466) (lf 13758931085) (lf 13758931085)) (node (lf 140203773485287) (lf 1130511268944838682) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 918828891648401546) (lf 14630871130) (lf 891809487940616214) (lf 918828891648401546)) (node (lf 1466531) (lf 128656551526476) (lf 1466531) (lf 1466531)) (node (lf 2040021) (lf 9371954905720602493000) (lf 2040021) (lf 2040021)) (node (lf 2007277) (lf 1103512761730449446) (lf 2007277) (lf 2007277))) (node (node (lf 116558434312338) (lf 1008908580441292858) (lf 999900283486847014) (lf 116558434312338)) (node (lf 17114325151) (lf 1053947873035026472) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862875) (lf 9372063007504822370404) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 630578716099051528) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808763408) (lf 102264782405656) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 7822338331541218279556) (lf 8634031084182186917932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 1130512367516958732) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162439) (lf 7305658325498614562824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 5903651739295679725588) (lf 11074117765)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 8634103149472806371386) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1130507970812559392) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 16644137080) (lf 828753601236353050) (lf 1302667)) (node (lf 12752191654) (lf 125359358771296) (lf 12752191654) (lf 12752191654)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554302) (lf 130850138996778) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805780629) (lf 1035933476740448320) (lf 7453376426261984362564) (lf 10805780629)) (node (lf 141300197695665) (lf 1026937269984591912) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321437) (lf 720650715021967368) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 666607514460258312) (lf 3195173) (lf 3195173))) (node (node (lf 3422904355) (lf 1035911484024356888) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 900822184887795764) (lf 4899528773) (lf 4899528773)) (node (lf 59930564976683) (lf 1130494775867523092) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473749) (lf 855785093397463048) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 1035911486239457304) (lf 7305649324896429572116) (lf 40133852274697)) (node (lf 4228243499) (lf 112162668904506) (lf 4228243499) (lf 4228243499)) (node (lf 1843345) (lf 9150539929242110165056) (lf 1843345) (lf 1843345)) (node (lf 958565) (lf 1130500274499485732) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 125353654517800) (lf 828759099197227040) (lf 3288604689)) (node (lf 103916399648923) (lf 837764092583575592) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 9150593983432754987092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227907) (lf 138001864130628) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 1026932871938015243) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 1053967664244621352) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1103489669972656136) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 882780298318888968) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 8043681219631762702360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 1117002666804314164) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742765) (lf 137999849668630) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 5903624713299868942348) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 738667307521572876) (lf 1597573)) (node (lf 2751782949) (lf 8634112137980363456536) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 7379562422871689527354) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 138004682096662) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 13422878792) (lf 882793492458504214) (lf 1269899)) (node (lf 11215908654132681310224) (lf 116561655005256) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916741) (lf 8265096218100487585864) (lf 14295916741) (lf 14295916741)) (node (lf 2056411) (lf 101166210785318) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 109960491499572) (lf 8781442902787499622436) (lf 14161240211)) (node (lf 12953575611) (lf 918836583665713192) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 1130534361507938372) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 1144039659006836836) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 7527172396562072010796) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927751) (lf 1103473177566429196) (lf 7449927751) (lf 7449927751)) (node (lf 3277119) (lf 6125057697579801018376) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7453376395475658784780) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 17046683688) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8412634134196832010298) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 1130534358689366042) (lf 1958065) (lf 1958065))) (node (node (lf 385041) (lf 15301927012) (lf 107764488110102) (lf 385041)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843353) (lf 9150620998433449492552) (lf 1843353) (lf 1843353)) (node (lf 1941693) (lf 96765278027818) (lf 1941693) (lf 1941693))) (node (node (lf 10256524826167014998022) (lf 1053944574500093959) (lf 7453376409769309945894) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 954873077803057192) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 16845283350) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 630578717441228808) (lf 3326231) (lf 3326231))) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167501956) (lf 8634058105779951190060) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121016393) (lf 1130525561656688652) (lf 8121016393) (lf 8121016393)) (node (lf 3293511) (lf 792708304429465608) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 720657307058569236) (lf 13221798021)) (node (lf 846773498580074636) (lf 13422362676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 9371981919621785370682) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1130512368859136032) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 94567328481320) (lf 8191210137324945391642) (lf 1433735)) (node (lf 16711622809) (lf 139653010145376) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 9371972922318135263308) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105599) (lf 1130507971886301232) (lf 2105599) (lf 2105599))) (node (node (lf 101715631349897) (lf 981894678989979720) (lf 101715631349897) (lf 101715631349897)) (node (lf 9445602264933595545760) (lf 1144030862041055272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321377) (lf 1103472077786349576) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 7231790284410349322248) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 8633850929201975492632) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1053944574500094004) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609002) (lf 138001058529300) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391835) (lf 999900281473581064) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 1105960) (lf 7305658332095684329492) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 9371927879724791709760) (lf 1745107) (lf 1745107)) (node (lf 2007269) (lf 1103486373316771876) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 136348502523944) (lf 891813892027105312) (lf 1187981)) (node (lf 1126004373065261210) (lf 954857684640038952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 9371972926716181774420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 138002266783818) (lf 3293443) (lf 3293443))) (node (node (lf 981871590588432522) (lf 1053954472319729740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 1117019159478976552) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103492968507588616) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 1071931485487022088) (lf 3260721) (lf 3260721))) (node (node (lf 125355869642914) (lf 8633977029991542095896) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1117004865827602484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941739) (lf 134701985955862) (lf 1941739) (lf 1941739)) (node (lf 3391845) (lf 6493920523659648335884) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p39334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6690782a50e16095402b8ed91de20264136829901ba061c0d381a3033e3ccc70f8e3f1cd62f0403380f701961c9c37c875b23ba3aec8fc82211b1202240a4922a8533483c38582551de23c0c6c482990442477475d4299a42205248ff8e3f1e06362403282990de21cd470f91e90eff064409f4299a4220524907870b04aa3bc47818d8901ea01943bf8e6b1db209b412086a10d3619a4386877900fa0a6401d833b1bce0ce40aa9217850e0b52908c77f1cd60a940e1877f24213c0e3bf8e6b241e015c8c68f028eff1dfc06f92171b12490c0b28f02a42f1dfc1438ebb241e1c2c12a8ef104423b640ea826d242e387a921d20f00ae0a94044524190761d623bfc1ab241e1c2c12a8ef11db2015c15286ad0d4e1a8434d833906ca0b6c3bf8d89247f01b4044520f9b861c2c91d92311cd603bc04a86ad0d523b64133920f034e068c7998e1f1c7e49040a4814f029648fa920c11700ce2f048fd869d0d3648ac065813f0e6a1cdc37886f50e9e1d1c0dc817102de148c11b8af0a41f1c2c91d82830d421a6c907523f9bce362402d91aca41f483c19c523d907a1d1a91dc6ad0d520992152c70b0d5a1aa4350869b01a2034c19c82a5247303fc132523790761eda91ac747246720f43925231833e1a8434d8283245f0d3c19c470b8e163c0a3e4c74b103e1f22916c74f037148ae08b806724492e9e35686a70d421a6c5d3521b8cd201bc16a470b8d421a6c90d92150e163bc41a48339243f034415652158d421a6c0cf834b06711c2e76c870b04863a541228dc300ae027413686a10d3e39ac8fd921f1b1202c40688181059a38fc70f8ebb022e075490a477f80ca03dc8fd826d01321dfc0d381a31e66387c71f8bc1029e48a608b92278196489639392238df2488639c81408eff09b4350869b06720b3419d8e1f1d76053c3bf521f80ae027407c80b0a43b068c8ef521b8e163b6406980d905063bc412182451d2a370c90cc05701611dfe11080f723f606dc3aa86fd0efe0a7a90bc06904121d64378870d01ea47ec90a814f000601f290ac069029e088409f820924271cec40f875ca41304fc03e91f18e6a20ec3864731907a1cc2385d1f11e060d247788a250e1607fc74a821b059a3aea8f8d1f10d421a6c19c8a250e160a1c1418ebb1de2086c0ff8e94a3e31a7c34e8667034e068c79991f124114846735834b1e05483e1a48f02a41b10c420b51e9821a045c8f451938142464a905c7010ebd48267989207a34e12c2902c15f24070134044520190a2203e421880e840b1d7c06587010e5507fe0ff801d040947fe350869f23fb027c0c051fb8316387a8fcc1d5041147de14c91f581961de48f9c83b0e4547c671f869f09be29328f1c05501612f0634f869d088e110c5d4cf29234e3cc24e7c06d011d1c2e35486650cba1c2c6c4806d17462ea41f785928e171c2c35486a70cca19742ca85930d1e017c16682df1c3e3aec0fe8225005e273c0a68de7094a04e25d5c06f050e076c10c4ba98d5a1a9c350869b011e02340b2816101a22e9e0698103174b0d9419c4ba38d52199432e805100a61662385c6a90d3e1a7434d86910cca197418685950b262ea45e083eb22ea2e8c5d58ba71e621a0c1fc86cd173e21341d6846d0e162e845d287f10a0e2f46291854e9783017c8f8866507b63ca48f191849753199432e86a90b262f045d48b070b862f448f1d1dd0b612f0648b869f17821a745e983a7073a478a8f8d1811b1147be00f91ed806607f28f5c053230147a68ef8e3ea3cf1b348f2c84d0e1620fe41f86a4a3c72ecc20c83f91e6147860808088a3bf1a8434f809f030947761668f02a3b7039419c46d78dbe18b436b51c5a38a1e3a8ecc1e103c619c2384c4970fb21a2c3848836a3af1a0c3c351d590861e128e9c28f067d47460ef8034a39f1c2c3d251cd83660d028e5c54f23931f4c42187f28f0f1a4c36747078f0e0d0438387a8a38f21348e2c84f0f05470e16191958d4a46543c351c18cea1a2a8dfc5150d851f5641a87d4a37b1a6c36b47dd909e1f728ddc6bf06c146e68db8670855720d43c342a385560a8c07451b7805e00c42c251b58a9e20cc41a87f4a3671b7434751b1803600c41db51af83ba467a8d6c06d2357040c04451a9823604ca2b4c37b0ad1469e050845506f6106a8d2c133005e08028d1c29b23431d6441d877886031a841838300a33f1a84180479990761e628cec7bd2337207c39d519981b6038401a51978d4a20048cac8351089077e0ee81df0ce1464e22b841aa323058c26a518f88be03a28c6c10100da057c0445177820201b40b091768fcb055c26a41cd90761f920e3c1cd01a2071a8c5c69b0d3a1a84631518980da040c04645698142115420945638ad2158c361455d8aba155c36151879b02137c6c2517581420dd48ba5185889e460e03883df06e60f4a8c0c06d020a0fb4046517f8342157c8bec4510a9145ee036844f07ce0f4a8bcc06d020a45de1f6808aa2eb10b42268412a2bf1a9419f884110861e9a382c8450e0e1e1c42087051062457a8b9c5090d2e0fe42fa84e322e31a943ee916f909e20fa3ffc8430ffd45b612786a50eea2094423516b8d2e14241fc84e888e71414272446388c611cc0745169905e459e427884ca2cb047c0bf51638906121401a51618cea457e345864f0581) (ReplayFast.packedGroup 6 0x4b560b5852b1c7949ce350828b0d3649cc19c92c10d3a4b542298638a5ab1a9c356828f06ca199c2d692d389624b4634f869b22fd49ce14592c10d361a7433380e5034e18e49659272a59f114c07452c584da09bc74c524980ce3b4c9248199028d4b0e0338d691d9a053c1ed8084a5830a3c961920505164b1490a92c1059a37dc72392cd1aca053c4d952cd809e4aba951c44708864a8a960c28b242a0b3496052cb8b5a12c2960cdf71c8e4b046eb52c982324872962c28f2586481418682df25894b1e0ed81fca58b184c348869b0d4228945208a591486295c33d82b10d0608a436691c70581478e06880d723c54a8633d92a0a587088c51252af80da4aba960c14b13654a8615892a0a52b4a546f581891bdd4a162db91a725094afe09f8117021e372295ec23b2467032c91987648ec720ec3b152b1851e4a4a6ced2b11b3a369295dc69f0d3a3b448d38ecca57301a41399242a56f07542d28210a56b20b43ad52b3822e4952958c24b048a39ca957c10501114ab63a992ab905a1c42954c69f0d3a36048d38d7ca52301a41109290a40b2cbc95592050d3e1a6c6fb92a903160664723917f1d694aae04c8e98a40b03ac07b80f51c8e35940369204a5532cbc6fb929b0dfa4a941399254a54f019c0a052a58d3e1a74222844925473acc8d38eaea4ab019c92a520581ea03c46b292051b414a6e086811725354a8616091c505d94a7e427878ea53b04242b381caa537487471352998d3e1a7405091a7082e10c46db529781ee03d46ae52958316064471052658eca499414d52938d521a9c3224d9d84863672948c03b00f94a3e334921505a91c6e41e871aa3eb47d414d516f8d3e1a747138e3b0b4a469c71c48278cb61a948b78826a3cb4794367528d8cea47948eb528b832a1be606587270df21d6c10746f5813601a439287270dea1be43a3875b0416003c0b85289907a1d92943c06924e94a167598d8124ea03d48d152838312032c05392818e4620ec38c527f81e2092c14d527d94a629ac0fa8ae0a41b11349064703888a112479047018f82032c381872c8de31d643af86f10e021c343df920ea4f71c9c065527981961c8c39386f10df21c343dd920fa41e020293bc82d0f7549d60ea820aa41b027434f869d241949ce33482d4a4e30db41e5526f8d3e1a74222844924db3ba48d38ee4a4d3469c7924b2f859a2cbc762525d8d3e1a6c225917f1da549260868117243a38a2597c6fd059a0a1c03786ad0d4e1a8434d80991dba2cbc1b2833901a2061c0d381a31c0e394c924925d0292052c044804f1bbd36b671c91a71c752cbe76e86fd165e0b3491d8287033e49a46d6526b80fa000c09f52699c0e01bc9348191022e019c078824504f20264935810901d210fc92a526b8d3a028448a85db1dfd49a68ff8e30a4cf1c6c932c83d0ef53b761668edca4bf013c044525981422e9622680e8965f0b345d282870dfa2cbc92c8187034e068c0cf925ea4c349840655263905a1ce292fd1dd1dba497c02b806f01120524924c2731c0e394c7188067022e03dc09f924924c31ce44168726a4bf4774703925d9ae2019c13980f51ca638c4924814f022e489292dc22d1ae149661438b2f174a076c04e806f01d2086492bc665089e16ba92ac0cb0e4e1be439c8146a4a7032c395829d24a31c043c0524fa49a38f40cc8deaa49b06440ca8e1aa41f001c1e251f78bb6385a8eec097013238a273ec1db177f015c0fe4ba5850e027403786fd0d5a1aa4350869b0cd2199c130920f174a0ce419d82cd165e03a48ff8bbf1e06048473e8ec51c0e3b7471882790322025c21f809d0cce199403391f701ea35c4026844d089e02d48cc843707093a3e71481911bf939f676e8e8f1cf93c0e04e91e29d1f090c7624e7790761cd25dfc2cd23ba01347814ba58d5a1aa404e82610dfa03440c381a70346067c922809904f239dc5df82cd174a01340584e7780de39dc6f98e251c863a3c07b844b245205240a5814f1ba6358402a8088977f1bf404e924504f202640cf81a3034e061c06886ad0d52098434f869d177e393c7168e031dda112c9238d6d009a02d42188ee90bb6137c5b3522980ce48a2925c1490111491e033803d01e6053c8f9c07d019647cc3864bbf8dfa49140e9819f0346069c0c380e50d5a1aa41308243059a491c04e869f0d3a02ec07b8bbf241a398a923c2790132491c3bc86f10e4649267038f0100ce112c065524784f20a6a922c2cd1d89483e00e91dca3f7207c3a54bbf84f2026434f869d088a176c5df823b0eca1bd439280cb01ee388426f8e66a3bb1ab43548287013a09841668b2f01613c0e73e8ba59dba089c6b84b2f8d5a1a9c350869b01a203ec5d2470b8d421a6c11a8b2f0c2a2ca237ed1dd05310a962ce83ca85330a6474a8ebb043e0a6438586ad0d520a948fd8e6b24620982152c2991d2a3aec0e88069241e027415286a10d363c0c77882831db2026413a86fd248a0ce41a482090eb620b490d872701d210fc06552459db209d404c8069034e3ccc5e0924381961c9c915c6f90eb647e237ecebb241e3c0c7788ed904ea0a649188e6b1d2a074415280f31b12013491581a31c3e38fc08b806d00d208243ae80890dfa052439d813ea4570a0c350869b0cd2484619c91e986920b52781c2990e161ab4354828f04c1)) (q (ReplayFast.packedGroup 6 0x385c8d38e12a61b09d40ea80990d361a74394875d019608442ce86170c722f04799530b82de285c984d2630e914c1e3f6876aa5f738fc1738ed8a5f3106c77447c18f461f02940d281019548d617380cb246a05ba977c0f325ba391a96ccec105ce3b7a367c14d0d9d4ab695681b6a43b0b341b05219822e374e0a78a129b9b0b9c0b74c4980ca03b4052807f17d34aac38e4a17822e04fa419c2e704711f4e34d86a10f1f068c3c2c28306711a2e04c82388c934bbc96c8a17011e374c90e92dd0f1e01cc3248dcd05b608b497a82010cba1aa433285930d0619d42e5868b106220cc42188350f0a1f4c3d48be9067e0e1c34f869d0d420c446268bdf186a0b041d48659243231225f4c69d0d42309c9718be8a4af18bc92b4dd3811e4b7496c808f1be64bbc03286490f1e390c0a480f303164b6c6e9803b021e04fc39a883b0e1a172c03f4181813e1a7c3508281055a03440c0521d8cd200bc0ed921d05b10d1614a8344a5eb027c34f86a125f5285e04792dd142d4b6611592eea59b0c4419f478f811e01cc34e86490f1e373416f8c188f1f285c324808f00e6373416f82db25de1a4434e86a119123184188878e9a0708b41a24a17a5de023c03986491b9a1a6c34e86a118c6306c16f8d3b056219ec34f8d1d0cba19943548a1705821e343d787db0b96171c6618d350b260e1c1d48d0308fa48662838494942f4bbc34d869d1836197433286a9142d1e3e15892a105da089c3c74dcd8cd2059c96482d28c93023c04f869f0d4219246e68151029e4b646e351e1a59618e2324c08f23c206940d1864906761a6c34e8a2324324b347058e1b0d924be470f52cd8d42023c04f869f14264afe0868182a4331a7434d8a231cae399c36492f91cd547868ff808e982721443c8c8430f21284e03280f3031606dc09f89f1a4c61d4a43dc81f0ed11b3e0a88dee8c93023c977869d23c221ec4f88649067e089c60989e68c931a7435089eb0d36288c34887a70f521eb442188350f5e1e44419885705da192432786cf14261a2c51051e19b9a05440a792db1b8d37366f7814d1b934b6c6e6408fa5de1ab435392191c5a4afc8f08e21011e35541108e311c4e0b3471983611bd6053c43d408fa57e023c9668dc8a3c34afc0478dc925ea3554036804f23c14bd690c8e2d045a4bba95fd2ef011e372490c8e2d257e08b46aa52bf82b238c290cc08f1b924864036804f0206056c04452199aaa48649739219011e3724977866905b208ac712805b03b60a9c0fe5219a5de486495f8075029238cc0328deb25d2053c1408e21020e0ab412081c31bd6065c33381a11c7a38a48ee827709621a7c34e91a71c76110c06587250e4e20f441687650e7208ec0078146a4334bd4032869b0d4248c41418e210672486407981871bd6053c03f870d10761cd40a252f5811e3724977869b0d4201ec95f82830672069c71e8e3102ba284c17052bf811e37243348e3310f60574169487b8d361a74350887a8e431dac3f68720a43300e401e8d951c4a473e07e82550559023e0478e3102c64864718808f05b61a4434d869d0d4229b454b8af115060ac418891cea43338840478e3105b64bbc348869d0d4229b454b8a83067a4a84719821b059a389a43cc09d01fa095490c4315a46238b2047c8791c4a0c5434d869d0d42023c6aa806d00a2022406980d1152e2bc45418339062238ca8d5d2f10f51023e047869d2612279a047c3151c620b848d5808f1aa946ae43c83152612304e348869b0d3a1a8451189eb13e20c449504879862a4bbc34d869d0d4221e471882e1011e355410e8e27059a38cc6f5814d10f7288c4f5831113e1023e09186ab0cba1a74333806d2606129c2658053011d21e618a92ef0d361a743508bdf18362fa471883111c660b3410f8e26862b4bbc34e8e3105ba0c544f38c1910f2304a18ad30b1aaa4bbc18a88791c4a07cc43d82291c5921ee036869d020602245d18ae290f34c2c6aa8e3102464bd49834315a616355471886910d3a1a844f583151c4e21e471292a1061a4c1a43cc06d25de1a740f9821b143238b45d191aa862b1a7443d86a113d621e434d8a2326163554718812325de0b346f58e33032e4afc18a873b103e1da49838e2503d207bc11d8e28a60f1ab43539307231a46b41b0530b9c620b74977869d261228842e0822d0456089450f8e2d1c4a389c10a82a7260e07f2984c14d1bd54c1e09186ab0cba1a74333805f094e4c1653693039392049c562530187b238da37fc76b002a1fb437f52ff8d4a20c44218840a5fb199c25852fb8036060a92fc0d101ba497a97cc6ad0d4e18fc1b047098cea11f42838708a40b481474e47df90861f7a97bc6130b61304e32e86650d521a742e3859518254bd66e4834b1c42052c6f54a1783ce07cc2ca8d3494271a7c34d869d1446284c29184bd142d4bce3098644a5e320d441952ef8d3a28ea976c8430fa54bae33d82b105854ba633482d8a5cf0d2471851cf85da1e3e19f91cf0f1d4b9611f922b0ecd4b8e15882c0a5c33c2c2228f0ea5bf0f7401f80808e0b1c1435252dd833a47fa96dc09f0d3e1a8496cc11903053c0e07d8f02a5af10dc05a484d909e21348eb5273a4e62892960ce290bb638ea939c28f24e62cbc96082231d492e9e0688101174d49ce960866924e60b528c3d1871aa9) (q (ReplayFast.packedGroup 6 0xcf41168af8a673083407280e30d361a7431c85ad00ca3c2411683db1c160a6c0a78781010a1fb438a5337867a0b9c5c7520f841a039407180d70d5a1a7c34d86a90d3a483c2258443088e2f0495d86390b5a3c8420b920d22ea4a6423582651e2609141ee8a46a41f1a9c35486450a3e06ac103920f03514cd699982711d8d483e10682cd0a3e06ac996920f04da3b12907c207041a47740c3806501961c8c393883b105a1c343dd8739241e053c50b8e30a65b0834103807324b60b340d45327a3ba38a40ea82049b5b1a7c34e8443088e36b2990c0f50c7e393a75dc69f0d3a110c2238f0b234e3c22753cebb04fa09fc7534ebb9d7609ec7875269a4d23cb298fd3271e354c6e26f8ee8a6331b2426f8530a62300fc053530f8d92371e173831c8f6f176c62647b185ce176c26f8c4c841b08343d88dfc840b081410547b1841a4c4470d930f1bee4c341038deb012e061c07280e300ca1a6c34e82750f62387c31c859d044a082c3af87ed0e56032c07a863f1c051ec61068df704ea4c4470d930f040e37ac04b818701c6019434f869b0d3a1ec470b84df0bb634743648e0b251e37bc07980cb0e4a20f43a387c5080a00440b847b1a61a081c6f58097030e039406b80650d3e1a748d384170836384c20e8031003e0d9c1ba85a51c1e00fc1ec83c50f6e1ee43dd883b107a20b43d886f30e4e0e5c00a80cb092204440798dc71bde381c0aa8134a623069c974530d83aa37f2985c69f0d3a11142249318a343176c7634735a3420a7a106c20d040e038c72387351c664a3c7104dd78342069c72b47358e6a089472387352616375a94dc8431052196a6ebcdd7022e061c032930d25360822986c26f04fa3b7c31f8f0ea6171cd410680e3251e4c2c137827d2636393a985c065022e061c98f929b8ebe1fb439e81469c8f19a418682d8942738f40d08e208e6b083407186691c8e4a3c16c420d8e6a284c106929b1ba5486602d815d0265083610381870c2e48647168e31069208325cdc065043a00f403e4a138e6a053c1038b9b142638ca5cdc1872616053c079827b17354c2e1038735029e389c509c11714254afe1738318a3c34aac3be4e6f822e025c9854dd783aa3b1a6d0d2230e911cd619d814f01e6081c0c38065041a389c04b8a170e6a1cec41d881f0e321c343948dd701963684737803d045601f26d0c0f300ca478403e80391b4221e49628e9ca3c3081c7138097067603cc06880e305263a7443c82ad1b42090401c80a49baf19a49518eb5034e0b62106c14f01e6081c0c3820d1c5209d45cdc225241108360c38617029e03cc0328097142e1cec40f87290eba08345cd4617829e03cc110826f24110836032814f030e285c39d881f0eba1cd441d870d01e60394071869b0d3a185c1129209041a01f230bc065029e061c50b873b103e1da43ae8729012e03cc07280d101c61a6c34e81d504ea032c108859d055a18e4120823b04724c3430b82e7034e3c3a5cdc18701ca038c34d869d1d82075413a80cb042249bc2ce86cf8c723bc2106c27d000a08342ce86391db1081e0d282070d9e375c75a46cf833a06940d180e501c6035c356869f0d361a9c354869d2642478436784430896111c5e092bb0c7216b472f8f091e4218fc20b9299241a10b41b082651dca11ac789833d048a0f745cd51e18d3e1a743338099013637269038ed08d9f06740d281a3030e01943678ec71c9603cc8f08dc90195478607280e30d361a74333827f23c23b626e4d311033a4afc72546cfa622067499686cf029e3722996d32d2622068c0c380e501c6037406b80650d3e1a743508183005e00c4086841b027e1cec40f87290f7a032c13b827904323c2c787859d0b5a49c4784532d833a01cc079929701da4cb4727533384ee09b476f532d82d219240ce80f31b3248349968e62a6434c440ce81a50346061c0328f0d1cce3b4c079809904ee4c8406592bf8e4e20b439c92bea643069407280d70d3e1a7435092ef26423cb2977c0e501c61a6c34e8441088a3c947998eab8b5a18e26ebce99040e375c9519311033a391c0a781a31d4e4bbc0b48649030e019404c827701961c8c393883b105a1c343dd8eab1d66176c75d807d045a18fc74e4dd780764b6c6eb533180ca00fc1ee807e9d57081c95180e501ae019434f869d234e106c757836706ea0f0c1ec8eaaa5471a7c34e92a2a65f09fc76c532d8bb64c6a995c6a70d5219142d68ecd1dca397c784827701ea4ca619e829ea64f0f641e25311834a386c98781a31c16081c6fb8dfd04ee06746f780f3030e019404c80cb0e561fb44108727105a1eec391883b0e1a05a432480e501c6037406b869f0d3a4c449078e1f0bb6385c20d803326464c962ce8218a41f039407180650d361a7431c85ad0b3a384c1ed920ea6234c441168e02a623069470d930f0346382c1038df71bfa09dc0ce8def01e6061c032809901961cac3f6882101c603741158df303b608642ce931126471b243115321883600c40c1531fa3f2392a904c06524d61fb43af8209001e0014904526b80ca1c5439e926aa63b112c5e04207834619a410382d8a63718fc73553199cc6469c72f531780ca053c0a25315903e1e7a95fc18701ae019434f86a1029e4afc09f531381961c8c41d8779053d4c4631f8e1ea61f1a7c34e8443088e) (ReplayFast.packedGroup 6 0x10b4906841d1b223b64765827f1c06032a6c8c0331b223aae28f8e6f87824bf2701c727105a1eec1b3803300ca0f6499283c49b23081c10691dd1a86061c032827701961c9c41687bb01c603746c881a1264a4b0a6c8c20723ba350c0c3806504ee032c391883b0e32364472d93111b31364613b8d43040e47740328e031c1e36446f5803f2505380e10391dd1a86061c032827701961c9c41687390e4620ec386814f142e38dc01f83d900fd350e5e08207030e019422484471c7e3b6437e8f331e1e06841738e6b1426387a5e0c63f03ad1b3e20d8ed0848f0b3478041d9859a381a0ebc20d040e061c07280e300ca1a6c34e82471c5a075c76f819f034e2cbc7278e031dda18e45c8814f022e167477283db088e05048ce83c883af08341238ec1040e38b407280e301ae1a7c34e86a105ce075c9378ef117223b941ed84411dd2105c2358a7483af08341238ec104ee081c71682e71a8647740c380e501c6019434f86910d361a7435080cb0e4a20f43a387650f8a1b3c77291a71dd20ff45c88ef10bb6318c626823f047a100436384db09c207640eb85fd104d2e4634d869d1d550ff613b82e70022004c0ba83fd047d1b3e10391dd048e3b0413b818700ca032c393882d0f76039406b869f0d3a0f6c36783c506ce0db497c46cf81ca038c34d869d0b3a167c3674a13829e39ba14ec3c10cce06842584247840e08348ee818701ca038c34d869d053a091c31c859d0b5a2f0413892230342284c5c88f1f845a0f6c6f94b91840e4774138818700ca032c392883d0e8e039471c8f251d9a384c1738117045a05d48fa84df048a4a647904a138d52081c07280d70d5a1a7c34e86a1142638e47928ecd08860b9c7908417253248348ba846b048a099478983dd1721284e354820701ca035c356869f0d3a1a84223844114263b4c79682e707b6105c906846b1b7e099478f5223978209c4072869d0d36038c12386a9041a18e42d6859d053a081c8ee818701ae1ab434f86a11c42392c72f82e7045a0f6c6f984411cc6105c906846b04ca366478fc245172137ce03292789783091c10680e501c61a6c34e86390b5a167414e820723ba061c0328dd71be6392c72f8e6704da2f026f9c29d1bae091c10680e501c61a6c34e86390b5a167410391dd030e01940cf93351e123c345e0c3db088e1c041e44247853a081c10691dd165e4cd46f98247041a2cbc99a829d040e47740c380650d5a1a6c353869d0d422f048f080cb1e3e1c9c7108e4b06c220b41738c2b184e1eec2ed92d6a3c311149114f1f83420a741068b2f266a091c5e0820723ba061c03280cb0e52207c3cf8f1f0d92284c95f8ed29e3f081c10691dd165e4cd40c3806501961ca440f879f048e0c6a5e0c20723ba061c0328e6b25f606847998bc11b93032c394881f0f3e0c62123c20d165e4cd414e820723ba061c07280d700ca1a7c34e91e1048e38fc73592fb0342387c79981171782032c3928727107a20b43a387bb02ea137c79891a708363ca41b3837507860f6478f424780ca081c106829d165e4cd48f091dd030e039406b869f0d3a091c6e485db2446032c393882d0f764b5c9348e3b234e106c71c930186ce0dd498083c2a5af488c07280d700ca1a7c34e86c90c2a4b0c0d08e63234e106c72f836706ea0f141ec8e5aa587039406b80650d3e1a7479691a708363c941b38375263d488e34f869d2616112c911526985ce081c8ee818700ca49760658729103e1e7c18e518b822e05ba6e4d1dd030e1a7c34e86671c9638a492e81a101963b4c394881f0fd64c646e44247a3ba061c04782471c96497469ed2b31bf9091e0c380d101ae1a7c34e82e723161b1c36482471a7a1d9441e872501964c2c911c449034249a2907d1a71e5934f634e86a1047a0a5459542478d3e1a743508c4d0d22111426d84e101961c9441e87650f8a08fc11e801303b2075c1208245048e1004413841d016e34f28f0d1dd1be7375c7198f0d1c16045c0c38ebb24a91dee08b9222853b1a9c354829d0c891c460a78a168e071c0c79484411e610a7690781ab040e08348ee818701ca038c032869b0d3a18e42d6829d04821dec1368243048a37cc38881a7265a36fc8f0920d0e1a3cb441d92ef24a71c8c0654df39be60832388c22d053a1dec1228241041a0394071869b0d3a18e42d691e1053a1dec122826d041a0394071869b0d3a18e40d5820723ba061c032870d0e2220ec41687230efa032c9959329088236c473ed20d1e1537ce0a78d911cfa37ca8f0c0d101ae0194042933100fa0f6c789803725ae36da3bdc20d01ca038c34d869d0c7216b490780731da6069c11693351d8e37f499491e125850a76354820d01ca038c34d869d0c7216b4907820723ba061c03286ad26760994906829d1da63b3476881a7045a110499a91f4853b1aa410686ad2676099490680e501c61a6c34e86390b5a483c0d5820723ba061c032826d0ef6069c99c829d067a38e471d844124a51dee10680e501c61a6c34e86390b5a081c8ee818700ca4cb47928f2d088247d214ec26d0d4e1aa410686ad2676099490680e501c61a6c34e86390b5a06ac10391dd030e019434f86a106c24ce419e82e724a60a746118c270efa1dec1fd882d107a3c843888765045a0f6c11c800501014cee0d586ad0d4e49cc1b093352672)))) (q (q (ReplayFast.packedGroup 6 0xb9c78780ed25323c2c2ed8db11e1214bc068869f0d3a0f942b38cad08f210dc1ee8f069b33038c072820d03ae03d414e8c351db207640cf8ec703423b4c3648dfd022e3b3429780c1030e019434f869b0a620f943f48caf105a01dc9104c35972218fc772452f853a07640d080e503ae03d4076852f1752067c6a19299186a3cb43648dbb1e421cec17380d10d361a841f28567187211e421b83dd1e2d30d614e81d90342075c07a80ed0a5e2ea439d819f1a860b9c26f85db1e4a075c0d080ed1b7e0394068869d0d420f942b38c3508f210dc1ee8f1a853b0a740ec4d91a41a36fa5dfcf0d1b62137c73e46ff9da6369426f920d1da114be31f8da91dda483498d43f78c7e3b020ecc1d701e608340ec82cd1ca507660eb80f301da36649068e631c96076473585db0d3e1a743508e570a5e0b9c1b58c4d1cb60fdc21b8c428a5f075c07980ed1b324834731820d1c96076473585db01ea393c05f820723ba395c1738def022e14bc72181db04aa2efa297c065007a074c37f823e83b3075c079932083af083410380e501c61a7c34e81d903ae38e48d38b912615075e0ec81d7040e08348ee818701ca038c0328e030a5e067c0d091f71b22032c392883d0e8e05c470b932e9427387c5098f0e9783384c7668f091427045c17381748a5f380c0ec8207041a47740c380e501c6019434f869b0d3a1a8429781a723ee2f046d091a71c1e385c3a3883d0e4a032c6e692e105ce31446268a130c3239aa70bc17102e6045c1738e0a9c1f038c072820d03b2069c8fb820723ba061c032931f2586032a703ce0b1c2e0ff496b4bc181c60394106852f17223682297c20d0a5e2f0407180e503b247dc37e8279248914be5e0820d03ae07646c88e03040e47740c38065019614bc16686fd040e47740c3806501961c9441e87c51c061a7c34e8ec51c1e469c7038011022e4b5c70b4e079ca6081c8ee818700ca032c393882d0e72381a707c1d91df514be392883d0f8a1d1c8ee818701ca034434f869d02e605c4008852f05ce3c2478791a725ae3c2a297c729103e1fac392883d0f8a3b1c76692bb1da63b641ff86c9083a14bc2a583e508f11cb639680ca9c0707640eb8207041a47740c380e501c6019434f869d1c06067c0d08d4323ee1cec6c882e701961c94394883d103e1d1c3cf8bc11c1e469c8c591e19c36137c70b4ba99e66137c5d44e0f8e760b9c79493251e49380e0ec820d030e0394071869f0d3a380c0d391f71c1e4cb46d091a717224b841738dcd142647826e6ce1f088a385a509c065142536860d381d9040e47740c380651cbe384c6e68117029e3682996cecd17224c7a8fbd1f704ee09e47848b911e1d47de7638ecd1722488a707ce03034e0764103820d23ba061c07280e300ca1a7c34e80cb0e4a20f43a387651b9a469c5c892c31c1e05bc0078117047e47dc70f4e0f9c064b0c393882d0e72069c0c3816d05ce383c72b52c38e4e20b439c92c29b9b384c7668f09022e37328f0d1e11cd54c7e95d84451db1483e91193389c0707640eb8207041a47740c380650e7636440d48e030dfa09e40658727105a1ce49078e1b0e22399a907c20d03b21cec10381a91c061bf413c81d71b2247740c3869f0d3a137c98f91a71cc6483c70b531f83b2081c8ee81871cbe384c907c14f2451380e106820703520b340ec80e501c62e4477d4d918d3e1a7431f931d1e4a4bbc9074ba98d3e1a745d44d438d3e1a747848f0d234e137c785473ba576137c76941d9840e47740c380651782350c0ec8e3f1c524c7c13c80ca83b336445e0869f0d3a1a8414e81d90e76313473781a71d8e3c3c9968dd78bb63c2a39dc29d03b236440c380650e76069c6eb8a131c151cee14e8d431782081c8ee818700ca06a437e8e03019609e439d932f822e37f2701c29d1c0507666c88d431782081c8ee818700ca4cbc0ec80cb267639ba0eccd91040e08348ee81870e4a20f43a38171022e0764705532f9b22350c5e0820723ba061c032816d265e032c39d933b834e4ce676382791e1d1cee103818701ca035c032869f0d3a06a437e82791c9637f476984df24d23b4439d841b103e0d9c1ba87bd07860f64765532f9b22061c393882d0e72380c0d38dd71c1f49a47054e038e4e20b439c820d040e061c03281a9059a394c3888d43041a039407180dd01ae1a7c34e8e1b09be385c20d8e0306ea383a996c207041a47746a1818700ca36445e08f0f1d8e09e406580e501c6037406b869f0d3a106c70183751e0d381e9348e06a6571b2429853258d920c7298fcd431782083410380e501c6037406b869f0d3a4c2c20d8e0306ea38da98cc41d082d49a6032814f0281364610391dd1a86061c0328bc12446032c394881f0fd61c9c41687391b224c2c98c8ed91da249a4961531997823644985820723ba350c0c380652446032c392883d0eca0b9c98f823904824c6298fcbc1041a0f0407180dd039e19942d78218a6332f046c8930b05ce081c8ee8d43030e019491180cb0e52207c3cf81d701a2038c156833b06314c468c58e1aa617081c97dc64925f34b0471f52d78bb61012961ce4b040e38a40c380650e2237f293cc69f0d361b2426f8ad4a4d3061c0d093191da5488e13b932e9b23350c5e08207041a47740c380e501c6037406b80650d3e1a741f984170836) (ReplayFast.packedGroup 6 0x64c04b85db1ba5076614281d888d3028434f869d08ae106c1ba869b0282152420b83f3061a1ab435392bb1d9611241ec8ed90a5e45fc23482851c960d84760833d1511081e72182069c8f12b47664e4388a2385e0a08e0f8d3e1a6c1fb445b88b6380e08580e89baf4acc70f4dcd88a20fda6dfcecd1b231104768494184e209ec74e48e58d3e1a6c0a0845f07ef15642a442078d3e1a7410383f71282469c7928e031b223174786924d048f3ccc12382790892025c03281d511ca16946eb820498bb364404b819318b936460768d9098bb3ccc13c869d0d3e469c792844901420194065872310761c6462e8eed241a11346d08dbe98bb1a7434f91a718ba3ccc792844904f201940658727105a1eec6e68f331e4a11240328eb50b4a0f22701c3f71da5375e1108eec98bb1a7434f91a71e4a0f648ba8f1a9283081c1fb8f330282199434e86a11e5a375c07580f301ea03b47338eed1b7e48c404e8f0d1da6176c17389411c060a04074844f1e4a16bc2cf8c5c9c073ccc75a85a10cca1a7435085b118b9375e10383f71e663cb42228dd71e1a3b4c2ed8e03048f091c75a4e03840e0fdc7998ed3012e05a434d869d0d422394776822117024ae496a8b2a91cb050434d86a10506239419c4dd7840e0fdc7998445012e01940c9827f01961c9441e87470eca3b4c2ed82e71ba708fc007816e9b4309146d04dcd828236a614086ce9b434c645df4d99a40a3a92367c0a10d3e1a74226810b0d9e106a1fbc69d0d3e0fdc8d392fc98731bf47874bbf807202a21fbc4df040e4c740ca80971e620fdc7688bbf1e160a1c14189091b312efe26f8ed107ee09ac1038f31263a065404b806505ce1b2472382811dd203d492e43fb81961cac3f688210c450fde10384df1e624c740ca809702820194768827907ee2514785890901961c9c394882d103e1ce43ad879f18720fea484c0f301ea242473149459da21a6c35082e70d92251c4a280e902162efa1fbc20709be3cc47688279263a065404b806507ee032c07980f51cc63ba49188f0b05ce1b2462fc44f1e421a6c35092570b3e317a1fbc20709be3cc47688279032a0504032869b0d421c9c41687390eb63684785833907ee3acc61ccc39165d368639587ed10423cc413c931d0d92113c7908f310b3e188a6ccceb31dd2088495c4c39a46247843888e6287f709e40a0869b0d423acc1fd8f0b07ee0ce21fdc279032a4c3a1fbc06523f2088477f83491dd1081e04b814100ca1a7c34e820707ee0fec05091a708b2106c7928ed306ea3c6c01f83d9241a36fc076852f04d60a141448eed1d6a09140ea82210472020495587668a5f028422c869f0d3a14ba1fdc3f7040e025c0328f2d187209ac142828905163bb475a8f0d1da603d40ea8221032636647928da107f64b926d0c06501960814391859d1076461438692df1e35366622085a3040930e622983f71e5a081c04b863f1dda3b4c926826d045a03d434d869d0c7216740328c2f1e4a2e4475a81d524ea08143ad83fb105a1d9c11f4c2f81ea110478f473584421cd48fc48e586923c021fbc3f701ce036426f8195040e025c34f869d11ca469c20b842d08da11ac61783db07ba3c4a618c0f501da36a2472c289050a09ac0328ed11dd23acc07a81d5044218c43c08f21230a3c5c01f83dd01021c3441d875904111e0607a84470b463c7a0ebc1d701950fde26f8195012e0504032869b0d3a1a841fb84530c7218fc2ce88e51e163b44774833901ea09b4116833b053e1df43c0882d0fda1d6c395927501963acc2238b911e41239634f869d11c930be34d86a11872148c6184909a4623ba21fbc4df040e050434f869b0d3a114c31c859d07ee1bfc472c0a10a5f106c013852e8dff0504229863f0d423ba45df822d0dfe239407446ff9dd21ab435486a112110fde26f8195012e4aec37f83f7088e03b41388f1e921302746dd8265048a24225dfcee91da20c3435686a70d521a8408480ff1cc60d84509cdbb04ca1cee12293368a5f1a7c34e80a1041a105a14ec0110785081e0b682070a5e0a2c14e8f0c8a5f386c0a0869b0d420a7478683390676374c73392151e01081e0b5809700ca081c297826b050a0a2c5df8ec71d763b7c0768039048a4a04052452f88a6050434f869d0a5e028420b841b08de1b3e01380e88a5f114c34d869d0c72167431f820709be05b40b5809702821a848f08f0b1dd20ce407a833b1ba6398c9478b911da23c8413684471e3d081e26f869f0d3a0b9c1038021004e0384367429d85ce3b4a106c46f01d1081e173873b05ce137c0b580970282019434f869d088e081c08484531da21bfc050841701da00e4074841d014e09ac9404207888e137c04b80650d3e1a742298ed11c961bfc050841701e600e420e928304e20fda0ecc5b30c71075e39392ab0101050610381d701ea03b40a08e2d1b2a483431f930a8283075c07680f5041a0394071869f0d3a1a840ec819f03420a7494c852f186a36640a08f0d1e5a3ccc17387b68283366429781d701da039414e929903b2067c34f869b0d3a1a846d08c4d18a205043648dd6828336840c38207041a477429781d9033e366407180e503ae03d414e8c3514261d2441687391c3e045c79480650d3e1a840a083e500ee30ba6d0c1d9033e038c072820d03ae03d414e8c351b32)) (q (ReplayFast.packedGroup 6 0x4c7423486f505ce313462886191e6645fc1b08e6b067a308a37ac29d07ea4c7473e8f0c87eb100c14e843f02824ba40378ebb051214bc1fa8f0908823c2a1fac69d087e050429782070d3e1a8417386ff189a24d41fa80e908de30ea201c29d08063b64224931e88d349bc7784403853a3b1c20192bb088623947694403888e36442348ed2853b091c103829d08061d1c37e8b2f0e061bd44c48b6580ca01cc34f86650d361a743508b2316d22d9c30a82350bb64a145b246f5848e100c3a38b2f0e061bf414e8207012e05a4032869f0cca1a6c34e8e9904422da45b3861516ca16dc1e092bb1d1e1bd4065474788060a741238207028201cc356869f0d361a9c350828b0672114c3a3806f059a0d9492d88f3021203a23a3c69b08060a2c0a086a1053a1d1c1368b9108a60ce419d809700ca385c75a822d032a4c4a5c8c29d0e8e09b40a0869b08061f1635087b785160ce419d873580ca1cd23a3c14108060a2c03284530a5e1d1c5c88e0f1d9a0f6c3db4747853a100c1458453045a1a6c34e86390b3a025c0b480651d32385c962924f0df1100e14e8247040e025c032869f0d3a2ef499a80cb0e4a20f43a387650f8a317468b8d3d186a30e478491a71e1646842ed92d70806004c20e823b048209146d880ff016d30d67949335177a025c34f86a105ce24d40ba800f0222045c11c8241048a090c94c8e07186934f668b8c5d177a025c032829d048e4cd40658725107a1f14391883b0e32081c34f869d1a7a30e49728f0b014248342268da11b6134f668b8c5d177a025c032829d048e4cd40658727105a1eec392883d0eca1d1c103869f0d361a7435082e7189a314449a81750022003c0888239048209141218c350c2a0f2a61acde71b863a5402d8c349a2f2ef414e8247266a025c69e4c5d977a025c032829d048e4ba499a80cb0e4a20f43b287470d361a741448c5d1a2e114c31c8ebb0b3a3c7c7844d17851201bc103809702821a7c34d869d0d420b9c49a8175001e08e412284530a5e18e407486ff0b3a03fc75d8c2f1b6d3176144869b0d3a114c31c8ebb0b3a3c7c7664c3581fe02c25dec1930312488496a429d848e081c34f869d053a30d47788b2f1d3a2ef44c68c4b9d82176c1128b66977b2cbc74e8ef10d5a1a7c33286a90d3a1a841e085a50b6e345c6258ec10bb608d47748bbd241a099261ac29d048e025c032869b0d3a114c14586391d82167462e8c351d3a385c112827525163bb262ec28b08a61a6c34e86390cca0f0476e85b2853b091c04b80651dbe064c14e8ef104fe032c394881f0fd631747728edf1de2064c10384ad26563bb262ec2471dbe064c04b8065053a3bc413f80cb0e4a20f43e2820702821a7c34d8ec10e22373462e429d848e3b7c0c984531b320a2461a8ec107b60a726ccc2471dbe064c103809700ca25040658725107a1d1c96c8172931b1a7c34e926c931308846cc429d812e0194123933301961c9c41687bb0e4a20f43a3820725b20a723dbced11bfa0db4924873f0f820f0a388cedf1d563bc2381cea71e260a62123c20702821a7c34d869d051e48440378281048e10fc3818c350e2230e408580e9131a18644c44711a63a081c73e87b68e070a041e086cf0c7e1c0a123c247243648c496892d4848f4844140806f040e050434f82471b5248c4388810b116e03a2388c09700ca390c72d827901961c9c4168739089e1c426d4c24724220a04037828f040e05047948c351c8e36a470192b89c8f30e408586cf1c8e03a2701c69f0d42380a95cc69f0d363b6476386c9021626340744f2988a2114c7218e5b1e4a3aac3db4f25889e3c22755c69f0d361a8417386c918a1396e229844f1e51390e2278ecc848f05047218e5b0c7e3aac70782469cb7390c72d8eab08a2091a72fc0cb251e1c9272dc3c10cce4b82721d2110502081c04b814100ca18fc90780cb0e4a20f43e28e5f1c86025c03292110502396c31f920f019601bc10381410d3e1a8496f8e0385ce24d47014e5b812e019472d8453241e032c79284511e193c96392883d0f8a114c2288c5c9cb748441408207012e05040328453241e032c392883d0f8a396c72fcec718721b3c9728f0a9cb7025c03280cb0e4a20f43a3820725724b7a723d1a11e1536a6140806f040e050434f869d0d421edc72d8da91c8e0b9c62689350bb6116c79047b78d3e1a743508f251da63ccc8d382e70f6e3cb2721c725107a1f147218c5d840e025c7998ed318ba4b9479647119c261c4472f52e586da4b5a123c2471da54b8622f84b0a5bf1ca440f87eb040e4cac76c52d5832606547865211828219a434d86a124224ba2729c1410d360a0c3508339069248c472952c384ea47e28d0c69f0d3a46844c452b985ce05ca959c7b9251f20f43e244178142105a14ec29d02e94936083924ca4bb0194065872310761c3404080050409495e15480e8a49b0d540e1521185064842922c0cb0e461c9c41d882d0e1a1eec03f80070785488634f869b22fe395a90dc169252948160858f0ea3ef1a7c34e918b8142106a78dd21b01d13c4e139827d1d393c3e037828101d13c0634f869b22fe393a77fc69f0d3645fc72541d98cca1a6c34e81d89ba71d1c3b28dd29df70a242974ebb85122e42759c33d184d39f634f869b028210fc1fb4e5b895a3ca26e9c2e704ee) (q (ReplayFast.packedGroup 6 0x23400c804d00a6116c21e853b08f11386907828100de01e432e86650d521a743508d891ad211142ed82e71ba620f440c84e11afa187c2ce8219230a076c6bc85931ac2163462b44e1888a167c30f41858d4201ac4718939120e07c474340bb81763c2c763863f1872176c0c28e6f1e1108f60658729103e1fac29640bba5d20a0405d8f2d1da20b9c31f8f310d92317c0d4894481774b54974828123ba18fc91184e10206176415682410f8e1f1405d87b71e66399c76985db05ce08f4392876703621dec70d47b7850201bc33384df03521edc701844f09611f1e22184451e651f1691192d523ba1a7435087c51e663b4c2ed82e7127e48cc11e47c5a4464b548ee84df03521edc7558dd68f6f0a040378e6f1e524ae22ecc103050201bc35686650d4e0d7c2ec83c10b5e086400e82db01111d9622e8eba8eb3014c8bc474780da1cee028808c8e6b01e46b491871d563612392c69f0d3a1a846118c2709be176c7994141951e29cc54d8141152d08e617380970eca374c11c82451b851c4603c869d0d4236246b48d5d0bb60b9c75946fd8d5a1aa413280791ad21bf46b6470b9da23ba4356869f0d361aa435082651b7609140788b9304722e643b2883d0e4a032c294917f1e591c0e7688ee90d5a1aa43508a128dfb01e43508d5d0e763522363c72901951926028918c8bb31a7c35085d905ce29ec34e86a11752176c54145d99db249e476944e180f2362493c8d8488d30f34046441b8216113c074440382160c5622880e885cb4a04054418587821a7c34e8d4315a1050617284e109b61b1c2ec85d3104d023e97c808e80f31c0c0c287110e0601e4714921100f238b471382210d3a1a7c20191a707e60614324866502821bf42db916f0e162c0c906923a82830c5405e80c5030a050434d87c488071c0c90880791c4e38b403c8315017a03140c281410d361a8420187b71c510c560a091ff030a0c5438887030836484434e869f234e061403c80651c4e38e4716822104de11a437e84490b4a4c9a20dc14123fe061420d8711859a01e4718441b88360c5638183148a5f47a43e9431581ea03cc0c28079062a388220dc141083647fc350818502821a6c135833900f2389c13792e71c59106e381921100f238b471d8e27083610fc2218e171c79106e11080791c76026c03280cb0e4e48ac714420780ca081c065429d887e110475d8f08840f0194912418580f206143818e32830b14bc0a0829d030a1b3c77d82070d3a1a7c8d380a100f2050435086670e22106c71c47118d3a1a7c8d380a102821a84333841b00f2019471691dd1c7e03d422480cb0e4e20b43dd844d260247da0c2c29d030a081e10384570e21061629789410d3a1a7c14e91a701420fcc03c81410d421d1c4c68e391d5e03d40c2822102321cd23a3c52f053a1a7434f91a70142050435086670e8e106e0c280310836115c2584747928211a41f9807900ca38fc7168e2722de112407a8221089a47dc1ba8e3707b24974378800b041511a634e869f234e01e40a0806508b247dc018837523be38dc7168e391c4e38a401f83d901ea0884040870d10761d642d19274853b0a7423446f5867a06da1fac3f51c3d0a7603c814108a61bd414e86f50a5e05048ff87468ebf2be457b831116111cd670987351bc91d1e4a080791c7638e471384ad00f238a404d8e2d044203d403282071c7a36b492146f5828247fc37a4735829a4822388c1410d3e1a6c0cb818d040e37bc2ad85488deb114c29780790d3e1a6c34e8e2d1c7609c404d86f5051218e42ce8c2f031a081c8bf8e208deb14bc03c8e2d02821a7c34d83f700f2389c04d8271040e1e0471e46cfa6664cd4760452f8c7e0504297828123fe1b3a297c6f500f2050434f869d0d421c4429780a1234e106c71c803103091c4631f8ea70dea01e40a080650d3e1a7429783f30142106c018836723be38fc713916f08920f2c3df87ed0ebe01e403292b71c511c0e0a091fe8dff026492a46cf80f219240a08e3f0d9e4b0237ac0e702821b3c297c63f08d305048ff840380f24bea1fac5db1bf90a7675d91ff1c71091e91b870c840f065c0cd8e1a80f3050434f869d040e091c07580f301ea01e414e8c311c9e0274906890907ea1bf45978c4b1d390fd61458453242a3c6a14ec079048e03cc7294079848e03d40798207053a0fd403c8f010e223bb203cc3f50282081c14e869f0d3a4ba414086cf080630e478585db16ce025c103824701820fd414e840318720504974828100de391c79286cf1e164b943e3882d0f760db403280790785100e1fa82e70282081c12380eb25d21a8434f89351e1e113c22892fc87eb091c07a8ec10282081c123829d01e63bfc76383f500de0a0476992b9089e4bf21fac2471d3203cc77f829d1db2081c34f869b1da61b241128b68853b091c07a80eb040e050434f86a108a618fc7608c311dbe0274173893301d20a2474e82251645091e1038247053a03241fa84030dfa2cbc2348449254a4c7c1108b6488070fd414e843f048e081c0a080730d5a1a7c34d86a70d420a2c19c833b080614bc37f806f059a0d94084917f01d21bd492d88f28dff032421f8e170dea1cd49518eb48deb3ba42218eec88070a2c21f81410a5e3b442218e171da50fd614e8247040e1ab434f869b0d4e1a74350840307ea) (ReplayFast.packedGroup 6 0xbea394c09f22c905fe04f817e82fb027c0be4183813e060a280c69f0a01023e1f9808e8e4f01e4954472580a24622391c05322ed1c4603c8d848e1701e46c0470380f235f237ec0791af11b3e03c8d6c8d2301e46b4464980f235922ecc0791ac1156e03c8d5c8a5f01e46a8452d80f23532270c0791a9111a603c8d5488b71b8436143fd8c1a1b0a1fad2ad00f90dc604b811102dd0dbe3c488250ee90d8e07a929086b70c2413043498c220982174c04d01f201b492542a5832601a450b42998342156c0e242398a92121c27f423790f61d2a0ecd26b030b1fb43d0418184f601a40c992bf23f21d6c416879c81970d8c35a835a811f0224334852f0cd20b54350808905061a6c1a4833901a2037406b808f01960134046846b0165032e350808905061a6c1a4833901a20ab435686a904ce01440b291ac811f023c04486a105061a6c1a48339034e01e48c3869f0d3a2b4205dc83b0e89023e04486a105061a6c1a4833901ca034406e869d0176023c06585db046e0a6437e863908d20762065c0891d3209f40c0408f8d420224141869b06920ce40689231252a02ec156808f034e037406585db030318fc14c40cb813638a47258ed30886032c0b2920281971ab435482671b4a01448d680ef029248a205dc0790309023e04486a105061a6c1a48339034e034405d828f01360c3434f86910d3a37dc6f58d3f261a386c8f08443055a09046fe808f04ea31ec11d8d1d189a1d9c3b582e9067e20b43f687a70eb61f2c4218211080a20a4343836f06e2196a047c63f07e902260448141011e4bd403682a501a214b2044c08f25ba032c047807925d21b3c0448e0b1aea3c2c72b8edf00ce062c0c0809b01ee3784087814b054a06941fe92268113023c03c82390112360211cc0cb0d9e023c11c808982ca02221fec44325dd0a968ff808e8473026c03c8d6d252e35446ae8067032e4b6c6a6810f029647fc0d28d850886489a044d2f500da022406891fe830304640ac925f23bd04fe087814b027d032e04792dd25d2023c0658ef300f235d497a806f02060602065c66901960b4a0c2cd690c7e176c6c440cba5d2032c081808f25ea01bc0c0c1650111032e974828100de023c03c869b0d3a36046ae8d511ad2026c0c6806704ee18fc6c484450bb6057c6c286c9030a060464582410c42206c4108823105a1fb43d187390e561db4065823b0362003c09f41858bb601e46a88d5d0d361a7416d8a2302964b6c6a6415f813e0694201414180f235c205dc06700d237da047d2e9017638ec04787651c7201ac220836d028206147168e331c6201e46aa81011c5209dc8ee806f02be19240448e25006e013402982431b2a38dc6f580f1083e065c1724185a3ba38cc710818d0eca38e40358e2904ee38b407b80cb0e4e20b43dd833d0d4e1ab41b0828900de06140ed82a5043106167168e290d5a1aa47128261048608a457c4141817618fc04740bb82823bcc0a092e90176061476f80791aea04047638f0b00de1ab435586a902be19240448e8104c2013402982431b621c44783418580f235d4080806f0d5a1aa4270845b04ce0134044815f1de5050605d92e900de17640c281410202057c04881c709a20b820c2c0bb0bb2040439182e725d21c0c367819300de1ab435386a90d420cec1ae815f0c920224130804d030a4afc3cd883d04723ba46ce8a428473374c7788e9503a608e20c2c5d925d201bc05d81010d4e1c0c356835d02be02245d1804d003a02441ea86a90c92098419d872305ce1b3c0c991dd05121d9410c81850b3a4b4495f879d0f421e7c41687ed103e1eec3a6876926220ff474581d30e150ff60c983fd0886137c1e28bc08bb302ec97485d90eca199c969472381764ba4381806f1d8a01e46b481011da23b0435686ab0d52057c324808904c201340298da51b3a3b2c388c43d083e2922381c0bb25d201bc35686690d52041c31f85d909c2116c133804d0112057c169445b820e0a0422d82ac8bb301e434f869b1b1245fc39a44e18c92050222dc35502810a7601983bc828319a416940bba5d2477405d81411e164a4c76f8e5701ee062403c8d750d9e1a6c34e82890eca0a74784806b06da032c393882d0f76114c31c859d078a0f5c8f58f0682831a9c35680bb06c24ba403c81411b02398c381804d0bb1050697480bb0d4e1ab41b0845b09c2050417386fd0bb301bc2ec41418d4e1ab41b08ec11db2392c19e8d410d3e1a4434d869d0d420502270d2e901761a9c356836108b6064c36791dd00de1a6c34e82890eca114c08286390b3a138417385d90dfb1aac34f86a90d3a1a840268053087a29ec54183f914ed1766082852c89c33b047258dbf1d9a03dc035836d01961c8c393883b105a1de43dd9329078a08a41ea873b1ce5116e03c869f0d3a1a846b48d6d1aba1bf41738711067a1d946138c231afa0fe4610846b086e307c1eb8d7881774ba403780790cba1994354869d050202ec31f84e11aea3c2c7638c390bb6116c78485af0432167c00e81db23023a042ca8f070b1a34ba270c63f01764ba4140806f00f2197433286a90d4213846c08ed11e620b9c22d8f210b5e08642cf801d03b6460474585951e2e163462a44e18c7e02ec974828100de1994270810308b616bc10c801d0a5b0fc4046445b88a2040c35586a907ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4702713c7e11c4b4bc48e04e2188a211dc0744e1f8ade178270dc47d09d1385e03487bf24ee482c93d800b0415384e04d84450f9d383e04e80fb01d1382e00d81fc9c0f145427f4e0380b202ca6fec05b040137de6fe81911bed37f66fe90970332437a6fec1970326066c84c4d51821235426fbc1950326432a6f7c3c51bd7091c0404de78342042418a4de580ce1fe48ce81469bc3010403380ef014a04fc6ebce770e310c66138833d0631374e33f82009b9b00fc07a822d07ba02026e4c271067a37226e1c03f07b20f146dfc24700fd36ee02680b29b6f008c0bf4db18a7e36b624384f89b53184421e4c5f814a317c0dc4da58ce2077c01a85770405368619e818d07e936760cb92a69b33121c288853309f1362608c884b833a05f22b1c243109509666c48f0300aa096412b81c7027a1a042b14d9587e202426c8c5a70ce136260838f0300aa0964059813d0a361a041a941c3820e070a1bec37f06fa19c26c2c09904ee48d2152c2a5242608221acc847076d0d4e1ac83530d85360622783d28c6718cc36a4b67833e2d9a521c1d114862e6a6bec3510d8535e637085390db135d65f480a69ae3157c0e54d6d8c0617b25c9c103172531262ff8c489ad315d42c94d658bfe358631385ea9727013c5c94d5d8c8619043614d5581ce11e26a8c55f0391353628d86c29a930ad48cf4d2f850634ba625c1a71895350e0dc8755002935062bd85ec9a7f0da41e14d3d8c5203a2697c1a70805345e02f83b698f706e40538c5f8e361d4262ec8470775315628786a498a309bc2d0861e98970a2c8c74c498aea17b261dc7330e3930e62ff85ec986b0ac41754c3180660802617c7a7067d308e0ef82009843113c23c425d84ba096c3614c1f887202ca1a6c34d05c12f061a686c2921324243864bbf86e60eda5dec033077127c64f892a6975309bc2d091a304152e8e3b087c1078d2e663e7922c909303dc4244b9382b248fa5c8d2a7261205c25b3c15503852d9601281fc9647494414f4b0986e60f4a581c1911081290e38692410411285e2d183690789284e3028260931b0a2c4c4c45d01d1098e02080a484bf098c35f825e928b0f9c3a3484984da21224a0d1970b1d24fe3a592130e8924e693187ea9267045c0c4887a921339dc3f5490781fe10dc05a48e586e60eea471c051255d21ee38e884fa4c64a9a425c26d03a62126932823a908f0de41bb8670908b01f48f8874490871b8429c86d490831c3473b92a6907b013c91f483b8ed21f342a74835821211e2419c427105b1eec3b4482b8eba466c0a34829829e1d12413c0ff01611e6e944879a904b045c0a3482388964c8a172c09505c9081603482048df301a437c48218d26479240fc0ef2505205e04d8c2e8f0309bc3c046f180d61bc2409c18b248d203604c8832901709c4994480981364b5a401c09b25c92006225932a8ff3110c93847f78d264a323f7c09518911fb602d91a4827f062c09f441b80e2106a3f5c18b24d1185e0c586168fc702545df47d98d324a82040c065010101f6032807c81070194041407f80ca01fa042c0650109178e34a85e28bc31a542f045df8d2a177a2eec6950bb9139e34b84e689c71a5c271458f8cee163a0b7c09702dd082603482088153025405440ab812a02aa11dc099047505c604b817082eb025c0ba43c780d60f1a1e2c06b0789029604a80a48803026c20043c380d60f0a1e5c06b07950f2603583c882e7025c0b9421180d20842105c0690415083e034820e828f019c0a3414380ce050a0a2c06702890ffe04d83fe814f025405342c58cf60b12161c67b05850b1e33d82c6893319e424c449d8cf2127224dc6790935125e33c8496858319ec160423f813208fa202c09b08091b2e34986ca85d71a6417544e98d2e13a2272c69709c911ce34b847285e31a6417842ef8d320bba176c69905d9125633c84948d9b1a4c36646d18d261b423e9c83510011d9e42187668ee3210c3b846f7905a1bda399c82d0e651f3e41d92528ddf20ec37747c39076205a3d7c83b0f851eb63d787ac8f2f1ebc3cb478d8f5e1e323bbc7af0eed1d0e3d787428f9b1fe43fb47c78ff21f8a3e2c7f90fb11eee3fc87ce8f6f209440947b5904a1f323d9c82510051e8e427880c8f431e8c411479f8f46202a3cec7a30fdd1dfe3d187b48ef71fb441047758fda20223b6c81f0fd51d5640f87548de720f4379476b907a1eca3abc83d0ead1a9642586a48ed32124352476790821a923b2c8470d491bee42286a48cb720ac32d40158df6005237bc6f700291bce37980148ddf1bbc00a43f581e601941fa475b85ce064c13b83188e9701a49614745822e019c3bf437183120dc239dc0f9009a48fa39cc67b25c51b5e34d86d68e6b19f48d9472b80b646a2209c0a1082502e604e80b8816b027405a45958cfe165220ac0a10829106605084188bd31a742f4421980de086236dc69b0db50bf635082fc8dab1a6c36a46d98d361b6227dc69f09f517b634e85ec89fb1a7c27e44ff8d3e13fa27cc69f09f10f4e03883d2811701b4045409180da0242059c09d016502c604e80b0816f027405b45938cfe164a2cdc67f0b35165e33f85968b3319fc2cc44a78d02129a2f5c69d0bd517be34e85ee8bcf1a742f3408d80da0232347c67d0d1d0c0e350830285ff1a8417f42fb8d42) (ReplayFast.packedGroup 6 0x5c09c51bf81c203742a4867d1da21a3434f80e1019e11e48ae91be9f3712dc7cd5323829e44028aec0e1019e182423c508181ba033c0e24f9b9da2130499093231f364202858c3db11d53e6e0a48023002e04e47cd915d029a053c8364f9b80da3df48588f9aa647052406e80cf05ba072a8aec071219e45161ed822511d542c60a58f64a1030524037806d0046005c7dd90b1029a04e48405141a2ba45042cf9144a2bb168c2d0915ca643131442f531f81be037403782d705aa1ba415a833892c3258443781b312913bee0a7815107b63bea439c07100de18b42da43438e6a131426082dd10fe0d0c44c887310bd4c7697f887490e706cc45c486d84463e8a1a1c0dd019e072c038806f00da21cc1a1894910da01ec7cb8f8b0b4617244aa92ff12a121ce98e88728687154c3fd87ad06854c76038806f00da258403d8f971f16168c2e4898f93224bfc4c743438dba01bc036931d1f16088c1a18f8ea63b1b74116931906870d0c31f9270a6373e2c1118f8ea633089411690eea6274aec42f53118f9a154a987c06f00da41741128f52a61b3d64112907aa61748b49755309865e0ad416c530780e201b48608fdb029e43fa980c14f10bd4bfe038806f25fb15cc2d952238d76488a18cc18d06314bee8f88144a5f309bc10246f18de2082a97ac1d104fa082a977c04d01f2022a974d19907a54b9e22e83d28c671b7c31952e588664b8e1ba8412a5c304440b847cb8802187c3bd87ca8e430b9c12292e102de000c0078720a5c31d348fd93070e3e203400280a4a5bf137c0ba52dd833609fc992472184da1c82412c19110494b6624483830ce14b5e13a8210a5ab065c0a352d38a2a101c6d84b918322045c0a58b90a5a303e404652c588b217941c18414a5871d943db85dca5831e8c3c14edf860a3b7a95fca69138a049c56052bb9116049c45652b98d420c1436152b78c5a1b52957c5fd084d4ab623f8670a4bf013c4e74ec787263b1c24c86550cb2163c92f82c29d8f1f5c3ed87b30f1a3b1a954c4c325454a96326864f24654a8e24384f925433b2c2585299881a10f294ac5730b253ad62ca859300be3ad2949c5050a46138a948c39d075600d205cc05901714a360508d40a51719ec92d52859f6244c41ec9132a507448c89a85db22711ba6374868ea5031bec93cc2ab058149d63b38651092d49c618691bca4df3c942a84d618bfe3582936c65b0f8a12524bcc5fd12f1494e2889252922b028448a5269858649963c68839238124562fc85f51222312448a5215813a4852930c09d04ca097c3078e36a4bf1ecc3c4525d861202741539220a4b7465439c52579062475439c4921924207bc0fa88f6924323840f88920a4a7028404f853709f9393e28586750ed21bec3e28e4e92f302842fb85fb12f1492e1fc85dca49311f424b522b8142027c289922aa48f218c44781271161490e03d8f52a46b0fe42f05233892e48c6161922d8f1a1f6a915c48109fd489e00c802b03f9489601c807ca447374c13352218c16099290dc5730ce148561338e37803200ac100497f9c6e177a4bcc97f189225e2908c0a1013e483e24385410a0135860508d60a41b148c2725203890e13fa8ffc03900fe2fa43f151f986120a9c1b251e988fa395e72b86faa3cb3acc24a51e190824cc28efc28123652d2e5ab8b4b07222cfa8d9c1db04311016220836d07964acc20251ad820e0d5415651a9888a0db42d283caa34b16941e451a3882a462c28a8e3ea343026c22187cea31f09ec0cd927aa31b03c407b8f38a3131a1c3665187820e46060cf80e8a2f345d427d84a10ac213528bbc10722df0684074516586821ea63d387a923aa4bc48b050df80a2022a426c84d105d432e2b7858ea13303a484bc09f233d36fe6df83c2a0ab117436a4deb9bd60f22799c4ad06fe1b542d383d29e63137c1ff4721848a1c82796c05b02711c8605287210d153ca614182ac9e4b1f343b44f218bb6188278fd17520113c6e08781171fe93c5e379870e9e271c3c38d80a4909f019c9134749821e0644427874902dd3c3602f80349e171b8436a4f09820205840454f078afa19c2780c26d03a6090c11d4eff8892167c1e24ecb88aa3b2a77dd055095a4142779c18b24c20512778c50b0a9e1fcc97683d709393bb618682fa9dd312cc25d83b6816b03f405a4ee585561ea276fc31f1dbb0ad417d4ed98a52186436548558f9a2152769c5170d853b46372868e827b04640be4137827a006c09b4ecd8bfe1b0a765c37b07a53b1e1628ec58cae163a760c6070d850efe30586c2876b0ed400f83be9d771b943614eb586ea0eda759c7c50ed13abe29185050aa13aae2f98e1e9d4f120425342ef86220bba74ec6130d953a661d684a69d2b1d943db85e086ef19ac2ca859300be0ddc1db476f8f461dba747c3ad0b313a2e3c982ab25d53a1e2ba85e69d030c3417e4e7d8a2a103427c4e738aee164a737c7f30a9d39ae2bc80349ccf148c2734e638f8a20dc8e04e5b812e026c70d847d0fc2395e3ea84969ca71a0c8e04e4fa5e2125c32691c09c9706cc2aa4e478af215dc01a4e43890213e271fc48709f538f615092569c770c1c3614e1b8a0e386a71cc2f50d8538de3db87648c971a9432591c09c6720fc158929f05e138c62a086d89c5b0ac41784e1f8136026470f4e29a5fe)) (q (ReplayFast.packedGroup 6 0x1ad4038806d0e06037c067807d26763d847e38357265d3f1e9aa80711f8d10ee2b0843a9fcf01c400b80251ba63a127edcf490ff2054425f885e9f8f3bec5cd911a96cb005c5b24f4980e201b43fc80cf002e3f6c7bc810f21263e5c0a5818b254e498c3a98fc71fce03bc8478f489fcf152c03680711ef2062c0a581b89f8f01b40388f790ff23f6c8498f970316043c0a592a70e6e0f5403680711f2e038406784791f8e01040248f49086e3f9a7e3c41d0e3601b40388f79021e01bc7db806325f23d2421b8fe708623fbc7e3836b264b02640ea86f2a643010497cc0ef014d424e0b1909181ba033c846c567038941fe06e802305ea05f27b0c017004a09740fe48758cd6129a3fcc07100da21d43fc907f2122424c7b0806f00da111c1eb8f5f1f6a3ddc0ae908d03323e5497c8fcf0c7e4c947f684b726414be62d1822304de03dc70b83cb001a004c97c534589aa4cf628d847f094d424e83f87f900e201b47788fdaa12341fc036909321223d6a849d07f00e201b48498f61a6963d8221dc5650d8610ec9a8533980e201bc2d9530184de4c02849c7f920fe424a980c2751f7d453603683d71eed424e03683d721223d7a847c46d016542360ae9080a0ff0f7483f508b849602a283fc0710ff20f6c8a6934b21191fe63fc898f87aa009c00b80e1019e3ba423c47f9a116008c00b898f0ff13f66036818f03323da23fcc8751fb20f6c3fc4d7d801e49521abc3571af91fe6036841d088e0374037806300463d542168f6306da168c3fc87b9251e0ffc26b84df02fe3d42834c07120a319ac2584fd9a1160f5483f8fd900e201b42b38027002e3d848289069029e11b41db84c910bd41fe1ea8071211621d407080cf08f210b47ec9051211e0664221907f093e01c4843c51f096141fe036807101c2033c23c8fd91ec210dc803905120fe0b7c840930120d141fe03680711ec20254828806f20fe018c26a814926b2421c31f9093044a4d12845c07126724cf4845535d8f1a0b1a99ec3d5267221d41ed806d004e005c1db842d1fba10741b6806d00de3ec422380dd00c6008c2d187f90f724a3c1ff84d709be05fc7c2533980da01c4252933d1eb5422e99c908aa6b719bc258535981ea088413787cf109e1c34001807ca6af0754102528784ea4a1a521c21d14854d5614782211df54d4e183817ca6a3033c00b80b28437086c97c531d804e005c340867f07754926047870a9327141c924487590ea42444c95265a4ca4baa7ecc4a51fb1424625993389fb30574992498f894a057409a487590ea263a778c3d71fb1264e43a8ef100e242442ac898f8302264c2df898e9de30f6c77884bd03013bc6036806f1eaa3d9443a8ef1097e264c2d1898f8b8a263a778c55926a121d6036854b10ea060498e8f6526a201b40378f5500e23d841ea8027002e12e41eb85a31de23d7a9a8c3d501c2033c23c841d00da135428d933508fe129c2168f6300da01bc7aa80711ec24acc2d1899713494c762a5887500e201b498e934b1fb54c86309807100de167c2da89a50b9623e27f6c3d71fd94c76990815d07aa01b443a806f1f62009c00b83d70b463f642528ef187764bfc778898290ef21f42df88770b8a4c729a7c5730b29265e2df85c5132d4d2e0ae9320a68f384c386530784f6482243ad347260e21d49a5534d8316482243ac07107aa06041ee83db269a4cac0ae90cd029e4bfc43a534ba68e4c1c1ea83db07ba4d2c9a6c18100e24cac0ae9081220d4d2e1ee83d5030201c4995815d219a053c43e85bf10ed4ae637692b8a68f0f6c9a35349a3aa0b1a959c36d0882038406e859d10e6152426b92b307954d1e1ea818100e201bc013801720fe41441ee8225211a4d1c47c92ff077612e48409069029e21d643e85c510e94d1e2df88fea68b01c4037907f0c2616842da88f8a65303740679328a687058c8405341807247ca983c071260e4cf61ed908aa60f4c1c0ab9080a60f0f540c0933d02924c1c1ec84d5094a42fc0a790fca67b4cf442f533f87ba0f6c8a6533d89724ce299dc07100de089489953398046005c09d4ec18cfe3b0299bc07121420534834533588fe3a6628d8e98a6671a0c365532f84ae0ab2996c027002e182430383b8a657057425284d4a653058c0e552b3a5660ffa993c31123ad4c860118017026548a61b683fe9b6f064491444e581ba36da187c47d092a1f443ee929f09ca0dc40db830f05d54c7e0f98738a37f037406781490396255261dc0a7187604b28a2c6090bfe1052886c735263d42c628585509bdf004c0028deea13b181c2c9439987321dac387509b827207144aac06d12a9412e386923707851ba616e86e89f37183c3614dc386d2370a77dc07100de01b47db910d044e44aa0c0c06d2642052425b908103024c944aac34312aa3d6c036896182963dca4aac34300da3e421a1c343029e05448254343a0c6053484e4181a64205241a184c11f3646fc84084b700e201bc0c0895502a205348509145213525561a1932109823e6c25b91bf02924204992818112aa3bec44f495580e241a498790b083030524992908100e201bc0368027002e4aec7a98f551ec2168c0c0896107ae3d7c1dd92ff12aa06cc4c8418180da01bc7aa80dd00460cec1a88305068e3d640be8f5d04463d5c0c08f50905720ac10853258046) (q (ReplayFast.packedGroup 6 0x18f47c2821b1e6d18f6223806d019e005c43f80b30c7a3ddc20e84311ece0da47bd811109be0ffc3e48170843701b4187852f1a9e0d5c42c85610ace15647be8fd91ed2152c3fc83d501ba008c02080ef07ae3ddc10d8241060e029462f92bb02fa1c640a4849f098e3d9c05d917925c2137c7bd421b80da0c3c0378f6d06ae168c2238b651ed6087c0e8821b040a3dc413e863f1efd21661ea932d22991bde03680991edd0c3e499830e8877146c253430f8ff20d5c4aa830f0dee21640a5843b02460f5407080cf10ee135423f84a70a3611e243bc4b70302147c834933910ed21ee283847d09291bde1ea830f12aa0d5c3fc80e1019e01bc03686f710b2053443d84b7114a23147c585a3134a265c1d684b308f123162599080914b0f540138017114a4bfc1dc48a587aa053443d849f00e201b420e84b30962420421692b31f3121ee013801707764bfc43bc06f00da21dc2d190931f1521de4c1812712452166187885e8def0c3c3fc814b10ee0c3c25b93130ff1174e3659169238115960208c7a8437074410d443b89664c4a187c3570ff22554499843b0aca0f540138017061e12e41dd430f90b20f541c38163029201c4037806d1e8610741d6830f0c7e11b42da86f71272356c6ab8f991f3a11041b685a304fa260c4c887cb0a16174c399cf250aa91bde03780710b6a01b47a48fbc861f010404a810f00de01b4031887b1f163ebc7dc818b01de4be4220836d18f630ec38e87190e3e142c39992630dee02ec3d787cf0eaa04ac1c482b307fe09b4187487b8082043c03689391f3211041b6887b0f72168c1e5487b80da018c7b9485982c60524087806f00da21fc7a58f391e7a026c22088591c223d0242cc06d00de21fc79e80710c7e168c2da88c48acb0f5421d842d1e8510ee499895502c605243fc810f06ae0f5407080cf00da3d8442c8565031610ec23c841d08620f5c7a3887b2641216e33084b0887705240b1843b0aca043c2a5855909923e3402488a5031601b420e843110b603042238c7b1e99216e036885b12723d0242dc18b021e01bc03680f718f63cf442d8f4c9f1b062c037806d1f6a3f3c7f5826f01ee111c427456580da0f5c7ca45618ac215927b9d3251f1921661ab893312aa058c0a487f9021e01bc036806310b23e647dc8fe903160da40248f73264a3f22708c18b1c2136760c58d9c9f0f07f42cc48a5915a0e3c452485986ae2554499843b1ec2058c42c485b8332384242cc44100de01b41eb8fb51f2a3f3c2d1818b01ee088c13786f8887703840368027013610ec8fb870a88773e1c04d806d087610c41eb8fe888773e141ea80e1019e01b423c8859099210ec42d838f1aed3e1e04a806d07ae3d1a2b2c5650d853e1604a809900da3cfc04b809b019e01b400b863d016610c47c34f738e6e4a9a4f8c1b90316043c4f84f6192660d5c038806f00da18fc2da8fed1e93167c4624f4381c2033c013801708f213241db4ef1812a026c8164b9189be2e42708c26f1b3b03dc427498f8f9a1eaa4aac98f0ff20524091909112a92e6e20e83b6931f0d5c036898f12663bc24c7c7f900da24cc7b9810f00de3ec46b7814106ae21fc7a18041131e107421684351fba0db45cd8f490e6e36747088fd7033206447ef8f8520fe35749598fcb0b46088c47c4f4980de01b47d88063264a3f02708c93300da1fe445f8f729273010408789389737263c20e87f900da24cc43f8f4300823dcc08785671f2224e60c5887b25f124ce1ed8356917f043c9534703831e06e21abc0711e921c0c99f8f490ff201c438190c1029a01bc899835700760f5407080cf044a159c23c841d086e40dc0768d7500f921fe0678017086e02ca381d09306ad0e260cc92a686af3d243fc835707124d440388702871301c4850810f00de43d4091933700760f540318027002e407404a80ed10fe1c7405280a7048210745b290e91736074438786f30e620e24096910709220eda43fc071203a03b403790f502464cdc01d92ab044a01f2381c3dd086e441a31ec0dd019e008c00b935301610d5e1ab818b00e2063c8678f490ff21564038806f215e0544079803b07aa03840678479083a0f7411290cd00fa10dc38790190e364be21abcf490ff20544079803b07aa038406e80cf00463f6c23c915d083a0d5c43f8939117e18f428a843502fe0f74038903d219a438449992f88c7b10740a880f3007601c4036870300c61b0c6ae863d07ba089403e870d0e1e1c6c97c9033208240f4137842d1c2640fa45fc3d500e219fc98e8e111e2236d40878c3b072622fa49cc0e1019e0f548ae847900e210dc218843912723bee1ee8f1092730544079803b00e201b438180630d8618f477d827d07ba08948ab934700f921fe07080cf07aa11e47a480710ff201bc43f902b086e0f7489e487f80e201bc857810f01c2033c23c841d007624e21abc35707aa03840678fdb08f210747a487f9007601c4037887f215e40ac0878939a5f224e438e487f86ae0f5407080cf1fb611e420e8f490ff208940a880f3007601c403e870d0e1e39dc38d92f92032043c3f5435787aa3f6c8ae8f490ff20544079803b06ae1c4c3aa887f036d3bee1ee915890ff0cec7e3887f0d821aec35a807100da1c0c7b08efa9f8f037c067932e9df74d540388efb043a446a1abc6c10d76) (ReplayFast.packedGroup 6 0x2ae45798aeb0bea4dc29bbc67915da1a14714485995764db455a4833a6a23dbc9ba88330d2a19e499f87650f6e0fcc42c842b15ce2b949b6867d089a2b8420a8381256d216634a933f0eca1edc95983f315662aec226920726da10543098ab5070616ba419d33f0cf20fcc524885910654dd634a933f26853dbe5208f6f26e73e1c97f4f6f94da306c1f98a6114d210ae1ca85f50cf21da437d8f6f0f761f4c215824912454d769ae86a4a6e31d943db936ca6df079c9a7536b8cf24daa99bd3370b5d4d9e2f993669f0f00cc00f8f86a6db15c430a85dca6d70e54419c69510654da63228cdb85022f3608582ac97632f342fd85f917612f365e685fd19b54d9e2fb85f517593e1e1c183751f0d4d969b18aaf0a1a2afa9b1c50f0a162ac29b0c05701654d2e2e28471153d201e7128810900b2014403878d0f8a4d2c162535f8dbe4b5a952c5f50be631b27b9d2a51ee54d4648692b326a14d5600f80b29cb7098413280571cb54d4e24384b0a6a30ad418084f709614d2e32c849aa69317d42f98cd4a68f17d42f98cdca68719e435287690ece38a43c687c5106219343419161092a1634573533f8bea17cc5594e4f8be6393a99dc3830b094cde1c192fea65f2434996c44d21c21052992c5730b2a164c0fd83752332105298ec6eb0a2238ea983c48f02f613ea97fc44d08294be63c5878d0f8a1a94328849aa5bf16e457452d7865e1b62968c69325871a0c95dc67b1c514ade35082b51e0d4ace1bd845508294ab630a91889a9305fc6a4501f865a0bea486c90d255a039480f52ad860e352448691a7207e05fa922c1a302fd488e18386a125593d9e71e922303f20982486c515060e243427b8f6724894ab621892999aba0992922c0a1080e1454183890d02f238f42188264a44738f401a80af04c9481e34a856f0be64b0a71dc6a11c7547e634d8670a38f172c2df8b74a10342048e051c58d261cca3b7c0a1006a04cc3b751a5897204ca8c7c17f01ca462a8c6c7930d0638928bcc6750cee30521d2c51b074a45e408c84a6a30f1b7436c496d80c625b24a4c063129125a60318968a2f3146c1d284a7099a04ca8aec1a3067139be3ef8e6ea2b3041404640e1804e03828abc67d0dce1b0a8a6c2e11cf10386070918aa27b1f1440250f588c2462a874d18b21c30e0c1ba85929c4f1a0c713907ea19f471c36650cd874e4a527b9d1c1106247549768f72a197196424b50c188b24b648c550af898a04da759ceb3093542868b8907ea1270cb416950919022423e15582c6a117049c4e65081a69220c283fc47d252541062458670a07f122c258503d824e26e281bc66b024140ce2458120a057017c100501fa3160e0490342e584fe0b9275dc67d1d75407600f8200a0331b7c36c4e639cc61272716ce2d238a1ce2426c84d2381178e2b886150bc53fbe06f80349fdb0ec47f5c1fb0b313fa633a867918093f6e0ce80e89fb315cc21685929de7019c7794fcf824e270a74ac6951d293f265738fc786221f6248ec06312393e76031889e9f3312747c6d22d058d2576031895c9f0b19dc7b74f7f836626d27bec3e50b693dee08c813a9eef15cc9514f6f8d2a17cc7b74f73892e19641614e338d3238ca7b7c56f1d293dae3498f698d0638a27b3c07109612f7e34c869517bd306e349869518351f2e22287ca8e4309c43904c5f81de317a6c2c1931b09159607785649ec31adc9114f4d80d2463a6f2c1991bc9371e13b8dc6854b09ec1524ba984462ea2491c5f31245010e021908a9e97065496f4f498a2a4a627a1c68125593ce622491a49e6f0a0c8c34e678a0a399a5b3c0fb16cd203613b880c901703dc4054809888a2022401c441100520060cd88008fdf00e43f744e5834a1392792c6ed23f13c4e2f990ca9d0f03d48c64e5b81fe02ca70fc5071cb535460d08d50983f03ec60f413f80ce04fa3f1c0ed0fc5384634f86a1030600c434e91fd01ca462c0d180889b7f4a5c92a46e38dc636fa6f7c6011d0d24562fe891492fb1b7c95b404d809a4b424bbc6dd23792376059805911b9243e20b841509021dbe1ba84a6816f02dc04a8099111a182c30381ff0ede407a128c5a50de102de44680ff04a2107430580b6921b13ec337919e8edf1dbc0f981ef121d23d604b80991c59237600f80551d4e10623b7c8f503ea2372128c60704a218244bb42518c12182c2f88095013224342ff81f512fa09443b78e1e9b7f0ca48de4d5b805e006c1004d57a48a00040068dbe98f719b42d94c3b8aea18042ca4b65829e4c1a59ec0f50de126968f8807e932f03fc05b46f19bde1bc24c8c45f034e1b4c2a4498383aa4b5a4aac5411c7d24e637086d89267016c09d4923872a432a462d16114e122962b985ae90ff0e541c98b3c8c7b00e431e4877a426051207cc0f91b7521665248a51072a292a40fc48109f51fe60d2813c8f9319c442386f78afe00d231ec0ed1e2601f2272c45709ea15221abc35709ca29040f98a5089cb07bc0f88a6886af289451b81f5144d0c3e30582ac8437007c099406386ae0f5c4aa821b268601b418783570ff20f5407080cf00de018c1ed8f6d1ed21bdc7bb847910fe10742168f371ef60104220836d25f21c643d783ff09ae13947b3881f04ea3dba10dc35707b615642b3806d061e14bc1ab87f91a9e3df47ec88590ac2)))) (q (q (ReplayFast.packedGroup 6 0x29442858f6e8e9b0be4837874c9c4f017c1dd4c0d8bea17cc66f474d85f21d3460690689a271a1495d4c0da65e1d325e1c61517771a1c36547fd88fa47923a6d33705f20fcc3a687fd1776141c34a86791786344c2f9883f0fba41fc56e4bc38a0e389c6068bc317892eee5dd850b1a1a490c6834bbb95a62eec606c5f325a12eee5dd8bc38bee4b423fecc070ffa20cc34a8679178642846064bc39c4e299a3fecc0710661a5433c8f6918111d361f98a7117862bcc23e90790d2a19e41718ae70be6481c7c287fd107e09e409287dd09c6386c225819502de1d343bd85b90c452f0e83c86950cf2347c68a8bc30be61c160fa8704a6a3141c2858acaa66f0be497bc90d23a5490e2e38b60980f141c2858c06a3a7113420b4cd18a0e143c2858cd0a0f3141c2858d0ea0ef049c7b9506f889a11b420b50699f0e11348c54fd9a0de41e42d290769a271a5433c8d23179e344c7b7c5f721411ff634a84f78cf24e02249c66d0b5d0be627b86b125ae0be4562849309ee0be456483f30c0e2b043058a4b03ea17c42b78609155e3dbc2868abf08e22a7c1c8858f0ffa1e8c9b685dd1fb22b0a7b7c607158219ec1f992071ede18545614f6f8c0e2b0433d83f31fb2481a73dc67b2501124e53182f989ee124c35e86b10d6e182435086d90c661b5420a92c5070213ec17c8670892713dc30486070c1617c42498af115c629b452a8ab703ea143c9be449387e61a547b784930a1e10ac73d4ec7a462127273dc4f70c0e182c30484930a1e41a433c86b10be24dd473d8ae489273dbc83484f70c0e182455981f50d2a19e42f88493058e3b1c3c68a9d0d4a11c49b14fd98c263f62249c127137a124c2628ab889272acc0fa8abb0d2a1a0c2494f6fa486474c27b85f107e63dba8e9d1d309ed490e27b860b0c0e29428e9c6090c162922834d1d30d2a13dc1f9924320d2182453052438c0e29a28e9c4f70c162902847c50f0ec941a6287842a9fb3182495993369d8b0284235846f12ba03a2735c3330db113de9af84f6993f1b7c36a48338be617dc5c544f7906613dc64f846b153e10b494a8ac30b8628c264fc4f7106611ac54f8ac10b9228c260dc59b0b2a0ec47354ae9861a474a512ccf10b8a327a27bc83308da4d444198ec501421454983867f257219e420486a107e613dc5488a971536291444c850b0d2a17dc3b287b726da121c9c68a9489ef306c9a888331d8a028428a93070cfe102435083f309ee3aec7ec8a250d46142c45c8adb090e38fc26282f71f9e19c42bc8573006a423c56c4a258d261a8441985151d764d44050930708d619fc95c867908120fcc2438e3f05ee13143388137038e15e42b99069006a0ec42cd81e700a228945278adb1f9e17dc9ae4a258d2619e4512924325ee2ba42e18a3aa5ef1a4c2fb87650e661edc0d9936d138d490e55489bb0bee2312512ca471366289409381b324853f6633c8a5915be2bc42fb850b0d2a13144e688c583661cca27bcc1b26a220cc76280a10a2a4c1c235840907e6231427b86a30a1622e456e8adb0d06470441891d5101e4db456c8573269e164c0f383b1058200d432b821525ee177227bc51509ee1a4c33c8515260e102435080a107e62bbc4698a570bee1d943db936d15d615cc2c983b1006a0aec9bd44f789ee1a8471f82f726f513de3418f73024e1a4c95d8fd90bee13dc4e44fd99ee6049c4d984f789ee4aa2462c67914b22b7c5798af10a161a542fb86a50df64ddc3c692f1269e079c4624c1b90663b1460d8a7108da4d444198a4114da17dc33c83f314ce142c3b287b726da3f645355393856a0b529c7c7ad0689423e1d8936d0b3620440f3908ea71b15cc9a7859303be0ec401a44f7856a19fc3508573233e13dc338537b8cfe1354243921b25513b16419846d1d894d0e1a28a3ca3cb19e48f24ec590664d447628ae314da2b6c5788a550a161a4c0fa85fb26f60e4c2358aa89d8b3b14419935126864d2c9c481f5271e1ecc2858add03ea17cc34782df1f9e3b1c9c647b383ea17cc34a86790d4a1d943c687b31e260e4c2358aab0d1e0b1c16f9391824e26ea9c7c5f30d2a19e43728add0a161d943d98f1307264e2e2358aaaa7134e2c2e48a24a69711ac52f85c9144d4d0e33c8ad715ca294428586e50bee39ee3478a6905be0d5c0ff92bf1cf53b16419935127124d2c236938e89274d0c8e088310ffe475416382c109263b129c7cae315b62bc452a850b0d2617ec9a1538d88d62a8a9c5c46b148d4d2e9c4883326a211b49a585f30d2a4d0c2858adf149e1a0c0fa91c110621ffc8ea8f1309260b1a9a5c6950cf22b5c5738a510a164d2a9c4c833270f4e0c53453858a16299a9c1c5c508d6297a73dc2c70f1a1a9473d8dd105be04da3a1c7db0e86054a9c0c5f30df60aac3ea82c7058619642c6849aa6ff19bc181536b8b922c529a5c6830bee38a2419d35f10653dbe287936a90674d449b9935110663dbc5608aaf0a1a2afc9a584bd158d3dbe9b993630a1e3dbc25e8ab89edf143c559850f26c617142388a9c90674d444198ac914c6292c7b7937315813dbe1f98ac50bee1a4c33d87650f6e4db456192b3240e184c99b4833a6a23dbc4198ab715e229549bf937315c54dfe2fe81f526fb0e54349937b8cf21da437d87c50fa6163c32a849490674d449b98832a6f3) (q (ReplayFast.packedGroup 6 0x133498380a1100e25b46d24807900e19ec1d68a490d2a0fcc52b8aeb0bee15c441f87a326da177442c8af2900f120428984fb080e102498380a1100e234c6d248079532120428983ad094e048c1f9880726be29245758a570d462bcc4078bc30f4e15349a148078a260eb424084a708da1a8c0918a4907e62f2440390911a5215c42ee88591905201e0f78b70874b133417c84810a2613ec98380a107e6291c4038409080e38e41d285130c0e0eb424084a70246292435184fb0d023404407883123821a0c670480f9492475440782c714b24db452981ef1471296652c81ef147d0e9624083a51b4938e61d68a4908d6297c2df8a6a90b3184c64f480785f2120428993071a16181c9b986070a261a041f98e3b0e9a1b7c4878683100e243c351885926da143456c4da58c0e05e41838f66948f0be42408a4708d613341d68a492541340635086df1c721b62524c6072529291e26682f90a264c1c523860714924dcc34a86070a261a0471d874d0dbe4b4495d8ce18d0a2bb2524c60726e60be42899307148e181c34083f31c761d3436f8a6b14e21a14403936c948f181c34085f50bee29241838e3b0e9a1b7c55a87ff1576470430a882f22ce46241868edc8fff1a0c3428ce08e9b181c9a781f92649133617c84810a264c1c3a68a4714de13343518ae518ee0fcc289848108da295c0fa856f0ffe177468088108fff02843098c9f15e62b7452b81f511a62a64289930709021a0435087ff0f4e12e40e389cb03660d0436490eb056a214c6d24c779a1633ca266ca4718ee13342358aab0b9228f2680c2ab0fa63402266cc770be60be43a684810a264c1c5238a6f0cf61a546858ab915ba2a6452b81f50df61f4c7898391155613343998d2d8366272a63bcae5148f1d346968c7705f2144c9838ec508d63e1c52388310b7247042e28683154e25f45564a478ffe07d42e28a469f0f11ac5528f87238216fc3418ae112fa2b9a7c3c4810a2613ec1d286a310620d5c40791d50a264c1c24086810d4202841f982c70582048c32b82af094e17741d78613193e2b9c9b687c915c11ffe28984810ffd3da60f78b6a9d8b12042898d0b12a212d4740ce810a1a17145514e818b8a2a723ffc7ff23aa34067898d01058d31de17c84810a264c1c9c38c769cd7297c733c5c514d131de6858c769a5b1d346968e810cea1a5437d82ab25e239ac7334e818be617dc5284e6b8b724b448b081f524fa25f452c4e67a5a24aec8b08ae70d0a25f493e4d2d8e9a20cc534938307e6399c6968a6a9ccf1a5433a883f0f464db49af8a709a5b0be42408681089a4adc20a4d0b889a10540198027003e13243b74d01870e048c253474d8e9a0be4639c60b0a261a0491143a5802e018c1d2889e91bb0ad419582fa8e9b182c17c85130d0238ec36f931d260e1d3446e8c7319e72ae42868adc99db12e450d4c738d2a19ec9a3883f0f460fcc6398af326da2baa641cd2d26da34a2639c2b5060e144c24086810d424adc33884150afe0354639919891bb1d3446e82f892a32b5c2868ab291bb1a04305931d11ba25445488c0d8a1a2a2a4a8c513260e182c46e83070d0238ec36f8a9b12a20ad424086a1014222642dc8c0d1529254695282b50cf6144c340830709021a5435080a107e6254441f87a326da320c606d2b70ce210542bf80d518e600d246ec60b0a261a0471d86df263a23746068ced15ae171c51a4ced8a1a2acc2e38a2e981b1a0c33d8695267e38a246ec8dd121f2b7c2868aba91bb303415a867b060e1a5437d876705561e9c17d830d067e0a3c130826503ce237416380d50246243a3a6c74d14dd31de533850d14c131ce46e885304cd1d3617c874d14d1214e28984810fc3017c02d84a68e9b171425a8a5e8707148c3f088531cce475c0b48e8085f31d3417c8ac48643181c7c342f986420be4226918b07020e0c19144e9852a457a191c67d0d420ad4338432189d231cc17c8609060a0384050844d08de10bc95c866306460c8417d4323860a03a419182fa98e70be48e94c718a462f0a274c4e90e9a0be436f8d0b18e2116431a8e6b1d89206640c8abc98e3113483c44e985f213a45dac607089a43a2486d0e108311f1e2fa8bc289d30be4837874d20d20be448684e918f231dc63986830e9a0be463885050be619ec34a8e2889d317cc8e9867b0d2a469c1f984e919de341467b85050ed21f1c949847b0961289615a830289d30b8c1f98bb5157a11ac512856f0be619ec34a85051d2a481c13c8f6909d120662828abe89d319ec3b487c70ece1e9c37d82ab0b3a38a432684e909c6148431144e9903a4c5440c923d0c9a193c27184e905864b741b88340976b17cc34a8bb50b72340467986830a0a4aea5dac5b919d9243617c874d20d2474c304869519d633fc67e8cf10a0a4b0c2fb890d176941a63a68a6297874db49008bc28e9b0be43a6907f20d141e607080a120f21b6a83fc6df01c2028436c863320f30cc4199820ca0d31d3417c8d0b8c66105a3a6c2f90e9a18248e9474d85f241bc17c874d25ee41a23a6c2f90e9a0fcc99b8af10d26342c33c8adb15a22954571907f0bf645c224bc127092d342e283850b1a153dbe2fc839523c91ece1c984948e9b1d3417c933720d241bc372868907e6474c7b7934b27124d443d94f6f8d2a19e456b8ae7159a) (ReplayFast.packedGroup 6 0x19129dcd39727294ede02f8592a43f038c90f53b581aa0ab2939d273048a1a42918c66d03ba48c26aac0d31aa9382e0178e0aa7670dd401a53ada75a34129d8c0090f9d4ebe1538268a75b34ec6628ce71a6a347a9d5cc19171947de8fb8088a5370e0420947078e0e0b0226ec791253613741764fe98cf63fa29d4c2d505a64e9e1438218a74b0a2c31c53a386220d029d0cbd51dca1ce29cfd07f09fd4e569ca8644a73b4ddc338539b8bb61f2a462c50d11894e660f78738a71f034c068833898332f8411a8c18a6ef0adc9c740df80de037c9bb490780b2241a9cbc0d301aa18e29cac45308f14e3e15c8034a25b114423c4fd39fa644b41168fba9fa7088c1128fd2a71b0a2410c51698d0645a22e9c6830ba5465628587390bea46529acc06926b14e263268494a70f0b840a05383836614342aa4ccf8a1614346674d358bea34d29c0d29126fb122c15c8670a6f7264416c53798cf638ca6abc06b1aad4dce0cf83389f974dcc89382251f95428633c90a0870b12241c24e6f8a4639ba9bbc0dd06720b5a9bac53b09614dce111822d1f614dbe17082d4a6cf119c23b9098a6bf15bc2ee534b865e1b5a6bcc32f1af132661ca8c98a68714e44be4c9987263262198c3310c6a46f21b0c6ed06c14cee37682a306c9465e33b9196a66f19c437bc57d0ded4cbe2e38b72a64b0e7c25352a18bf64a82426c68310994a8633b81f50fa61bea837c51f20dd1f4e3e982ab058e0b0409186572542129a98ec4871c0d2f4e2fd85f317a54c1e28586770c9616341d252f78dbe18b44be92df9a5e1912961c6df237910ae34a842aa56f0af48cf442b87f210aa952c12721971bec56887d521954a861c3858ea527182475d52818ade177a93ec39310f549d68e692459dca0b0a4c4c0711311465e0fa928097634d9c5d849238d2a19e48cb8922a487015409c4ec7824e3b1a918c5932447017c0fe5169a38245a4366521b81ca11e2906c6130a3e0bca7b5c6751ed539be2828e6f09c5481e0d9938f0d49480622b8416a3db122433851d3836649ba8e5c38f239621ea8e3c6590ff9470e1869186a333049c9188992a31f0e3c8f25171a522164a8b5c05f23da0eda87ac2cd05f543ae1c391e4852f0a5c14886c6a19b1a4c34a8d3aa143142c2a787f325da49d2848c76710a21b42840c4870ce141fe22b8414a0f3147c2a7506f8c261b52834c1271325165e2b985969e270f342d74e298a3e1b62712c607269d33463038594998f33446634d3588fa0fe4695c38f092a109c3da87d69a37181c9b74d11a36a4702686c47d08e533a623e916a9993007401983b6998f33242868505198d3326664850919d1342e33f921a890b1a54242464b8c961e3416086530c9e38a2677c47d24192cfe67785bf0b822cfa677cca30b962d62639c50b0a0e34325eac295067d21be031886e85770aec17d4bb58a0a33ba17fc09f05fd0aee15d82bd00692b4633d91c2956f1a5c34a8d1a8c9720e43254a55a1ea10f2529c68324d1291e52385f50bee2eca523cbd30bfa338a4b4c6071d751ff60f782c08e0b183486644858d261a5c68e43a58d2e1ff21c1c37508310bce36e86d481c325a4837896923a60e9453682f912d2146c30486810d42038436f86c30dbe1a8431982f281c30e9417c896901c22bbc17c89690e0a12141d28ab707e6294c5238af1060e146c25381230d060e0c84081f31475294e1d28ada8e0b19ec55b83a505f225a40708a551a7634746958d3514a62f5434b85050e0929565778adb14aa14145684383856a1a0c6888e2507052ade5da896985f2144c4b48481260e11b468549699e2625a2529cbd50bf634d24b4c3a514da0be41d28a530a261a044b486df156e31ca7c3c60b1c7531ce577897d25be2b8a55bc6071c764dca4b4c3a505f2294c289930712d22bbc56d8af115c62adc34986830bf23e1a4b4cc73075225a41ba80a1076600d42bc84810d421a0415d86709f0f143495d4c9f8c0e166a639c4810a26129c8d2860710a6166a52ad2d115c617ec52a4a53874a0be4240851309f611ac4b4840702f2028423780e914a618d464f4a5385f2144c24083a518e610b425381231f0e29245788a6d15c629545298aee9f0f0be4289842d074a028420493071f0e1204289842d094e12e4099801d2676203e350880e9f0f120428984a70972144c23589690c124c1c099885318353d9e88186c922013c4e25b82f899a714342828cd281c3038428d844d231600cc018801f0702133c3b743a585f212dc1d24ec583ea07cc5804e398dca18c42da8ce1850219121d2c3a519c2474a6d2c57f0ce1338617c83a519c2120c87a4d4983ea07cc5834a47875a291a694cadd0a0a2b4a680c5c71629338628d844d22ea462c2538031003e4692641ca670a0a299263bc6810c12146c95c4bc98cea38a2529c68303ea4202242c66f090a294c922830096e314145194a59951e14145484a538cde120c242918f0605291e183860906ea10cc8c5826701ca356c6a448598cda0bea179d18b0db20bcc96c480f856a3d0a1d2cedf0749201e40385b90b8a2a9a403d1c715491d362dc8ad8899b0dd497f43a585f212042899307099a0e944038c7714de181c34a868107e619ec4078e3b0e9a1b7c9bc480f8c0e4dca403c3a514de0be4240851309f611ac2038409074a))) (q (ReplayFast.packedGroup 6 0x250c4cd801900562404494820103e63e9c7dfcf8105ce3e8239ac7350dad3e3e0c987208e6b51d47df8735135602847e08fdd0c5a176c7f040f181ae02740788f41253a3a1a078c0f101de4a747c74fbf8c5a0b342da4f3f9e7e3e841258fbea8eb15eca3a4fa9803200ac1008fa9111e230c0f98882a953121c2804c1b8c1a306a747c60b1d7521d628d83ad10ea3a3a824ca7d0a1629e2246c031091a381c82484f8a94f0c1c141919f034603a2a52cac70a162b72a51c50b1581528653d850714f1116e34d845aa93f29ec2828a7ca93b143453e549b8aea00c415e93f918920c0422c817b082552660508c489fd7183c1d98feaa92f0c1c509949584ce03f405954098af207e474753398a821b527b4c31128124e8a5f4cbe90fc53b160cf865f26723da407483d11d8a216a7b4c65f050e0a2c2d8465d8d72197411c809f01d13b1662585ae8287043c0a14b898866380a588cb11181607c45c44c3180be30c41dd4bc59d8a3da45e2549383e628f2a48c6570581523e14284028e4b19fc0ff86bb0d6e01343928264a91b1c3403e4247848e020aa45c4330779522607f9487886e380aa42c0e109f139762a286328f9739747348e491c8a1f2c73048e58cfe1a044725483958e049c537548187ce0132a3fc67d155551f631893eea8f718c432252e7896212d49735479856208d417854698bfe189c36e94690c8913c634c915e87030e04278918aa8ef1fe427c52718c2649c2a3ac6370b5d2ef600e8bbca8e71cd41669471895a16d2a37c60f23dd4f969f28034a5bf1b7c30392dea7db117c9f645478a8e1b6217ec1a505f94a6e243929a9ef3145427c468d80ca3de21a6c68d06993de6033806b1ef151b613686c69bfb076c6fe546b8d021a7c28986c2a8d30bcc6978976a8cf148c9995465808203bc05285fd2641518e33d8a6ea8c314440bf545f8d7a1b04132545da3ee0dd404451158af64452a2dc60d0b35516613d820e84a311241284399807e0dac20f839922b703b40405143a28608a410f9126a287445c111910aa27f456c89f859f2285456e2d185a122b5515e5bc8b1703ea2c1aa2ac1ef03e23052a25c03d2895514e01e807ea7eb08849fa5451a3b20862a27c02f0265513601c80a4a897089c03e5449807201faa23c01b288d41260d2817c9ee341247b88f58a087410c0a78f50a88f00c41dc5445829640026cac1051b29510e3078592a8832b644e381b3152950fe5568aa30a462a82a1ec04f0271040608081caa877168497a87610f3e1732a1cce17078a00360068013040950de54d8adf03662732a0bc44b0a9d4ef6300941686b7182c1ad4b9f881a381a57ecb9f15f92ebea1a937705a92eb602f8202973f4ef45d985c10b8e172c5d78bad173e4b1e1e6857314924b1c71253bd95fa12dc26093bca58f0eac96385b2a77b2e7c2e185c9175e4ef45d654358afa0f3c2d95433a5da1fcc2aa543188ae104aa17c57b0b6150b622686290bcd50ae0de9429864e032a1b0c309054e0d82a13c05f2765470e3b3926f0f4e147c8e1834099af092466b4b3d84de2cf2671cd330bf2338a5d2c19d013e04245d2542586d6012c00a522f833e48ba0ebc06503ad508e0cc88bea84311041b683c2a83f04440c48170a83b06640a3541ba642375c09f541987e204142ac912ca09305440a79048a82f15d42f454158c4e1912a04d4090f4d504e31385e8903f144c40f4e29861a38a2a08c0f501012696079813f00762692a07c57b27f150361588a52a81720dc3e681b50aa54c8e86193231fbd50263c8940785620bb2a02c4870a8212c2a01c66d05a93c5e78b8080a803182c37682a70c894ffe2d993fd8cda0b629fdc30705f54fe630285e8a7ef4aac03f535f8c0e0ea494a53518b5a4e326e3c1931b8d44562ff911486631b7c19852818be64d7a7f6c5f3250120669a888189e9318447f64e8f8c1a3a3a509c3071425010e07880428c07180c7a4426381de098a5b3c34b16cd25862888960a79b183c9e651518d2645428bcc67b22f1208e13f88229b9306346e453f58eba1c4c03e8005041536de04b8db6a7e711b4312841490ab153c42a8786a5bf25f431692df0dad4fc697b86d6a7df042496753ed850a45da922d24527454fae02989cea7d30274050843ca7cf027c05084fea7cb4ddc82053e38cde0b4a49ac2e709be24d29f0c3d10c5e16ba9efc5770746164a9eec59b0b2a15dc1db43a58a0e0e927f7c0d91fdd3dc60a8814b1ee14f6e33682d2a7b348f438753d788fa126a9eac017004e0eda9e9c1a501d14f462268478a79f273c0a053cd8af207e42ca52c1882e0222719c2351c65433e18890cf0e713d6e11a824e92c314cc71f434386863e444b08f5aa4e708d49cc85dfa582177a270c6cf24e613829e5c2b1278d4e8625f82e0a2a31a6434a8c62a29f0f4c2a484b0a2970e8c24184a6a22b18942f450238c9e1e1a695c311274133e61868bd499af408c88e8245222920b62858d2b084e1944416490ba296453c364915090cf219c46f807b1215333e6678cf90a1e335a9d9c0a127650bf60d382fca7931ad432253c38d3e4f0a9e3c31105d94f1606680d905591f2e1b685db0b4a1f2a9e1d37721014f0611c84fc86430c8420a53b581ce4ed29dfc23505d54ef63038a4922d64d3a90dc0d124354eee9ca9397a72e) (q (ReplayFast.packedGroup 6 0x23bc1fc85f50ae2221c454802b01b2167410c86070d2e052433a80cd0142027441f87a30bba4db430985a1120a44fc81686df0c8a0f9c1568fb9048218f2479c5730c5a25f425685ae9153135c48088f28e0b25344ab87051295228e4518705115123de2858f729193035c066925d039122de45b88c3111e23dc01088830b82232247bc021293248ac47b86751c4a079c46788830b96228c38288a90bea192a435c60d10d523c611a8e94910f223c44388f111fa240645b850908d622a247ed22b11ef22c4287850b115211b445e48f191e2228a479c5090a0a256c236896291e300842e5888291c323f4a4c88f6910f221c915802111865264303886b116e233c45486970bea19d43258d1303ce389446448c38042230c2e38882910f00849238f73116121ae28d83ad27d1219643289750a0a25ca432c5090a1a261a3cdc2b123311c8601088df0b8e17044888e2512251c060fe8e24861f25e448a8afc826b0b8416940218042235a078c69f01b6035c050809f27810086010802d0052006401580f109824ba2078c4c5096e3b444c286e9003200a409a924711c22654066808b01ae072401080d90142027c07882ad114a12ac256897d0a020ce4390830f0142027c832906d20ae24d4835430f81b2035c19c80cd0392027ca1b870120b22274187831110d51c0638088968e43028404e809f1ec63d447a98f351e9e3d947ae844301de019c08b8d8481e31ba44c28019005204d492388e1132a0334045852d0042028404e802b013e1e6c0fe820128be480c25584ad1a160abc16482cb10ca37dc4338f511eb203c47ae87211e69219e112822d20f51e6e00c80cd0116027412f888710ce262c3cd48e181ae03340e4905f10c622740d988bc910f027412f8901110d2196470886511e246644794995879a00824c5c249048a41ca4c2c4bd11ad25be18290968f3f00e42e7915b0f3e1c5a3f4c6990cf60274278925b051e079c12f47e7a1f6053c85e430f80e60c3c0a6815121290c3e821905683230ac492240218042036406b80cd013a00a400c802b11ae1ba44418225130a0644930830f0dca099c347820105be070c09987e70fd2491c82e8863029e41123f4c6e9019a03644c2819124c20064187802b013a099c10087e725fa132c3f447e781b200ac3f382188e031c04173896e8e03417c380904692df41948268701829e218a0c8c8830dd2033406c82ad045608b403280a1013a024c00c802b013e07f44b79117223a435488d902122220864166844106da0f6c076859d214a44641e2819104ee1c024c2c8830d6a1a3c16f886300f61304451496f81b2033400c802b055a07f44a9c225045a08ac8844947856a425a49dc0db013e289415a83ff274a4f248cf49378b463fc2010c02111ae13043f448a5813e0ad418044d383ce496a010c021114a15cc2d984d30fcf18fc45244d389a6036406b809d0052027c3038a491c4a18b491387e724ba099419c86b50d5a235c347921905be0b2c0788d0b093e491c7ae8f591e6a3d5c7c78f50924307f433685948fcf027430787e692333f442d18fae92030274474cf3f11d23cec1218f4091d309141248fa290db181c32247e9910623242e188a28043134c01047e7860e09923cdc09d1ffa3fe41218ffe8e6b3fe42c6900489a7235c0668019011a134c91f465d846a444a1ffc09f07fd008604f865d00420ffe1978a24804319740108fa90e6a167c2d186c501b2027400c802b013e08641008f9f1f5a3e0c79e8fbd03a609241ff8fb31b8e1e6c40643ff8d8a1b4c7b683ff1f751cd606c80190056027c4cc89a7127a1ba44ab821911f6080449281f30e723e047d08f9f23aa0b9c1118c2e8cbb008406c80d70cba1cd44d389a9127a1ba419c89570622036400c802b043223ec1008fb3043e3e9a39ac65d00423ea42d187350b7a240406c80d700561ba419c8219120a239c4748fb28e6b036406b802b1336267c49d86e90672254c18882191f6519760108fa901b20064015809f056a0c04101865d0b461cd4488892104323e7a39acfa90b4600640158203004216f406c802b0432238446f81f51f3d197600c802b013e0ad418082031dbe03640668999124a244c0fa821911f60ab4275c86d1f3d0ffe04f8f83032202847dc836d088200b400c84df0a621fa43f39277251e0f0c1ff83d507ae10741dc8fb487ef028461c402180420fdc82885b312320b34768873500420fdc4cd89af131624042e4896f08e226542918fde8043028404f94a90e6a24644a3893724561a7c06d80d901ae008406680a1013e08e432e86bd0d8213ac28a928d01b2035c7a2866d212e0ce4374925d133626144c089ab1286245c1ca82351f893d162d982cf0ce1251e050809f0a2213fc33585b3059a11c4375868f133624042e4896e926f48ac050802d0032027c98e83bc87ef1cd406d80d707ed24be25283ba92331cd448c8fc0925b036c06b84bd0a91246e31f85b492333b4404f8a250dd2035c066801900560b7c1008f45128e23a449d88e710d6246449685c903e624bc2688937039606cc7c448e9803200ac100809f0622254c48d8f7511d1251e00c802b0402027c4cf8947120a24ac7bac1f31f7d3d1600c802b0402220c7e1809d1e8a3e9c12480d7005200641148fcd03863dd47c98de102663d727e0c09f144a) (ReplayFast.packedGroup 6 0x2ddc2e58d3291e310c495948e7830e237c02682a9054e09046bb82e591da0b94473814491df00cc00f8f6085cb035c33f865f0d5e19f43408e0d095a18fc8c283b511ca237c36a85b108da017c02e84d505ca3712476c67d029223b41708e0491db19f43408149029e0b84728856709a9239e8cd87130e7a1dec39b875707aa090447688e704aa237c7648e83007a074c115863f095a01f40fb8f1d1e3203cc2dd88231cb2067c78248ed8e6e1c6c076944c91cf1aec3058db3037f239402f8266808b05240c380ab037e051402283dd1a8d06fe1ee8d4e808b01141c380ab07aa19fc33e86810552090439b871b11c206fc1c7839119fa172c5a541bf81521f8c0778d59037e3082470c73d0ef61cdc38d80e501ae01c435c82a10c16090420e843d01521f8c31f8ecb06f602fc06080ef1b0e167430f8d590ba2379c0ce91a285cb061c33184bf095a308420e82e51d8a058c16942e5824605240b382cd05ca366c6a38dc11b1e365c6de8daf0456112c13f86c91206204a172c04105ca506c6a78df1045618f2172ce691ab2399472a806501da112c17240ab84820a841ea82a9011a006420d8187011a02440a48037009e013432e84bf184210746ee88e10e3a02ac6d548e1a4c622fc70248df80b22392467c2791e41230e312942e9147228c112821f1f49228e885822b1f611fc618081a305f515764e38ac3024e29aa277c4ef1e82088c79e44ef844a08b481244ed834a13bc8fe44d38e420c3c2698225045a42a46f0902489a7134c1118f6d1bc23cf2269cf711232271a187d319263508e633e86e50d3a17fc11c855d0d86221c3f882650bfe1b943f886451146134c25486e90c560c3c2764705a11629c2276c2d9067348c40ff430f861e069c19c83230aea07fa269c6e50cfa1a742ff82390d861574443830f096e1314254845109a630ec38280cd01a211bc0828549076a13bc27648b78b0613aa382c69d0bfe19f411c855d225a1a742ff867d0472157437286c30a2a1fc432288a3132210bc382488781fe10e489647f18d3a17fc18782390dca19f42ae86c309521144269863f021644b428a842f125a15246a085e71a5e038c43393fc8fd3087c1128faa8d971b2c4d847018e02438c1128f888e0308ac10f8f8a8aa7142c51842398dd21b9426287e90c4a184c11c85590d82147c18785ff0cfa1c0471d89b10aa61b2e51a81b31455154e51a85530fe2459c3658b3b17762cd2365ca3f0ff61eb43f891670d964e8c3438b288e0312a43f485590d821144269830f116e11e490d8549110e4e3c38083230bca480a443c88705b20ad418548b78c561b04228846f1152069c0d28a25061522a62a480f101d11fa644386e509a617fc3f48644910f1b942ff88a3110e1912451c69d0c56189425488678cfa514211cc6e50bfe1a7433e8239110e1914315862510cd221e34e867d05024454433c4a928a108e6372868f0b06134c2ff82390c7e1fa62f485eb0cda028469782d88b0705946ca42398dca1a3c2ff86450c4a160c2ac86c1096e1144269830f0d3a1ba416f84a910ce11e490d88870472179475a87e8910f13943808704910704740be48678c4a18ac22885ff08de219c04f93d290cf2e7c9bd866d0bda45d46b487e98e424afc2e487778b7a2a9a390d30d10ce088c7aa45838dca1a3c25b815d026d13ae2c1895309d5160e114822b043e3eba276c5ff0d3a1b9433e86c309da04dc61c80610cda16042c1812100691c169fe8c388e030bd49c7465d8206059404845dd8206014c04644f19d6a0ed226dc3bb00662eb2269c4bd061e060428f88b900e2018c4b885230962121c4af430f9ac2189ca3482f30a3e15640c04021819a036446194990c0e177432e84d304820ab4010830f127624f2187c4d31186090400c802b0e01008632e84d30482230c2ee80190056008438089568043033406c865d09a60904156802111861774a4c88b70cea136c2e5829511521c144b589a308d623cc18789ad062213c2382c697014217dc11a86a5228e1ddc1fc8f5b1a361fa226dc2e30b0e036406b80a1013e238447d85f7046a23cc48283390622452486d84db09be1fda269c88309a61c1445288968e0b006401581fd0e41134e01085cb0bba230c26987050bea228c3f4c96708d625ea382d499119d134e46188b70042172c45485dd29321a5c33a87051346389426989268e0b19742ee88c30e0a23cc4ab8021116e172c45485dd0d2e19d406c80a10056027c10c891312ce11ac492897b24b61fa41fc821f224a0b9c86c470585c622dc01085cb115219742ee88c30d2e19d406c80d706721c144d48e2503ce496c4954705916e00842e588a90d2e19d441f929f0fba1d9c428865d0bba230c3418ed90e0a22740108887029222dc2e588a902da1a5c33a876710a21e9c0508093062213c49d191d70526367426f90c88e0b1c1446f895712964d7c4a748df8142027c18882ef0d9a176c86e470599d2386c382831105de176c366465d910e4974461860711be0b6c2ee9499003200ac0fe8e250e4223ec4d18925127a07bc32e48df803200ac47345dd9186181c00c802b0bba497446f88e7924225ba46fc8c3004217042ee925d11be161c47088b70b7e23b423588ef07f217d42b888a90cea23c447345dd80421704461858711c222dc2df88ed08d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bfc8c5846b123206740d084fa9233197c20d8f0f0b5e2422488c63f1b82182c32f85e91b4619fc71b82a10bb6244420d8db50b5e167c8ef89a11212119448249119b821ae43578661033a067c0d08d9309f646f46d78dbd0d92137c68e423b854e02ac3dc88f1048203b411d91fe91e319f4340814905c23cb4488423b84a21ee4477867f1c6e019432f82a1054e182c20e823b1b4636cc31f8099007e17a46e092ff04f236e41b588ed029201fc38692370f9e3bfc0c3841b1b6923b633e82e11b5508ee20e825111de0094055867d05520a9c12087cb0fe223b420f8ec90c7e3c7411d81490a570b8477a423b8bb609e401c809500ca01fc38687630f5e1f0c3e78d510476233c78c80130a562022476c039012a0194767863f1e5e09e4476814900fe1c343e78187039211c43d848ed8cfa0b8477e47f18d721a0433082f88f97197c305863f0bd10be620a907f0832039417c817d09f51ee61288d9b008a0a9c3dc814904821fba3dcc67d22991ec633f947f0d172a942e38a2c853b016433f86810f9509463d882551ce20274012865f0542182c120863f04a201142f48e9104f21a2c742844905391a2e12a8e71013a1ae433186bb0cc21a2a3d8c2551ce2027401286b90cbe198c35d866105520a843058241017e030431f80450bd23a44a43829d0d1701c4227841b11e2379c79b819d0fe23a2427c8e8d1cfe1ec4711429d9d0618fc748865f0d5e3a142d783691dfe167c14e87b90f7e01bc10c92890ef6379c0e7868b0c461b5474682e30d9248bc73f402585420a9c01280f301da39048e78d9691cf017409d47cb86ea522a1ccc0550275009632f82a1054e182c120863f008a09440128e411cb239a48e78d9711de39242f48279073211ac1f292ff0b5e39848ef841f0f950e6601f867d0d020e6420e846d0fc6135438e814927ed0e6697f8e61083e176c64b402584a2011431f865f05420a9c01285b10b5e01bc227890507ca061c1208399239e076c6e9803700b623b403f870d1cee051470693310e1a1c3c73b871b028a37141318d8e8733061c7418df1029e05148f89330804b011431f80650cfe197c33e82a10c16009403791df04323a4401981cf1ce217a41cc8d811d0a167c47343998c7e3a4413c8099048211ac23292ff120a3a240c385db088a4af2012c251008a18fc15082a7053a473c47789190732009400b8dd292333604484c67f0cfa0554473ccbf1686171c65c43998c7e182c32f804504a20a742f482a70542473c47786630d7611c42358465082a24143f8867d12123c7475b8dc11e5e08941cc841f11ce16e45a849099212239c1128ea91b3e3a5c758827906d6107c9cd490987ca0552473c6810ce62d6458a8b7d16da2d3c594869523290a7633f86811d2239b474185a1044a2dd45a18b5908d60e545a74251808a18fc33f865f0d020a8447383b507be16bc14e821920563a447428e6d04fa0894128429d8cfe1a0400e829c920b19fc35d860b242a38f2473c60b08d6239a470c46b077502ae153867d01560b840ae88e0815702ac00d802300520aa448c8e3d120a03b46d584610165241670280ab054e0aa433f8d5b1cf2246401180291c7a2484728814f021a2424482492188ce072248cc8e10d0224640a481369233039405580230052238433f8d5b1cf2046471789151e6e39440798e05021a2c0c48249158cc60b4a470c9150cfa0a9c47082e10cfe356c73c81e90cfe1a0495f89b503e626c248ac0ab054e19f447082e1122324440f448fb854e19f41708045045623ec488c14d1c0923ee33f89d513a216341f58ef491c302ac33f8d5b021a198c33082a7029223840c38121033a24446e78df11c8200ec95380f323361c4c02288fa92230a8401788e10cc6198409081a301560b6410c859d034a0524086803d0c7e0114488870d122708ac0414911830e39dc3e192a71c3a38244118e1891c30a844704905808a514a470c0230052198420d8403096107a633e82e11bb902ae15480ab00360fc4046415582aa16842d18f2682ab3adc2cf8eac81570a9c154801b1202052433f8d5b021a00bc1508d5f1a9e18fc0228d87015635640c592a70e7a482c0aa81e90432358c2d0821f25e907a632f8f1282ab043415382a9003624046a78149054201140558d5903164a9c8cd863f00ce19fc6ad8d5f006200a432f867d0d020eec6bb804b0b1a2fcc65d8ca1168225940f485c1002a509465c838d1afe16bc649841b086223846a340ab8c7e361c33f8d5b1abe006c4808031004600a4357867d0d02379c6c186d501560eec6bb858d197a32ec5a086c90b8235cc7628cb88157008c014866308ca3cdc16981550155240691f88fc91f719f403f8081029208ac8a640ab8cc61984055819d024102ae23881c8808b011405583d50cbe198c35d860b0c7e16bc47d8f1107b635dc32e804d037e0b5247dc3d50cfe1a0430583b511cf10dc17247259a5e12c2172c67f0d761a0413388ef1c4d06fe8ef82668157008402283d50542106c47380ab008a0f5435d860b05ca06fc6bb42e58542008420d8187015601141ea82a9054e0904172404587ba0f5c1ea86bb0c1601146bd8725009a099a022c02105420a9c30580ab0c7e106c47d804511fb19f41708d6e91f7361c33f865f0cfa09546b385e91abe16344788d7f0bb6) (ReplayFast.packedGroup 6 0x78e256900a80ef16841128ff304fa053c7fb81a1033e402c801820f0ec21e844114075829e3fdc0cf90030342402c364844b2002184c03383c500ee1b6c0f1831b103649dc1e4807516920f9480343c5833e400c13f81a120161b24225819d1fea025c0c386c7262a371c7fe431b833e400c13f81a120161b24225862303c7038c6c68d8b0b3a167c10c82cb200e078c12842079e6a03cc801818701ba035c6c68d8b040e403418d88fd04563fe480081db23be249c165859d0b52401c33883db124a402c0d28ff51e3620a48f0873f233640143e087130fe201fc2478007078a110478f48fd9e6a03cc0c389031ff200f447e807c9207081c8068f3501e6400c493900707b62494042900b0e1a069473b88291fe90c6e79a80f32006061c7ff8271067a08b4591926a840f3cd40799003030e24841038ff5034a402c364831b03b23ffa18dcf3501e6081c7fa81a52016112c4909003030e037406b80651b1a362c18d822b1ff240040ed892523be0b2c80385ab0ce2047c3f89005266247849d8870c8637400c80586c90896184c079818724d61dec411859d0db6477c48188131ff10766079833d045a076418d492781c616b48d9492581e6061c1ed84471aae09fc138900d123318fc7ff420792423cd448c90070892081a48cc1ab02d206a46c68d8b043a045c4908f35040e1114804891906f6061c06e80211e6a36346c591e1200a017c8c293b326ee16ac8204207822e025c0c38206924309e47fe49199ff200f411588448c3f019413e85a1040a1f3c002948c801f01c401080e904d60a1c1418ffd1ff63ffc0ea800f041603d43b087a118a2176c30f9008922b042c7ff491380422424488c76d20052426138827f1ffe403408584531e1d20ae2c190008e4b1c94311421187aa0f741e983732009003e01085a30b42401c4c6900c8017065c033800b24f6495495a800f0421002e004800b105524161089213104924061368243053523f68f8931691f704247fb48f18f7a466c0a248ef80da040c07448ed831a09c43e748479fea0b8c0be481d813209dc93d427584ea3ff23f8c8471e191f2e32e90008f73067c0e147b186aa40021c0c45707011db616690008eaf02649ab474d82ca4002266c42d0999187e2d0822304de3ff40ea928717521d8492082430f421c347fc861f0ba24acc21690051b9a251479a47258eda2072382c5a506d211241e5468d97aa3b943fe40458d2a01122a3cc1719fe3dcc69b439988fe4b9a172cb5f06222c8214ecc750622311a128c4ab0ce1087625791d883ef130c17041e983d20924121901283d3403c12290a483af1c1450741bfa6ee0b4a0aac9b31496049c52040c58dbe151a022c6970d323132012c2a7004a011406288fd1ab2058c0128d6f018b0a9c0fb80451ca202ae0b08d94808f0da477f4045808a011c1f287b0808f18fc055806f004a197c33186bb0cc20aa415082a70c1616bc8ef81bf0432027400e81cf1202011c39282d2808f05940ae8d4f1af61a346af8d671a96011c04c810f027e1cdc379836906da35dc14e8d7e8157009415380ab1ac607dc75040ab81561a041538241018a05540eb81f71c0a37840f4815b287907de33e816505c107a60f481651bb9075e47681651b5505560aa8025054e23f46a78d7b0292062c0a2873f0f8218fc0228f391b0d055606280250cfa0a9c120815505c2075c6a78d471bc205746a541d78cbe0aa431f844f07ce16c4046801f07a5055633182d4818b198c06282d50cc6095404e80250cfa0a8415382e102920b640aa841b034652046a78d671aa6087c49f4155a902357a062c63f008a095401282a7018a0fc402640c5818a197c2d9867d1abe353c6b38d871af6074410f818b013211242d2890928762cd45bf820508e206d43a640c584ea09f476a402583ee03cc12882a70cfa075c16682e10292055401280ab008a514c3868e7724820b9452180c5043a1d2c0a28df885cb1a046fa813f073237520fbc251054e19f40eb82cd0f720b840a48025007a3924722821d0e96490438682e483af1ee4153867d04a20b840a48025007a05740eb8e551b9637b40cb810f254e466c38980451225075e3e582510cfa0a9c17087f11c1209dc0c680f3004a074c04c866305b201bc0a48155007a0904022945304561c3438781d70ec61d5c21f880d03ee24146f4858d034a383470c829d088638523f8c0f3004a0a9c33e825105c205240c5804525f6514a3e5c2a70cfa0944170815d0f720524012803d1bf23764724813f01e6466c389804500fd1ee6153867d04a2058c170425184a20aa415385670392067c48a452b9cee22fa128c155004a02ac34082a70a56490c128452b804a08ac0a48e5101e600940aa8ec303a600f4154824100fa1c3c3ab81f70a56163421b8ef48a57380c2c68ef485cb0114041425191f607a20aac0450f621aec31f80250cbe182c1f285af037e08ac0aa8a38847719f4295402584a21ee4477867f0d02182c01282e500be11ac1de40258cfe1ee471b8251004a0a84022823b0f9618fc6e0844b089236f47f38de68f97011411d80c1054e02ac01287b911e2094447782410f9647fc20e87f10c7e35444888f2f08963caa488c445083e3c7211dc2510f7223bc33f8e37004a1ae432f866105520a84305823b0c7e17a44888db9089a)) (q (ReplayFast.packedGroup 6 0x1f048d48705201245d48024007862a3fec0f190071fe6043405e83c51ffe0a140a3900d1ffa1cf42d2800689e33fcc0ec810d0516400c7fe81970dfd1016002900b0c3e3fd47f981d9021a13d4804809b09e21014806828b2006065c92a44058c3e3fd4002900b09ea402426b83151ff6078c80385a5080a176c7fe44f1800a402c7f9810d017a0f147ff8285028e40347fe8737251e187c7fa81e3200e135c27a880320110c5618a82811ffe0f147f982872006065c7fe809909e10c56002900b04163fcc01180290002379c2288ff701d2062c0828f35029e0014805861f1fea078c8038ff303b204344278d5701360f64804900509ea45d2105c023005200040758314800b00147fd820b050e3fcc0cc81d9021a1cb401787350b3a0862105d003021a3fcca0e9263000a3fec0cc8067041620747fe420b8c3e3fd408f8d8d1b160f147ff828128a2167439a400583c6401c002900d0b4a3fcc0868ffd0c465072002c0051ffe3fcc0cc81d9021a0a14105872d8f424952002cff30332078c803806703b2043400d83c50e9a3cd43d0884f0e5a05243e08005139d1e8604c8ffc8ef71694111800c8e9b0f147f9819903c6401c0ec82210b46003670b800d07951cd60f190071fe604340118029000203ac0748451089a402c6f290088c3f05a415241e3889e006c0f1861f22b23cd230fc61f1ffe00c40f1848b07a63fcc0868001095a402c0cc814723361cd40a4814f1fee04248464735878a16747f981d91b1a362c9fa8ffb041216b408e900d1fea112c6db41e383c6466c38983e71e6a187c7ff83e10db7373480241e39fe61b6c0cc81e28db73fcc08681468c3f3fcc08680310c3e0a041418ffb20063ff41f283d30b3a4b54311d2131305187e0148001083513c60ec810d24a90a9615c903284eb000411182251ffe23bc79a420b804600a400080eb259d08262d5867083b307647fe82771221081e2d4867083b309d47fd41758d8a3fdc0c580cd1ffe00040a79001059a400c48481d880ef0884a084075850a4b3a034c87728b1001e9058982800b0f541f78a17200900060008fff000a3cd41f887ca8003001479a80ab1fee00047fd8187044609bc07b800707aa0f9c1f69007200a168c1b4943917461b6a003c0011ff609bc11180051e6a061c06891eb012202343a390050e6a052400f8ff903a2327c5a083d7200e45ec7f9859d10ee082a002c0011ff6089403480f31fee06740cf8ff31fea400c0038077054a1cf48cd800524161c4c0ba859d28b1001e03480f51ffe01d400340698c4600047fd8225030e01a480385a307b650e413d90030c3e081c8f8808480d300047fd82250e9a402c311818709e2402404d80690c3e400c7a692b51fe609ec6be82088c3f067c7fb8205829e3fca034c4f12012026c0008ffb044a1d348058623030e187c8068069266201f48028005230a167413a820480d300047fd8069030e1c343bd91a089e30f94278477b84de2462278c0011ff60894765859d09e2401401f83dd01021c3492092871ff913c6765837b01ca10b490d92b3096645142bd84f08c4700047fd822501ca030418d900d0e9a402c2238443200e40241bd862307aa0f747659005085a4fcc90d462381821d348058447200e188c386844320120dec0408037007e0f94802842d1dd2486a3a6c0011ff6061c0d381a11fe61d3480146db819200047fd85a3041d188e92080c900023fec311859d041d188e73b80c100023fec0c386db2006188c80581a11fe61d365b28ff68db7067c0d18ff71fe63c6c3f54623888640241e3c3e51d950f1607b80f51fee02ac79a4207830e068c1e28ff283c309cc14f41cf81ea512a0bac08307ba0f6c8029185200d01de0ce8ff30e8a3fd2003c63f201900064158007201a3fcc79a8075000205d2003cff300ee038c0f08007040e3cd40a78ff7200206740d0819f1fea3c6c8059003039e5072103cff301563fdc2c1944483c3034400e83c703c200047f941e183b63ff40f080771fee06740cf8ff50606400c173863f1ffa3fe47ff825f04862bda0e7c7370e7e4a243e08207039e076c7fc8ffd101a090412191ad1ffd081e10c93510b3a401c22383db079105d67fb819f20060684805819d1fea01dc07181750432001c2ce900d0e8a1cf43bd882282eb3fdc0cf9003033a3fd403b81e102ea3ff2000cf3500ee03cc0a78001201a001c0ed8ff9007a01f43868e77040e061c31143c59e364a9a000cf35029e03cc0c3831b078a00040018921109d0f160a7807701e6061c1e2807d001221021e2c07500ca01dc0c380f3108a47cc7fa827f0346400a0bac30305ce28a203bcff301c620ac79a817500ea053c03d900d1fee0f140ce81a103b646cc78d900b26a21674803941d088e01da311d2a703463c6a1e3c74d247d05d679a818701c636346c586230456402c7fc900123660b341658ff32006081c7fb819d1fea3c6c3a291151ffa1cdc39e82e7247a06147a5817525ba402426b90c12019001e071821926a2401c2ce818701a2001c1e38f3507b6188c80584471fe623c41e44623834e06847f982071fed0f1e91f875900a2165c39a89d4800f038c7f982190b3a061c0a2873f23361f04389874d1e6a0f6c0418007078d0f161158ff880ef1cfc3e083c880eb01dc7fd80751fe50c6e224844b200e) (q (ReplayFast.packedGroup 6 0xc009800f031623ea007c00f1ffe3fcc41593591e69004e7f9800301d620ac79a80c32411003e0048ff3000603ac4158f35020e4d347fb40098006035406980cd04e9001608580028003400c0018915001e025c7fa80091fe6065c001882b1e6a001400081091fee053c953873d030a078a007cff3032e000c075882b1e6a019493d92631fe6000c075882b1e6a019400280010212042c7fb8fff1052211c6e4400d83b61fc2005c4c105c1000e01e8003200e00340098ffb04de20ac79a8221078a01947fe8099001649ec3ab92ab0b3a37348c290048017002c001900700e2113c000802101d20a2c034400b8016402404d900d0006401c227803d001a004c7fd826f10563cd411083c50002168400786f900d3400c0cb8ff28017000c80383c70b3a004c006900d00d2400c01e8ffb04de0f140058ff280d3000c803844f007a20ac79a800d00263fec1108001001d00f6001900700e2000418d900d007a402c221900907ca49643188eca807b000c2569006800700f40638002807b20ac79a800d078a004c7fd826f0442168c1074003801a004c7fd826f10563cd411083c51fe6400401e859d00d2403401083db041e111c80580070abe000c8018c4b06964ca2001c22128b21d74920919b0e1a4b54001807680d300340098ffb04de0f14034403d801a004c7fd826f078a00f4806806988921dea01ecff3001a004c7fd826f10563cd411084530b460f6c4638b3d102e1e04804900b000e157c7fe928724821c346e6900507d610b423c4013807a00344158f3500d208b41358289201a3ff4143900300ea0f5407383c510563cd4000808100261c343bc808510160a7c0a48ff706764a72009c099078a20ac79a806500021d8c3d787c30f9e23b4310819b03263fdc362831720163fd42af8549047e139426b801310124022040c26b05124034143900310563cd41e284490896401c80583df200a373438a925110160a7c7fb833b1aa101d64158f35078a0f5404c80650ba2176c80484cd200a00fc040870d1fe6065c3e78449200e11ac9594069807a3ff4144900d001a0f144158f35045a01a47fc8563120217442ed877d20124aac26686da80d3003401e8289201a20ac79a822d050e400c7fe826b00de0f1400281db00d2509c80283dd1b9a030438a807524a20784405829b06763fdc11a8b1d1aa20382060d1151d962d0c2cf900680eb20ac79a822d099a40141ee8b4480d3076c006882b1e6a08b401e8ffd0512403413580e701b201bc00290090bb6057c6e6900500be00d41b98379200e17bc1ed8b44807b01bc0009259201201a401e900680d301bc000844f00d100f60378001007a402c2288069804203a201ec06f001a20ac79a8001004203a4229900d0b3e09cc10e8816801b3ffc4158f35004200342ce831900d23fec10591df080a3fe401e844f200e167c1ed900d0102116438681d9201101a60068021000216842d1900d200e0a144c4400d90563cd4006806f1ff6089447c800d00e201bc48d400d804220ac79a8005000236346c5800d044a08ac7fd8ff920023c3c0ed843f059603043f89005089e401c6e18149040a49347fb400d801a4034010882b0002084413e8ffb0b6a01d40748ffd00d20a0c04c928720064ad4256831b1e9a402a13ec21100420004787843f07a2401c226845112264024805882b1e6a026c1ed821d018237ca108c021000208447fd820b0502477c7fc840504fa0f22202c82b01823cd213ec82b1e6a0f6c01e843f1bd50846006900d004220ac79a800104fa01d40748ffd00d24a1c920870d0422401c224820e842320ac79a821110563cd4040803f2306401203ac27d004220ac79a800101ce10fc03a820f0793106c803420f87b61bc203ac82b1e6a01d43df920b041d0036010800100190c664158f35044a08ac7fd91df1ff10c56139927a83c7078c0be421d83323fca105c0012409078e171831882eb15d42cc40c182ea3fcc01083c51ffe000403980690836401c1ed80c1017a23c403a83c900de168c7fd417581e63fdc1e28fff000205243d8929c80d33cd40798ff7078a3ffc0008ff320020d540348149253901a61e28fff05023fec1419003044a0a1480685a1017a01a203ac00101d600841e28fff00ea403420d80e9200e11340ba836d2011076691b942082eb0f6c77f415f800201bc7fe871524a21c343e18065004203a47878289050e3ffc8069003078a08b42228e1303c20c4c467410d831e4682006c10b00e9001e7fb8f35001a001c48c400d80420004a47800c800f01bc003400d9fee3cd47ff800d087e000407486171ff6057c80181751c423fdc19e8f35001a031c0868ff5262e1cf40c2875b1ff904366c68d8b0219057e7fb8f350c2e051e3b68ffa821b13948048441200e16b410e8218801b0a24003c6171ff500166c68d8b0062078c803861f1fea047408f8005087e11242238441201a402c80484f52316179433840058c3e3fd47f981d9021a008c0148001000a402c003800d201a1e8422f80e90212057c0828ff71ffe3cd40a78d9c801b001480580070c3e3fd4011800d02be3ffa006c1e3200e0c547fd85a5000a402c003820b1fe607640118029044600340c58de71fed001e18a8ffb03c6401c7f981d9080a001c278900d0b4a002c80182831ffe3ff411192870ec2) (ReplayFast.packedGroup 6 0x256c524896512d6166c0f388670b2615dc97f872d09f21504578496b945217045404967a58a13e24b2c307150a256c49f85f506122a64577852714921ad44a5817503ce4ef44b1c61315e62bac4afc687219d256e4658527083a121c18386c1236233249ea855f284e0dd461d82f8857f0ac418893c7259a4c9c0ca82be9197149c9e685f5083a121c36093e70d6a1afc1f5909d1232292464f866d0aee094c23a864511964bfc9c684f918960b624aad22d058924fe29385f514da24fc2ba83eb21392536188884c87c312c41f08592928b121c2a089550db247e40d18882927f149c2fa8a6d083a219e2ba86bf1d6a31222a3c25d0001149e2fc85f50d461ad44a28527097612f425f92bf0a8e300c4a68c1517e60e3c3418e628a8f17e44a28527097e4afc35184bd0bea0c1c35a8ae51ee633ec623894b281a151a293c9450bf217d426b830706121ad44338a7f15c6252c4ad895f15262b942fc8ac1056217e42fa812515ce2b5c72983110e5a24fc41888390a4e1e443d680852599257e2fc8a6892b717e4351854714d217e41838a7f281a2b92433c945090e0c2426281c7026e17e495f841d09820ed435a868f10ce419c365895b04a6197483a822b1ebd256e8428d95045a3d7a433c6b50d1e107435d86ad0d7e1094278800101f2095c39086450512219c4abc2cb040d254e9938ae6928b0c1c18486c10d6a17e420e84b5128a2b9c4a7c4870a824ce448d84b1254618dc959494d982e29b44a5c6272671251625b84b9096617e45728ad7127e147c71f8169128a2f745f3893b13c925162fc8e5310621e444a293cb14fd25162fc8a92927f1a8c8da8e5283bb19b403883b9276607742ca45458a8a41522afc55f09fd24f608e818290970624425400f8212003a49dc1b3105124d60c593168f67142c3d9448d88121232497c5f71eb524b60d08d70925717fca16487390e61b5a467c4412451221e1f288ce8aaf155c44349278a364c92270d23b09c12496076944886b70a9c1ad49238bfe504a490c2db285523ee30588fa9237144c721431b87e20c6a48cc6011ad124562ff8d4089bb1a6426e482d8cf220b2489c67924d9244630582668857141c215464b8cf6192a484c5f91245240e33c92f890e721cc97b49018a16472a47ec69f210123ee18493ae91f3141c69a48f18a0e33ba477c2b71b49233e22787a090ff3b2c25582090b6121de02d91d0909703bc0dc4847850245da422c245289910ce02c837508660ee2421c4f523250fee1f2856912c23082023c3d7008d066e0cd86c907f521064e481b3152d20ae5ad85c719f520a69d191ab1ca5208e2a092a2903708648ef85790b29205e31686e28df3182c15386f9275d20360d990b0901319e48f4445b8a32116a401c50f231d1fc63088e3a8fd319fc7cd400f88a6003a14fc681053d1f9e1d68a48818f0c2437680c689b7017c26d47cb8fce3f5a3e1d103218a053c7f047bf812a019407693408f630ad408e884a8f5f026495e47a18ace20d22d2c05d125d07a62d281e920211e0625281368efb128c09b477b85a60b5414394508edb43c4855814f1f611d8633c8e568ebb47649c6475b856a0b4a0bac60102e91d5e2438e7c857f0afc9e38111010b30d49e380851e011d36034866b173d15361888f6b1ca6213441c854d0e991cd6188873510991d363d693a28e6b147c2a68e3f02d23da2396d2571ca51c1628592ba8dff142c33d92a48027004c2d846f9a44207fa378c3ef07691b6e0c581b88c4708ac1ee858d0f3d188633682b9056e4a4484e461f824e2a322f7c739058e049c53c45e58cfe3d249e145db8aea01a2102c4570409157e0be8183034a13e2278c4f10abe2d322d2c0a303d2428c12590b28ac72fac1ca8bec8abf2d2c278838f168113c643f8b4a89cb4e248e0427b84ee09ec876444588863cc221dd3a505f51016a3b920287bf03ec1e4c05501650f1e1e384b515590f1e25b8af30b9628fa1e2c62725850de62f6826708b24b921aec4c1096e3ad218dc15b24bd0c6602889ce862f44548d34315834e1b5a168c605060e099a14fc6eb1da50a6e33d915e84fb1fa47de822b221d09d634e8ecc846f0ad4849421d8c4a503a108c62b1a79082e1d7843a83c7078c5b081e30416261c3428d091172171c96f8d0683c7082c0f188428417078c34182110416345210dc57d079e16ba108c6830d0a34642b98b690b5e0f3410841e38d06078c687868316d211c4108c5cb195d083e1658215059a517482087f08417171c5b4420586ea462a0f1c6850c5a2b3a0f0c031043507660938a66832f2af40c2c12714c9057e98189e6828f028422b916e820f19ec71940c7854e0d72061c19d03890036037800c8183183c2cc4085846e05c2040c30d22d101de9978d2480eb18142f64069881a35b201ecc73176a33da009c66d05a1003e14591808013052409b8342800f03dc18a400583b6477c0ff92231491000e02c93b2800300147ff800104e2400c1378146800300040038ffb1fe6000c4158f350212042c7fb86171ffd001e0638ff3000603ac4158f35000e3fe4084810b1fee3ffc0a792fb2895001e00180d3000e401c0ed82190b5a0c6c80640079fe6000c4158449088e04248068007201500060048ffb0eda0002004cff3000620ac79a8009029e23ea004c0091fe6)))) (q (q (ReplayFast.packedGroup 6 0xc1c21281dd128a09ec013865d0a66147c351848727ce25b42f2857315ba2a645428aeb15e61a1c18888548cbb2ae4545865d14ed009e24383070d821aec01980270062007c2bb855f2766253c47e465d8a3e19742b987ff238220bc8b3932715751976243937d1d6a157a06fc1dd04f614cc1ae84d50d820c1c2a18945084a121c9f383090d761ab406f865d0cda220c15b82b92406253c1ba88e727661794029816703562ae45458a7710522aea4a7c66d0d7e164a32ecd0b0ef50d763608307090e1afc32e80310aee12341ae855e8cbb0774262813704f614cc28f81810d820c1c2a1853f128a121c9f386bb0d5a1ad435f865d26ee4f0c7238d0b0aea048427a894f04ba094c2c8843d12df1ad435f93ba929f1afc2cd93dd1c7a10dc12f465d8d820c1c13d8487003607ec2af8cd10aea41fc1d8945a84f7121c36093e70d5a1afc27c84b100e20dec13d894f09821974951494f84f625bc1f0c4870d8213e4258837b00e24f9c35686bf07c21976685934f03f64dda1f0c4870d8213e4258845506f60c2435f83d325520f8417093da84f725bc24386c109f20c1c71f84b106f601c49f3827b037e0b4c16b801d1106038c32e83cd0431197613d86b5090e0c1c3608e3f096225bc16b868f05a60abc0b4894509ae0c2495185ad281e19742f9897315de0afe536894f106220bc41c91d50f22459c3d682c305822a0c15f81f3170125ce2f98c890b8e2cda32eca7f152629a45728ae70c2f46349e5427b92de121c36084b104f6185c26092a311860b2c2d34617861207dc24386c109f210341838e3f09620c2495185a711060b8425f921a84f725bc24386c109f20c1c71f84b106f601c40b4894527ce0c24959865d098a130c95489730b4e0abc9bb80af04f6097c2f981e714da0b043c68839129e34ec6308fc7191109ee24383070d8238fc25884f9256601c41bd93e712de197495485a726ee02bc0ae8165098a05a44a2830914fe09ec1c3806103ce29a47e4895b0e5a32122d3c6bb0d5a082416c427b8612121c18386c11c7e19744b9815d02c605949548149096213e43568425128a25bc0b493e70d761ad435f824112ea121c95981690b4e19146c885ad085a10c44418e87030e185c8828f95061e427c879827b2411185e4bc9029202e185c7a349799bc22a4c19e90c692eb4acc2d3842d086243e485a941b206125ce24386bb0d5a1b0432e92a911de38fc0ae8165096213e4959845506f601c49f3825704a625e471e465d890e0c1c3608e3f096213e495986ad061207744a2845506f601c40b493e70d761ad435f813712ea4a8c4b988ef257e169c12b82531c7a19744bcc177006a10b403045a7a5660dec03886450b4e16b421684310b064f0c030872103ce2c4c4b38b7b1f8e2cca4bac309001525ce2f98a6d060e0c242f98a8326064bac3c1929f280e2bc41888a9692df0c1c3608e3f128a0c2435a86bf0f1e4574145864492cf2c9c2f98b2a92cb316c7298c58928b121c36086bb0d6a150499c894509f2116496284b108d63cca4adcc870be6322a498c1b314f9232e7b987ed94f2049c4db4725890e337c2a0933912ce25120eec4b711964b4c3608307096a121c35d86b503ba15044a28f3309610776184830712de037c35686bb0d82232c2468931090e4f9c4b981dd041600d49bb81bf05aa048410b915c83bb25cc4b786c1060e232c25a84b903ba121c18484050fda103439289748f87082416a472592b6497c091859d09ae12b44b28e3f264604f40d182d70f9616b43e186c91002112c13f872492eb232c184830712de037c36092d3090e4f9c25885431c7a10c412f497386120c1c4b780df0d5a1aec36088cb096a1234969848727ce4a8c3bd854326ee02bc42989719c7a097a4b7c4b906120b824b5c6b50d7e1914237821092cb25942f989ff0b8a28824b2c9e514362874a0689e8929f394c2e28cc28f97052425981c70f96497c4a7495b838e36244b0494fa11243ec0a590bc9263121c15b91d905a9232e25a86b5096e07742128487060e0c24360894f096612e446584a702462ae4498895b0b8a326a4adce531062475453b92eb17ca2ff449d89e2926328146368c3f19be24ec66a48cb861207743608307119612cc25c81c7084a12dc25283750772014c1708343140a282c2e389d29197121c202855f288e129a0eec4b903b91cae2ba937c83bb0c24212872b075a1ad43608307096e12d44a783a30766121c9f386bb096612940ee851f11962aec55c884d15160c4449893c29197147c1d683b30aea15cc4e788cb141228345058a07127f18542e948cb8612071c170834283bb1b0425a8f770d8238fc48d872b075a0e8c1d984b5090e1aec35686bf096219c408e81dc8e571b0425b8487094e12e418484870d761ab435f859b0b261cac2b9852785c21dea212c487060e1b0435f841d0a4e10949ef84b91196129c48c8405256641fc25848cb8a4e10941d986bf27be1ad43608307096e107425a894f06121aec35682e1119521064208ada9197121c9f380df27864ddc2b9877a90cf26ec2a3ca8903662a8a212c5270bea107418388cb09821314433813714da4c0c21285470f164bac54145478bea1a8c3e2849d1589109636086bb0d5a1ad435f8387084a151c2cd48cb919624fc29385f5083a121c18386c10d7e) (q (ReplayFast.packedGroup 6 0x9ec4878adf0a162b2425a933506bb2ab415fc5c515cd09ee1838945150e0c1c184894515360c1c4a28a710d3201c433a8307006e150c441851f06122514013848704f612e4a1b926f15bd09ee34c8d13251619d437d87d50ece214441886ad15922bb42728d0b03af16344a94071860e02144a28af3060e00dc28f8169010a0c24013807083370c44349883f10424a7c32793c6828b0c34169407180e212e45428a9914de3da46968adc80e31a4c7f494a50ece20fc428929f150a2a641889023278d00de1838169010a0c244a28027006e12d42618145294a2bcc038894515e61a4c5f0855f180905162438307096200dc26183e9096a0c240e38169010a25140138145286e0b8409b800903ae418a0a2c6931ca63dac418904903ba153430b84d3180102a6824949d041629da038c6930cf620fc94f8a9927962a1201bc3070d76121c25886ad0d824a8c01b857b04a2220c73e921a806f1b0418392a3090e12c418489450d761ab435a86bf057e0c1c44187b1030e068c0428487096201c436084f906f64acc9f3866d0bca45e49bb80af006e4a8c183841d061225148a8859d0d6a1afc120842d04f6184c2d886450596094c054910121f643f487386c90b1a32f469b85cb16f502a626b85650152051486190bd202a0d74225827f0d920254077899d033502a639b873f0e361e740549039100240d2054c0ef015115960a484d51b2a50dc3e586c9264509ee0578037055e10740428309060e251401382410da21c1c26a81490f1e05940ae82cb00c2079c129830f0e4213bc2b2827b05821e3441c86a50a1652947298ac884f729bc13d8a708f1f0b5c2d690c5220640ec0a280ef1bae02a2383c0af010a121c18484b90416214c92f82e104be18fc890822b1fc11b461848307128a021401386d10972214c17086cb04be18fc88146d1946a154c3b38831147a394c51f46cd8d761ab43e1465d8fb230da1aed0a70b1a42fa13dca5b0a9a29720c0c6b50d7e1972042c307097a25141838181004e0c240428a5b06120c1c0138181010a12dc5438a7d14f21a4c37f825b898a26da042c6bf0d3212dc0428a6309a61e9c26282f8810b12dc26b84c50cf61a640428aaf151a2afc46289be810b0ac433d869926c64a2c41f86a515a21c1c8b3929f0f5a04942ae812721161a1c4dc831110421b3496693a3031e18540424181804e121c18383090d821ad435f84c1096e131425e835d22a2060412d827b0abe1c1c0ee850b15be3f3c3ff92eb0f0647548b3929f0f4e4f2c9668169051e13ec28f92f30da11c1e158867925161a9456881e70f5a049c845934f13724afc9d181f30d95157e26987a705f326d45388a6705f22972269c679270a1d9a13dca630cf609ec35287ad15922a3455f89bf05f30c448e6427b83ba0ac45648abf137e1ffc0d9870703ce4d3c51881f31581096e53c904914b619e43f690ca83031ad425b84c506120c1c01384c106ba1b0425e92d3090e4f9c35f92a30a3e150c0c0825b24060fcc71e86450862184c12f81e722a209ec2af84d284f745443c784d304f60be42f7928b024e42843c187ff0e4a2b623ffc1dd062241223c7ca6d178629aa392d1672311157e5388ac90dfe2b7a12dc4bd0d820c1c26092a30a3e06042a1835d25a6121c9f386bb0d5a109444186710abe096c21b945a8c073d4c11690608abf13d43608da90b2225c2269c9c713922f0c4e64425910646e40be435d897a12dc24386c127ce0c1c35d86ad0d7e39f45cf840d0a3e150c441817d030219c400d857518ba180c05682110bd50be65628bc3158509ee5418bc315010776546850b1521009e01384c105f209ec28f8307128a109418481dc85f311ac01342bf8b4e36443c7864484af33c42f98cf483bb2a2c55d82bf1571037e5568a891556219c4148a74804f0be406f802704f6150c0ee848706ba131412b8aef0be62b921aec6c1060e0be4246802704f612b42a1853f0a66147c4a281dd090e4f9c18486b50d7e090409b84d5038e06046ca8e3d04ae19142378613189622a471c828905b24ddc05784d304be1b2c4b381e706ba17cc5368b7d166e257c5c0435da57e2ccc5bd819116250be606f802704f612b436083070a8614fc299894503ba109424393e70d761ab455c835d11de147c0c086c127ce0c1c35f8e391c7a08e407480ff04be08046ad801f05f2157a1aec51f030238f411c896e81bf037c0ee827b0a66009c18385430a3e25142128487060e0c241ae893f04af1b04183848d27ce10342af802300360eec301825712d50d763518a8b0ffe470441b87cd157625342a78c3c81bf09ec36083070a3e2514212848706121aec35680df0af64df42af840d15162aec15fc94d14ed037e01386c1060e09ec2a1853f0a3e2514212848727ce135c18486bb0d6a1afc1ae80df0cda0afc42685d3061a184c16c806f0cbb38f432242bf92b62b9c2f98a6d057e0ac4631435d95160d744a687250be633921aeca7f0be6310a06fc27b095a150c29f84870d824f9c2d9806f042e0832013c27b095a1b04183851f128a0774212848706121aec35686bf06ba037c32e802712da24fc6858573059616ca4b6c487081a15d49be855e927f215449f894f947e172c556493f909a174c1888a830c2a2a0242aca9b152e24fc54a40278d7e1ab435d86c10612) (ReplayFast.packedGroup 6 0x1fcc3d381b307d24732189c1af0922049c2618863262626c42e0855d0b8e06d44e242eb8d7e4a5426c41b58d761ab435f93cd252a15cc9c041af84f60ac401383e10626049424c894f062220a44a68e530a4a185c24681af036a20c441c809702e222cc3c887ad23f60baca3692cc89b3136457186d712fa0c3428f82eb0bae138a26cc637281d126635f8021093221cc269caa70b8228b224cc5bf0b96008435f887314710c4e1f08313097209ec013895d157a22c454f848d159217142df8ac125be2b0a246c52312990fa6714855087c300dc551838b8b9628d2189c31302461a2401b84d50d8211fc2538309006e071c17093eb06850c4e4dd85cb136109ee01b830714fa0c1c0138037293e0c24539827b097212d453a86b5136e06cc53d83130aa216fc3fa87fb15024bc43d68e53239a2a1c186862d23790c4e28f8523150e25f42df8a8084f70c1c52d830704f6009c53d847d112e224c01b8a7d293e0e2c53a83e1070e0e9424a87db0f8a1e3441b91c11ca64584342858b06250f8634b83070d7e11ac53b83e114fe17e498343e1a52a24645408a830bea344a1c5c3070b9628a2189ca8715024b7c53f427b860e29e213cc6270a3e1b5211ece77027d078e10b86310b6106fe10b82d882e705cc2c941b1820a11c43a341ad8cda40da0cdc5cb145506162698a8882e7391c0fd859a82db4f348b8415f81b24ddc0af4037897e00da0b5d1b111cd057e90b81be825303b491240df85020b62042c9bf08fa141c34b879125da1f7c3b382eb10f6138c1c983f30bae2714624815e806f152c0138307048212f425d84b31fd200dc04286c502e6061434191c102d620c441c89c1137e26dc430885d1376037c3c892ed0f5a075c43d812905620c443968829259a05b41c580f7033506165698071158e075c542416b8d06470441891d50bde05aca5088cb14f105ae34191c110721eb4418879123aa0ac418892eb0c2e20a44a692cd05d645a4093819702d606c429484d904e6074c45584dd25a217543d7417394ca29bc5318a5f0d06470441892ed10f60e3c2368a60810b12cc25d84bd004e02145328a7114de298c52f853902e61c24342897d14d5021625e84bb1f3a00dc2598027060e1ad40c28ac914f22b1c45885390daa1b64158828b061a06b404291c1106220e48ea87ad05820cfc0f3828f04be114c07f833701d102163428084835b4994342897d158506162a581ad15a6270453d81e3030a49920d6c507035a232c54241ad83ae06b403841d7a616264a0d6c5071ee6422c093853902e626ea0cdc2ed05d605ac0e98d4282e716fc042c97d0ab900de25984bd004e0c245478a8d153229744dc850720ed009e1838309010a251401384b3006e05cc54d8a9914e629744dc82b10c3e294a0b9c4bf004d00de01384bf060e12cc4b081690a96251426b803702e6037c0cd87ed024e185c5644173806e009c25f830712c205a42a5894509ae037c0b9819b94e2296c44688891ca60c444a68829107245a422581ad03621eb411e8273259905ce1838945004e25840b48037010a1b0425984bb0a661aec0b98a87155a0ac49758783253e0bb42e2830d07c22b9a0b9ce5314a6185c4188659055e29e453a92ed09320e4c47e8f7714fd037e4e689b50c2e26da01bc0850d820c1c01384b3097e12ec4b085330612121c25892a305c200da038d483139500de09b86cd11061ec406880910686272a013c08506120c1c4a28027090e1b0401b84fb0a3e01c406f8af31fd2251435f8a7115be2a1c54d8ac90d32142c38287672516344c326885103ce2bb48f2934f03ad037e03886c1090e00dc27d851f010a0c241838945004e037c25c84b5286e19d456f8a71150e2a6c4e68aad0d32231455d817302464cd415f4173a5d64c443c540df928a2bca038c037010a0c240388a9901be1b040428307004e1aec3568a85090e13ec28f946324064f9c25c817311a633cc246840d15ba0c441f98a6f13962bbc15892751786048c575820b11de1dbc9bb812082e71a4c56e8d2d24dd037e360848709f60c241838027010a147c26b8fe90d26529441f929f150a2a640cd831121222084326864f05d609e456e80970ece1fcc9379417035e06d44688ac70d8e395c8fd941e80e31a4c3608487006e13ec28f8309004e19d403880df02e6077441d417380e20c241838a7301be01c43608487006e480c1848307128a009c0b98123094e12d41ba8f6b181a3e7410586c1090e13ec28f920327ce1aec7b58c0d081a4ddc9e188550303048437b417380e20c24a068a5c81bf01c41848a9080e31b04243803709f6147c183807101be25345ed40df80e20c1c013854d14b501c63608487006e13ec28f9203010a0c2418384d700e2037c286850b0e6a29e4448889514ee10345418e530ba62134a05827f0c320c4c36384b923f6071c4db817303660b8486840df8d82121c01b84fb0a3e25341838a7c80e3009c9684037860e009c24386c127ce05a401b851f0a7e150c3fc817d004601c433a827b0d26037c3b388512666184c0c040df810a0c2418389450d82037c5338a7d15224c9c60993ca81bf14341f48a8b03ba12e425a933501be134e2e28a9287d3142c1f48a5b14c624ec25c89b487d3143439a904914ee12e425a933501be171453f427b80e20c1c01b87f9128a))) (q (ReplayFast.packedGroup 6 0x10f452a854f234e1224843448d8aea4ef4491896284bf0bac0cd81ad15ca03043e2820d83360bac0138ad30d7e21ec1c3859a835b03043e2802705d6066c569847d006e2b742fc87b327162ae2060c02705d6066c569847d036a0c1c54282b10d320214575867b0182083457240c18f1606d4175830703362a1415882c103ce030455c85f518762bba060c48d02460bac0cd88d311ae009c18386c10d7e11ac189825f02ea03042bb81ad14aa02bc723425f85d6066c01b8add004e2b4c23e88d311ae34a404286b5070e0ec41d0849526ee4bb43f984dd15e6397412f91bd05b218d49e6821884bf0cd419b80e91c7a02b412f448d85d6066c1838a85036a12343c592ea841b234c46b856d0be617e432d8aef15721a1c5798e5d078a0cd419b820c891b066c01382eb15a61f144c944738d0e0e2e291878685f326ec3cd8a7485d7131417c8307010a12dc0da847307160bac2e18ac285d706d40d78307096e0bac17c8473004e04dc1c5806307aa12344db8863056212643ed878d0582079c0f98313138a334461d8577035a272460d88f91379126618381b5035e12dc17582f908e604dc1c5848d10c611f403183d510f61ecc1c389c5004e0c1c35f859302e60c4c0d6448d836601ec83481270e8511ce51489b10f3628c21c5c38b08e6466415884c114e911ce2608a9e871713044dd42f9804e02145678a330b86130455042eb804e00dc18381b5159612dc53e8abf03ae13147e741af804e0c24547830903360bac0d78a9885d7066c1848a9906120c1c0da8a73098a40f40eb41b5806e299c0da84c114be12dc531802714ca11f4445888f06120bac52e816919061afc2628137136a06cca1987b3092a29a41c38593035a05ca175c1b5010a00dc013830706120bac52e84c5136a130428f811f14ce06cc0e384b7026e415c2ae8a5f0b86289a175c1b5006e0c241758a67098a26d40d98a5c85d706d42608085006e009c183830905d6131411c81c721a6047e0c191fd023e00c4072849885d7320c5338a6d008a299417587f30aa10bae3c887df1a1a11cc27386470cb21d9c2eb82f1096e2f620dac19b14dd065e0d291fc810b009c042819b15a6065c26289c0832f009c0428a3303362b4c2608aa106122a3c01b8acb029206cc03d81c7032e172456641978292130435f934f096e04dc18c81971ea502160cd8037004e1afc0428a6715ba13042628aa3138628d42e48ad7269e4a5425b81e7070e206455f81d91f31021635f8309060e00dc0cd82eb05f2141434b808509822a1446b88d3036a2b941c5949325150e2e2fc846b1571021635f8309060e00dc0cd82eb05f219ec1c5848d098a12dc4db89bb10c621cc4df82b1139a075c2918311010a1fcc26e448d8d7e0c1c0cd8309006e0bac17c838b0a0a2a144e58aab09722b1c23e848d0fe61374579907912f913762828bd0891b475497687390f66079c7128ae4871706cc1c58341061a1b5c24687f325da41a426e84b7150a4e8c57944dd94f24e8c564448d8a0a15521c5c5050f4e1eac97687cd20d23abc2a8851f12fa2bcc25b8ac885f329bc52d888f111613144da81b327e229c417c898f1d5d0bae5398a5d15320ac452e84c5137246640d7c4b71519066e184848d035e066a13dc3730a8a0f4a0d7c2eb035e123401b802704f620642e58f73146109ee2468037071611fc17581af04f64bac3c6883923aa123403180270d6a1afc72985bf0042171426e852915da12e41f089c68a53008435f852910e62b9a294c6bb0d5a1afc9ef934f0ae607ec9ce44dd8a0a2b544398ace891b0bac13d81af006e009c18486b5091a137429484b525d647543d38aa10a0a15348e684b913751536975878b0f9a0c341888aad0db2147c2a884b910cd14a60d782eb004e00dc40c8f7304f60ac434c8ad1116222b454f8529158206d456185c1146114a62fc846b155d137601b80270612296417581af09ba12d454444dd9ee62a32246c48d006e22e455188bd036a2b642e08a34891b00dc56b848d0bf200dc551846b15611236175827b05621a640d78037004e2b4440c84b51545010e021926724fd0bae1838a5b0612297401b8a67004e2994513848d14e2222c44786bf0b96170452f852909b906be0d7888f05d50c4e0c1811f00620c4a175c1af05d6297c2e58a2685d70bac2a684c32625153601b81af14ce06bc013854d14ca0c240d78a5d04f606bc2468a708a9b06bc51386bf09ba1704294c1b514d513968de938d05b1137643984dd0b72170458944dd9a023042175c6ad0d820c241838027006e048c13d81af05d612d435f8e6717c62fc45f78bf3123e12342dc8bf910e62fd2189c93d23fa03940d284b10346169c1e942eb896a247423f84a722960ecc44784d8835f048c013830706121b0435681af06260bac23f84a7096a452c1d9889d1292136623f93771e86342c72381ad23fa03940d2849987a612c2175c309035e2a341848027035e2a3c23e80370626296413d82b10d321afc17581e70b364d3c2ca8387152a15ac342891285d70c2401381af151e11f401b83130b0e296413d82b10d321ce4945872d0f061e2c3c68a9b0fba4a7c3e2883910f647041c3868505d62a52189c1af06122a4c18481af0b8e28aa0d7c1af096a0c4c51884990b822b0a24cc8ad116206d42e38ac087c3) (q (ReplayFast.packedGroup 6 0x29b2247c48f1921002e005855e8bcb002c2f242ad80160ab20c0c00b03011546005855090b3002c43b48478016211a0b9c00b02e5057e005815e82db002c0b6400f8016003a310c00b0c41051e0058146841f002c107485580164cda41bc00b175d084600582109043002c92c40038016000a400c00b284d1ffe00594a68ff7002c9ce47f98016391a3fac00b11511fb600592de8fbb002ca3e42bb80160aea3edc00b27dd1f660058ba48faf002c9f647d180164eca3e5c00b27851f2600593668f87002c9bb47b980164cea3d9c00b18351ec600587c88f5f002c94847ab801642623cec00b1e6d1e3e0058e3c8edf002c70747478016379a3a1c00b1a5d100e00584028547002c15140e9801603a2231c00b08c500d600580348e6b002c8b145b995560be455285b926962a9a384cd7905f1196e0e18a5f15461bfc4dd450193fe138c4fb448f996a138c6554425872a27ca17cc2f90cb619f436f869b091e145424385411296461c4be84250a024acc258448f8e120be2212c1a302fa123c21247098a821c2232dc2f9154a15044be865b06bd1c264be92a28e0f17e42f98c968e03143c54e46f78a162a8a325c1b313f50be654f864b1542297c26282f88dab141c23e812712aa125a325ca9f154a2a8432585f30c9a2aa2325c50708fa297c0e18aab0c9616348f246d18c5a25f4a3986d6835b35940d689228cb7171c2dc8b428c9b002c31386df0272358436a8d2f0789191e00591bd1a5e1b52271c3f90a120e5423e887b0fae1f443db87dd250248342714637801639f420685ff0bd611bc62544bb90b201d20e1c1c30d262ab215ec2bd0919070e25d81c30dbe252a2ebcca7193232ea25dc69515510d3e29b8f0a83871a5c55041ad8b0250c209cc5ff0359037630286c280df0d3c3dc400b801601bc886800a819f0da41cb40238c120baa005c00b1f39005e2fa924a8017008c00b82db0015008e25a84710271005e23880dd019e008c00b81c3029212d484d41c38986217a09cc8b911a64c4c456850b1ee6222a037c2dd001501b619482d880c7144c753400b8bae12ec09c80dd00c6070c005806d00de4c3c17084b7262501be25d813900463cb425b82e080db01bc03687008017226400581b30c6e22e2031c0630c8e11c444f46478016175c25d889901ba033c037806d1172072c0d9830e801704e425d800b10dd18de25e86368baf018c47585d7098223fa31bc4bb05c204e22ebc1390d1212ec170449988721b0a1f1c0bd00fd04e609c849909760f8c4384499893204e443484bb89863e7224ccf9d0932130c2489312893344347ce8139098612ec43e88f7117104e60a48f9d0046005c1f18139097646fa1f1c4b51f390d7e1af83e31a62172465f43e38b8616f465d435f968e2de42dd8b7e855b118423788a8846f240c16186530cb23aca0d4c6451aaa2f32062c57903b61652054c3370189023608280a9009e0232054c16107a2059408284bf08f21824256897d097212ac0468019009a13142d585ad00a20f8c2cb806d042e03a411b82ad0bae50a432284990d5e1acc1348251087a0b3c1f99115035205a40548636855b08dc10b83d1097e11e425684ab0b5a190c1af849912220ab21afc60912fa12fc25c84c50b2e23ec19381a906be44540b486c1087a0fcc32380a98c9a02a42e385c5145902a65288ae30bee2b8c8a891790cb602a43b38831046a2592054d4a3015208d4690465ba2f2196c366d4a315ad196e3b3937910622592326d179006e4544a52883f253e295c57794791509191e47d863794da39ac5c694a518323e1460a4619978a2c422f7c02704c1179604f8fda8baf2cbc8fb45d5a376191224cc6bf004e12622b6c45525350f8e02983e30ada05944e7456d80a60f8c046837307c6014c472806d019a03549bb83d305a608542d5856c80a301441f891588adb2e9c2a845658132025404d902e8abf458c2534551a3da4f922a7c2e718510606335818088b301d422c93f88a9b015c10045298d261a6463244e782ba1e0226ed41f27b206d226cc17f0605126635a9368891b05ec247812087d33254665839319b10bae3408d4c84f309e451e85b9147109e62de85c715d505de0bb85431c7d097e6078bcb16e61a34640425d8a1e2a7a123cac70a1e2ae2106c98b000106d601d80f302a201f20d7c3d91a7e00fc12341ad8dbe50520b9c60f02e64f3494840c18cda16c2042c08519ba17f45e740858bf617e45d9403797a62f3c2fb8d32804f0c1c36086ad0d6a009c01b819b010a06d40d782eb1a522b7454286990562030456381ad041a09740d984b91395097609192eb23aa1e9c3c587cd15ba34a435a819106820fa4579420d95a62a1425c89cb0366083457285f315de09743d587cd1d5e154413c8af284bb06cc8e693a3061a0f14579420d896a11fc25388d311ae452c1d984d8835b2b7433d87690f9a06b45728ad1024612e499a89cb27062ae20d6caeb096a16ec55540c185d6066c0428aeb01822b942de8a3c81830304175830703362a1434c8037004e34a40da81ad03ce4a2a0d6c1b50cf60bac0cd8037060e2a1434c80271a52030437d87d50419030606087cd0f8a0bac0cd802715a606d41838a85035e00dc56e80851a521b0435d86ad0d6a1afc0d68ae504be079c12e848d15de17d455c887b070e) (ReplayFast.packedGroup 6 0x11215fd24909c10a7634087350ff508ee9ed8f1282fb119411d4009808a130c0228465053a0854004817d008a0f3415f82b5059e124c36b8625062d10ae3058256862f147c30985d308d618ec31f8257199e454433a8bb100ef20ec03b42bf808a0a7410b80090d12008423a80e9034e04d214ec009008a00841e685b518f618c429d823a830b1afc9e440878656021a0a2cbb11ed5021e19680e8801301141e6935b010e0854022817d001206143128217079a25f40a2425f804e099a0a2c6130d120b8423583f10c7618fc25882d3090e0c349b99169028a095e0138080828b331c8a8868905c219d45d88bc90ed2193c3e6825f0aaa095c1a181b30246051463c8c7f03ae30aa12bca0f143a288c50a89e1085628320c2c2570089021e02283cd18f60612004c465056a1a841e6897d0d1200841708185042e085412b86130b521d6c186832d22d212c407486610aa2021c0e380091399095e1e690510b5d08ee23a80e8830b1a249b7417d88e201120a2cb0b0b8e2f9a075ce8112a1030612e85c5169a143c5ab408184c215341324045810211fc02286130c5a0d742e9851f2596020402286130c5a0d7434484b905c22242022c081030a1a2433a8021096612e4060835d0dbe1b5c439850126720cbc2f885ff0c12172c2e2804516d6275466983328183394c41c87ad010212cc0608493095a1a241708185038e03ac7b3834081831a2417080c10a3e051442640c18102086c44786c508fe12c434083d10b56094440791f702824e3c04840818182147c04086130c5a174c1ae40818182147c0408689004205f41ae86df10e6140499c86090b9617145b58b57169a24045b1417d818205f4256849282fb0614060851f109a0c344a686830d8a1a4c12b823b02fa085c040802105a612b40ae85af0cca197c2bd82bf0cb60a7442a848d22f90a76181865b00360a7429f817e857f29fc2e3885c853b147c010865b01d211bc9b28bc91a224d2456d42578cd612bc2d7423b81021a2426a417da8e20302075c1850d96171c2e5864b196103064be835d0d26020406080eb0c26189415782b5030a1a0c729916910620c4414e91d510ee0b040be8705164a171c629417d92ce162c0be40eb81821894309897d010203ac2d684b108f6121c11d8e53105e459c41892ed0ba6121433a88190ece0afc41582570be6519c67542bf892a1624a1f85cb146d08ee431886710be0afc6578cc3197a17cc983417d8b9630ca075c0c10c2625f434540c192fa0204344821b09aa030443e85af09560f4404680eb0476082415782b505960d7488a8e5310624754349818502fa06ac0b38123058621a4536886f1c9e29a20bec17d1052412211dd1f703030b340a0417d9ed620a44b385c714fd03ae01086b70d5e19149028025243d03064be835d010225f434484d5118616d42d880c105b20f44447815d030a05f42bf84ab0042394c41888390fbe1eb4574888901d621c41008181103222dc0b4915d03460bd441987ab25a203fc23785f104ca2ec2075c88f010225f434484d5118616d406082d907a205740c2817d061a05942558149043622244388317047603ac07f846f076a01840f381ff04821594437888b14c91596729883123aa21348b4844b05821ddc8b282b304e62ea47788ef3287e42b41ee8f6c847720642da83171112394c41c87ad01820b64186884d22d2112c461868909aa052401080e91842061c19686090c8a0cfc1a08f6b0d6a09cc11d8057015e22dc2b2885c82fb030416c830d111e16c42da83d11186086c4be80d301c609ac141832b1112308430486450d6a0d7434484d502ba15fc0a480211ca620c43c8817d0402060445b826102d2217430b82ef14da08d457a485da092259c7b5483390d221bc4788b0e82fb394c41c87ad109a45a4225801b02fa0cfc1a08e3f2346063c40c8f6b0476015c05788b712ce15962b2872d906629b22b2c3570e5908ee07b8a550aca099402f8ef3116e07a446d91f48103156425f868905c208ec30988930b5a12c49f1808110b9224e309885d112345a418682d690bb4d0c1ae468b85b20c348b4835c847711b41da84bf26861a24170889109e208ec2ac83b5112213c477b888f10ba0b3c345887d8cd616ac258485d876a2244278890b1632217442f887d16a522462e385cb13f6324c650887d17e5223e06082d48e0f1c1c552488b8d0614142918d1091131af4359864490fb143c83b429d853a1714616487b90b2129a29dc53b0a864dea43bcbd70b8a2f72438c4f909f603848ae486f97e21714605486997da1714601486797f2171460b48639a4a171465b485f9952171467f485d943a171450047b9834e03a23d4c7391dca4b322d9c2150b651dde3d4833e8e130c9c07447018f861542244c48910a91bde37b8a9e878b0f14550425d8e020974647468b84a216ba32dc2b5034a0c0a2dcc5fb240d06b60d684b70a01157e08487b88a031a2c55544e3846a3fb21e2c50915390486090820b00690bce1798b0c86671d9c1f042f383ea2bea0d6ca9f035a16e438482f285f3121ca4242f39cba0be455282f30be62aa41988d61078a0ccc247c46f01d10bce262865a835b1c242dc8aa5035a123c2a0897d0eee28b20d6c6df0c4e252c0d682f2891f070c383848f09c61bfc262850113e5138e5f58bef09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x39740548021066a03a423b848d01821b7c156827b0012181c344849319920ddc258819b19a219b40d4419b8182397405486df0d360024010805f03fa066c3f4878f0aae517a249c0c1091f008418bc335015205aa156c0c1091a02a419a83c5167e123c25f82ad062e41da247c009091a181c0608e5d01520cd484e8577078a0f4c2bc866d0cd61a2425881a989aa1b7c0a28e5d015200849d482d905b61b4c0d4878f0c890f16010816a866b0cd431a92c283c70f141d181e2878b15cc2cb859328de0f1222dc67f0c1a116c0cd830a891b008406087ed001111962a08dac8857143c517416d8c1e05b2202c5910aa10f3610c828104c10f1633f80210b261aa435e887a853b0d1c5e041e38ae60ecc14e40c1818211c406084b303c50c5e0de825c857f0afc04441e3801203040f1860708da119c1bb855909620f4c8c28e7283c715cc0f193e10c0e0084236847706ee0f1407483cf26e90a8e33f869d0e5507260d38548830b18a4971414584324e3467040c1828a0f343448009018200843108607030a0b840e44185828a0024060846b00421884303840305464f340c2831705b10a8e00480c1028a100c8f78021062e0a8a201c60707d6166a0c2d1b3271a477c0698185062505161e680090182181c94a8e2500a20084310868908060b840a08144880700240608607252a11ac23a8e03258e181c153830904c90f3626180c0878b181c84e8d170b29030606081bd09a50d7683f80e086274d8413242f18f863d0a151c6ed004208ec84e805f0f860a8c16c423b8c0e19b411d420f8cda083a10dc02104350b3e18c93eb0b350ab615685c10b9627f2156c9d10b7e275a151c607018a4e34a0081fc847715e416c938d23be191210dc0350ff208561d0909c841f48c42ca400f9e4a0084a00800f018d07269d480c505a907061409450837b172c2df8a3882d711bc23080e881d7035407281c881831a2400480c11492389402f85730c0e19fc01093e101d605ac26a93df08fe203c3fd945d271e11e20b5c4b9001203ac2b993e11492389402f86070cfe008466483b706ee50d410d83cf042e014410784b102d607f40b3819b03421dbc3eb8264828b15cc33f802126fa00349b740eb804219fc5248e250ae64f8402f83a10f8603ac21691eb086e05140c0c4e1030249220a2c5730cfe00849be8251001a4bf2075c2d3041e0b62060ca491c4a017c2b986070cfe00849f080eb028a13549ef847f0ff6517419382a30182041407f84e0828b12e471282db0042292402f88370ae64f84303867f076e0ddc1e784b1243607042a482cf11f903ae2b993e11492389402f83ad0742135401087c305b60b4c0af8327091d032e19b853d0db102362878ab480ef17d41fc93708047144436140098012008c51b85c115c1008e3448278802711fc25840098012008c76f84bf0012205c01182db0cea008488a915100ee004c30984530c7e18c449081450fb603a41ae8f25019611bc341830d17624d948f3401380124454376802305b650040098325064e02342da80eb004217c45d8864508c24812075c00900460b6c0098325064e02342d7866b102e008418b835d061a1bb425880210a3e100c07586090c89023637680210836113c32280e90d7e157a009c009280201dc40b911522a2008c16d80210026085c10a823b06ba070423780e9037a4f6c16985af055e0f3c046816702460ab43418bc924d24e1443442ad8d0649a4396423b85b608ea10ac009280201dc88a881708ca11841ae8bb126ca3daa075c0eb0fed070623c88350216032a03bc4b9004701dc0118121896604da011c0091dbe01dc09b812108d60024230860908de030419380770382146c88a81230dda478c0f091f7004608542528a54842b11fc0048327102e0d7434191150a860ebc40f85a702d20abc7299269106229b443b879105e208d452041c1864e1bb4184802303c247da090c077026e048425a921a827b12042898404824301dc09b847f0012051410a8009222a01dc0f092ff027a205c0a2835d0d062ec48a883c5094613fa03bc689024201dc235846d09a903063768021054651ec07440778242002440b911500ee11c423b846706ba07045d884710181070601094010c6203a419381c081833dac12e85cb018107060e08360851b19ac27c42158dda0ab20a2c021062e0514010831708ca05f415187dd042e0a320a2c4650dda00840be82a30c62175203bc1210012205c3448675004213541f283f108ca0c5c1f5831302fa0ebc6639115090a105c04482150a3e45fc1b08bb1028a01da10ad3ff042a0084258935b10fa19842d785510c7e10ac0ff899700c10ebe243854309610c4e10b86311ef905de06880d50a91048634484b5024205dc236934482ef12cc25a80090dda05dc156c2a70612182c37c81e581fe4e520bbc12100c644545d88009102e12d41ae86830d260f12090c4b50012205c3768021079a31dc28d846d08c20ebc1cf842d086e1f0c24681ff03ca1cd401a81210626246c0bb82ad05460c9410b8631051907962bf81e482431f0c09043139c220c4c011448d86121be21e6c4b3096a2ef4004848d222a0f34004448d854e10aa1e2cbc9078a172c2e28a36879b2ec440b835d01d63daa0f2c21503c90c5e193832502f90116340869f090219c2004c009096a) (ReplayFast.packedGroup 6 0xce418147cb8c0e4cb4226891925c6246461d805f0cfe02841ba87ca911f223c11682231f6d223e7e882252255200633881df023a2002445c88b045a0894894488b9f9a088c7d9487b96722cb41888b8290ef0d8418481e281f703ec9b04875997e331430a8cc090e30a244ab945090df01ac04d844124f5217e0d991c285e7017c02c826683e307c4179462f8c5e16da284c85f07ae0f747cb40778a1201da434c679211d219e33d935c90cb009c6ae826890c7067c0d0918690bf441c1ed8f948e774b6497f43bb80360eea048c73b0206024242ed01f02fe467a1d5d133088e44da1cec78504c9057e1d5839d02be1eba42ad3a7271a25da422c60f04cd20ee9d382fa90731f0c01a85511c220a9241bd3cd006a07ec2b248358f861dea0afc81b02be08620f1c1e3018120ce75791c9132520c674e8dee8df319fc29486f9219a0ad42ba88fc905f19e433d8bec905b164c2ca805f0aa10e861d083b10f8520ae33c867b180520a65c185bd1a7107c60f981f1170d18ae3158a4e904f29b40f98a6d03ea2c12106c001041a092c841481b85720b520f0c1e10905205e1c98bfa8c6f0ad49fd44d380ae209a1f4c58707d20e54269462b8a16292a19bc33702d5037634e80dc8c03038c07286388b8319bc2a8453d8066407229ac6770bf607d48b645278c5605aa25dc40d00ea12ec335863688b32dc451a440f8c02099a168c39509350a3615a82d10a4e0c049fd8a130a7a006c0d1817f28c2116429a840f0519134e1c88ca2884b134c21245818a261702205c581081501de34a807686270a9c189453d81fa14f20e0c1c105b1003e16d800e901f4cfc5714809813e028427e42a38d3a0a8a300c0550db10a8ea4c817505461fea0c2c5750c0217b40c293bc900f19942cc47ff81ce476a3fdc3b307460bc23e5c5750f951fde1c38c9e8207040c13447df8c4e4ef21bcc30706f11f765f481288fb7149c02c82d0834b069407440238dd6008a172c2e516611f5e62283f9189d1f366378c8907f231f205ac05701691ece9a38ce28873182c06982a1018210e413247ab821611e23bec48723f1175e36285d68eef19dc4a0476f8d321a54630475b841a41c2395c02d11c24fa21fbc72b07ed1cd60d98a4e8e5719ac9f347058c4a15ec7894701953206cc56e46f98d261a5c68f46e38a1e3dba0f4c1e9029a23a2370c47721bd1a2e3458fe307b64552345c3dd07ae3f92212c9f5084a27ea2d0cf910d1643f22cfc5a10b3e44ea36cd49504c11b163628cfd071e0e4c66e46c587220e4c66640238d3e008a345c3d921fd1a261fb85508817102c6b64683881e36c233ac6971011197e95991151d95196e4fb8a010a4627e232ac18b0a5d12268208489006918ce34e857b1e850eee01883ba882f105c90086328837486c20d464b8c0e15e42cc45a38c9616842d191528c9744cc2cf91388c6b18d47db859f1f7910be2ff842f0bcd18ee02e83ba885f10bc9e846358b4224da01cc03b007200020ddc0f3037518c69d382d485e31fe417845c1890217041ba84fe8c53195424d400b90ea0eb4a0481fb0015187e07084871ef1185e04e82668bab01347d845d38c1648522e5d22b10c91706240939f103d16fe8c980e08b6b40f430f89ec8b63182c15482608b534e4452f45458a8a3cca2d3c32d0cb50d7e403835e8b2f03b44224565842a1eca25dc3070975157e084892c81971b8406542158aee0852241c483124d055e0ab877c807b00f49d645578d2a25fa1bcc3790bd1155633a94628aa7019478b453d813a1ffa29dc38f10590a06140881a8a7303dc47645278c0a525a051c0a319ad140634c928a85ff143c48442bb85fe0aea272ca93138a06cc56b44e19efe299a26cc6eb1f0d134e1c983911405081604491a7040a12c212ac6b10d6a098205ac255016912be561850b15b102360468ac2892b0ea464f448d82f2116c27e866f05f9116e0bc84fe86270c24305831306b510ae828909c878b28bc2fa8a3a85d72b042878ab2855b10ac518419b8336154c5aa423ba91209a20f1c0fb04c906f691c939483531844175404588fe144c27c84ff008a150c441419b8a1628d2083c5f7020d0306189826080db0cbc26c40098012030434d819b08fe19fc34480210c0e4f7c0de81df00da19fc1d985910e0101b6004909d0cda19fc060869b0d12066c0de847f03be06a403641bd8d3606a423f867f19a219b42bc806d897201b20d4c47f0cfe00842b988ef26fa078a0cdc495095e030411d832f06521234010864d0dbe002459f82ad0d3619fc34481a9070e09ec2c8805f14da2f7c0cd867111fa0d642a8847b08b64f3460391e50bee06f45c3419b8cde0adc0cd84b083530cd472e80a90c0e164c335866d0aee15e41e983c5096214e40d444af8182123400486890c0e1b7c66885790cda19ac64f827b096214e424781a88477030424686df0db212bc11d819b056e076c16c423b81821b7c00486070476164a257c0c1091a1b7c0048cd10cda15e4272406d8d36149c036938d0dc512ae14482d8855b0ab424ac0c109270084054833502f90ab624680c10d36002433f86890042181c36f82ad08fe12e49ef849507661f0c7a1857909251256004848d0c0e0ab425c847f01821b7c34d867f0d12327c84e81df0cda124e0a2806d8d3601b429342ad8182)) (q (ReplayFast.packedGroup 6 0xeac86b90ab022205c2053c0ab1f6203b401f907d023244c402480a1025204242b380a7250a031c20e819f0986030c05d40a7807e41f408c91310092221c256841d226e062c053417187121cfc3e08d3e823305c408c902683171c749318189807e41f409481ae82e304245c4411987d60dd401f907d025205c408c84ad226e42ac0cc88bf0e6e466c38d8713124a3ec402987230eb243c425c8b9b264105c6226842d01ee1e84878411982320f5422a8ecb02123a84752842d256615b42bd880108f2389425983b482df025401f907d025204240878199109e22fc13587370bca1c6c99090f0823304641ea842d1d960dd422a91a30af615a440f8e3f076a1af475a411987aa04248ba842d09ea258489640bb807e41f486b8fb10076019408880970252042489883fb22664a141b487ef124a1c3438780bb0dde1c6c08c816f0466448a08cc195032644dc89784570f3a04620a6d0ab002b062c01f907d021e019c0778041013604a40848e9f1d4604fc4f8873724c6466c2a5871b0e621d4c990812d0256107420f84912262014c1f683b7225a0d9c89b822f00290486174871d24c600fc83e813f215503de226810901ee3ec41f8941908f244dc118827081ef053489980f302e21c3438992370eaa04a408481892262011c89c863f0b520a14893882101ee04820c4c44d025204241ba83eb04c611e489b854b0e0505c6079803f20fa00ec899812907b601fa0a6d133007e41f409490d7022206240e28fb1007603cc0a687530ea24aac91e807f02e20a64942414da26607147d880f3007e41f401d90d70312113409481090372152c23c83d5029a01fa0e2d0d7089a04241f8941908f244dc0e28dbb204d0ba601f907d083a10c49909026850b04a4142828b224e03dc897429989ae45d207bc0f70de908c62a582310ace43c2118c03f20fa04a40c780ef03721d4c93188bf2155071601f907d00820254223806b0a9604a40ca856721e203bc4258c5f17321d4491e83710462448a0d7d4232155061e26f92e08243068c897403f807e12fc0904119a246165c89340c7924a03b46ba403f835e042401f8431079100fe01f831b1f6100fe81380c70232435c01f83d5025224940a6c70d1cee0532063c073018e061c49988a2830f061c898803f018e24cc1ea902722161634004879e835f44d40c39131007e0f54094831b07ca3ec4899844102ae07140d7427181f2409a12ccfb10252020c49281c483c3522481341c5a04e3f2c43c88a2807f00fc06390ae833f042420e841f243635544109134807f061c89880c7025213543f2815b21e23ec485580f3007e067c03f870d1cee24d20cfc0c709aa056c7d8862b030f206c06388e6829b1d1485540c78252042406384a5029a12d46108479225a44dc48d831b250a12e472e865a829b031c084844d096a11e2067c24b0fb9031e20e849102520424752831b094a3ec4898803f097205340639133250a033c3bf8717124a01fc81380f504b2449a063c4a50a360f9430481c5038e0a640ce819f018e207c0f08f031b02445452a414da2620c6c7d8814d21e1055e1b68441209624920a6c3dd01e600fc094807f0e1a1c3c73b876b072e00443f590aa82530ba4813836b1f6203b40328095025243c40a481090ace071414c8187033e44bc0a683d507ca0fac89983ab22620da41e1927724f609fc13891390c7e449a0a6c36b1f6204a487881090292159c0e290ab029a41f40e382e9204e3a84752921b083a18240ab8353224e11143f182452245111609490f1021205242b381c51d42071c752836b1f6242ac0a6907d02ae486c3048353224e04dc25291310e3a4aac6e6436b82923652174c12921e20524084908d05d23ec40329489226204a487881491d4a061c0ce81a1033e435c89b912f2156025c0a6907d04b20f7c893841d086203d4138913506d6110c72f84448c1b1d040a94129829204240948fb12156052c41e907c825306ac039876c8213042c07f8105224e409c7d881090c1a08b4094462b87ba44c2314cfb107b644ca306c10b224e03fc81381051f621c3c38d85972245171e256913682130414084876c8b53062c855450b83de34aa257c33501d1066e40c869f26ca140c0cd92930b510776306867d0d3e4a542b983a12101066e0ee84af03364d9423585c30ded077628581dd0dd216a600494a48a17142c013862a8a17066c31486cd0b8e16a4a52850b0b92130455145a984820cec2d4830a8c53090419d830b056a1aec40c857311f916a615a86bb103223f42b986cd0b8e2b1c26085c90ded156e2d48a9e884705343ee43a78cca183c2c983a7086e1ab421185dd04c9108e216818183020222210c6550ab5058e0b181c6846f19e411b427584ea4b0436142c5858a20143c5858f0f8a18a214bc67f0b321aa4338426389ea50c2117c71f0842108c221809b01de098c36381b703d608bc14b916c8f7311443dc475b8cee20aa106c69b04a107a60f4820d0eb5007600e944e86f3515c1bc94551a922e321bccb7928aa2f3a034c60f0aea05d41bc80690fb52276285812707c20b0e8ea92ed0585125e2fb927285870b0c32c84968bbf17dc11a85df25d50dbe14a836e91330c3431b436f83de24bc1b793988d131a743444897998a31ac1888c36912707ec0fc8034838319b40e048918616) (q (ReplayFast.packedGroup 6 0x4a62719271277d01d603a80688243085441b411980b22442005c51b0015032e18482a70379011e29b897d0196494c02384630a22208a088c2e10c6104262da8a5c81f319745fb40f7810e16fa048c5190fe1014e2408376804711b433f860700a6008c0488d99004e119c1904053897a014a079c55b0e41014e004809108da03cc303846d01224cb400484bf00a603dc259813700e23d8a07bc60708da02449968009097e159c07b84b3026e01c483540f7812211b425f80090c0e4cb44e58151029e12cc09b905281e72bbc56983f9157103869db859480a711c423686070cfe03840d88595193e1994336805309920d62070c4710dc21d6464f40d98012235a05fc0b523de360205ec7d718c102d66c0918506fe166203bcbff183a01dc60440ad81b2036c31c409188da0242055c5fd0df502462ba86070b2611c42ba81850a6612cc2438090810f021c35a82b5203e145437586df01e223740b540878156145404381ff0bb60be404380ab0a2a182405a80ad00be07f40ff867f090e1a7c0ef40b58a2a1a7c04380ab0c1207fc760867f2572176c8f780a110860e040ff83391122342c06180be815b134c21e4087810e176c04380ad010e1824668859b0cd6133470340ad82f6027c2b24087817a02b407084091086101c05a8a2508de021a05fc7430c8902b605a8515017e11bc0718179015a1ee427e40b58c12145405a40bf8a2a05ac05f88dd24060bdc17a81be818f0de473c40bf8d3e14543049203017e198c17b86c2817f1824237846102d6021c16c8213028902f63048515081a0fdc3a685eb02f2149a05ac01924561caa056c17926fe116a055c6090a2a0c1c34f80ab0d863b040128663060e174c304826527f602b423080868157145418386eb0dbe1abc05e80ab015a123405a80bf11ba1fd205fc5151b6202f605a83070c12145434f84f5017e02f436140bf860e198c8cf40bd880e02d405080bd0a861e3a05ec0bd081202d427a80a1060e182412a91af1126020205ec0b509ea0c1c95b40b58a2a202425d861e8157145418386090d3e4a62048c51109f2181c84e842d1d6901d62ba807503f207eca4d8411006901de03b8a6c81070cd436f8337237901fe3358591094d00ae0158019014201d4101404986320242023c537069e0a2c49c403b8076008431082d48077008433f80470ae6100c0ed803b02824df43d78a48808f100c8d980d903b6057c84e840317564f6a01fc4eb0eba00fc11682291f5500fe7ea822b223d00ee01d83ef193d00ee26188e2802b01fc7d8801522620f740239137007e41f403f8fb1007606248cd871304b1011e2568048802b01fc7d88049002a43c40239135007e41f4084844f2156521c81380ed095a221c89b841d088606640c4816f0e6e435c91e818680ff005405590f0809301fc02490ab008e44d48998083284202d439b928f119e135c05e913709be435c00a90f1033a0f540bf801b1e1102f68998047226a0db422090ab0092020c1e580b50e6e4a3c20085d1119e135c2ce801521e2068405f9123017a030c89780c721ae05fc0cb801b00620c1415d40c7807e41f409482e70e91030e22f86d3274902fe8998047226a0db42208049016a1cdc9479283080102f600a8d5121e102d6855803f20fa04a40a14083807e41f409487bd2336050a03fd0ab2266011c89a803f20fa04a47d8803b0c52020ca104049807e41f48558047226a44cc2208129083a01fc898841f204e03e47d89285009234fc041c7bd0f82466c38b83e3117d01fe899801521e25224813807f0e463ec203fc047226a04a41ed8156802b020c0c78047226a00fc83e8129016a44c40248015017a0f541f883e51f6244cc079807f255621ba05ec0b52262020c0239135007e41f405e9027083e062c99040bd802a011c89a80830886063c04d81892156466c03386c701e6175200ad0ab008e44d405a9131007e41f4041813f017a3ec400a9027009a00fc83e810f008e44d4221812907aa0f9c0b89132817b466c38980bf016a44c40949330816b020c0c781ab007e41f409480b507aa42ac087813f0e6e498c8cd87310ea61c4c05e80bf0db606dc2a591eb1f62059c01d81b5025a0a4c248912709aa190c34740bd810642ac01f907d021e02d41ea8047226a110c0c7809b0252213c6ce80f3224e17747d840b5807e41f409490ab016a26947d840bb847a1c3205ac047226a05340f040a7901614e43bc4083810644dc2569133014e0f5c89840a7a26e11440538559021211e40418047226a12b48998437204e05341ed8fb0810744dc2569133008e44d401f808320f9029e2569133008e44d401f907d07aa020ea1080a72155011e02380830b8d011e02390f1024203da041c04721e2063c0419027007e41f422680ef025204241f2818921561cdc4f8871b0a960ba423c40838862020a053d19d027d020e02390f1023244c401f907d0252042407b83e50ad23b2c6108063149212fc21292be808f00fc83e8119226201240948109014e409c2268431110e1e8489983d507e201ac7d880bb01c609ac05a91391efa168c0238449118e370c05e8082816b10c422680a104224d5420a40839f6204a493b87c124f61c5c07a8083224e02d445140bb889a029c81384310f420f544439133023244c401f907d025204240a387d9226e) (ReplayFast.packedGroup 6 0x12e25b835e8067182c019403586fa47641048584806700cc02a825e8067009c30b804b0066019c251847f00561a047a1800300ba47642c28207006a009ca008d5d0035019e01582d900963d0ca0180270d02128c1a686c2806700ac0258f43004e1a04019857d09461b0c03394030056009c0664067804e012c0158f430afa00cc1e6404b804e022c25284b30006176437e852f0096019c07d836725b647742348825022e1cdc37981d30d2103ee34f869b08fe03ec07e9193011211440e440fd82821a7c23f84b10732469c04492b1059a492436740fb8a5e050434f859d01f612c48d38089059a4b24324924908d20744367826f120903ee34f8665095a464c04482cd132216da066c3cd069a0b6202ec4b900ba033425b835b05c10176015805d1e86164425a80cd0aee11fc68584b705c203ec03180fd24ba224a07ecedf023e0a9207dc0cd096e0b8402e802709461bb43f440cd8056017423f8d0b0d021dea059c0cd01b611e2047c13300b6050a02ec6651fd612d425c93cf011e12cc25c84b50cca3fac25b802b000602cc04482cd074e1a6c4e7870b00ba14bc15f86492492026c96483df0d9e11a4210929704de045c92a92b1087e4e92059c3a70d3e183c001890c811f12cc25c84b50cca3fac1d3869f096e00ac001859d139e023c1c18a48811f0504044870b059a023c29786490d9e09bc02e92c908d224140ea869080bb050404482cd0c921c2c04786cf04de14bc04d869f0a5a043c170834b08424a5c92a92b108864dec388402b8cda0174a21802a808b31bc6448c8d0f9a1f1a015c4b7096a00ac02e82b9008900ae004847f01fa0adc10087e109720c6471b805d096600ac55580b301f60b241b082e081fb0174013847f01fa129c305840e81fb12e402e84b300122aac01580270d7a099c30b92ef016603f407d831305c103ee07d8f25046503ee2d08d55083502ce35e80fa808b011425c81332679017602e82b70572040c04e80350cd21fec29e839f004e16c40594119990a348c66e88c519d9040e013805d056e244410082b90cd200843fd405d804e017c08c402b805612e4259866d1fd6182c0e382a701f50116013847f0c2202bc105805b04cd00ae259802b0cd2009c02281a9056e017430582010db103ee15b825680bb19b4307805d057219a43fd8599004e01140d480fb054e099202ec8c90cd2009c02286810a2e0efa022c669004e1ac414f86ed005712e40e34003897208f415c8003026612dc001805b0012017402a81310966013c47d82e1038e08cc87390fd2036188c7c84003847a0ae415b82b50cda181434e86810056040c289804500c6214c00188648207040c302823d0cda11fc015820b0ad2179c22e801f096a44541e94103847a00ac336847f0416007c2598605020612d40f2892b0825079633685e708a6486c3138915229d040e11e82b50056006415c82b70cda18140138513008a0ebc031868310a6000c3c78268805708f415b82b9004e181401581e50cda1f442f386050c7e08ea045d2ef0206022a0f2c23d056e0ae401386050056185c01a84b509060a8c259847f094e12e435984b700122aac4e7826311f60a9c0f24263838e0b84119835f079e1682015c23d0cda098ca4c802a84c708f433682b7057200d4205826304e212b41c287cb056e0802138c23d056e0ae434e87fb0401098e11e82b7057200d4336860508fe12c41bd85ec847b12dc25a869d1e8618cc2ba835e83d3138452e401b896a12dc00d823d0972273c25981c71ab61a0408882e103d2002411990fd0b42439c2c68aa4847b009c01794470c22020209ac07120c500c60ad8031003600a4017867f0b2220e2088c2b9005e044409a42338e02272a0adc15b0f0107a624582b910360504104415b89ce0ae401480310916006c26185a502b619fc0a08d0b106906c633f83a1080903ce0d88a6680db03cc516403f846650142478493004208f436f8607035e042c07f826304e2002408287ed01521a6c33f86450c263344335866d007e07a403686e9147907a625b84b9160e26c425281e884e31a6c02f91ef1c161fec1db42638d36009ca2f87e880db1b7c34d91b10a3a3b04036830a847b00843f68335047a096610c91b30c9508f611e82d9004208cc3ef87ed04b2030c2154259804206bc085860704ab1b7c322423d8cda4272119c0210fda397436f849304f60f4c2bb909c84631a94568878d05620b1c59681ef172d08be90e8364843f37746ef86c28427076c2a640b1816202cc01383488423143c0f985f9072a0b12101c61327f107e60938f8c83c3218c94e41d98fe6392a080c863020106fe0df89b2838b071410f822921dd0716872822321c506fe39a8a44837b1a943bb878d292106de093823683631ce453e4007831e112c00341af9cba02a425741aba38e200a0d0c29b0a020a3c0f38260833f28c40938a26833b22641a04197838e1b2c2844075a93201d207bc0f706b9065628782d08327046c499418b8afe16ca0c4c50727ad002e435800a830f172c0cd411f832e047a0c2c6a10ae619fc30793cd01c20ad424441798d664ee4444417180360a9c1848361183e099200bc571002d05be0ec8abe82bf2454312857b0d3a19f446186e50b5e11ac34782cb10fd055e3e58914829b17d491a41478bf208da0a1c05d193d)))) (q (q (ReplayFast.packedGroup 6 0x1d6376860f0cfe0c2434f80750046032a00cc6ed06121a7c33f80750031040e1d3849881fb160c18740fb8c1e15d4a4d8c4902da3ad206ac5030336455c12340d18af62454312869d0cfa3b4446185af05960f9443f40cd8cf60cca064cad10cb21d8205dc0090b862baa05bcbcd0c8902ae068921f2729029e2d58d808017002c05340a580161f3a04dc00b102502667f78218812f0e540f985f90422195c32c858f227a065204ac4871a15022e2b18391102d011e02386d10115024e18a897c811716ec567404780122a842608ad28083049c1614011802209241258ebc802339c41228e74800f3cb43408858800b05440778041031e18f40da870f0e261c6c3988755264251940dc850d000a004400384430a76025c124808a800f011c003818f0c7a01041fa833b04821efc1358291012a024a045c005036a1c3c38d9465031e03bc389875503724c84286863d00820fd400887310e1a1e6403280c90a4a110c290853b09ba04bc9bc8099063a022a008c005031e03bc0da87130eaa06e4387871b26421434a3287150eea1cc40208011025604bc08a86e30b9a026c5e485ce81371a142e74011831e03bc0da87130eaa06e40238005000e1c3c38d93210a1a5194398876b0e1a1e6431e804107ea0cec95580650cf61d943da80990116025404d8011049209dc40e85010a4a0c72008c67b0a6a45b40f580108137143412092af021a09ac049cbcd217500460498011024a0e6a049c00b012604b204cc00b0cf61d943da80ab055603bc020824b0522025c160810d024a0acc2138093871a1bba023c00b000a063c07781b50e261d540dc870f0e364c8428694650e621c3431e804107ea0194049824b0522043404b804710d214ec3c687b5084e0e3404c812b0aa60acc1604099824a28b426189b4812f04b409781130cf649e405540938082063c1fa81b50e1e1cc438d932128ca03bc389875503721434002808b0c7e024a04ac0bb0369024e0c780ef036a1c3c38d9321083a1c3473b92ab0126111c221813f217242dc1f2865e812739dc032881d284642ca002c007031e06d43868799008218f40498da1000a18fc34c86931d7e09dc18e40058d2a1a643b182411dde3b5c12482771d2608fc00281d51d71024e0da870d1cee18f40498245027e37ea049c18f01de06d431e804107ea0cfc3d38771000e1c3c38d94650e1a07349208e770676024c34b86930e96093c52180c90a61024ea1180931c02090466d40939d3618fc75c40078016063c07781b50e261d540dc870f0e364c8428694650e621c340e6804107ea4aac032844b000e1efc13f808b0d261a5c298408b867e1eb414d8047025d01e638c872f014a4c84a3286a50f1a01e408a811310061ff40974079825a06ac09540758a2a0ff2033c1b3157d016622881a480ab0e1c0c4404b85c204dc0e382330269011e33c8c54801700240054035804600fa019c2cb21e9002e00588d5012a02644428047115e223401a888103de09343b982ab058e049c0194035806a226c0058885052a2202023c4b711a9002e46a84b7111a235400588b5115e0154019c4c510c1002e446800b00b2235446c88950dba0c1c01980b728d500ce01a889b00b2236402388bb11aa1b74457889d012d002e446804b001622bc09380968017016403c88d9111a012c09188f50f260aac3c880471176235436e84cf10c20f84019800b11824c7c4404059806a226c0338059012612ec03a88c111aa087446385bb09822282033c08b112a019c3c887a70622473404bc861098a2352045c8d5097a22ea02cc059012e026c04c8895119a019c30587950f6e3aac2f188c1118e4d3c0f38e2d1119019e01a809701322254177889a80b3019c46683070116235402c8e8f0a2222ea045c08b0bea229a045c48711aa026c04c808b0bc215ac191408b8066026c04a88150f7610a44534079806a226a033c30711aa016428a929280bb069c3fa40599c22477202ac1271c3d012e74588f4806b1ba446a40338a1a229a015c68109a9006e19287088033182c1538876802712d4001c05d009612e400d805d096e00ac013847f0d0200cc7a181df0006004c3f086bd00320a9c040401985c2500a009c47f0d0200cc02e8c230035000e23f800300ba006c019802b0d023d0c02a86bd040e00d410b81df0402006443994010a2e12e425b82e10a2600ac00981770f720b4a02ac0330d02006c23f81df00ba1f8410040338972006c02e800308fe1994355803300b218bc02a8dfd094d016600d84b908fe1aac02e8319028201646fe82cd28ba129a02cc03300561a7c33285b709664dec00940558d3e199406a90df028218bc1668204806701e4355869f0d3612e400d800308fe0f041e783d1234e47dc01984b3094e072496491dd0632493c297872702821c4423482cd0886045c15f864924922d9c9808dbf0d9d00ce23f801b0d561f8402e83b923ee000c34f91a709720c640a082cd086e0afa00dc4b9096a0d6c305805d096e00cc8bc84b30006006c99e8063038e00243d98ab70466046417090fd0b1a439a00dc4a1004e185c02a802b00ba12dc23f868100ce09a4977805901161a9c00d87b081174e1c3614067804e0174340825f25de10cc03386c302824924166808880cf015402e8059005611fc34086a71e0e10dc1dc405580ba) (q (ReplayFast.packedGroup 6 0x1240288c6701a2131465689bb0be601da024c049007e3b4426282dd1376049c2a388328093014c02b8aa5008a20bc0cd8bef00d6070c03f8523007e1d9c024407f807e17cc2fc8a6d02be2faa035c03f0dd22f8a024c7f3101a13144dd4045807e01fc16e82df008a001c55281ff03e201aa022c053007e01fc16f89bb145a0b7434f819b008a19f40e180070dca034455280270d8601240b181370ab6151c28a8f53076a1c1c115906710ce022a029c03f00fe0b7c4dd8a2d05ba066c0298cb317ea328c6348127036601043a087a71a06054a03fced1007d01de0d986770e6501b633b85fb09d101ae4dd81c7026e156c2a3905a80af001c01f4053807e001c55285bd1459011652f86bf0d7a1aa401f804500a61af4354803f0d7e4a4c54e405380ae014c0f8858703fe19ec2f881c30df60aac1608657055e1ddc036864100d501b61ca805300a228b401f84b717420a54546406b8bfe107401f806b223a107c4cb902080d71aa433e873a80af107401f84b704b9014e35f803f0d521af474740518dd200fa022c969154900fe0048aaa807b00ec2c384c1035a172451d403b80122bba018c19f1361007e30c80f28037483ca0288830a8a1df2003c00700621b9430380350dd213142608239059e006c00f80e3016e00fc300401f8036001c37484c1047200c4303820f006a008c33f801f010e145407881dd11fa15e4022401b8dd21b9426080310c0e083c01a8023015600f400f93b50d3e014c685801a803f001c011917c8037001c11c86e50046181c23c87ab272d001e374800700624ed430384c1003e4f14768820f00360b641418bcc803719fc14080c5059a21f48fb882c800f130426280070a061b0435580310c0e083c3728d95006a19142298613004619fc3748ed1007a10d428a851b007e164c48c81c7026e121405f866b0ad610ec438806d0a12065c42081e9037e1c8424b85f7007616d2003c6070062131400f820f0dca365401a864508a6184c011867f1da21ba401e841d08de00fc00d80bf00a2166c2c989191c1619ac2b58665274a180431c80070ff221c40e5826b00fe015c21e80f7234605a403b888b111e13bc39080fd00d603bc990818d0e3202942238fd280ef066c4d88a2d0d1614243af82e500ee06cc5338a7d020e2dba03bcb0b16362cdc09385de80a3114c2168c49274a12ac31c403f8062181c107867f252a38942b98907085a0ec40fe818104a2062a01ec0310c0e00f494a8e25096e45aa01ec0350c0e1b94322845300461f2c6aa8c490c71007e00f91ef27be08549ee4031806215d42b985770cd613046c0803e806312dc3078595288603849e680310436183ca2180e1279a19fc2608377177e00f401fc029096100f6344823926b500ee33d802314fa1ccc498825a80330024065808f002629bc542808f0ede008c0cd80190c1e00ec01f8af280772a64016c311004e0682014d3cd0c1e00ec01480d701c603940d3854321d2022433f882d05b215cc10c4029806a00ec01180290ae64f842a4869f012900a6009860f004e00a42cd82f304ce100c21b93dc805300d4013803b011e4f3400c860f03f600f4014802d013a02641ce82d8807b00d400c808f0076183c9e6803d008b1b940a282d90f0a030c322403d83f6079c01a80270076023c9e680190046183c33f803d274e01440a2821905021a9c06980e704ca15440608549291210c4235866b0aee029c70381690012011444b80bb10f5011634580f8807b008c00c803503ce009c01d808f0c1e0b6418687ff271e1e14061839d03920304444843108d6480c0b4800901f202ec51e403b804e00d4307866d01c2510c3378019004600f404f802d0142035c06d85490026381c1db84c103ee00ea01ec60f0cda16540f380e12886147c04780190046043c26280ad0c42004c3e183a105963fa45df90e125fa0434060828f054201143c78639075e00f2022cfe90a3e14fc22f803d80122bac022803d227e01dc3d480bc815b043c307866d01c2510c2ca8669011e006401182b902421fec09d80eb05ae069c3c280ac81d701440b380eb108e078a087c10f0032008c009804b8012012a087c60f0cda0384a21866900461b944b484c10d1e1f0c1d082cb286a05e4154912c811f0ad4087830705fa044c0118019279a00d44a386a10c1e061441d84510abe15243c7843b010e121c444932d09fe3aec0bd82e102e6023c1678fcb068626c2089c10f022a044c1838947060e4f340c288dd0431045600c8d508227044c0b29392822713140878035022612b426184b925fa04540ae82b505b2030c08b827d001202ec43a41178cfe4f3430782b50d42229441685770656043c01a802311260af40bb87b8822b0c1c451816703f6064c7bd919e822700d4262810f0a3e0c1c76e830d147a213451f410f8d424f3400c860f0cfe229415a882d0aee15cc0878893207e044c2618d80822704442608d80821f4f3433f860f056a1a84452882d0ae615dc33584b108063602086c2a929120992081c6df0c8e1912065cab90bea2bba056d38f018101d63438203219d006ea4c80ac80330064376830924ba183c33f940108a6032c0b9847508d6006c03a40cb8c1e0c2415382650dda008c33f8103019501d60b8827480331bb4184925d0c1e19fc34f86c3003210e403a832702f9) (ReplayFast.packedGroup 6 0x35209dc009139504d6004823082630024119412f80122baa096c00906f104ae00493aa824b0024414412180121be208fc0090f6500de00480368233002429441178012091a042c009010901c60048070822b002486641138012291a087c0091a5104360048cf2820f00244c04105801224a2081c00912b103fe0048bb281f300245ff40f7801228f207ac009157103ce0048adc81e3002452b40ef80123012076c009170503ae0048bb881d3002448b40e78012339a072c0091a0903860048c4481bf00245cb40dd8012250a06dc0091839035e0048a9881a3002454240cf80122cb2065c00915e5031e0048b068187002453740bf80122c5a05ec00916b902ee0048ac6815f16ec01f40ad801200d401b40ab8c26020a053c6a1056a014a052c6271ac2040a050c5ff0c4e040a04ac02f0129027628f80998eae0012040c66b0101025615c93a881230e3c01f40638b02018a045c67b107d006e05788448003000400d408980020832040c001038101fe000873a80fb000441640798002037203bc00109b101ce000829c801b0004006406b80025142032c00126f9017e0008f8680bb000495c40598002158202bc00103bd014e000867080a319dc2dc4049800219ac2e040458a2a0012021c3a307661f0a015c2950cf63bb48af40258bf6465a002c009000a2b4a008c393007d001625e8a65004a010c0128007159a28cc0f98acb005601144e081b3000a2b5434980110322219c1638a7b0bf647540248a4c802301144e080251466001c5668011099601362e4803e80931e9c0ce4047898200fa002c005004901162628024808712dc0cd402b80562a3a01cc001012100ae374802580122b4a008c12715790016023800715990006021800507e20002002c001000a059400480050002009433f86bb0cfa1a0435b831925de09a4038804500021a040ac8136800b00041f8803f00021ae433f86bb0d5e1a0435b80051df20f5c77a831b0e461bc410f8e511c0a1074a0d8052800b001433e802b00021ae435d86af0d6e117418d8161020a087c7288e0508f204fc20e87370e364c840268daa800b19fc33e868108e211b401f83b51dea002436240018072001400080250d721abc35b864508a211c423a80108073198c01c82d88087009435786b70c8900e601286b70d5e191435c800108a20014238847500220a24012867f0cc61aec357867d0d6e017c17d8261004200243a3805906f208bc7208e231cea39c473f833d0a9d0046369828b00b90016008803f009219fc3408005008600e461880251ad608a46af40438cfe1a0421b83b480731a0433f83b5083a00146188d47004a35ac6af804304da359a002c005002312b40004005800a00fc33f8681076a0142002c03f00a2107400080250cfe19f434080051dc6156421b84d51b6a052400887dd0482092c26d8e8480230094771822700ae3a12002c3db007d0006040808b0112009435c867f0cc61aec33e86810cc201dc00283b5077610b423684f9265621740c180011c9a3b9c6ed8dff172238aa000c08b0d0219fc00280890cc219f41da846d09620dcc713843700ee4cac008806b007213540a48073083a0204032818f045a01f43ee870d1b1e14ac00040659b2e08b43ee400b87ba00fa002c08b007e01ac044808107ba01dc012867f0cfa1a047708e59000a107423684d5029205747068de3027e1cdc8cd871b0e264c840e783631b663a0c1098ea8800b01dc72c80251dc203d46a2803f0cfa1a0433986610016066c25884d5184205240ae8e0d01fe378c6d98039027e001473b80788017025400584430cbe3c52005c0771cb20254706814f08ce11dc0128ee1007e019435c867f0cfa198403f8f1d004208b40058f05051603a40d184fb1c6a0fec78a84df09ba378c0ae89cb0b8a284203fce0d029e152c0c780251dc203d4032867d04e602943a7807f06764e8204ac051007d0206045808900d638640128eeb007e19fc34083db07ba08b47918f1900ee237c1b983b51cca36f4713841d029e0202045c3e510b5022642d83e5007e01ac1ee885b07ca01ac01286b90cfe1aec35786810d6e381476d8ef511be0dcc1da8e271b5618ec20e8e79043e089c12584228103033c746406b9b0619fc33e868110b60f94035846d076a35dc00485d680d70f946a7867d0d0213546b7814907ca06640ae8d4b117e1cf490580250d5e1adc32280810b3a16b46b1806b250e359a040c67f0cfa0d7a03fc18f0375017e012867f0d761adc0ed805e802300940088da71b36090c6d140778cfa1a042b3919080e7009407a80ed1b4d01ae0128225044635aa02fc08103fd015e02f80250cfe1aec34086b703fe14f41de843704c9014e77a84371b550146039804980923bec6bd404987ae0f6c6bb402580a2012416d83550cfe19f400489cb004a07fc1bc8e411be2053c0a58d5f1726373a028c009004a19fc33e81ff018d012633180490506037a024c025179901161bc8dce807f011425e803e808b011425b803e808b011455f803f14ce014c02b8aa50336070c26289bb01a2049c27b8cb4808b014c02b8aa5035a00fc0e1804517f232a406884c5198626ec2f986fe808b014c02b8045033600fc0248c9d0a461ba45528a8d105e00fc0e180d1098a32944dd85f323a501260298057154a01140cd803f0386))) (q (ReplayFast.packedGroup 6 0x7d404186970a060074051403d896e00f2055c7250f0500f6055801308fe00f407840ab896a030c00982b522f203c40008035001211fc2fd81f506be1f4c31980aa807b00d40618001023200f200ec4b5003902ae08a86fa815317ec09f40a581de03ac0f780bc814719dc0de40a1810e35b203fc57500fe029a002c045010e001201fc3d9007d01ee03d803e8127170c01f408f89ae1062045c4d723f9022626b8182800b13f40024087881a0012041c51300090206288800480ff121c00240538d3e001200dc1fb00350126333804880a3199404040478cf604d200cc019023d00f69508008806b00f42598034807b045c2368035806a043c086819b0bb600ec2408e990246008435180870fce034409e812f07e64db440882ab25d6030a01ac009033603dc25a804c80430004065401f898a365200ec391007d005e39c80d0801f17ec07840018dbe014c00080050c9a005c003868f05be0074536800f007a007a007c6df001e023c0298001000a193400b80070dd21a3c16f801d002612dc5368051003f02b467d401d8dbe005c34782df0dd2001c0238335011e003c00f801d2366058c27280fd146d007636f80170d1e0b7c374800f038e007c01086df002e1a3c16f86e9000e011c19a808f001e1a6c2728a37038a01ac42a82cb0cd600740448603257e132c24f80258a1200fa010c6df002e1a3c16f86e9000e011c0078101004213940e28a3680430cd4047869b00d61b7c00b868f059a12a480c401f8be6007c012800f14ce014c00b86e914fa1b7c34782df008e182c0f0858300020cd404780210bde079c8d98501061e1162012c6df0be619dc00b868f05be1ba400080050d2e023c00785050e660086a2085bd0d95007e2b785f30cee014c36f80170d1e0b7c37480070002001434b808f001e07fc0108035003e024c11a8a67136a141442f80250aae02ac5f2401f8d2e007c2828b010b7a2f1a00fc6770d4a1e3400f807f10be2be42de8b9c80ff26c42de89dc806b014c00b800703fe17cc36f868f05be1ba400080050d2e003c53e89b70a0a00d45c780cd170900d6029808f00420c5c0008005001e29f42828025163e16f462040258002001434b86770be620fc3d187690f7615bc023864d083a0fe40a68417014610a200bc64d0002001434b8053011e003c36f812f007600d400491790be6028403f808314fa037c2828025011616ec32c87a3007e11ac060801720de45ca041c6df0c9a00ec01a8009014201fc049808f025e16f4063407f800200140078a670a0a0284029864d02561b7c01a807f007600242f99179011e04bc2b885571f0a184c1fc80830181028602380a1015200d4004808f025e0cd40be80ae8143009c9304047806a1934000800500a6023c00786df014202dc05286e90d1e0b7c0238051158202b406d8127019e075c53e40db936e26c44ed836f13dd033e8cc889d05623092056cc570f362862028c19b0d2e02b44138051160a26c45b78b370bf60332028c19b0d2e036c0678b95184e01444f540cf8562033c5db919913bd033e2fd85bd019e287a06dc5bd1a4d02b60cd80ad03e6036c53e8abf0562024c36a89d881b717cc34b80cf251626da067c697019a2a340fc9068815b17cc0cd8697136202b4158809323322bfa056ca7d019a2c6a023c6df0c9a003c374868f05be1d6c0cd8001000a1a5c0478a670e5a26d406780ad008d033e5898b8b240e2f9a056c5bb26d5029605b800f0142066c3268053011e04bc00480ad025a052405240c181fe038404980f8816f0aa401385d3035d028625b808f014102962de80be8003150400086090bfe1af423292b326a501fe01d800901d203740498104800300d402980a5066a023c36f869b01524844718816b02fa0d7c3478001059201fa050c0c1025d014e04786df0d364c2419a803507fe0cbc15a80a125ae0c0c2d3805309e601aa029c17f0e5204748db8052812707d439c87890f061edc94f82b10251023e36b83290dbe18b405b886d011e182c322408f804202dc36b809303fe023c768812d01b605f419882870272450c889803b018e08d406740db811e00fc7688140811f02dc04781390da204b401d82e10972039205bc0b709820a3c04786d7061a003c06d81871ac20414083803b0cf61a542fa832922be040a05bc0b701b71b5c3a1897c816f023c00780b2811f1b5c0478283012602dc01388f30ba605aa05bc6d706521b7c30486d7011e0a0c31680b6811f18243168254801f12f4011800908e200fc9a1800e80c710741f983f9000a04f40314069811e445409780e700d2030600485bd01ed023e183860b01ce098414780db01820c3401d808f023e053a073c0db01ce03b4a4c80fa81db002488a827881cf079c06d803b011e039600480f505fe02ea06dc46b0d42036c004808f042a30eca4c857500ca224a06dc03f01b600ec88a800e81b703042e8814a812f03b407380db012e03920a7c0030d2a45e4086915f01ad05060a080088297021c002810f00761a540478013001245e42f986fb0faa002493e80ba81830cb4183807708720ad43e440038c160c2400182a708da396a007c5bb025d000e007800301821352001c0c10005052628085bd019d050e2fc80f48183182c23a82a708d60c2406041418b9203da09fc0230013002457240d58012) (q (ReplayFast.packedGroup 6 0x4c000819b0056006c00c802500462b04021802900190006009801b000200640028023257e2b9c001800714fe0c4405592ea800f00dc009860b15821a84183802f000e00e406a880f0ce900ae00d802313890096011801b146d0016011801b14a2004c02080048047005c05740198032289a00fc49d25da076200cc05b0031007606486510ca648ca00ac0911d8d000e30a8023147600dc2ce86130bfe1914001801500a217a2001c017007e184c2ce801f006e17fc322810b0006008c020861b0c3a4504364859f00de011c00e859d003e18d401b85ff0c8a1a7400d804b08da016427883b5006204dc129904f004a026c7ec401d803a41442174023802e024a00fc5ff089e3b2c1e9837f0bcd0056166802c801f00b4010804e800b008400281370336008c00d8015048201241ab800e802b09040ff835720b5003e011824103fe374482d80430bf6219a002c01f0062003c02b9115260a1a542fb803d136a07bc1b789b7056a00540cd8e7b0ece00ac32c87a70d7e0d140028055257e016e00b804c80ab43ac94a403d80ae445498285f70d2a00c40078055002b00f400a40578aba00c400d85bd257d01560cd920702dd00b601b802c801f19e433d8a62800b003c002401f801e0422001c01f0005013e00781628097131c0014049801e07a2023c00f1e51010e00784e480831314001403f8472000a01ec4d1000500ee9498002806f1b940014035801e28aa019c00f152500b634780028013162c00440298006130403d4023801e071a003c003056a001c37380390c6e017c180828d065a356ca304021897a000a00ec02700f1006e00380028033000c0038a68802f130400140158006013400392be801f1ba4001400d824e010430640098b123e62002ca8d00ce26fa001c013018603dc0078003000a07bc07840058012003c001800d0336001428080d0801303dc011800908e20132007c0d7001e030c07880010196003401f400f8002007408c80c30c1600d400280d1005a032a002c00f000a17f40784005800a03d2007c00500320074068800301ae001400a8c3b001d0056002800103ce03d406585f90012030c2ba815700ea04ba007c1430011001600080cb002a00242f9803b001e001488a812e801f006c00780030622035a002c6870186003c001846d00360b8c00a80090be600ec2fd8021000a1e1c428885723aa1e443d68017186a035c19f93a303da07cc424400582d2147c002852301e50086343801b01860ac42368015001217cc01d82ed0f2e215c0798473013a1e1a00dc015001217ec00d800d01bd006e00e80d0801f003c00ac0230042000c00a84c30095005601093cd004e006c1d380150076526448c81b11875005601093cd042a009c0618001002a006c00185f10ba200a4019885123aa005c0f386171c4a1594a2d83cd0f8640fc58487ff05b100ce010801501a200840018001279a0854013801b074e032c06b831101b21f0c0248d0b255a04ba010c021007a00ca010c02101e217dc01d8023017600dc079403f81a2142c07b403d8aea028201bc47d1cde0fcc624402f810201da00ec013002b01a431b400d9dbe030c00a801d006a004c0008121005e00f4163878b0f8a02ec006803302ea015403f400d8186005400e80350002048401780370186489c7058015007a0b1c8ea87a70f161f1400e8607056a00d43508013014e164c23d8387001a126c16c80bd01d633e4546403d818603c40f780f6806f15d4019c03b0bee03c2017c67b00261da456888670f8a19640f380a50fee126a00ec0350039003e0078008803b04b40048013003a219c2fd8037018e16f40268705025d007600086930d2e045404b8125010e245200ac01300e203dc00a80090986013200ac2b5018603c406b80f70002032c00a830d05b20b4c350860700660c0c35a809f018a05142b9807c802b1a4c33d80350d1a13a45ea806d0c9e17dc2fe80a90f4a002401d80f501e6459c1c58099010e147c4184013803a001c25c8015003a004c0278061007a0ea41d683a327d612cc05c80b3005e014c0478180805f1bb400e8607074611fc02182f11a1600bc04a84a1028a01cc16c403d803a181c23f8013003a013c02b84b300c200542cc8573025e00fc0418edf007a016a01fc01d08fe004c02780570b3215cc3368063006a018401d86950276005425a84a7139e048c09986ed00ba3b0404a803f06a20d1c03d82d904b2034c058804680c71aa440340579c1607f409980570d56129a030c01d002611fc34e82a300ae07f2027c01d009e00741d98a49025e004c25980151dbe11fc3f08083007a246402dc51b0106000408983c7007603d4079806318e1013e1d98c9e808f23a4078403f818e17dc02380be802b007403284b309720054027805b007e0074032801500b6125201fc131038e0ecc3038a4905c243f47c880b5007e43fa00ac4b91b2a007403284b909664cd425a80130262071c1d989971aaa018452482e123662f3400a90f71f22088407b4065803a019499a84b30972004c01a8131000203c407a80f3019617f42aa91c480cb0074009847f234a046c0ad80650ae6382c14b4065a34a12e4088401d896e007201ec6ab007a3b7c2768089011612c408e806505b2038c2d5806a807b0c7c193808a803b00f428d8013010a002406180f101ea) (ReplayFast.packedGroup 3 0x17003601040098005000600640008007158602341f48ab50aba051a003c0050006004c00e9115000e01344d840078026004400c804d078a0ab40db40058026000c1da801915820bac02092bf026e2acc4e28091002a003c11b9067056217f40218a7f000e2942001c041002600140108ad70336000c00c8ac1257e2714021800d0016007a002c01300020014561801100420104009819b00022b0c00c855d001208da002c0210026001400ec04d1461001688a804d1476004c008819b00321a542f980a3003a0e940fa8053008a00ec020802702a9000e00b8033009a00d2000c0010046006c01940018082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39334 : (runProg 6 (evenMask 217) (s39334,get4 s39334 0) p39334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h75 h78 h84 h85 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39334 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z6891 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4848,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z5375 u90 90),Z1894,Z1894⟩,⟨(R u126 Z2803 126),(R Z6191 u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z164,(R (R (R Z4051 u14 14) u78 78) u84 84),Z7104,Z164⟩,⟨(R u71 Z1161 71),(R (R Z4974 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5637,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4184 u84 84),(R Z7450 u28 28),(R u71 Z365 71)⟩,⟨(R Z1498 u85 85),(R Z5066 u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2347,Z5782,Z2347,Z2347⟩,⟨Z3326,(R Z6560 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u78 78),Z4548,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5189 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6008,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,Z6765,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,Z6948,(R u65 Z24 65)⟩,⟨Z976,Z4899,Z976,Z976⟩,⟨Z1933,Z5510,Z1933,Z1933⟩,⟨(R Z2849 u56 56),Z6236,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4075 u14 14) u78 78),(R Z7195 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),(R (R Z4994 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2173 108),Z5666,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4292 u90 90),(R Z7530 u28 28),(R Z436 u75 75)⟩,⟨Z1581,(R Z5105 u84 84),Z1581,Z1581⟩,⟨Z2403,Z5839,Z2403,Z2403⟩,⟨Z3378,Z6632,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),Z4694,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5248,Z1744,Z1744⟩,⟨(R u52 Z2620 52),Z6052,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3611,(R Z6794 u85 85),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,Z7021,(R u1 Z40 1)⟩,⟨Z1076,(R (R (R Z4921 u14 14) u78 78) u90 90),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5537,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6294,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4099 u14 14) u78 78),(R (R Z7250 u28 28) u75 75),(R u7 Z306 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5015 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5703,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6452 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4406,Z7615,(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5132 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z5906 u85 85),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3433,Z6720,Z3433,Z3433⟩⟩,⟨⟨Z794,(R (R Z4743 u14 14) u78 78),Z794,Z794⟩,⟨Z1765,Z5290,Z1765,Z1765⟩,⟨(R u52 Z2675 52),Z6098,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3651,(R (R Z6819 u28 28) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3975 u14 14) u78 78),Z7071,Z87⟩,⟨(R Z1124 u85 85),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5582,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2952 121),Z6326,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4128 u84 84) u90 90),Z7370,(R u71 Z329 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5042 u14 14) u78 78),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2313,Z5746,Z2313,Z2313⟩,⟨(R u126 Z3293 126),Z6502,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4486,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1656,(R Z5165 u84 84),Z1656,Z1656⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5976,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3506,Z6741,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),Z4783,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),(R Z5338 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2744,Z6136,Z2744,Z2744⟩,⟨Z3737,(R Z6847 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z6895,(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4855,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6198 u75 75),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4057 u14 14) u78 78) u90 90),(R Z7128 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z4979 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5648,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,Z6378,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4200,Z7490,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 Z1541 126),(R Z5072 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),Z5818,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z6576,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),Z4636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1713,(R Z5201 u90 90),Z1713,Z1713⟩,⟨(R u52 Z2572 52),Z6028,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3568,Z6779,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z6963,(R u65 Z28 65)⟩,⟨(R u52 Z983 52),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1948 u40 40),Z5519,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2854 120),(R Z6248 u85 85),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z270,(R (R Z4080 u14 14) u78 78),(R Z7216 u75 75),Z270⟩,⟨(R u120 Z1224 120),(R (R Z4998 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5671,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3197 126),Z6418,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,(R Z4308 u90 90),Z7579,Z460⟩,⟨(R u91 Z1586 91),(R Z5110 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨Z3386,Z6652,Z3386,Z3386⟩⟩,⟨⟨(R Z754 u75 75),Z4708,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1752,Z5256,Z1752,Z1752⟩,⟨Z2652,Z6060,Z2652,Z2652⟩,⟨Z3616,Z6799,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7042 u75 75),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z4926 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5547,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2937 57),(R Z6302 u85 85),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4104 u14 14) u78 78),(R Z7259 u75 75),(R u7 Z316 7)⟩,⟨(R u91 Z1368 91),(R (R Z5020 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u108 Z2281 108),Z5710,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3231,(R Z6462 u85 85),Z3231,Z3231⟩⟩,⟨⟨Z546,Z4422,(R Z7654 u85 85),Z546⟩,⟨Z1637,(R Z5137 u84 84),Z1637,Z1637⟩,⟨Z2451,Z5956,Z2451,Z2451⟩,⟨Z3445,Z6724,Z3445,Z3445⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4747 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1790 u43 43),Z5296,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2682 52),Z6108,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3666,(R Z6823 u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u90 90),Z7075,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R (R (R Z4946 u14 14) u78 78) u90 90),Z1128,Z1128⟩,⟨(R u104 Z2067 104),Z5593,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2960 121),Z6346,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4140 u84 84),Z7404,(R u71 Z333 71)⟩,⟨Z1464,(R (R Z5047 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2320,Z5761,Z2320,Z2320⟩,⟨(R u126 Z3303 126),Z6512,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5171 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2500 104),(R Z5984 u85 85),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3522,(R Z6749 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z866,Z4820,Z866,Z866⟩,⟨(R u108 Z1853 108),(R Z5348 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2767 u85 85),(R Z6170 u75 75),(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3753,Z6857,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R (R Z6905 u75 75) u85 85),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),Z4877,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1914,(R Z5403 u90 90),Z1914,Z1914⟩,⟨(R u126 Z2818 126),(R Z6206 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4065 u14 14) u78 78),Z7155,(R Z192 u84 84)⟩,⟨Z1184,(R (R Z4984 u14 14) u78 78),Z1184,Z1184⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨Z3124,Z6398,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R Z7501 u85 85),(R u1 Z392 1)⟩,⟨Z1557,(R (R Z5081 u84 84) u90 90),Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z5824,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6602,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z5223,Z1724,Z1724⟩,⟨Z2596,(R Z6036 u75 75),Z2596,Z2596⟩,⟨Z3591,(R Z6783 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z6984,(R u65 Z32 65)⟩,⟨Z1025,(R (R (R Z4911 u14 14) u78 78) u84 84),Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z5525,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2858 120),(R Z6256 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4084 u14 14) u78 78),(R Z7224 u75 75),(R Z294 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5005 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),Z5687,(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨(R u126 Z3201 126),Z6426,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z481,Z4378,(R Z7589 u28 28),Z481⟩,⟨Z1594,(R Z5117 u84 84),Z1594,Z1594⟩,⟨(R Z2427 u43 43),Z5855,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3413,Z6672,Z3413,Z3413⟩⟩,⟨⟨Z775,(R (R (R Z4733 u14 14) u78 78) u84 84),Z775,Z775⟩,⟨Z1757,Z5264,Z1757,Z1757⟩,⟨(R (R Z2661 u116 116) u123 123),Z6068,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3632,(R Z6808 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R Z7046 u75 75),(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R (R Z4931 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5565,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2943 57),(R Z6310 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4113 u14 14) u78 78),(R Z7297 u28 28),(R u71 Z320 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5032 u14 14) u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u108 Z2285 108),Z5725,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3235 u64 64),(R Z6472 u85 85),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z557,Z4446,(R Z7747 u28 28),Z557⟩,⟨Z1643,(R Z5146 u84 84),Z1643,Z1643⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5964 u75 75),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3470,Z6732,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z814 1),(R Z4756 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),Z5305,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2719,Z6115,Z2719,Z2719⟩,⟨Z3707,Z6832,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R Z7083 u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5609,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6354 u85 85),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4152 u84 84),(R Z7413 u28 28),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),(R (R Z5053 u14 14) u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z5768,Z2332,Z2332⟩,⟨Z3318,Z6532,Z3318,Z3318⟩⟩,⟨⟨(R Z621 u14 14),Z4510,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1678 1),(R Z5176 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R Z5992 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z6753 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z877,Z4834,Z877,Z877⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5356 u90 90),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2772,(R Z6178 u75 75),Z2772,Z2772⟩,⟨Z3758,Z6868,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R Z6910 u75 75),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4890,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5413 u90 90),Z1922,Z1922⟩,⟨Z2839,(R Z6222 u75 75),Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4070 u14 14) u78 78),(R Z7185 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R (R Z4989 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z2160 u44 44),Z5661,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6404 u85 85),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4260 u90 90),Z7513,(R u65 Z418 65)⟩,⟨(R Z1574 u27 27),(R (R Z5087 u84 84) u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2388 126),Z5831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6618,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5234,Z1735,Z1735⟩,⟨Z2611,Z6044,Z2611,Z2611⟩,⟨Z3606,Z6787,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z6998 u28 28),(R u1 Z36 1)⟩,⟨Z1044,(R (R (R Z4916 u14 14) u78 78) u84 84),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5531,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2877,Z6268,Z2877,Z2877⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4094 u14 14) u78 78),(R Z7242 u75 75),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5010 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5693,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3205 126),Z6447,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4397,(R Z7596 u28 28),(R Z490 u90 90)⟩,⟨Z1603,(R Z5125 u84 84),Z1603,Z1603⟩,⟨(R u107 Z2433 107),Z5868,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3425,Z6716,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4738 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1761,Z5275,Z1761,Z1761⟩,⟨(R u52 Z2668 52),Z6078,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3644,Z6812,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,Z7059,(R u65 Z68 65)⟩,⟨Z1118,(R (R Z4936 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5575,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6318,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4119 u14 14) u78 78),Z7326,(R u71 Z325 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5037 u14 14) u78 78),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨Z2299,Z5738,Z2299,Z2299⟩,⟨(R Z3260 u123 123),(R Z6492 u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z586,Z4464,Z7802,Z586⟩,⟨Z1652,(R Z5152 u84 84),Z1652,Z1652⟩,⟨(R u108 (R u104 Z2485 104) 108),Z5970,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3498,Z6737,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),Z4777,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1822,(R Z5330 u90 90),Z1822,Z1822⟩,⟨Z2731,(R Z6122 u85 85),Z2731,Z2731⟩,⟨Z3713,(R Z6840 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4033,Z7094,Z160⟩,⟨(R u7 Z1145 7),(R (R Z4969 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),Z5616,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),Z7436,(R u71 Z361 71)⟩,⟨Z1485,(R Z5060 u84 84),Z1485,Z1485⟩,⟨Z2342,Z5773,Z2342,Z2342⟩,⟨Z3322,(R Z6542 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z641,Z4532,Z641,Z641⟩,⟨(R u65 Z1695 65),(R Z5181 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6000,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z6757 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z897,Z4842,Z897,Z897⟩,⟨Z1879,(R Z5362 u90 90),Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R (R Z6186 u75 75) u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3763,Z6887,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z6892,(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z4849,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1895,(R Z5376 u90 90),Z1895,Z1895⟩,⟨(R u126 Z2806 126),(R Z6192 u75 75),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z165,(R (R (R Z4052 u14 14) u78 78) u84 84),(R Z7107 u85 85),Z165⟩,⟨(R u71 Z1163 71),(R (R Z4975 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5638,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6370,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4187 u84 84),(R Z7452 u28 28),(R u71 Z366 71)⟩,⟨(R Z1499 u85 85),(R Z5068 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2348,Z5785,Z2348,Z2348⟩,⟨Z3328,(R Z6568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u78 78),Z4570,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5192 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6018,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3563,Z6766,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z6953,(R u65 Z25 65)⟩,⟨(R u52 Z977 52),Z4900,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1934,Z5513,Z1934,Z1934⟩,⟨(R Z2850 u56 56),Z6238,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4076 u14 14) u78 78),(R (R Z7203 u75 75) u85 85),Z247⟩,⟨(R u120 Z1217 120),(R (R Z4995 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2175 108),Z5667,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3191 62),(R Z6411 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z440,(R Z4294 u90 90),(R (R Z7568 u28 28) u85 85),Z440⟩,⟨Z1582,(R Z5107 u84 84),Z1582,Z1582⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3382,Z6642,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),Z4696,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5250,Z1746,Z1746⟩,⟨(R u52 Z2623 52),(R Z6054 u85 85),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3613,Z6795,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7037 u75 75),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z4923 u14 14) u78 78),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5538,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6296,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4100 u14 14) u78 78),(R (R Z7254 u28 28) u75 75),(R u7 Z308 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5016 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5704,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3210 126),(R (R Z6454 u28 28) u85 85),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4416,Z7622,(R (R Z517 u27 27) u43 43)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5133 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2440 107),Z5910,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3439,(R Z6721 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4744 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1787 u43 43),Z5291,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u52 Z2676 52),Z6100,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3661,(R Z6820 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3976 u14 14) u78 78),(R Z7072 u28 28),Z88⟩,⟨(R Z1125 u85 85),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u104 Z2061 104),Z5583,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2953 121),Z6328,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4133 u84 84),Z7398,(R u71 Z330 71)⟩,⟨Z1447,(R (R Z5043 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2316,Z5748,Z2316,Z2316⟩,⟨(R u126 Z3294 126),Z6506,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4488,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1657,(R Z5166 u84 84),Z1657,Z1657⟩,⟨(R u104 Z2495 104),Z5978,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3517,Z6742,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R Z4788 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z5340 u90 90),Z1848,Z1848⟩,⟨Z2745,Z6138,Z2745,Z2745⟩,⟨Z3739,Z6848,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,Z6898,(R u1 Z13 1)⟩,⟨Z940,Z4857,Z940,Z940⟩,⟨Z1903,(R Z5397 u90 90),Z1903,Z1903⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6200 u75 75),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z189,(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7130 u28 28),Z189⟩,⟨(R u71 Z1175 71),(R (R Z4980 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5649,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6380,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4208,(R Z7491 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5075 u84 84) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 Z2360 62),Z5819,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z6580,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R Z5202 u90 90),Z1714,Z1714⟩,⟨(R u52 Z2573 52),Z6030,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3569,Z6780,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z6964,(R u65 Z29 65)⟩,⟨(R u52 Z986 52),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1949,Z5520,Z1949,Z1949⟩,⟨(R u120 Z2855 120),Z6250,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4081 u14 14) u78 78),(R (R Z7217 u28 28) u75 75),(R Z272 u14 14)⟩,⟨(R u120 Z1228 120),(R (R Z5000 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5680,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3198 126),Z6420,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4312 u90 90),Z7581,(R Z461 u14 14)⟩,⟨(R u91 Z1590 91),(R Z5111 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2417,Z5849,Z2417,Z2417⟩,⟨Z3388,Z6662,Z3388,Z3388⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨Z1754,Z5257,Z1754,Z1754⟩,⟨Z2655,(R Z6062 u28 28),Z2655,Z2655⟩,⟨Z3618,Z6805,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7043 u28 28) u75 75),(R u1 Z45 1)⟩,⟨Z1088,(R (R Z4927 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5561,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),(R Z6304 u85 85),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4106 u14 14) u78 78),(R Z7262 u75 75),(R u7 Z317 7)⟩,⟨(R u91 Z1369 91),(R (R Z5029 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u108 Z2282 108),Z5712,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3232 u64 64),(R Z6464 u85 85),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z547,Z4424,(R Z7733 u28 28),Z547⟩,⟨Z1638,(R Z5138 u84 84),Z1638,Z1638⟩,⟨Z2454,Z5958,Z2454,Z2454⟩,⟨Z3446,Z6725,Z3446,Z3446⟩⟩,⟨⟨Z809,(R (R Z4749 u14 14) u78 78),Z809,Z809⟩,⟨(R Z1791 u43 43),Z5297,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2686 52),Z6110,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3668,(R Z6829 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3996,Z7076,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R (R Z4947 u14 14) u78 78) u90 90),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5596,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2961 121),Z6348,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4142 u84 84),Z7408,Z334⟩,⟨(R Z1469 u30 30),(R (R Z5049 u14 14) u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2322,Z5762,Z2322,Z2322⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6522,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z615,Z4500,Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5172 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z5986,Z2507,Z2507⟩,⟨Z3524,(R Z6750 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z869,Z4822,Z869,Z869⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5352 u90 90),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2769 u85 85),(R Z6172 u75 75),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3754,Z6860,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z6906 u75 75),(R u1 Z17 1)⟩,⟨(R u91 Z954 91),Z4879,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1919,(R Z5404 u90 90),Z1919,Z1919⟩,⟨Z2825,(R Z6208 u75 75),Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R Z4066 u14 14) u78 78),Z7157,Z194⟩,⟨Z1187,(R (R Z4985 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2154,Z5657,Z2154,Z2154⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6399,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4236,(R (R Z7502 u28 28) u85 85),(R u1 Z395 1)⟩,⟨Z1563,(R (R Z5082 u84 84) u90 90),Z1563,Z1563⟩,⟨(R u126 Z2380 126),Z5826,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,Z6604,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z5227,Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6038,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3593,Z6784,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z6985,(R u65 Z33 65)⟩,⟨Z1028,(R (R (R Z4913 u14 14) u78 78) u84 84),Z1028,Z1028⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨(R u120 Z2859 120),Z6260,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4089 u14 14) u78 78),(R (R Z7227 u75 75) u85 85),(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),(R (R Z5006 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5688,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3202 126),Z6428,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4390,(R Z7590 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1595,(R Z5121 u84 84),Z1595,Z1595⟩,⟨(R u107 Z2428 107),Z5858,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3415,Z6708,Z3415,Z3415⟩⟩,⟨⟨Z777,(R (R Z4734 u14 14) u78 78),Z777,Z777⟩,⟨Z1758,Z5266,Z1758,Z1758⟩,⟨(R (R Z2663 u116 116) u123 123),Z6070,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3633,Z6809,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R Z7047 u75 75),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z4932 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5566,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2944 57),(R Z6312 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4114 u14 14) u78 78),Z7304,(R u71 Z321 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5034 u14 14) u78 78),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u108 Z2288 108),Z5726,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3257,(R Z6484 u85 85),Z3257,Z3257⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4448,(R Z7753 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1646,(R Z5147 u84 84),Z1646,Z1646⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z5966,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3471,Z6733,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z817 1),(R Z4757 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5308,Z1814,Z1814⟩,⟨Z2722,Z6116,Z2722,Z2722⟩,⟨Z3708,Z6836,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4022,Z7084,Z141⟩,⟨(R u7 Z1139 7),(R (R Z4966 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2074 104),Z5610,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2965,(R Z6356 u85 85),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z339 7),(R Z4160 u84 84),Z7415,(R u7 Z339 7)⟩,⟨Z1474,(R (R Z5056 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2334,Z5769,Z2334,Z2334⟩,⟨Z3319,(R Z6536 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z623 u14 14),Z4524,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1689 65),(R Z5177 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z5994,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,(R (R Z6754 u28 28) u75 75),Z3530,Z3530⟩⟩,⟨⟨Z879,Z4838,Z879,Z879⟩,⟨Z1871,(R Z5357 u90 90),Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6180 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3759,(R Z6884 u75 75),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z6936 u28 28),(R u65 Z21 65)⟩,⟨Z971,Z4892,Z971,Z971⟩,⟨Z1923,(R Z5414 u90 90),Z1923,Z1923⟩,⟨Z2842,(R Z6224 u75 75),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4071 u14 14) u78 78),(R Z7189 u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z4990 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5662,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6407,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4264 u90 90),Z7515,(R u65 Z421 65)⟩,⟨(R Z1578 u27 27),(R Z5102 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2391 126),Z5833,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,Z6620,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z4688,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z5235,Z1736,Z1736⟩,⟨(R Z2612 u116 116),Z6046,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3608,Z6790,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7000 u28 28),(R u1 Z37 1)⟩,⟨Z1046,(R (R (R Z4917 u14 14) u78 78) u84 84),Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5534,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6272,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4095 u14 14) u78 78),(R Z7247 u75 75),(R u7 Z303 7)⟩,⟨(R u121 Z1279 121),(R (R Z5011 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5696,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3206 126),Z6448,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4400,Z7598,(R (R Z491 u78 78) u90 90)⟩,⟨Z1606,(R Z5126 u84 84),Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z5871,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3427,Z6717,Z3427,Z3427⟩⟩,⟨⟨Z783,(R (R Z4739 u14 14) u78 78),Z783,Z783⟩,⟨Z1762,Z5286,Z1762,Z1762⟩,⟨(R u52 Z2669 52),Z6080,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3645,Z6815,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,Z7068,(R u65 Z69 65)⟩,⟨Z1119,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z5576,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z6320,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4121 u84 84),(R Z7334 u85 85),(R u71 Z326 71)⟩,⟨(R u91 Z1426 91),(R (R Z5038 u14 14) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2304,Z5739,Z2304,Z2304⟩,⟨(R Z3263 u123 123),(R Z6494 u28 28),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u108 Z587 108),Z4472,Z7822,(R u108 Z587 108)⟩,⟨Z1653,(R Z5153 u84 84),Z1653,Z1653⟩,⟨(R u108 Z2487 108),Z5971,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3501,(R Z6738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),Z4778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1828 52),(R Z5333 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2735,Z6126,Z2735,Z2735⟩,⟨Z3715,(R Z6841 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,Z4035,Z7096,Z161⟩,⟨(R u7 Z1146 7),(R (R Z4971 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5628,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6363 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4172 u84 84),(R Z7444 u28 28),(R u71 Z362 71)⟩,⟨(R Z1495 u85 85),(R Z5061 u84 84),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2344,Z5775,Z2344,Z2344⟩,⟨Z3323,(R Z6544 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z644,Z4536,Z644,Z644⟩,⟨(R u65 Z1698 65),(R Z5182 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z6002,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z6758 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z909,Z4843,Z909,Z909⟩,⟨Z1885,(R Z5363 u90 90),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R (R Z6187 u75 75) u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3764,Z6888,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z6893,(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4853,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R Z5380 u90 90),Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R (R Z6194 u28 28) u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z166,(R (R Z4055 u14 14) u78 78),Z7120,Z166⟩,⟨(R u71 Z1165 71),(R (R Z4977 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5641,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6374,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4188 u84 84),Z7453,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 Z1530 126),(R Z5069 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),Z5788,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3331,Z6570,Z3331,Z3331⟩⟩,⟨⟨Z651,Z4584,Z651,Z651⟩,⟨Z1706,(R Z5194 u90 90),Z1706,Z1706⟩,⟨Z2556,Z6020,Z2556,Z2556⟩,⟨Z3564,(R Z6769 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z6960,(R u65 Z26 65)⟩,⟨(R u52 Z980 52),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨(R u120 Z2852 120),Z6240,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4078 u14 14) u78 78),(R Z7204 u75 75),(R Z268 u14 14)⟩,⟨Z1222,(R (R Z4996 u14 14) u78 78),Z1222,Z1222⟩,⟨(R u108 Z2177 108),Z5668,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6412 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z450,(R Z4296 u90 90),(R Z7572 u85 85),Z450⟩,⟨(R u91 Z1584 91),(R Z5108 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2409,Z5842,Z2409,Z2409⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z5251,Z1749,Z1749⟩,⟨Z2632,(R Z6056 u85 85),Z2632,Z2632⟩,⟨Z3614,(R Z6796 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7040 u75 75),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z4924 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5540,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6298,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4102 u14 14) u78 78),(R (R Z7256 u28 28) u75 75),(R u7 Z314 7)⟩,⟨(R Z1312 u28 28),(R (R Z5017 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5707,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3211,(R (R Z6456 u28 28) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4418,Z7631,(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5134 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z5923,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3441,Z6722,Z3441,Z3441⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4745 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1788,Z5292,Z1788,Z1788⟩,⟨(R u52 Z2680 52),(R Z6102 u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3663,(R Z6821 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3980 u84 84),Z7073,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u85 85),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5586,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2958 121),Z6338,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4134 u84 84),Z7400,(R u71 Z331 71)⟩,⟨Z1459,(R (R Z5045 u14 14) u78 78),Z1459,Z1459⟩,⟨Z2318,Z5749,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6508,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4491,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1658,(R Z5167 u84 84),Z1658,Z1658⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5980,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3519,Z6745,Z3519,Z3519⟩⟩,⟨⟨(R Z859 u85 85),(R Z4793 u90 90),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5341 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2757,Z6144,Z2757,Z2757⟩,⟨Z3750,Z6849,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z6900,(R u1 Z14 1)⟩,⟨(R Z941 u27 27),Z4858,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1905,(R Z5401 u90 90),Z1905,Z1905⟩,⟨(R u126 Z2815 126),(R Z6202 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7145,(R Z190 u84 84)⟩,⟨(R Z1177 u85 85),(R (R Z4981 u14 14) u78 78),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 Z2126 121),Z5652,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),Z6390,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z387,Z4211,Z7494,Z387⟩,⟨Z1553,(R (R Z5076 u84 84) u90 90),Z1553,Z1553⟩,⟨(R u62 Z2362 62),Z5821,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4648,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1717,(R Z5206 u90 90),Z1717,Z1717⟩,⟨(R u52 Z2576 52),Z6032,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3570,(R Z6781 u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z6965,(R u65 Z30 65)⟩,⟨(R u52 Z989 52),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 Z1951 104),Z5522,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2856 120),Z6252,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z289,(R (R Z4082 u14 14) u78 78),(R Z7219 u75 75),Z289⟩,⟨(R Z1229 u84 84),(R (R Z5001 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5683,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3199 126),Z6422,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4372,Z7585,(R Z462 u14 14)⟩,⟨(R u91 Z1591 91),(R Z5113 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2423 u43 43),Z5852,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,Z6664,Z3390,Z3390⟩⟩,⟨⟨Z764,Z4720,Z764,Z764⟩,⟨Z1755,Z5262,Z1755,Z1755⟩,⟨Z2658,(R Z6064 u28 28),Z2658,Z2658⟩,⟨Z3619,(R Z6806 u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7044 u75 75),(R u65 Z62 65)⟩,⟨(R Z1097 u30 30),(R (R Z4929 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5562,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2940 57),Z6306,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4107 u14 14) u78 78),(R Z7265 u75 75),(R u71 Z318 71)⟩,⟨(R u91 Z1372 91),(R (R Z5030 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u108 Z2283 108),Z5715,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3233 u64 64),(R Z6468 u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z548,Z4428,(R Z7741 u28 28),Z548⟩,⟨Z1639,(R Z5142 u84 84),Z1639,Z1639⟩,⟨Z2458,Z5960,Z2458,Z2458⟩,⟨Z3447,Z6728,Z3447,Z3447⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4750 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u107 Z1799 107),Z5299,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u52 Z2689 52) u56 56),Z6112,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,⟨Z3675,Z6830,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,Z7079,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4948 u14 14) u78 78) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5602,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2962 121),Z6350,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4144 u84 84),(R Z7411 u85 85),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R (R Z5050 u14 14) u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2323,Z5763,Z2323,Z2323⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6524,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z618,Z4506,Z618,Z618⟩,⟨(R u1 Z1672 1),(R Z5173 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z6751 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z873,Z4828,Z873,Z873⟩,⟨(R u104 Z1857 104),(R Z5353 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2770 u85 85),(R Z6174 u75 75),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3756,Z6862,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R (R Z6907 u28 28) u75 75),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4882,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1920,(R Z5406 u90 90),Z1920,Z1920⟩,⟨Z2836,(R Z6210 u75 75),Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4067 u14 14) u78 78),(R Z7173 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,(R (R Z4986 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z2157 u44 44),Z5658,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6400,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4240,(R Z7506 u85 85),(R u1 Z396 1)⟩,⟨Z1568,(R (R Z5083 u84 84) u90 90),Z1568,Z1568⟩,⟨(R u126 Z2382 126),Z5827,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z6606,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z5231,Z1729,Z1729⟩,⟨(R Z2608 u116 116),Z6040,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3594,Z6785,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z6992 u28 28),(R u65 Z34 65)⟩,⟨Z1032,(R (R (R Z4914 u14 14) u78 78) u84 84),Z1032,Z1032⟩,⟨(R u104 Z1961 104),Z5528,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2860 120),Z6262,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z296,(R (R Z4091 u14 14) u78 78),(R Z7240 u75 75),Z296⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5007 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5689,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3203 126),Z6440,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4392,(R Z7591 u28 28),(R Z488 u78 78)⟩,⟨(R u91 Z1597 91),(R Z5122 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z5859,Z2429,Z2429⟩,⟨Z3422,Z6713,Z3422,Z3422⟩⟩,⟨⟨Z778,(R (R (R Z4735 u14 14) u78 78) u90 90),Z778,Z778⟩,⟨Z1759,Z5271,Z1759,Z1759⟩,⟨(R (R Z2664 u116 116) u123 123),Z6074,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3641,Z6810,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7050 u75 75),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z4933 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z5572,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),Z6314,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4115 u14 14) u78 78),Z7309,(R u71 Z322 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5035 u14 14) u78 78),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u108 Z2294 108),Z5732,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R Z3258 u123 123),(R Z6490 u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z584,Z4450,Z7769,Z584⟩,⟨Z1649,(R Z5150 u84 84),Z1649,Z1649⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),Z5968,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,⟨Z3472,Z6735,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z823 1),(R Z4762 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨Z2726,Z6118,Z2726,Z2726⟩,⟨Z3710,Z6838,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4026,Z7087,Z158⟩,⟨(R u7 Z1141 7),(R (R Z4967 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5611,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6358,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4167 u84 84),Z7416,(R u7 Z340 7)⟩,⟨Z1476,(R (R Z5057 u84 84) u90 90),Z1476,Z1476⟩,⟨Z2336,Z5770,Z2336,Z2336⟩,⟨Z3320,(R Z6538 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z625,Z4528,Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5178 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z5996,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z6755 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z882,Z4839,Z882,Z882⟩,⟨Z1874,(R Z5358 u90 90),Z1874,Z1874⟩,⟨(R u62 Z2780 62),(R Z6182 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3760,Z6885,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3822,Z6939,(R u65 Z22 65)⟩,⟨Z973,Z4893,Z973,Z973⟩,⟨Z1924,(R Z5417 u90 90),Z1924,Z1924⟩,⟨Z2843,(R Z6230 u75 75),Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4072 u14 14) u78 78),(R (R Z7192 u28 28) u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z4991 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u44 44),Z5664,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6408,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),Z7516,(R u65 Z430 65)⟩,⟨(R Z1579 u27 27),(R Z5103 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2396 u78 78),Z5834,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3375,Z6626,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),Z4689,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,Z5242,Z1741,Z1741⟩,⟨Z2613,Z6048,Z2613,Z2613⟩,⟨Z3609,Z6792,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7009,(R u1 Z38 1)⟩,⟨Z1047,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1047,Z1047⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6284,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4096 u14 14) u78 78),(R (R Z7248 u28 28) u75 75),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z5013 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5697,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6450 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4404,Z7605,(R (R Z492 u78 78) u90 90)⟩,⟨Z1614,(R Z5127 u84 84),Z1614,Z1614⟩,⟨Z2437,Z5878,Z2437,Z2437⟩,⟨Z3428,Z6718,Z3428,Z3428⟩⟩,⟨⟨Z790,(R (R Z4740 u14 14) u78 78),Z790,Z790⟩,⟨Z1763,Z5287,Z1763,Z1763⟩,⟨(R u52 Z2670 52),Z6090,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3647,Z6817,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3973 u14 14) u78 78),Z7069,(R u65 Z70 65)⟩,⟨Z1121,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z5577,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),Z6322,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4123 u84 84),Z7364,(R u71 Z327 71)⟩,⟨(R u91 Z1427 91),(R (R Z5040 u14 14) u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2308,Z5741,Z2308,Z2308⟩,⟨(R u126 Z3291 126),(R Z6496 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4474,Z7831,(R u108 Z588 108)⟩,⟨Z1654,(R Z5155 u84 84),Z1654,Z1654⟩,⟨(R u104 Z2488 104),Z5972,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3503,Z6739,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z4779,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1834 52),(R Z5334 u90 90),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2740,(R Z6130 u28 28),Z2740,Z2740⟩,⟨Z3733,(R Z6842 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z162,Z4042,(R Z7097 u28 28),Z162⟩,⟨(R u7 Z1148 7),(R (R Z4972 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4176 u84 84),(R Z7445 u28 28),(R u71 Z363 71)⟩,⟨Z1496,(R Z5062 u84 84),Z1496,Z1496⟩,⟨Z2345,Z5777,Z2345,Z2345⟩,⟨Z3324,(R Z6546 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z646 u78 78),Z4539,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5183 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6004,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z6761 u75 75),Z3547,Z3547⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4844,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5366 u90 90),Z1888,Z1888⟩,⟨(R u62 Z2792 62),(R (R Z6188 u75 75) u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,(R Z6889 u85 85),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z6894,(R u1 Z7 1)⟩,⟨Z917,Z4854,Z917,Z917⟩,⟨Z1899,(R Z5390 u90 90),Z1899,Z1899⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6196 u28 28) u75 75),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z180,(R (R Z4056 u14 14) u78 78),Z7121,Z180⟩,⟨(R u71 Z1172 71),(R (R Z4978 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5642,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3029 57),Z6376,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4197,Z7461,(R u71 Z368 71)⟩,⟨(R u126 Z1535 126),(R Z5071 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),Z5817,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,Z6572,Z3333,Z3333⟩⟩,⟨⟨Z705,Z4624,Z705,Z705⟩,⟨Z1712,(R Z5196 u90 90),Z1712,Z1712⟩,⟨Z2560,Z6026,Z2560,Z2560⟩,⟨Z3566,Z6773,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z6961 u28 28),(R u65 Z27 65)⟩,⟨Z982,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),Z982,Z982⟩,⟨(R Z1945 u40 40),Z5517,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2853 120),Z6244,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4079 u14 14) u78 78),(R (R Z7205 u28 28) u75 75),(R Z269 u14 14)⟩,⟨(R u120 Z1223 120),(R (R Z4997 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2187,Z5670,Z2187,Z2187⟩,⟨(R u126 Z3195 126),Z6416,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z456,(R Z4300 u90 90),(R Z7578 u28 28),Z456⟩,⟨(R u91 Z1585 91),(R Z5109 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2411,Z5843,Z2411,Z2411⟩,⟨Z3385,Z6650,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),Z4704,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,Z5254,Z1750,Z1750⟩,⟨Z2651,Z6058,Z2651,Z2651⟩,⟨Z3615,Z6797,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R (R Z7041 u75 75) u85 85),(R u1 Z43 1)⟩,⟨Z1080,(R (R Z4925 u14 14) u78 78),Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z5545,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z6300,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4103 u14 14) u78 78),(R Z7257 u75 75),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5019 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2280 108),Z5709,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3229,(R Z6460 u85 85),Z3229,Z3229⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4420,(R Z7637 u85 85),(R (R Z519 u27 27) u43 43)⟩,⟨Z1633,(R Z5136 u84 84),Z1633,Z1633⟩,⟨(R u107 Z2446 107),Z5954,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3443,Z6723,Z3443,Z3443⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4746 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1789 u43 43),Z5293,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u52 Z2681 52),(R Z6104 u75 75),(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3665,(R Z6822 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,Z7074,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u85 85),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5590,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2959 121),Z6340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4136 u84 84),(R Z7401 u28 28),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5046 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2319,Z5752,Z2319,Z2319⟩,⟨(R u126 Z3302 126),Z6510,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z593 u75 75),Z4496,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1659,(R Z5168 u84 84),Z1659,Z1659⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5982 u85 85),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3521,(R Z6748 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z864,(R Z4795 u90 90),Z864,Z864⟩,⟨(R u104 Z1851 104),(R Z5346 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2766,Z6168,Z2766,Z2766⟩,⟨Z3752,Z6856,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R Z6903 u75 75),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),Z4867,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1911,(R Z5402 u90 90),Z1911,Z1911⟩,⟨(R u126 Z2816 126),(R Z6204 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7152,(R Z191 u84 84)⟩,⟨Z1182,(R (R Z4983 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5653,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3119 u116 116) u123 123),Z6392,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7500,(R u1 Z389 1)⟩,⟨Z1555,(R (R Z5080 u84 84) u90 90),Z1555,Z1555⟩,⟨(R u62 Z2365 62),Z5822,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,Z6600,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4650,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z5222,Z1723,Z1723⟩,⟨Z2585,(R Z6034 u75 75),Z2585,Z2585⟩,⟨Z3589,Z6782,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z6976 u85 85),(R u65 Z31 65)⟩,⟨Z1024,(R (R (R Z4910 u14 14) u78 78) u84 84),Z1024,Z1024⟩,⟨(R u104 Z1952 104),Z5524,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2857 120),(R Z6254 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,(R (R Z4083 u14 14) u78 78),(R Z7220 u75 75),Z292⟩,⟨Z1235,(R (R Z5002 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z5686,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3200 126),Z6424,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z466 u14 14),Z4376,(R Z7588 u28 28),(R Z466 u14 14)⟩,⟨(R u91 Z1592 91),(R Z5114 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2425,Z5853,Z2425,Z2425⟩,⟨Z3412,Z6670,Z3412,Z3412⟩⟩,⟨⟨Z768,Z4732,Z768,Z768⟩,⟨Z1756,Z5263,Z1756,Z1756⟩,⟨(R (R Z2660 u116 116) u123 123),Z6066,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3620,Z6807,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7045 u75 75),(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),(R (R Z4930 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5564,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2941 57),Z6308,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4108 u14 14) u78 78),(R Z7275 u75 75),(R u71 Z319 71)⟩,⟨(R u91 Z1378 91),(R (R Z5031 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2284 108),Z5716,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3234 u64 64),(R Z6470 u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z551,Z4432,(R Z7745 u28 28),Z551⟩,⟨Z1640,(R Z5143 u84 84),Z1640,Z1640⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z5962 u75 75),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3469,(R Z6731 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z811,(R Z4751 u84 84),Z811,Z811⟩,⟨(R u107 Z1805 107),Z5301,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u52 Z2692 52) u56 56),Z6114,(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩,⟨Z3677,Z6831,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,Z7082,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5606,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2963 121),Z6352,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4148 u84 84),Z7412,(R u7 Z336 7)⟩,⟨(R Z1471 u30 30),(R (R Z5052 u14 14) u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2325,Z5766,Z2325,Z2325⟩,⟨Z3317,Z6531,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u14 14),Z4508,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1677 1),(R Z5174 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),(R Z5990 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R (R Z6752 u75 75) u85 85),Z3527,Z3527⟩⟩,⟨⟨Z875,Z4832,Z875,Z875⟩,⟨(R u108 Z1859 108),(R Z5355 u90 90),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2771 u85 85),(R Z6176 u75 75),(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3757,Z6863,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z6909 u75 75),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),Z4885,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1921,(R Z5407 u90 90),Z1921,Z1921⟩,⟨Z2837,(R Z6212 u75 75),Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4068 u14 14) u78 78),(R Z7179 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1196,(R (R Z4987 u14 14) u78 78),Z1196,Z1196⟩,⟨(R Z2159 u44 44),Z5659,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6402 u85 85),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨Z1569,(R (R Z5086 u84 84) u90 90),Z1569,Z1569⟩,⟨(R u126 Z2386 126),Z5828,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z6608,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z4674,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5233,Z1734,Z1734⟩,⟨(R Z2610 u116 116),Z6042,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3596,Z6786,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z6994 u28 28),Z35⟩,⟨Z1038,(R (R (R Z4915 u14 14) u78 78) u84 84),Z1038,Z1038⟩,⟨(R u104 Z1963 104),Z5530,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2862,Z6264,Z2862,Z2862⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4092 u14 14) u78 78),(R Z7241 u75 75),(R Z297 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5008 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5692,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3204 126),Z6446,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4396,(R Z7594 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨(R u91 Z1598 91),(R Z5123 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z5862,Z2430,Z2430⟩,⟨Z3424,(R Z6714 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4737 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1760,Z5273,Z1760,Z1760⟩,⟨(R Z2665 u123 123),Z6076,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3642,Z6811,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7053,(R u65 Z67 65)⟩,⟨Z1116,(R (R Z4935 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z5573,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6316,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4116 u14 14) u78 78),(R Z7322 u28 28),(R u71 Z324 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R Z5036 u14 14) u78 78),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨(R Z3259 u123 123),(R Z6491 u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u108 Z585 108),Z4452,Z7797,(R u108 Z585 108)⟩,⟨Z1650,(R Z5151 u84 84),Z1650,Z1650⟩,⟨(R u104 Z2482 104),Z5969,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3489,(R Z6736 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z828 1),(R Z4763 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1821 52),(R Z5328 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2729,Z6120,Z2729,Z2729⟩,⟨Z3712,(R Z6839 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4030,Z7088,Z159⟩,⟨(R u7 Z1143 7),(R (R Z4968 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5615,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6360,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4168 u84 84),(R Z7434 u28 28),(R u7 Z342 7)⟩,⟨Z1479,(R Z5059 u84 84),Z1479,Z1479⟩,⟨Z2339,Z5772,Z2339,Z2339⟩,⟨Z3321,(R Z6540 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z638,Z4531,Z638,Z638⟩,⟨(R u65 Z1694 65),(R Z5179 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5998,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z6756 u75 75),Z3534,Z3534⟩⟩,⟨⟨Z887,Z4841,Z887,Z887⟩,⟨Z1876,(R Z5361 u90 90),Z1876,Z1876⟩,⟨(R u62 Z2781 62),(R Z6184 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3762,Z6886,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z6947 u85 85),(R u65 Z23 65)⟩,⟨(R u52 Z974 52),Z4894,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1931,Z5509,Z1931,Z1931⟩,⟨(R Z2848 u56 56),(R Z6232 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4074 u14 14) u78 78),(R Z7194 u75 75),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z4992 u14 14) u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2164 108),Z5665,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6409 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4268 u90 90),Z7521,(R u65 Z431 65)⟩,⟨(R u91 Z1580 91),(R Z5104 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),Z4692,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z5247,Z1743,Z1743⟩,⟨(R u52 Z2619 52),Z6050,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3610,Z6793,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,Z7016,(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z4920 u14 14) u78 78) u84 84),Z1049,Z1049⟩,⟨Z1977,Z5536,Z1977,Z1977⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6292,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4098 u14 14) u78 78),(R (R Z7249 u28 28) u75 75),(R u7 Z305 7)⟩,⟨Z1296,(R (R Z5014 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5700,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3208 126),(R Z6451 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u27 27),Z4405,Z7612,(R Z514 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5128 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z5886 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3430,(R Z6719 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z791,(R (R Z4741 u14 14) u78 78),Z791,Z791⟩,⟨Z1764,Z5288,Z1764,Z1764⟩,⟨(R u52 Z2674 52),Z6092,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3649,(R Z6818 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3974 u14 14) u78 78),(R Z7070 u85 85),(R u65 Z71 65)⟩,⟨(R Z1123 u85 85),(R (R (R Z4940 u14 14) u78 78) u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2023 71),Z5580,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6324,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),Z7367,(R u71 Z328 71)⟩,⟨(R u91 Z1430 91),(R (R Z5041 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2310,Z5742,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6500,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z589,Z4482,Z589,Z589⟩,⟨Z1655,(R Z5156 u84 84),Z1655,Z1655⟩,⟨(R u104 Z2489 104),Z5974,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3505,Z6740,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z4780,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1845 104),(R Z5336 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2741,(R Z6132 u28 28),Z2741,Z2741⟩,⟨Z3735,(R Z6845 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4050 u14 14) u78 78) u84 84),Z7100,Z163⟩,⟨(R u7 Z1149 7),(R (R Z4973 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5631,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6366,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4182 u84 84),(R Z7446 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1497 u85 85),(R Z5063 u84 84),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2346,Z5778,Z2346,Z2346⟩,⟨Z3325,(R Z6548 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z647 u78 78),Z4540,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5185 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6006,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R Z6763 u75 75),Z3548,Z3548⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4845,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5371 u90 90),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6190 u75 75),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3776,Z6890,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39334 ok39334)
