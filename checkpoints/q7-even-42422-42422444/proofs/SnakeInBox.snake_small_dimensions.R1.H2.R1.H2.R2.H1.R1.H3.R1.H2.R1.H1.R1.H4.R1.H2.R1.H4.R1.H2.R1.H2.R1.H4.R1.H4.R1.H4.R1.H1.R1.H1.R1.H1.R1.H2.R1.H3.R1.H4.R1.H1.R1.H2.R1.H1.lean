import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36417 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 891809489148756016) (lf 155653)) (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 9150593976835685220424) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973564586) (lf 666609716033650700) (lf 15973564586) (lf 15973564586))) (node (node (lf 900803497552822404) (lf 100064618266664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91880723694654925561987088) (lf 7379562415175108132908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040845519) (lf 747674511809495052) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 6125057704176870785044) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 954863185889493046) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 134701180911652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 10335420442) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873453092876) (lf 1116976278524985368) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1153027620231119024) (lf 8486367067296275890234) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401323098192) (lf 6051225685288554807304) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 13288276038) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3391859) (lf 122058139484240) (lf 1597579)) (node (lf 59926403964941) (lf 1116998268757737512) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175202411205714526218) (lf 8486529206778466173004) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958063) (lf 7453178237092054122508) (lf 1958063) (lf 1958063))) (node (node (lf 112709673787525) (lf 1008900880973791243) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 6494019607249497178132) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256524826167014998022) (lf 981890281211904064) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 139653010145376) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1103489672657010736) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 8191210137324945391642) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 6493992579054663139336) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 792723700276658212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1035944469373550632) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 738667310608580620) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 13690830859) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1103503964563554326) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 12349259798) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346057) (lf 1026932871938015243) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691372703) (lf 7527136373262611120182) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 134703462678598) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 108862791794726) (lf 3391773) (lf 3391773))) (node (node (lf 55528088969251) (lf 8265042148516679974936) (lf 55528088969251) (lf 55528088969251)) (node (lf 125907840344261) (lf 8043699256020504772672) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219142) (lf 8781415865796572561416) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342667) (lf 90165859713060) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 125355869110316) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1103464381204840456) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 8781559983183671934988) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 15435874311) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780440) (lf 126456722931776) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135254024700054) (lf 16443277380) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249067233) (lf 855766398478565398) (lf 17249067233) (lf 17249067233))) (node (node (lf 3959676955) (lf 1117012563684425818) (lf 3959676955) (lf 3959676955)) (node (lf 9371806279240076607646) (lf 8412697182392592056374) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114603743) (lf 6051198663690790535176) (lf 17114603743) (lf 17114603743)) (node (lf 3457321) (lf 13557497930) (lf 3457321) (lf 3457321))) (node (node (lf 56628540203047) (lf 9372062965723380514840) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 8043699260418551283784) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711999717) (lf 855758701897170952) (lf 16711999717) (lf 16711999717)) (node (lf 3391835) (lf 882796791798988838) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 909831590682116158) (lf 548899)) (node (lf 10994520702000933650442) (lf 954863182198259752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 9372062992111659581512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 6493929530858903093260) (lf 7315693613) (lf 7315693613))) (node (node (lf 221195) (lf 116557292929064) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 7822320301741961707564) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 101164465954828) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 7010501419716539875348) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704425491) (lf 1026920777309929483) (lf 5704425491) (lf 5704425491)) (node (lf 855787295844221098) (lf 125358553464916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 101166210834470) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 6272631660065350516762) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 8264916047727113371672) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 140752589668572) (lf 91268592222216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 130855440597066) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 882809986475393086) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 981894675969933352) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 9372062994310682837068) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 93467883945996) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 12214255627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1103492969312894996) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 855765298966937620) (lf 1007707) (lf 1007707))) (node (node (lf 100615582834835) (lf 1144019867797536832) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956063) (lf 136354877866086) (lf 69823350956063) (lf 69823350956063)) (node (lf 761947) (lf 134701986283568) (lf 761947) (lf 761947)) (node (lf 3211543) (lf 96768029491236) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 7379517368183718068248) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 9150620990736868098106) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 7453223270889304653832) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178821) (lf 101166076264484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1117015860944044072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947140) (lf 9372063002007264231514) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 828755799320117260) (lf 1007667) (lf 1007667))) (node (node (lf 1302663) (lf 14227767307) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 119859250413626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1103489671180615706) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529086) (lf 10067050518) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261056275853246472) (lf 1008922873824018516) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015911309487) (lf 8486367065097252634678) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 134706147213392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359011) (lf 122056931524646) (lf 3359011) (lf 3359011))) (node (node (lf 125905692565667) (lf 7822338305145354944536) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 8265096213702441074752) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 792708306576998408) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134926016521) (lf 900803497418096664) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819243183) (lf 6863008545114027376684) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 1103478674856214536) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 2007128) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 891795195497594902) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 1026943869671735392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 108864402407486) (lf 3244331) (lf 3244331))) (node (node (lf 1035923583015338118) (lf 1026915279751708712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106405347334) (lf 9371864833728054919240) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16711999689) (lf 882780299661443080) (lf 16711999689) (lf 16711999689)) (node (lf 3277151) (lf 91265371340838) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 891820490707484740) (lf 1204357)) (node (lf 12550774955) (lf 1144014369366392872) (lf 12550774955) (lf 12550774955)) (node (lf 12101460473106039078920) (lf 9371900864724097204300) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438291535) (lf 84671790792716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 139646432772107) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 134699570364428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 8191093040436098662420) (lf 2023655) (lf 2023655))) (node (node (lf 117108257235077) (lf 918836583665713163) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559227) (lf 123159932829786) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 1103492970520854566) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 828753601236353050) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 8486403096093294919738) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 107761266884616) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7453232293481722200100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 891820483728162884) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 954875276826345512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 9371927890719907987540) (lf 13893198019) (lf 13893198019)) (node (lf 2105583) (lf 107761535320076) (lf 2105583) (lf 2105583))) (node (node (lf 385041) (lf 12483387450) (lf 385041) (lf 385041)) (node (lf 11437260579116744491030) (lf 112162400469046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48933972369429) (lf 1103512760522489876) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711434936395595868) (lf 891794095985967124) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282175639) (lf 1008916274136809483) (lf 12282175639) (lf 12282175639)) (node (lf 96111964126363120197550110) (lf 7527109351664846848054) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 16443179088) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 108862657576996) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 7084387477402337886232) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 7822320312737077985344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 828753600028393480) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 7453367401470543560740) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 792710506137124876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 14630871130) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 136351925076026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005335) (lf 16443031590) (lf 14967005335) (lf 14967005335)) (node (lf 140203773386943) (lf 7453223278585886048278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094446217) (lf 1035944471588290644) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866527) (lf 8486403093894271664182) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 6051162634893771505672) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 107763951239216) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 8265096191712208519192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 9150593972437638709312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 891813890416492552) (lf 16040911015) (lf 16040911015)) (node (lf 3375445) (lf 855785095410728998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 1026904286984699928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 1103490769484300296) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 93468420816916) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 17046683659) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 126457259802696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426865689) (lf 1103475378200330276) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 90170288537626) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 1144039659006836836) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 9371981917422762115126) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587343) (lf 6051207670890045292552) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 122058542137406) (lf 3391789) (lf 3391789))) (node (node (lf 26940786663461) (lf 12885426216) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 9150539933640156676168) (lf 15503794375) (lf 15503794375)) (node (lf 2040009) (lf 909801896888844296) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 855785095679164458) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 108863999836230) (lf 1335431)) (node (lf 1417261) (lf 981886979388424232) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 8412724216084984234060) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538181550126) (lf 6493947545257412608012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5167521805) (lf 837764098019508268) (lf 5167521805) (lf 5167521805)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 9933119508) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 7453232284685629177876) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558232961156) (lf 1026922976333217803) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 1103492970789290026) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9371864826031473524794) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 9127526408) (lf 15369789603) (lf 15369789603)) (node (lf 3326271) (lf 765702102512386084) (lf 3326271) (lf 3326271)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 130849266401360) (lf 2483200005)) (node (lf 97318390292621) (lf 1144026463994478632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 9395961868) (lf 974965) (lf 974965))) (node (node (lf 1187979) (lf 13422362631) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503480342) (lf 125356540198966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 1103489670912180246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007261) (lf 84672461881366) (lf 2007261) (lf 2007261))) (node (node (lf 6715326495144419672198) (lf 1144024264971190283) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405487) (lf 8486340043499488362550) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 134702925807678) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 130852890460196) (lf 3522841) (lf 3522841))) (node (node (lf 15235113123) (lf 9150449835259330035736) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 8486403099391829803072) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 747672310303211528) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 891802891542118436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 102263909990407) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 112161729380396) (lf 3154468903) (lf 3154468903)) (node (lf 112713499443340) (lf 134703328747588) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007219) (lf 101164465651724) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 15033524320) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297241) (lf 116561118134336) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577519767) (lf 2007224) (lf 16577519767) (lf 16577519767)) (node (lf 1153061708313116862) (lf 6494019608349008805910) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 828746454143238280) (lf 1008926169741606923) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588751548590) (lf 8043699250522946633782) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025195727) (lf 7231754255613330292744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 11811881008) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 8412697165899917639704) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150620994035402981440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 7231979435594699227144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 101166210547750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 110511187435657) (lf 94567328481320) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 7084387488397454164012) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1103503963624030216) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 108861583835156) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 119860458373196) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426767385) (lf 1103486373316771876) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 104463939911706) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539877081226) (lf 900803493189976088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 869299194305118384) (lf 7822284280641524072506) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 7453160220494521352200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 13154058308) (lf 3211569) (lf 3211569))) (node (node (lf 1333091880732508196) (lf 14630469672) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1646665) (lf 8486484168583169130568) (lf 1646665) (lf 1646665)) (node (lf 16040681643) (lf 1071931485487562760) (lf 16040681643) (lf 16040681643)) (node (lf 3514795) (lf 101166881636400) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 96762929479728) (lf 286725)) (node (lf 90067113590792198824411146) (lf 17046683688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 9371954905720602493000) (lf 44535120453641) (lf 44535120453641)) (node (lf 15168258218) (lf 5682272791614206427148) (lf 15168258218) (lf 15168258218))) (node (node (lf 900803498022609030) (lf 102263909990440) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11215841098488869093392) (lf 7822284272944942678060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978770998051014) (lf 1103473177566429196) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 6272631656766815633428) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 981884783653765174) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 139651667968076) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 134701180977188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 10335485978) (lf 3547567) (lf 3547567))) (node (node (lf 156136825323532) (lf 94568200896536) (lf 156136825323532) (lf 156136825323532)) (node (lf 1153027620096901296) (lf 9150449853951027707962) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668572) (lf 6125012661583527231496) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 13556645962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3424627) (lf 130854232637520) (lf 1335443)) (node (lf 26941055082509) (lf 1144019866924613672) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500821782538) (lf 9150611993433217990732) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718439) (lf 8781343810401557757964) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 1026915279751708683) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 9371954890327439704108) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 17249018041) (lf 765693306419363860) (lf 17249018041) (lf 17249018041))) (node (node (lf 10256632912558071889926) (lf 1008911878976176192) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356211759) (lf 126459138850916) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321755) (lf 1103490772168654896) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 882790195266093082) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181763) (lf 9371927876426256826426) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 828752500516749320) (lf 1859747) (lf 1859747)) (node (lf 3506497) (lf 855785095276511268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 1144030862041055272) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710733) (lf 8486529214475047567450) (lf 59928551710733) (lf 59928551710733)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 13691347020) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 109963645616186) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 16442933274) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227999) (lf 108861718052886) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 48929945329673) (lf 1026932874555457612) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200686117047) (lf 7822284278442500816950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008927827197329612) (lf 134703731048522) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440925) (lf 111061815083046) (lf 3440925) (lf 3440925))) (node (node (lf 55528357437477) (lf 8412616101106624823320) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219110) (lf 828759097586614280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391821) (lf 999889283538616356) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 10200743947) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 16442785800) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 136351858475160) (lf 136352327729216) (lf 136351858475160) (lf 136351858475160)) (node (lf 135254830006422) (lf 16443293766) (lf 135254830006422) (lf 135254830006422)) (node (lf 17249067201) (lf 7453367393773962166294) (lf 17249067201) (lf 17249067201))) (node (node (lf 6107160603) (lf 1144034160575987723) (lf 6107160603) (lf 6107160603)) (node (lf 1581121) (lf 9371927874227233570870) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 6124985639985762959368) (lf 15101321375) (lf 15101321375)) (node (lf 3522857) (lf 1507408) (lf 3522857) (lf 3522857))) (node (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 8265060189303468556360) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023753) (lf 7305793433487435923464) (lf 15504023753) (lf 15504023753)) (node (lf 3440987) (lf 882796792335859750) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 104465953325118) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 1026920777309929512) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 8265096220299510841420) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 7231799293808627335180) (lf 7315497005) (lf 7315497005))) (node (node (lf 352267) (lf 123154362794024) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 8043681230626878980140) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 134702523580428) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 7231862348601457147924) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704458261) (lf 1026920779927552054) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221082) (lf 126458065109076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350171) (lf 1103486373450989606) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 6493992588950267789338) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 9371720692151699734552) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 17181712606) (lf 96766150443016) (lf 17181712606) (lf 17181712606)) (node (lf 3391803) (lf 720976) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3375481) (lf 891817185193279550) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1026930672914726952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410282221763) (lf 8265123246295321624660) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 96766418878476) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 12214951990) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 837769598262853778) (lf 102266795671606) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 134700107169812) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 7453367392674450538516) (lf 1007675) (lf 1007675))) (node (node (lf 10268893331) (lf 954873081225707592) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 139653412798566) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1103503966308384816) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 12349374500) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 7527091320773662916632) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 9371981919621785370682) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426180) (lf 738665111048454152) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195205) (lf 101166076330020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 1144037459110920232) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939107644646129676) (lf 9371972933313251541088) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 765688908372852748) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 14228217940) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 123157785346106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1103492969715548186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 6272631657866327261206) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84122774184073) (lf 1008922874092453972) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034719) (lf 134705073340504) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 12349423658) (lf 3195173) (lf 3195173))) (node (node (lf 125905692565637) (lf 8265060162915189489688) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 9150539929242110165056) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 792708307113869320) (lf 15504007367) (lf 15504007367)) (node (lf 3211601) (lf 7305703377987562766374) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926082057) (lf 918817895927611416) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 7084369473998944649260) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349))) (node (node (lf 96766755176584) (lf 16643981323) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638576115739) (lf 119860189937736) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 16443490398) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105569) (lf 909809593470238742) (lf 2105569) (lf 2105569))) (node (node (lf 120407194820755) (lf 1035951068658057312) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475369008) (lf 8486529194683838267446) (lf 21475369008) (lf 21475369008)) (node (lf 17114587355) (lf 666607517010395144) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 111063425695806) (lf 3260715) (lf 3260715))) (node (node (lf 1035927981061849222) (lf 1144008871808172072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113812943986883) (lf 8043735289215570313288) (lf 113812943986883) (lf 113812943986883)) (node (lf 2040037) (lf 891787498379329544) (lf 2040037) (lf 2040037)) (node (lf 3293535) (lf 828759099868315690) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 909834889216999492) (lf 1335429)) (node (lf 12550791339) (lf 864793387331960872) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 8486484170782192386124) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 6051225687487578062860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1400971) (lf 11543085063) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 1103512759985618956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 8781388850795878055956) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 918836587893719098) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 125358956118106) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 134701315129382) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150485882748046737466) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 108860778528776) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 747687703466000420) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 891820484265033796) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 1008918473160097832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 8412724220483030745172) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 108861046964236) (lf 1958065) (lf 1958065))) (node (node (lf 385055) (lf 12886007872) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 116560447045686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 46734814781461) (lf 16442900502) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 909808493958610964) (lf 2105589) (lf 2105589))) (node (node (lf 10671546515) (lf 1026930675532202056) (lf 10671546515) (lf 10671546515)) (node (lf 96114251527134608856825886) (lf 7822257256844736544822) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761941) (lf 16443179096) (lf 761941) (lf 761941)) (node (lf 3408153) (lf 111061680865316) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 9150422813661565763608) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8043681241621995257920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382180388) (lf 7010510420318724866056) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3227975) (lf 882795692287361060) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 102266124582956) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 9371981942711529554020) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 855785093665898508) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 15033171975) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 139650460008506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716423) (lf 16443064362) (lf 16577716423) (lf 16577716423)) (node (lf 1153061708850118878) (lf 8191093041535610290198) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 828746454143238280) (lf 1117009264881107028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551833775) (lf 9150485880549023481910) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913153249393756454942) (lf 6124949611188743929864) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 108863462883376) (lf 3211559) (lf 3211559))) (node (node (lf 125355399856260) (lf 8412670144302153367576) (lf 125355399856260) (lf 125355399856260)) (node (lf 7822338331541218279556) (lf 9371954901322555981888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 909828288926007304) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 882806693175001126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869320014209030) (lf 1026904284635267083) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819226791) (lf 8412535047308448284716) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 12349243412) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 17046790270) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 136352864600136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769417) (lf 1103478676735262756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 91269800181786) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 1117019160754192486) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744817) (lf 9372062982216054931510) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587295) (lf 6124994647185017716744) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 108864805060676) (lf 3457325) (lf 3457325))) (node (node (lf 22542605918217) (lf 13422362664) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777987) (lf 9371900862525073948744) (lf 15503777987) (lf 15503777987)) (node (lf 136354878750920) (lf 8191264170624869285896) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408225) (lf 891806190613872682) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 108863999901766) (lf 1597575)) (node (lf 26941055131685) (lf 1116994970222805032) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514207752328) (lf 8486511192379956658252) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958119) (lf 828747003226963980) (lf 1958119) (lf 1958119))) (node (node (lf 5167751181) (lf 900814488306286599) (lf 5167751181) (lf 5167751181)) (node (lf 3691405331) (lf 8265096202707324796972) (lf 3691405331) (lf 3691405331)) (node (lf 5704933395) (lf 1103472078591655956) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 747678907372978196) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 116558434312324) (lf 1026922978950807610) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356244535) (lf 125359358771296) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 101166881873968) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 855785094605422618) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8265096210403906191418) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 130851011411976) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 981901273039798312) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 9371981933915436531796) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 130851279847436) (lf 958515) (lf 958515))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 126456051843126) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1103492969447112726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007229) (lf 6051225692985136201750) (lf 2007229) (lf 2007229))) (node (node (lf 1253401) (lf 954875280517398604) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 9150422830154240180278) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 134703328395332) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 96768163708966) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 9371810764144247308312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9150485886046581620800) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 747672310840082440) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 891802892078989348) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 83571943735320) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 116559775957036) (lf 4228243499) (lf 4228243499)) (node (lf 120960038027404) (lf 1103458883646619656) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023651) (lf 101164465717260) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104774) (lf 12751642686) (lf 135254830104774) (lf 135254830104774)) (node (lf 1148553160883421374) (lf 7453277321781414592534) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101165338640520) (lf 1008926172627337306) (lf 101165338640520) (lf 101165338640520)) (node (lf 9371810785588751548574) (lf 9150503894947532996662) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862875) (lf 7453115184498247565320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 12752191550) (lf 3326247) (lf 3326247))) (node (node (lf 30239321546787) (lf 8412724187497681911832) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670172896167501956) (lf 9371981922920320254016) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 7305766411889671651336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 855775194034716710) (lf 3539285) (lf 3539285)))) (node (node (node (lf 684626317392527492) (lf 1105960) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416622121) (lf 7379535393577343860780) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714443) (lf 16442818572) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 111060607123476) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 918834384642424843) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 123158993305676) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987383320) (lf 1103489671851704356) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260675) (lf 107762474844186) (lf 3260675) (lf 3260675))) (node (node (lf 1812111373) (lf 1008889885857480728) (lf 1812111373) (lf 1812111373)) (node (lf 9445602264933595545776) (lf 8043645209526441345082) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 675614716265152520) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 130855037943876) (lf 3244337) (lf 3244337))) (node (node (lf 1333088032240467976) (lf 15033172008) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453701) (lf 9150566955237920948296) (lf 44535120453701) (lf 44535120453701)) (node (lf 15235375275) (lf 81373255860236) (lf 15235375275) (lf 15235375275)) (node (lf 3539297) (lf 882802289357127728) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 882809992917844030) (lf 548869)) (node (lf 10994466657705893576714) (lf 837769590141796392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 9150611991234194735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051963562) (lf 6051207673089068548108) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1138699) (lf 105562444922920) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 9371810775139363586092) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523156041) (lf 747674512212148236) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 6493992585651732906004) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 1103503965503078436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 122056126218266) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 7379472332187444281368) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 9371810782835944980538) (lf 1597507) (lf 1597507)) (node (lf 15101313244) (lf 6493947543058389352456) (lf 15101313244) (lf 15101313244)) (node (lf 3473719) (lf 13556711498) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3473779) (lf 7305793463174249873470) (lf 1597587)) (node (lf 59926672416805) (lf 918844280247222312) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175256455500754599946) (lf 9371972922318135263308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 90169349013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835717) (lf 1144008871808172043) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1103489670777962516) (lf 1794259) (lf 1794259)) (node (lf 1153058410315284664) (lf 855785094202769428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256632915856673923078) (lf 1035933476740448320) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869909) (lf 1103492971191943216) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 91270471270436) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 6863008534118911098904) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 9371954898024021098554) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 7231862342004387381256) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1026940568519524392) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 7231871351402665394188) (lf 1007715) (lf 1007715))) (node (node (lf 1433739) (lf 14227767303) (lf 1433739) (lf 1433739)) (node (lf 135802505339063) (lf 112162668904506) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 1103472078994309146) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826438225983) (lf 111060741341206) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853262868) (lf 1144026463994478603) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200686117039) (lf 8265006136212335362102) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 134703731114058) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 11140726822) (lf 3490077) (lf 3490077))) (node (node (lf 10773096719422698307588) (lf 9150485864056349065240) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377215173) (lf 9150503900445091135552) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238163494748198) (lf 7231916385199915925512) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457357) (lf 828755801064947750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 10201686040) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1103472077786349576) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 6124994653782087483412) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 1116998273120780440) (lf 139650862661696) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1108007568218308758) (lf 16443326538) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105593) (lf 882787995705966614) (lf 2105593) (lf 2105593))) (node (node (lf 6107127827) (lf 1144034161448697946) (lf 6107127827) (lf 6107127827)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 6493920521460625080328) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 1507416) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 918828887084204072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027628456416746422278) (lf 8412634141893413404744) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040039) (lf 7453367386077380771848) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 891803991053746214) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 104465953390654) (lf 1106053)) (node (lf 11745468587) (lf 1035927976698888232) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 8412670172889455689804) (lf 48933703852041) (lf 48933703852041)) (node (lf 1639370194458083372) (lf 7453160222693544607756) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 614411) (lf 126452897726504) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 1103490769752735756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089207) (lf 7305649324896429572116) (lf 2089207) (lf 2089207))) (node (node (lf 5704425477) (lf 1116992772475125814) (lf 5704425477) (lf 5704425477)) (node (lf 855787295844155546) (lf 136353669906516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733439179) (lf 1103489671985922086) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 828752501724708890) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8265042167208377647162) (lf 13356277955) (lf 13356277955)) (node (lf 17181712604) (lf 12349145096) (lf 17181712604) (lf 17181712604)) (node (lf 3440955) (lf 828753601907441700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3408249) (lf 891817185730150462) (lf 872488965)) (node (lf 11068532859376786292772) (lf 1117002666804314152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 8412697198885266473044) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 12349177868) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 12483354682) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 134700107235348) (lf 14698569875) (lf 14698569875)) (node (lf 1007725) (lf 882786896194338836) (lf 1007725) (lf 1007725))) (node (node (lf 100615985504407) (lf 954873077803057163) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 134702926594110) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 104464611000356) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 9150404799263056248856) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 9372062984415078187066) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418382426148) (lf 738665111585325064) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227973) (lf 1071957877390688292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 1117019159478976552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 9150621011627589025888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811059) (lf 828759097855049740) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 125356808634426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 134700509888538) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544365527102) (lf 6493992586751244533782) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715094462613) (lf 1026937269984591883) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866551) (lf 8043681236124437119030) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701903) (lf 134706147213400) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 108863060230186) (lf 3227941) (lf 3227941))) (node (node (lf 94569074278532) (lf 9150503878454858579992) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311429) (lf 9371900858127027437632) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 855785093397463048) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 7453277330577507614758) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79790579942186610048679940) (lf 954846692946640920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1103486371437723656) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 90169885884436) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 16443621486) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105537) (lf 8781559988681230073878) (lf 2105537) (lf 2105537))) (node (node (lf 120409073901723) (lf 1117015861950873696) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421881) (lf 9150611981338590085174) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070879) (lf 666607517547266056) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 12751339582) (lf 3309867) (lf 3309867))) (node (node (lf 1035927981531652230) (lf 12214255656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512067) (lf 8265096218100487585864) (lf 13490512067) (lf 13490512067)) (node (lf 1876169) (lf 891787498916200456) (lf 1876169) (lf 1876169)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 107764488208452) (lf 1597573)) (node (lf 12550758563) (lf 900822184887795752) (lf 12550758563) (lf 12550758563)) (node (lf 110514274869385) (lf 9150566957436944203852) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493358686254) (lf 6125012663782550487052) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 9371846803936382615596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 6494001592850987663380) (lf 2023607) (lf 2023607))) (node (node (lf 116558434312338) (lf 981886982677020730) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953559213) (lf 126458467762266) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 134701315194918) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 112160387203096) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 9371846811632964010042) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 111059801817096) (lf 1876195) (lf 1876195)) (node (lf 3277119) (lf 747687704002871332) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 107758045757508) (lf 1409392645)) (node (lf 97318390292645) (lf 1026932871938015272) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 9150593983432754987092) (lf 14698504387) (lf 14698504387)) (node (lf 2105521) (lf 111060070252556) (lf 2105521) (lf 2105521))) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 119858981978166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133264076821) (lf 1103472078725873686) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105565) (lf 8191264177221939052564) (lf 2105565) (lf 2105565))) (node (node (lf 12282159251) (lf 1035937874518523976) (lf 12282159251) (lf 12282159251)) (node (lf 96114251522628260181950494) (lf 8264979114614571089974) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761933) (lf 134705074077790) (lf 761933) (lf 761933)) (node (lf 3424537) (lf 11006509092) (lf 3424537) (lf 3424537))) (node (node (lf 15235080355) (lf 9371783742546483036184) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 8265042170506912530496) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789637) (lf 7231871349203642138632) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 882795692824231972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 105564659515436) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 9372063007504822370404) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 882806691430170636) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115288719513) (lf 109964048269376) (lf 106115288719513) (lf 106115288719513)) (node (lf 14966907031) (lf 16443113520) (lf 14966907031) (lf 14966907031)) (node (lf 1153061708850118846) (lf 7453232285785140805654) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84122707067016) (lf 1144030862041055243) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200551833759) (lf 9371846809433940754486) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913288357382577569822) (lf 6272523563778688778248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227943) (lf 111062486171696) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284114751620) (lf 9150539907251877609496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 9150611986836148224064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 101164197216264) (lf 15503777959) (lf 15503777959)) (node (lf 3424597) (lf 909828290939273254) (lf 3424597) (lf 3424597)))) (node (node (node (lf 84122371432581) (lf 1035911486239457304) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 134699301863432) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 104463537258516) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 837769595577647158) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 139651399532616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287234073) (lf 134702523777060) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 93468823470106) (lf 3195139) (lf 3195139))) (node (node (lf 981886983952621706) (lf 1144050654123114616) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557171377) (lf 7379562422871689527354) (lf 106115557171377) (lf 106115557171377)) (node (lf 9371954918371161129118) (lf 6493929528659879837704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522861) (lf 111063828348996) (lf 3522861) (lf 3522861))) (node (node (lf 26940786663433) (lf 13690830888) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 8265123239698251857992) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 74772696924168) (lf 16040878283) (lf 16040878283)) (node (lf 3440993) (lf 855785096081817648) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 111063023091786) (lf 1204363)) (node (lf 26941055131661) (lf 1144016568389681192) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 7010456379322219577356) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017446539126980612) (lf 900814488306286603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 9150539918246993887276) (lf 3959840803) (lf 3959840803)) (node (lf 1745107) (lf 1103473178103300116) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 747678907909849108) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 126458870415456) (lf 35738356244527) (lf 35738356244527)) (node (lf 990912328639266970) (lf 134702523875376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 101165405241370) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7305703376888051138596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1008922871206674472) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 9372062998708729348180) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 828752500785184780) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 13422911560) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 134700241387542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 828747003898052630) (lf 1810621) (lf 1810621))) (node (node (lf 13745439023113) (lf 981896878281670732) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117051) (lf 9371783759039157452854) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 134703328460868) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 12349390886) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 7527172385566955733016) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 9371846814931498893376) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 909817290051633188) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 774702701744422923) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 119858310889516) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 630578722877046792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 15301640203) (lf 5435957261) (lf 5435957261)) (node (lf 105565532897432) (lf 123158187999296) (lf 105565532897432) (lf 105565532897432)) (node (lf 122059885166742) (lf 16443228222) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249067257) (lf 909828289865531414) (lf 17249067257) (lf 17249067257))) (node (node (lf 101165338624136) (lf 1026940568519524363) (lf 101165338624136) (lf 101165338624136)) (node (lf 9371810785588751483038) (lf 8486457137089800208438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025195679) (lf 630578719991365640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408169) (lf 13154844740) (lf 3408169) (lf 3408169))) (node (node (lf 30239724216359) (lf 9150593950447406153752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9372062987713613070400) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7453340364479616499720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 855775194571587622) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7379382255801213173892) (lf 327691) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605737) (lf 9150422824656682041388) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 1103472078054785036) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 9932767252) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 125358016593996) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 1103490771363348516) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 108861986488346) (lf 3318163) (lf 3318163))) (node (node (lf 156136825372692) (lf 1026904284635398168) (lf 156136825372692) (lf 156136825372692)) (node (lf 1153027620231151800) (lf 8265006138411358617658) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 675614716802023432) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 111063962566726) (lf 3309873) (lf 3309873))) (node (node (lf 1333091880732508168) (lf 15301640232) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933166964805) (lf 8412724213885960978504) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973761226) (lf 7231790286609372577804) (lf 15973761226) (lf 15973761226)) (node (lf 3375461) (lf 882802289893998640) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 891817192172601406) (lf 286739)) (node (lf 10994520702001000833034) (lf 864791188308672552) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852101) (lf 9371981927318366765128) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693645) (lf 6272568601973985820684) (lf 7315693645) (lf 7315693645))) (node (node (lf 106507) (lf 109960223064104) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 7527172396562072010796) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 792710508485935116) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 828752501322055700) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 1103478676869480486) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 6125057707475405668378) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 7822194189957278826520) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 7527172404258653405242) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668572) (lf 90169080578056) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 122059347443786) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3539315) (lf 882809985938522174) (lf 1597603)) (node (lf 59926672416781) (lf 954873077803057192) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410416455883) (lf 9371981929517390020684) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 91268860657676) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 12214919222) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1103490770289606676) (lf 1728707) (lf 1728707)) (node (lf 1040507) (lf 101165002588180) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 1116998270033264704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956079) (lf 139653278580836) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869901) (lf 134701986218032) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 93469494558756) (lf 3162391) (lf 3162391))) (node (node (lf 87650737709102135901454371) (lf 7084369463003828371480) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 46734412161093) (lf 9371972912422530613306) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162520133) (lf 7305649318299359805448) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 909828290805055524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 1144034160575987752) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551661581) (lf 9150621008329054142554) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007699) (lf 747674509863337996) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 116560715481146) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 765696606900404250) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544902529118) (lf 10066984982) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056275853262856) (lf 981901276328181844) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117023) (lf 8412580088802280210486) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 16442392656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 11140792358) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 9371846792941266337816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012120989734) (lf 7305703361494888349704) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 7453250308979743342630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852274697) (lf 819738704125280280) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 139649520484396) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1103473177297993736) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 7010438369321756573716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456909) (lf 15436177510) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261784) (lf 112163608428616) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332287332425) (lf 2007120) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 7453376400973216923670) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 1026943867054456843) (lf 6107389979) (lf 6107389979)) (node (lf 21475369022) (lf 9150593966940080570422) (lf 21475369022) (lf 21475369022)) (node (lf 140202833862815) (lf 7010429355525432049672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 14899675230) (lf 3195179) (lf 3195179))) (node (node (lf 819750800901554310) (lf 954857684640038952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 9150503904843137646664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 882780299124572168) (lf 1892553) (lf 1892553)) (node (lf 3539291) (lf 891803991590617126) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1071961177267748926) (lf 1138821)) (node (lf 11611234467) (lf 1116992771199516712) (lf 11611234467) (lf 11611234467)) (node (lf 12101460473106039095364) (lf 9150539935839179931724) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 675616915288408076) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 136348502523944) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 1103492968776024076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783927) (lf 738671708655091732) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235091) (lf 1144014370239397942) (lf 117108257235091) (lf 117108257235091)) (node (lf 846779546229620890) (lf 139652204838996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 1103490771497566246) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7010501423015074758682) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8412616119798322495546) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 104462731952136) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7305658340891777351716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 104459510874174) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 1144024264971190312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698520779) (lf 9150566961834990714964) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 104463000387596) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 12482723851) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1103503964429336596) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 891794095449096212) (lf 893021) (lf 893021))) (node (node (lf 10671562903) (lf 1008916276754251848) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 7379535399074901999670) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 134703329247300) (lf 794717) (lf 794717)) (node (lf 3293463) (lf 107763145932836) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 9371765728147973521432) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 7527172407557188288576) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604253569890156580) (lf 8781388844198808289288) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162439) (lf 7305793448880598712356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 1144050653250650152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 9371981940512506298464) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 792710505600253964) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 14630469643) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 126456320278586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967005383) (lf 16443015204) (lf 14967005383) (lf 14967005383)) (node (lf 140204310388959) (lf 828752501456273430) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462601) (lf 1026937272601968724) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866543) (lf 8265042165009354391606) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 76974940848136) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309861) (lf 111062083518506) (lf 3309861) (lf 3309861))) (node (node (lf 125355869642914) (lf 9371864807339775852568) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377182341) (lf 9371927879724791709760) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 882806691161735176) (lf 16040911047) (lf 16040911047)) (node (lf 3342673) (lf 792724799788285990) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 1008889888475185176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 8043600165833586163756) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1103489669972656136) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 91269397528596) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 125357748158536) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48933972287513) (lf 1103473179177041956) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 82469278318614) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073868947) (lf 1144039658134208523) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421873) (lf 9371972910223507357750) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612367) (lf 82472499068936) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326251) (lf 12751405118) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707295297670) (lf 12482723880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181639) (lf 8412670170690432434248) (lf 13893181639) (lf 13893181639)) (node (lf 16711983305) (lf 8191246156226359771144) (lf 16711983305) (lf 16711983305)) (node (lf 3342687) (lf 792726998811541546) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 999906881764573252) (lf 1204359)) (node (lf 6862972516324592599178) (lf 954865381221548072) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 9371927886321861476428) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740299874350) (lf 6272586616372495335436) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1155085) (lf 11543863340) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 16442884116) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7231871355800711905300) (lf 2039929) (lf 2039929))) (node (node (lf 954846693886673028) (lf 1008908580441292858) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565801365676) (lf 136354072559706) (lf 105565801365676) (lf 105565801365676)) (node (lf 999920078253867210) (lf 1103503965637296166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 828755800259641370) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 9127460872) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 828755800930730020) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 108857557385286) (lf 4630618117)) (node (lf 103915728511147) (lf 1117004865827602472) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 9371954912317672259668) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181819056) (lf 9395896332) (lf 17181819056) (lf 17181819056))) (node (node (lf 81605370723245044590002182) (lf 12886040640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 123157516910646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972254741) (lf 1103478675795738646) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105533) (lf 81369766690836) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 1144024265575612488) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 8412553067204515938358) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305051) (lf 1103492972131467326) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 11006574628) (lf 3490073) (lf 3490073))) (node (node (lf 12013887651) (lf 7527136356769936703512) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 8412616123096857378880) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789605) (lf 7305658325498614562824) (lf 15369789605) (lf 15369789605)) (node (lf 3293511) (lf 7453376408669798318116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 120960038027460) (lf 134701181263908) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007251) (lf 909828289194442764) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 112163071557696) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577716375) (lf 1507445) (lf 16577716375) (lf 16577716375)) (node (lf 1153061708849987774) (lf 747680007421476886) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 101165338640532) (lf 1144030862913814612) (lf 101165338640532) (lf 101165338640532)) (node (lf 7084410014100092207262) (lf 7822338321638029361206) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321435) (lf 6493884492663606050824) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 11811815472) (lf 3260711) (lf 3260711))) (node (node (lf 125355869642884) (lf 9371900836136794882072) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670170696942895236) (lf 9371972915721065496640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 101164197281800) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 101166210482214) (lf 3473749) (lf 3473749)))) (node (node (node (lf 110511187370117) (lf 1116976279532273688) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583343) (lf 9371765739143089799212) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 134699301928968) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 864791193341919286) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559987) (lf 116561923440716) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769369) (lf 101166076616740) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 12349292570) (lf 3227907) (lf 3227907))) (node (node (lf 981886983751221386) (lf 10200875032) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 141300197695665) (lf 7527136375461634375738) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 13153992772) (lf 3178801) (lf 3178801))) (node (node (lf 26940786647049) (lf 14227767336) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 8412697192288196706376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 999873890375893000) (lf 16040878251) (lf 16040878251)) (node (lf 3490145) (lf 101166881570864) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3359091) (lf 12348751952) (lf 1335435)) (node (lf 24741897609229) (lf 954868679756480552) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 9371954907919625748556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958095) (lf 7305604284502109274124) (lf 1958095) (lf 1958095))) (node (node (lf 95117487743109) (lf 954857684640038923) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959840787) (lf 9150566939844758159404) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 206716307144792) (lf 8191102047635353419796) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84022336846697872777953286) (lf 1144016569262653498) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244511) (lf 136354475212896) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 1103486374122078256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 999900282681540634) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9371900854828492554298) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 6272631650169745866760) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 792723699739787300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 1026937269984591912) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 13691314252) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 139650191573046) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 134700241453078) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753864720572) (lf 91269531746326) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 48929945346069) (lf 1008918476045942860) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372719) (lf 7379562420672666271798) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 134703462613062) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389))) (node (node (lf 24741763391523) (lf 7822320290746845429784) (lf 24741763391523) (lf 24741763391523)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7231889363602151653384) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 8781559996377811468324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 123156845821996) (lf 4228243495) (lf 4228243495)) (node (lf 120960037978252) (lf 1103463281693196296) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023603) (lf 909804095912099852) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 125357211287616) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830104726) (lf 12751691838) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105599) (lf 7453340372176197894166) (lf 2105599) (lf 2105599))) (node (node (lf 1269787) (lf 1026940571136852058) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 9371900852629469298742) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321423) (lf 81372987424776) (lf 15101321423) (lf 15101321423)) (node (lf 3424553) (lf 13289062470) (lf 3424553) (lf 3424553))) (node (node (lf 56628540153895) (lf 9371954879332323426328) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435608825923) (lf 7822338331533634011208) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892581) (lf 855758701360300040) (lf 1892581) (lf 1892581)) (node (lf 3359067) (lf 7305793449980110340134) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 1138728) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416572945) (lf 9371783753541599313964) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714439) (lf 738667312957390860) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 9932832788) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 126457528238156) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 1103492970386636836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 111061009776666) (lf 3449251) (lf 3449251))) (node (node (lf 156136825372684) (lf 1035911484024356888) (lf 156136825372684) (lf 156136825372684)) (node (lf 1153027620231151792) (lf 8412580091001303466042) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457348688) (lf 84671522357256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 13288210502) (lf 3359031) (lf 3359031))) (node (node (lf 1333091880732491784) (lf 15435874344) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 40136939708425) (lf 8486511190180933402696) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761194) (lf 7453151215494289850380) (lf 15973761194) (lf 15973761194)) (node (lf 3391845) (lf 891809488611885104) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p36417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0635a86bd06f50de61c086b706f11f063cd87c0a327010c845407b808201ea8c8c5f105bd463e0d4827500c217440f4518d87e21382391c0b70e46205c3f48552a24b4494104518980ba46228c5c575033613828c4c04300fd461e2f3807ea30b038c23380b6a3071c8c05b5121829e448237ec2190df9460620b807e8ea31d4404e407b829601ea8bad1010e0d1c7605b91750e39420e02a9082a1cf0964873517f8f621ef641d87bca2fb024c13280d48f930a4406a47af8f5e20e43e48492a2f710242465179855e0002392c02d0139186605b87250fda206430c5177a23a1da2841c1f52106439a390c721016d45d641c87c9091d43ae87580b68e431c8488e8070a2e71b142aa51718d8a0cd28b7c5df03a545b688e87cca2d71c7405b51698bbe073a841d0830509208642088210ca128161908a04a1e301540f9803100d91d661768330800f44743bd400180aa00043f6875903c6001c00190f080030154387872f00011e5640b8794a2cf086414a50fd870e119400580b721fa1bd23b6c7ed0ed91eb641487aca2cb06ac125516381ea44a23dcc79b0f711d463a880b6a2c3012411e915f835607328aec71f016d456e89f836aa2b3039c14a5157851e092a8aad11d0e2d454e079811ea2a309a41ae42038116080a8a7c19505a51d863b09134a29b44e441951358cd644d23b0c7611065452e13e836aa2930c841b24761903a1d840fc5147909e1e2e420878aa28b205c3b5514381ce090414a5141811e039c1208756a27f20bc3d0513d8d3644ee358882d108220fa89cc81d0ec144c60489130a22b02f40649114a1a319ac24b84f10a4a4342380c7010fb144de848857ca26b19e434d50f3a1e61da23f0c8410fc142de2a284dea103444c3b44789a16e1e22417c831105d1f4e39280b68d3b19ac33c869d092e149441684bb0ecb21043e942818eca420414050bb86ca42ec3c45133832a0d82898c0f702ed44be14c832b05e1212e426884b218944b62408574a257039437e512980be06641618138a24f0814892c0b721fa1d9a891c8390ec94486072807aa23f20a43aa511d90521c2a825c05903ea412a090c0570241415e42687888ef31d9c3bc8282a09700bc036471590761c523bbc7770505207e32886b120ae207a365d04b0d95446e335904b21891c16382884b2159443e3a9910d90761d9a3dbc059222d1d4638e88390e251bf6047910c8de71d443ac86f30dfa1c1c3db910ea2331c8405b510fa21e01c23d9c8290f65445e0d281e4800301b4000811e8ef320ec3bc5115808201ea888d111016d444e414872aa2231c8c83b811e8df31be439581268efb1bf43be510f800a0f9a393c8390e4d443601f80a6a1ef015c87b510b827601ea872c06d016e43943835109829e1382876d0ed0ea1441e0c3811ea20b20e43a8510380ba01ea880c8390f5d43fe05b87210df21ecc1f250fd90761c7a875d0eb0e4943ee1b08269070543e605e8294a1ef03cc87ac0b70e4243ce37c872b02411d5e02480a68e5b1cb440b8756a1e3047c03690ef8e4e43b641c8706a1d7078c874c6fd0eb1075e01f807a839f073c00981d682eb02440ba50e7834a078a3bbc0b70eee439641c871ca1c702f405f83608103017404050e18cf2433c36450df802a009c0e650dd8d92412e4258705107b20f43584179812205e21adc67920950d661ad80cf06b1436e068835ca1b31b7c31186d4a1af1a5416a813105460b323c3c675077e150426247038e061e1a86ac6750d49434e0d981b50ccd434625d87d90d3a1c063808834a19f212c382882b0d314336297857ca19704c416750c98cf61a62863c16702f9431633c90aca13b42743c446ff905e1bfc3d08364a18709e41b250af8d6215fc857883ea1831a2433886e905ae1a9285fc7f70e021e8c1b350bda0de00a285dc7050f3942e634086caa16f1c143ce8366a16b0d9c15a90b38f3a1dfe426877ea1631f4c857c8410fe542b635386caa15719ac33e869aa153077c15950a78e861f5641887d48fbf1f7c426873ea14b1a1436a47378e021cda851c04d03a142863f287f90f1d427e42687dea13b2134415509b8dfe1e0c15a48238a0619443f1883110454266149828b01a9425e13782168f5315041e484568de30ec400587a910721bc284ac53b085e115a849c57b212320bc41887f4a11f1a0419282b2a11b004401283d2835b06b40d5830ea1170174074807aa11303e4089505d872a4172843c0f502254216089802303a5420e3a8908190721dda83fc313061d41f605e80c10aea1a34270507b862a1afa83cc0630d220fda83bc8170e5941d603184770ba70fdc2e585d30ccd41ce33685b320e31ac44008831108541be0d681af0ccd137634884dd00c611dc1fb506d89020352835c53f08b541a632d866109bd419e2a4857ea0cb14fc22f50638ce21a14352506180ba03a403f505f80ba106403f505d812a11dc21b44e389c6197426e505b8d620d9441f88410f3d41662688156a0af213441e50558362085a829c66b0d3616b441687ff90821ffa828c22d0ee71ac43b9881d1089413e29f86bea09b148c281504b8d361b24824c82b208f21344255045820605ca821c66b09e61a7a820c66b0cfa1a72251c4a1094600a281fc6ab05320c6c177503d836209b40f7503b83be07e234cc66b0d31) (ReplayFast.packedGroup 6 0x1ca0b0c28121c23ccc02480df1e86069402c8251011602dc73d904b0e0e441489181e3040a0824156821905d2058405387a7017e02f41b08f8308d2119c7c486d11f0d467e83781d4a33b4474038519b88fe461e1c683f6a1c3037c128821b21c146162328f7ca30309dc36942818502038c7c146fd9cf61bf476251638432029a789c68d0da51bf6078812085033d0c0d2825101161bf471a8d95043a0814140876906c6447c0f182ad1db6458c789517b833245de07a8138a2e7061c8b5c0f30241458e0a88f608dfb3d0c0d28d950dfa1de28a9c1cd035e180a897c6d104ee0d7a890c1a50ef309443bc511ba0e216c288bc5b907ad445620985d2a0c320e483081130b6e03ec33382c50d420b8a877c38d07ad1ea6023811b022602b401187a903a943860d18031040a45dc03650b985860b723bcc7790409421635890838f4a0d9a1c8c3930722199a83ad0ef220d418e36e9062a09b1b8434685610da52136383872702411d363a68768816f02dc7aa48498082440a05bc0b71e9d081e41387f70af502de77f8f43016e0ab40d28253040e21243b4911f03c607d40f8876b0f2a36547b08f6b22160d8c76d8f3302a2010441c82e70bde0202424c20510920874710484984120814176821d1cb9081e1038f54908f03d43c9c14d0225081e1038f4e85a31a5416942079e86081c05b8f6b05a207d46ca42d1834a094c15690e70ea6443410482ed1dfd049e8898126840f3d543c982071ed50b26164865f05a10a0612882808ea3021c3a846cb8d4e1b2a2e9c0630ba5211612990828de7016c37944dd89ba137a421c39520e92106070917a907f11d48b9483b8d4e446a1adc6a706b520e60269084906301748c3482980c646020ebc0e903ad1c960438724904b1aac897481d809a073240dc6a721c1206635390b880e30154038406d80aa01b2037c05500dd01ce02a80728a0b1aa428245018d5214022d7c66d0b5d16c633685b083c701640f1409d810e0272102c08b040905a6044816887cf016c1f34421811a10821f2c05b07c90fa602d83e883cb01640f2412780ae049a091c0570245049602b8124823f015c08f441f811a107a211c08d084512fe33784be897b19bc25e44bb8cde12ea104c08b0411109604684248d3719ac34d46c78d4e1b1a177c6ab05dd141e35485068a071aa4281480f8d52413217ac6ab05e90bce35582f285e31aac178469f8cd61a7a25cc66f09711b2635386c88d9b1a9c36645b38cda16ca2d5c66d0b5516b633685ac80f7017c03d480d906220323c1c8310f051d7e418875e8e6b20c439a4801906220023fcc84110491f0e42087c28ee321043b8474190821d0237bc8290ded1d36414874c8f4f20e48b547a58f4e1e923c8c7a70f211dd63d387748ec71e9c3b147478f4e1d1a39cc7a70e711fde3fc87f68fcb1fe43f247d98ff21f623e3c7f90f8d1d163fc87449013207440747c5903a1f123ddc81d0f75200e40e8802834f21340d347ef909a20223cdc79b10351fb63cd87ee8f9f1e6c3e7460d8fda183240bc7ed10311d3e3f6874e8fd3205c3f447dd902e1f7237ac83b0de91eae41d87aa8e9720ec3a546b190921ac2413c8470d61209641f86b0902b2114358481390861ac2328c8270ca11d2641286508c1b205430646fb902618320d3c749034d002e37d800a8def1bdc00546f58dea002a885c2ed0312096c19850e780b2439a883c0f300ae441a86ac0e5007e440a84bc68721a942260499096a0c30134844505580a2417a21bc095086d02b604780ac83cf01840f341ef80c207ba0f5c06103d507a603081e883db01840f642178126085a822c09320a9131e33a84c687ef018c1fb413980be04e203ec05d00f9020e02e80828153023c05440a7811e029a055c08f015516ee33985ba899b19d426644c98cea1322262c6750989132e33a84ca80ff017403f46a58ce21a9281ec091208905ce048817282e302440b84177812205da7e3c14d22c51d9e02190608eab018481e471f8dc21afa05bc0b71ed50a0614082048e170164036802b022502de7aa80b71e9d1be62d08028816f3f1c37c870b1e863bfc02f80b71cf605347b0470b9e863bfc0d280590116095402f818905da08243b3883b0e3e02dc73d80f50272066c7c391851f0502de12a808b034a0bb4104876710761c7c3b488290eaa1c2c37b818900b203c46ca80df03ea00bc05b9117001601c423085bd070a0f841fc83f71ef9412e06f904aa1e71bac2c14fed862a091a7e6c6550c053f1e37c87931dfe3d8478c805f029e04e488a8eda9e3303d476dce3502f639ea3c9cf610eb300fc02f91208df31be47b546fd81ca1bf2395c1f105051be63958f191f9a3fb476d808903120bb4079805904be069415786f88e573d0c7a78ec51dfe0abc0c681a50116095417682090ed21d9c414883b0e561e4c76a875902760d8c789c2dd1ec1081e1038f4f1e263bfa7c8c03f01ca01748854f13834a022c12a82ed04121da4414872b007e039402e910b1d8a3b560c48059055e454a103cf13007e039402e910b1daa03cc02b81891f8e0bb4072825521e6081a3abc5b907a91cf6044873c840f022c0478209040e068c10c87571f211be610486f90ed11cf60b4873d041146662ba9197894a14728cac61d228b1b7c36c473da28a1cf23cbc7ed0f2d)) (q (ReplayFast.packedGroup 6 0x440e64ed58a7614723a4c5c310121d22762c04b01513ad602681d281e303c47904e4f81c2036406f8e4e87cf0f9c8ba80709cf719cc0e94e618b3617f271ac03307fe0f9c8ba806e9ba700fc0544d798ad2213625285169093064c07e81708a27144c81e458b8d1a1b522c2c58b0d6a161240bc0e90f2b011482f476b829a04e239ec18d055e047a1f1c4a50a6e155c28b41d781ba00dc222809c81e305c40ba81030a2d00ee01d8f4e8163022402c825f031243aa01dc0f107c63bfc058803b03ae21346e980f101ae212405841d783ae3652078c0f11dfd1be6018807081e300ec0588f4301e2205a199c5a30df103c639e80f106663f1c7b0473da35a069402c83330e7a3dac0d28059236235e239ed1ad09aa46146bc8f6a86673b140a08f8481e301640d2825901e23d8475a813b21723ad48d68f6b1af246cc2308eb500be39ec0bd8f831c6a11a404780e71f1209ac06a40f19ec20dc41b18eb5027646b47b582ed1af23b54104819b0ed61e541998e6101e21cf42a88f869cc339847594ed586c6017c1768d79041211843b5879522160ab409c801d00223c6407380d5050e029a75acec5027a39ea730c4671d69205e40b8d949cbb090c35f48178076205c05848498276212240bce5d0276205a72eceff1f223b6a0ebc13b00ba075c76d4df38d1e1b4a6eec399072e199a6bcc08b04b60bb4892481781d2212205ac53f08ad02c67a780b501620f8e0708f8281633bfc05a8f4300760f8c0588d95234a3d8237ec49d098902c676d8d951ec209a40d280af0162035c1b88e5d052a0864102876922261bf21f1c03b1e8602d440b884d1ba602c406b8ee700f60f8a426d1a51b29205e7a180b5016200ec0d28edb1ed60bb4104876922263b5476291a71b290f8e0d283e3034a37746bc82ed1daa420410443e39cae44ac10c82050ed240248d48edc8317068487890ed03c502d67a78f43007637cc1f18eff1ec2205c0c580b5030a09a412c81a506e246ac7c382c3236e0d7c17486c10da208247c4884d0edd205e12c81a500b23ef440b8f609cbf104c1fb48179cbe02f4730837104d2022c3e991190eda205c889820905d246dc1ab835d055a1b0488386170c663bb2730cf8308d218cc7c44e5f86e209a40458295043208143b4910d0eda44748ae87191cbe00b4392806f090a3e0a72fc6331cbe11a47304fbd9f7a3d827dfc05f033203527decfbd0e0e09640d29123040a0864073826906e20a527dec26921e23ef41b891411f4d3ef60738259034a022c02c9143052a086431982051f7a45ac7df43e387c63bfa893c3750d7d3ede34686e10ac21b5a7d8c40d00de1ede38887cf09250f8e7b5803b1e8637cc1f181f30f6e09640d282ed04121da48898ed51db63b147998f611dbf01344234ed1833604e23dbd1411e650f8e8d6803b1e8637cc1f18ed08e1742cc1b243e387c63dac12c81a505da3c641048edb0ed24474036802d1cae053438543e39ed609640d2808b00b20bb41048769221a450488e911f22ba43c403680730f6e118401983f907c616f47d891871f6d3b4612c81a5235e3b7c17682090ed24474878806d1da200b489351afa35e096400082af1ed5449e8a08e0c9be73d0c01d8df3224e3bfa8ddc62f0da546960748160a24f46948938d94a2d74434234915ca24f45ac89351b98c3e18028b5d16b1ec146168c28f82a2d7025c8b55127a24e469c03d8edaa36f0664134837105860d5a8dac61d0c01469e72e8f60a24f449c72b916b9db605860208160a24f449c8d58259034a469c10c82050ed2444c8b58edca24f00fc1348259034a01641b8829500fe08648938204a357061c76251278ede1f3c1fc803f015210e47628f83030e123c8938467033a3e1a893c05d0116023c89580d5043211848934df3807637cc8d2c0e91b2937ce77f8f431be63b9e04b8259034a3b6c6ca8f6b05da08243b491131daa01ec7624e5d80ba053c0eb4df39e8609640d2808b00b246948d68e5d1bba356c176808f04121da4886911322ba3b542308d7900be03540cd8df308ce37c272ec259034a3b9c8d58e5c9dcf46b412c81a5011601648958219040a44348ae8f6b00ba023c23080d5034a09648958219040a1da48898ed51dce46ce0cd91b19f06119c7c34ee7807e3bac23288291dcd46be0c481871dbd46b60c48f6aa3573b6c176807b041238343b491a9a2263b528d3d12b1b29469601d826b0c01468e0ce8356a343150435f506d86be0a84187433b867603523a6c19d20d9068e0d182050e9a071a8c0c59b0c051e1e24e8786a2430e1c1f250fd8c3e0352870c05107a541b613b906ca0c3165430150558a82131a7bec02703a53dd6090800ba0ee002a7aad057107921363cd86168ef3009c1ea403b9eaa00ec7a746518f22194201dc03b1dfd0a060d681cc82c3054488140b7a3020d5a01dcf43016e05840f881f5007633946ca8f331ec2010c76d815120c1049e0c380f3024d00ee0fa81f1034a0164128808b1b2a3ccc7b080e5007e435403f8151029e415420b8e7b1d8a3e0c7ba8f7d01e2061c071803b21f905867a181a50502037c0b087791c691ea629a90848ef308743bc41618502037c7a181610276213473d91210432086c3d48f32909b050c7c24161850202dc0b08f6101be3e147e38ec51f0603cc0c3840d109a) (q (ReplayFast.packedGroup 6 0x12ea490c671093a1a1c8e2911509c1172604a80910a721722486c3e3120522ae2b085848f1f385c1118f148f1b023c04980911c263c2410e8f0a8b93127c28e41d59e0e0abc75d40f18186007409c80f11156075416d88ec83ab22ac06280c3116203c42e4878d06c21b8c91d868d122e24344b082990a52059c178878f0fca075432086830a0625cc2a286230da5075645885c901e2030c4558917121a0a64062878d06c248ec0ea896091ef00b4036478d803a030c3c648bd8a8a140a455c5c9117922163728f668b9303c4458801d018604e4062801f0632491c490816712ea23dc34689270ce21b7485286d709a2079c15586670b923bd4455831b110a077c4924ef581223bca493c90d0636249a4bac0f1116225d437486e31de925d645880c3003a04e407883191cea243419589751eab1a347904cc78d56024c04882f5198e3d52924ce7b0499491e00e80c3027248bc91d86b511ee39d477ac90d065625d273ac2db1ecd24864b08903245a0c6c7b382db1241243e40a88030b5503c60788e7506320254049890f1dea491631986009deb1af435a837e9253024c0488ef4921f22c473a8ef911ef24a4487832111ed24a618d832b1251490e4b2832b120549062c98666a47f003c00f81d2a47b0ad491b869aa2af023c0499156928741844a1523b812a024491cc4a50ad6147a87fc6ab0ff139d606280c301e222f473a8fb786c23be604a8093236939d600e80c3027238bc35e86b5029a0df245ec0c3018a0d5c00e878d827238bc0a68f5a83ab04743c640f1818648bc458811d018a03c48db88bd12060a6487f8e7506320d840ea92271d4719f491c41d58dc6075273ad22f120646dc717832b12ca3edc913923b011e024c1768e4b02f63a8a717c08f1df239d40bd8e2ea1ff22c4481811d21fe248284dc78b0f013be60488ef8917b470445e48cba136214245ec0f1116223640b391b7117a232a91dc0911e0548e615a8699246f1c0c41b52358ece0e0a3c6c16705e2426c3c648bd812213a478140f18186007491788b1027203140a680f106320d841ab86e303aa2344919849d098a3d94455866b0d560a6446c852902ce13cc17888bd0f220efc1e286b11186181c46f5233803a003c08c52298cd61aac29181671eaa0bc20eac5610b0d03c691788d101e222aa0b1c0950126182491440f1818600744588139029a059c0b180c3003a04e40a680f1001e0c5408c849d098a02440498f17011e386c007801f112e026c10f88c31e1a0f240ea40f181e200740618139029a0df44558163a45e058c45b49238a8a0cac41d40f1a45e03c400e80c30272053491981630dda1bac49152338dd6241a918c5490a0548b618d922ca45f0254048919681e315dc04a801d018604e40a688b1018e003c0488119093a147445588d102c6059c45b86e311e64664195854901e148b6490832b0dc62592915c02d00de45543925229a0c2242a913c94709d2256a87fc67d05320c6c85a4f678d0e1a9278dc315051e0e0a752d1d9097138e630e8636923f19ac34c882d0ffe1fe432285ac922f1a1c37486a4922b05ec71c43239e36394c0bd8ea482c73d6c18d89151e3a058c42c8095011e02141918325123e3edc48b8e2d1ec205ec27f8e731ece052c26a8d8d1eca3d7c06c84f3071611ac87f4f1d81223bda72dcea71e3a05ec72d522584da06c40f44a3f84ce4872513ca3f14620ea4513522388fa174a910c1b70372199a90fc7e10fe615f290ec1a903d1397e1c68e5e87d316fc1f441c583e606840e2521b81be03847cf5219832a0c140b852178cfe1b2290ac265046a484e0d582169097212c4155211894e134c1cc8666a41b017c9064dfd887e10ec6fe520f85ba1a92906c06309c50ae623f86d285630ac432182b8a417013408b520984d20d5a903c269052948163fb8826a407024c13780d4a4031e7c1b350f580ae43d28ffc21d034a080a8fec0510b72074a8fdc6e10da547e62ce86930ccd47de14683150146092a1edc47707b547d60ca830504de0d5a8f9c33705420c22824c32b2082412485651f1a08e1b1a8f7c53d0b1947b60ef8fd0a3d716442d651e98fde1ff28f3c7f710a947963ea8850a3c714f435f51e18a7a131208dc0f702e1045608d80110229477e137835e87b70e541fb43d187a200541ed51dd8dca1afa8edc04b08a20e3c1e951d98fb2209a8ebc5490a4615f28eac539093e131a8e9c7650ffe16ac32584b8a3a314c41d6844aa39f127c26551cd86420bca8dfc53b0cf216542178517237e17f28e5c3c90995472609891c78d2a1392166c6950599471624e84c8a3871bbc2c151c18dd616328dfc60f237b151436351b7893a131a8d9c3c90b7546c621783e2a35f1a5409882cca35b084483f51ab8b2a17f28d4c3190615469e29d842f0a2d46963a28826a30b1a5409884dea2d7424434c513b8a921412899c7d9106a1a62892c6790d31444e137835ca21720b434c50eb8fe61fd43b2882f0976190434c50b9874216aa840c5990b2e00a282fc4a50a311f2614487c8a0130c4c35f4ee78a4a3b9a7dec62701a93e4689f83669f131a3436b4f8786320d9a7c2d0570e7d3e0e10885fe9ed715ac36b4f4f84220c22790c61d0da93c6689d86989dff14bc044808702fd3bb63f1882f0d313b9e24b85069dbb09bc18291329db7) (ReplayFast.packedGroup 6 0x25ae0308f4690cf1a1c8c6806100be017400b800d05b6219c4978dbb1dae218409e8e9d12a3241408b492f802e00344828117125621bc43684e70be221a2495c06100be01744958d7302863992495c06100ba050409f8d6290cf1a1c8c682d705b6219c42d890580c6017c24e84e090b7216c2f488ff10de21b4273886891ff23fc27784eb125d23fe4a484f51255216e42d8f55120a13ac4a881df11fd241648281df12d53d5644584eb1111219e02e8df5231a219c02f8ec890cf0b5c16d806300be005c00685e510b604f434384e1093a045c73f485b90b63d54433518da41a0334064806300be3d9c36e85750d0e460625284e0a2a7017c8a98f6522e30504760515780be44548a9c05d1b194456739813d1d8143668f887f09fab1fdc297857a9fa70c9440c8fa786ca3e6e3d288569eab077c43a4f2786220dfa78fc1f503e63e6a3dac50f086d1bce35d9248800b1c343da840307ca001403741e58de6079278ec187031242d23dfd0b306cd1eb6150831306151c6e1c383fd07c911b60d0826103c9027606c846d09fe0e24220841f0f7e1f0488e87ad0e3601c41d981c301393c5e8ce87cc80fb00fc072807c9e23005400d8021004e128c2644ee588c610ec20f83b10f5a1efa23fc47f07ed3b3e36f91ba9d7b114475dc38f086d392634786d49c370cf42b581789c1f434c0f34e0b8322098c8b84d7980ae063c3e94cc78a76109c6bc497581ca01fa4b8c2050ede1e6c30a4969879e01342dd49659f221a7a4afc5610dc2160a4adc31123e5255e4ce810b1611253e41687ff0b55208e29486a90532059c41147df8fbe05fa4a5c3110d7d251e311868b0da5250e24e893f8d2a199a48dc607123524f6377907a9277010404049238d2a137a48ec4a50a2e0f6c272491b875216aa489c3ab23a512ce32584b30b612436217845c91eb165410685fe9133182c04d8883902a1f1422648598d2a136a280c5230a921402418c609038609f41194619864a0d9a110c04b0159077604a809323010746701816386da058c44c88f501e2031405c808f001e007c0f38883044207740ef891d1062177c48d81d10386368c71e80d91d9e024478680951f4e247442c88f5018a030c04282af1f460d840c386c10c4618647d6422191320254047800f0126007c7e28e431faa087c7c681d10b7211647eb8fd30876244a0b1c163044223b2483c31912071a2c86c49018446392247ec1c30b651e3e3c78e0f0876382a3c7c43f08823b92110c36d122d0756902857c82c70db404a889703aa0884483878f121a240429981630cd61aac0b386b10e8e207c47e809b02fd207e29f8e288f1f17244818167012a023c007809301223c5c70d821f22a63c32110c0f106da225c3c78ebb0cd603140478093003e0244294816705321aac78b8e1b1d7a0884358879105e20abc0f38f108f1f075446c889706da1e3c04a808f0126024440f90611c52253c49d8609013614d470d8167128e25d428d892312ad207e44b836d0f1e14cc71482990cfa19ac3558095011e024c04886010c06183c330858f0a3a207c305809b1c36187441e81672486259482386c88f1f225c0ea878f0a7e14dc29082990cfa1aac335836d012a023c0078093003e4184301858f03a2207c04d8e711c79207e4a1893b103e125c49e478f8a420a6433e866b0d560254049894b0f1e14ec4ad849720c2180c4b4858f0c12207a3c7c36d127e026c4a58095011e0084007809320c225a41ec83ad1ca918163ec84b883ab0db43c781d51202172448181671e3907563c7852f0aee225c33586ab06da0a644af86090d621fe43c8882d0c0a41044b8922702ce48a4412831903aa255a4b8c095012248ec25289571246147a302c0f106da225c3c7866b0a5e1aac4af8609107a411c3588791053219f406280c3012a024c4b882f102ce18141b0849d0d1a137c36886008c0b17242bb80c7018602540498cc70aea259483486c90c1e1812663c6e31ea925c62e4831912e2059c921922d1ea925c61b6878f0a5e257c18c85c90aee03c406380c3012a024c0ea857520d2180a0eac8970532182466385a501e20314047800f003e0244371868d0daa18a40f781d103a9257e04a809320c215dc06380c30122253c2e48ef912be15d44b881670a923c7a3c7c52f112e19ac3558095012613a47178f270cfa1a64416882b0ff2411c3048ef90c0225c43c78fb78c1e1b22793c4e90a5e19ac0b18f158ff23c3e416869e9c5f0254049906086db0db47174f098cfa3bd6335913c9c5f380c44b4e1d811e003c049801f03a6093270cc08f0126092a701c31522ad0db61b688b092e71a448c649618a7a46da30cc46f0c3124a613c8636921719ac195835a8f1f242c195897086db0254049924506d907563c7821f03aa3c3a3c7ce031c2a0abc70e436d86da1af435a80c501863edc1bf478d8ce61afa1b6c36d0dda25821b6c08f012602441ba878d06da1e3c0478091043e086c70c436d86da059c77a8e2f12511e361b683750432003c00f81cd0f1a059c4b98ef51c5f0bb47174ef5a4663aee2e488d09ce321fc0e188de9c530254047845a92eb0254048855b0a3524a6049892912ea05ec7384975811e024c714497381263c9a4b0c09501221afc32b851d11a202440b38cc29287025404986091285249e2758925892e)))) (q (q (ReplayFast.packedGroup 6 0x14f42635011a22a3632396c3ad07562892092c72d02493f560d0825f03c5374e0728dd29f97127c28c4f69832e046a7a6c0dd08d21d42777c529218d39762cf802890b719e442d4e338dda18da20fc3890876107a70dc36106be0c4418749538b9e11fa0bcc195060a09bc16180fd06ae3b740bc84a51c361a3426d48ff91fe07d44a94df386ba37cc1ab4d7d88f214542ba4d7b8b4210b42fe4ce3802a044a3b5c0f5057e1daa4b6c211048d1eae32d86550cc2434c38dc26703d1123602580a68763101c222803701ba11941c3871b0f621ecc3d587cd076213ac246494f870e11940eb87170f660f924a4c6070b5524be33d8591129e1a6a141c5910d3620b43ff88210d5a16aa029c05f00a60a0c497840508063bba497c05f00ba35f42008d7a91fb1504265488b8a4a125c25c485ba19e1b1a3b6c10712c11da637f869e8eaf48142c0473d8a2a05ca397c1cd0b750e8e36f86d285070fe41d180530506100c20283ff206a492c8e043a3a49a0e8c141892f027a041c02f805d0d42055443b47198a5e16021d1c92f0506014c20183ff080a041c1fc806300be40d427185450e323f541d1471980be018c27180cd01921c621d1c0611fd2445c445428380a624bc083805d10b610041fe8de707460fe406680c900c6017c00d800d09c60a0c1e98719a3aa23f42ba43a380a6216c1fe840100ba379c497810707f20e8c474801b001a25847e543a390b60174497813f020e017c276896102aa21b2141c06300be138c91385450d42252427384ed12d9080e36f86be8177197433282d280a7404449780631ebe0a0c7a980532492018c6718e5d08aa3dcc2048f7e80a7018c71980d900be3b0c07780611e82041c8f8802f0196032405d801723e605c417482031ed2063412f82af0e7a45e439781f30f2e3cc41988363052a086411a80531e99080e00b80c902e20ba406580bb00c60dc490c8f4d22ce014e03080631e82069412c80d9010e0fe4029801b001a080c3b4876d223a1bdc38c90f10e4a3cc421c83a30eae3dca141c92f00c6017c76180ef00c23d04083901123e2032400b904b04a61c1c89187270e7a3da41418e3323e648640b88f4d05d247fa141c92f2022018c08391f100c23d04825870f0efa094c0fa80df017600341414f9d8a76116a4a9c1f31f3925264a484f312a5492e00d800d0a7a492a893c5410999397606580bb06ee0a5431a8e5c86ef0ddc89352538342078a927c7010d3d24be497924d8a8a48326b4c40d203124be1fc8d69125e494c927840307fe10149269256a4b316fc236524da49a40d292bd1c1125d493e6b4892f24a61bac1fc806324ae102c206924f2061495e03183f9206e10249279032831707cc0c55255840240fa929c92f1ad20fe4031805d24aa37b46f5840724a6378a92ac05d07f249546fa83fb24a637a292ac05d07f210041fe8de724a71bac9275251909644d2927c58d249b006c00684c3249714fc1e9524981760034054523b893a47826f8cdf108823572919c2a10615249629289249d633d8c2018f5e9d5f07cc7d4488b91163f026b5c5410df924be49788d49ad335ac031805d1ad23abc2068eb0911707cc4454d6b9ad610142018eb69ad701746b5805d1ad935ae2008d6a925f15dc350923b246601744978df4a487198432d84e0a46724bc91984051faa490a923c5910b5549167e081f31fd1490e35088e8a4671a84919923b89e623a2919c92f00c640da916c691120948a6376894aa44f15048db4fd58d3e3f5441a516387fe405288bc01b001a445a141d163050547ce77e817b1c6547c6031805f1d8604f473c51cb86060aaa8c6c49d0a82472a8abc6790d8d43de21785fc925f43dc206892f00c63e02880c6910be543de497901180c601746c94f558642431273ac017001a044a6f7c18721ed24be201840110b523f634689049113357c6a7817b1afd0f9e4338dd0801314ac2be40038012000c1f343b3806601bc1d987ab0e11220630488fc90f7045c8ab48678806102480846a38e0e44041f246a18bd61a8c43386a1001a00640e9896b10df07cc79b46a38d462202433c6a110b701746cc46a38d42219c34386a307f2018c02e801b001a37b41fd8de90bd63d52351c06308063e02350c87b0d421ba473a8687218224bc4a8885a8d431a8434486a30be221ba351c05f00ba0b640ad46a18be2222443386710196032405d806300ba006c00680190bd6074c8c68401081a101c6e88def1bc6369c35086a312560f5c1ea81f10a82371c14a86330d7e42941898356a31b23e40ef85e512693f2e2f583d69c6b0e1c71a488990ce22247c7c5f1117523fe7c781f71f952226031806100ba10042068db690cf219c4448687120a231a444c5f11176139c46a487b8d0e222c43d88818be2221a43dc4e7120a2222433d18d10f60b649068867110122360f881f31b9522060308fe9001a00642f581d30bca01744408fc103e637d2440c88111fe22328c0c00705053d5648283d691ff0324031805f1dde40dc15785bf205e44bc81c486f90de241447f487b90f62182437c86f10d22414273886c92570334064806300be46042ba487b8bd61a1c02e800d0032074c4958f551e6e37d40f9887aa33b07d40a18e849eab25442f888fe9aeb35d409f8d6492a31a1c482492b801a005c4b589511255) (ReplayFast.packedGroup 6 0x213c36653bd8a8a1b5a9c9c68d27254eee132837ea773183c71953b789ce0e9c24484b908921f143eb53b58a8a25d29d9c3a71115424e8498698a763125c40753af82620b421e9c013004e0f4a9d6c6411d4949063399240a463125c91853ab8402025c11853a7a74e27129d4c4e909da13c44e053a789d613bc6004c37986e13cc5f953a5986e13dc4eb49d593aa2f22938c67b16552ec613e836493bb27745798b1f09ce2c324eec9dd24e213cc57449dd95da13b458349d589e62ec24e2c9dd138a139c4ea486980a621a29d1d39706114e8633c867d0cf62dc29cfc52d0a462be29cec30b061a024c9cb539b8122024c1865399893a4b827b8cf710af23db29cbc2a7055200a29cac3090bee199a9c9c6e3067a1b5a9c8c6730405497e34a925e9f4f3e9c364538fa0de07329a8c6a926a14cd636e9334a55f1274957538d8d4e19e49c5c6071de94e26297817ca70f18244974c419882149c2918c1c988331042968c14a70b1a4c2cfc59f0ccd4e0e57d852716213c563358f14a70314bc2948b10a6ff19d42a09228a6fb12242bd46ff84fa1bfa78cc66b1e314dee3318308a6f30a844a153778a72127c26291d526eb0e3c9b9c04f07a94dc624f85390989309e33c867b184d4dbe2978b1ea6db14d42978c1c983314bc29a8c18983f14bc29a8c1ea6d714bc29a8afaa6d314d457e53678a72127c028804d09954d962a487e310a244ec8d4d0c502be46a2608cc310a4e30429b1c67105421a24333536181a205ca615c5290a5e30aa37fc6ff0d3544f633d913ca2b7456c892535f8c121fe2302c60510094d7635e8173061d4d6e292853115f14d660f385dca6af139c1d584b8982f14942988c16a6ab20043d0535380a20f5a9a8c4971d494d3e1d691d2a69b13a45fa534b9d023a4c2df8e8ca693042c4d153478bce2bd2836c17320d94d1629f90f2a0db41b418653438fde20aa9a0c5910cf6414a99fc67b15754cf62748b1ca1870c64861533b838627da99cc7a522954cde3d08735029121662528858a56b19bc95a52418d2a4902752c66f1d494ad629592b48e731f6c39c8148a66b1a1436953338d0619b489e5331a61e2bfa993c533264d4cbe3078636a65b0124056439d804e00541ce444b8136112a995c3ad12914ca6409880112914c9e29a8af6a64b0c44150833706154c8e14a930a8ee71dcc118472f8136209c3e3844a873b0e741c7872ea64316ec2f683d291f3014c47c531f8a6614bc29a8c0aa63b183c494531b809202a298cc32521094c5e13c8246a62b190c34d5313894a471a988c7470f4a0c4c83f830902be0c640bf8369012e09e41255285a3a64a12987c67b0d354c360af905ea61711ec31b53098c0e24ba983c34d260b1a3c36b51d9a3b212fa981c6570ca6136a980d02f205a0fec81452ffa18a4bf68418856a5f7199494e506d82e641b2931d2630dad4be683f92f7861206540b952f58e821e7a979d0710b594bc6052824a9c2b022404388e5244a16fc70a52ef8d22199a976c7870be54bae31a824ea5d308dc31b52d58a824b52973c0d106bd4b9632090aca5c745ac2be52df812a4b7c26252e18d1a199a96fc38f005203dc26352dd81ee044a96dc66b0cda2c9296cc8571f6d4b5e18d9294a5031b74940493780a624da96ac3c909894b4e1929294a5a304bc27152cf804a005408b52cd8ce21b9c35f52cb894e00a2964c13109c54b1e8ad8698a58b1a0419286c8a5871f2431b52c18dc61b4a95fc69109b54af634885dca51f4a3c42852bb825600a295cc193256f03f40b952b589d23c62944c6a725114ace417869ea56346940c152af8d0e136a956cad5064a2aba955c4970a014aa601482a9254f12a433352a586324942951c05103a54a86071871ca53f1524928529d8cbe136a94dc36b227e1a6a776c6791dd94a6684f87f0a3bb19c48ee50d18216434294bc01503a54246848869e9097212c34c52959f224102949c3cd2523072c2dd528f905e44d2946c66b0cde2c32945c28f1c654a263fc9287905a44d2942c82d22494a0e27384e9180922ee02988baa5031a1436b527f81ee046293ec1ab03a5451e8a386c8a4f733a42bc8ceaa4f31a9c33c8f18a4ef19e433e8abea4eb105c271527385be34ca938c4e709d22bca937c4e909d6268244cc535113149b627b8964813b00c404e50498d024122002c0e100093b961c48ee4908b037c42249278a4a249a486c53b1219250e33a8942838b00c40e243e988e60fa289dc523227520fe0c8883e86b719ac1ad50678a46419a8bcc1b322f1107e231841e9afb065c6be473d832e1cf278dc6ed1e35495e1928818a25f0674897482981d220a2392c0d90e491eae37192568b9b17343d5526b8dce3d9a4bac6df128d00fe01f8974a4d30b6c48b4513832e144a852c6dd2149411613690449273179c49c40038b7e000a933c48104e20352932c6a71029258e35386a912c5498e32f8308a4c320bc34d525f85420b2a92ec5570b05496e0e1887ca3c3127c8f0525786863922926c1c30c1247aa925c26703d949260e1860903f647ac3aec7ff0eb94816011801103a547fe07a8011004a47c61eb922707a945e615e81eaa2cf06a40f541e58cca0b3a001c00303c9445e240819d0da215d288ac68d094a15ac26d50cf8ad6417a863c04d0231245648a8f02a097)) (q (ReplayFast.packedGroup 6 0x2062390c0550e41532e86981eaa99311ac1c583e48373085c0dc85fca98f03f439e54c58b2a17faa61c61d0bfd3f2e29c8fcaa77b0c649de54c181be01c2a5fc59b1f0552f616f815aa97714b43fc5137883a17f2438d30910e11fae3cb87ea917f0a6415940cd8d0e23a4a5d868d0d22033406488e3241a15d445f937091b713cc89b90c8917f0e8445d8787078a22fc98488daa9771a1c46a805f00ba005c00688e9118e13a4a5d8861022e5142a5dc05f00ba005c00694b982320552a5bc52b09d24b8aa5ac68d00c6017c252856b09c952ce030805f0cc6196c16754b1a3d21712a57c29906360acaa56c61d23553d3e1898f4ea9573e0c108937aa9530b4ca53c66509c100162328004a81b1b7ca064c2b8a6630aa4b6c31312d951e629b9478a8bb1a9ca2e53ef8d121b9c9f742838cda0a0a888c0572221529637791eea33b07cc8ce54a3881200cc0374def811237baa50c04321794d7e336935ea3b315ec8f390ac851b19bc8ec4287851a0a1c06a549f8a4e204aa4ec53d12bd526e0b385029f7b159c2c44f919f221a6a312c6251f7952662b28ecea14f14a424b810b0976429c7774345868e0d1406a54978a922062a4ac045010117762ff90450bb9524e04880950a39524609a948f89c25236a2484dea28f2a848a3548b858a199a9cfc131230a1994166473b8cba197c0824127824e1cea9c1d39f27055226728851ca6a314949a8548786422b0aa23c69509c1269619089a497bb511c5ee54859fa207cc6e654558b325152a41c325155552062ca85baa8ff08d431b53cb8d2a4f2aa3ecb0711162c429e3d3c7255551ee27b8c0a84d718841358636a8f3155c82f535ba6b62c142938af6a8ef27cc27989faa8bb1aa43558ba2a54f186c2ff4fef8c8642b27f5c691254d3e660488093061d24067f589011f2d394604a945c9c9706741854e419c823fbc728821f1f413906720821b0446392a720ce41043a3e62534c325064229a2a3ac32105e110469228410a8e714ac2c0547182a20b9aa37c0b9018a0a52a36c2cb275e0b9aa35c31b157d51a6550893f894a24faa33d1990a35517e069945e84d7099413585fea8cb099410b546384fa07fa87cc0cf21f1481e9ed9206a8c318cc8d5545f81820a520c9c19301fa04e276dc0231db551761c78028a8b70e3c9858436a8b310dc23c84e2a887510c5c684ed1735510e2749442a8af151492854558026009c9905451a8a239fa30bc6170f361e62a29c28f049d5146764813d1b314aee0aa805f2575513e2a48c1687370e6c21b544d82623f24166944b84e607a2a24c47d07ed511e5d6831b16e551161908366a87b16548d586030356432a770c42b08ad3ac67588d8c9473182c51c4a4d8b7e2932524ca2d1492122451b4ea99dc23aa25a5c6931542199a597d43d1695284e1908b2e940f00bc0374a05942628145034f8da19646aa628cc511b463c7c7c6544389e62e225e5cbcb06422e72a16c19d09c5291e521888b148d4f6e05f80bd06b94e9e15f84e0a28f1a5495350cb8c06188410b4a89951a13a45444aa18546432a54ec061019650b2549ca931542139c54e4dc381a20fda628cc511b85432e152802894270c941958a1297b3014c4434ba984ea07a24dfcba9137e13dc5f64ba989e213a44e046cd8d8e1b3433f8ba906422f625c1c52d21952d2e5c1832b1695432e2448580938b4e9c4e293db186931460fb81f11b61313634a84a9054a199a61bc545182d300e6288c03186d311e3669217188e15246264fc98d2a432a5e8c321228e0bca4eac9d517762f2c2738bd093ab275427684e9176931466048c3d09ce3142601c4ed09d2300a770cfc91dc1510619082ee936b0c6c4da4fc9827a37826e1cfc91e3e370aa1fc2ab07212de6027811696872de41958b42a87b0c941908b3aa87704dc8e354398f062142a1bc0f901f6199aa1ac4a7073d50ce14c908f83be423aa18c0ff09c150be52481df189950b602f80c906ba0b22a15c563026e1392a14c32113dd49c634d913524e130be556832b158130466178c11182f4a3c8ab433b86720cea608cc171821509e2a285828037003400d805d00c60f6420d5425932e13e4574542389c23b4426d5421817e02f41af541fa7421a62a0ec26906bd506e1a68902a8330c941b25411875a50422b0c56112e94cee99d8a5aa7934f2441e53eba7d608caa0bcf9b0d9150563de87ca985f30bc2928527181d30be61785311829504e92693eb106150461d58be6a81f0ea4440540d869e189c36a540b8aca1b62a04c6ed06fd501e37690990705397634886670b3b167472e54058772132aa01c64f0a0546a6416882b0fc2411c8d48502a8032b5c3c38ad4909719e442553ff80a2467a9fec7710f3d4fee36f86d4a7f315c436953f78dbe39229fac5450d954fce13e822ca7e3190440750d9a1b215f29f7c2d90d494fb633f86caa7d71dd440353e9838625da9f3c4e70756222a9f2c1df0b850fae1f5839ea7c74f1c9d853e185ba3d9a9efc4df09c211f42ba53dd808e045a9edc4f517e14f6613e903aa7af13bc57653d58c1e151499a53d38f3e452a9e8c4a725c14f3e25383ed073d49e63359278a79b4ce435853cb894e199a9e4d09f0a054f1e3f187d51115477e18791df06154f1613e8fd2a78713a40ea53c18ff2213c36353bf8ff2) (q (ReplayFast.packedGroup 6 0x2f22ab9c313047209a4187819501a92e86294852f17414e76014816f273955c62ca802504220aa47c1906120fe11ec0b78436a5230f3c948556f84220c4c4b6956d849a039c054556b8ad63c4aab4c321282f505ca2245cda44a17342ff55678a5e1fe2ab2c67b133d45568aa8724a35346a45865557885217f2aa1c4df08fa138295bc6590d76024c0478f990496058a8d4c3ad1601003e32c86bb003e024c007808f1f321bcc0b149e7882e138225bc3ef09c112d607080df1a4d0a0e8d48b0882f31ae4359858d0506041c25a81550262279c0bc92b72aae0a0c08384b502aa550c338815d05be279c0bc92b700be194c32b956509d204bc26d84b72812445c94555658ce212d4141810702ba0b7c4f38179256e280463181f7051e335295bc6730ce24adc2749563964a28040e18a64a56f19cc952c9fb1636070c52f41798506041c25a81550ce604c4ab182eb02f13df60288f7d07ad05e61418107096a0554aa1867102ba0b7c4f3805f0ca619d432b89dd2aae05e409784db096e2c4495c8cc32812195c32984db0a8a19c458f86730cea0c649288b210ae20cf41a28acb0146027c0b3841b07b23df466244b78a8a19c458f86bb0d6615a42b5828716424a941bf4179820e0554aa1867102ba0b7c25b805f0ca61aec359865709d204bc26d956519864adc2b4828706fe05e412555658ce228043398c632ace33ec8a0804903a634840d49564aacf19c450086730096333c8a081d319aa06a40fa8cd0aaaf0a0c08384b502aa19c433a89dd2aae2adc58f867d0ce62c6c1ee954302ba0b7c02f811d0d761acc4fd812f07de0fc41438b1d06fe077c2c883190b8a5534158555789aa555aab2c1f51a19279e1418107096a05544f3867502622aca4f3c283020e12d40ae815505d6279c02f811d0caa194c32c86bb0ce219d432b82ad05be550c586812f09b619f42a2869b1056411c3bf95672aca2c3c862832b182e2b1c307830b1afa17f2ab2c6b30d760dfc33a8673161227dc32985710daa0a1c8d49564aacf19d43388b0d0cfa0c6492882b5161e0a6419e8ac6aacb19cc24082872ac7073c66749e785d619d44f39557160d5536381881093cf0a0c08384b509aa055225ac283096a12dc329865713ce105c20c91091a5d279e35c86b30b1a553225ac2830d7219cc32986710cea195c25a8cd9029e138420b803f0be631ec2ea8cd113ce205c6708ce708be101c2228bde93cf31ec0de86bb0cea3354127822303e2279a25ac4b50505557e339804303a606ac0e786bb007e1d9c12555498ca6195c27044b58ce6194c32b8cd9199e053c0e7804303a606ac27086bb082e20a401f824a85d71ae4359858c85071ae4359828305d613c427b858d096946a60e18a5a896b19d458342eb82165522141c2830ce22682141c6730cb21aec3388675132e49bc4ce899b096e12c425a84ed2abe264c4d195610cf215142ab89990bce267c89a9251050620b48d487e1131e0bac28155618d721acc2c15175a2ea5322aafc6b912bd5576108895aaab706749014d3b8816103469d55598146093aaabd27b19cd55562c8890eaaa7104c69754a381c2528aaa2c0212a89554633e8f90aa9f15c4767554d8ce219d44ee554b97fa4a0c5f750ef8ce619d487755498ce219d45865547825e0552aa1c6590d76550aaa2c6b90ce619d4007809508b60f62aa1cf9901e155061e88c6eaa7f1a4c169553d8b3617fa9f2c68327c954ee2cd86290bfd54e607b873ca62f0c6c81f836504024c5aa9bced523a73da428b510ba3a6442aa9acdab080a3ee23bcc0130ef154ce02380acaa2f545c8db55318c521eaa7fec4091ff9451e8a38028aa5f1a342b986d6aa5b0cac33e88bf246e44d2942c3a70a62181c942552b890211e47304e4b832e392aa94c4a5073522fe0ef88be9d6b06a475a5527893a549634a813109c1548e33a85390d7d54862a49156aa3f14dc0b9551d8d7a092a3c9c49d236e1e4c262551b893a4612a8cc9610a7a545e02784c4aa2b0cac14c82eea54f084418683090cc6040439e86029def166c9534bdb9dee38b25c0c0f701f614625a4c61b1cc111ce5ed8b8106562d22001c473000552be34181df295d42ee81f831b21754fc62a49047213e4fc436355139f361862a88c66f0a661fe2661ccc302f631ea718cefb02f638c277bc17b1ded543e55c81c314a14e3e021938eaa1b00c4037550b8046044aa84d4370225541e8378eb48f2703d40278792aa0b013c0895503a442085aa80c4791d7553fe27e8172a9fb0e4c1ea5089a44242227b7c0111edd53ee14c82f0a9f3065c0b8543f8116022470b4f6f804a0f52136c027004a50fa0f3cf711edd06c60d8826d03cd421e0209086a9ef127426f54f58b9a28fc2dd54f380ae016415b400b856e048402b800aa9e310bc76a54ef8a6e156c28c54ed84ea07b2a75c539219d53a6098815aa9cf037c8c08070a9cb118c24754e38a5e0752a70c533021612fa48fc66d123e18fc31e92f282430acc15b818d02411ce639c84bea9bf11e421b49898cca197c26f4987a9be26242748986a9bf13dc2788a9aa9bb150422f54dba616187c2fe54d986820de2a6bc80910a55356307928aa9a712a427054d18a521fe2a67c66b0a6a4a22a04c315051e5022a66d0a10a0503f602f939d01fa00a2465c6811196) (ReplayFast.packedGroup 6 0x41de1088313049941d62a091dca0a71bac82750358dd6478a7eacb1313f229749268b149e2f186ca5f4ecd8c4243f247ec3cb11f93ace32290529d5b1ad422f4e0584020bba700cb111c0238148264e638d3e051439b88349c13129c1f984e09c0b1874700c679163137fe31e8f1499c700946714dfd82162c126fbc31106f937d64e489cb09d227326a4cba90bfd0dee147837a99db37dc6fc86c51bc133964e284091bd933768d594fd0bf9333624e92d4999351a416f472f8c161cba3b9c60b013614d43b94cc3864a2ec2658c2110c0532a60148ca78b460854650c42f0c05324e299852f18690b2e331865b059526c609d8115202126be07b8172934b26944d78325065626c2646c04b1ca1322e2148e6083c70abc0f14161806610240b04c83a2d228fa63dc40312e11ede20685790f6e25c25b8c3db0c011d3e8ba8070838f07cc0d0803112e2071c3a7870e8f5f018c06a802107ed0f963d783e48d9f0e345b845db8d9e199a2ebc5d70bb6199a623c1f5298130ce03a82e297bb0fec8904bdb855e3f525ebc19928592eae0708720974f37741fb4b7f80ba03a406a497181c201c2395c21b0e55097612e897096e3104c4a949d18dbe189431b49c5938a37a42019034938b0fec1ff8df4937f27144df93a909f213cc4e84b6f8d9219e46234a998c12181c54c4b3989e213dc6194b37a61e4d0c4144a7997b639ca53bca430642285a239c47317560c6c5b84a6b96de2f5c18d8ba694d329a45a3832b16fd29a61928321166d26ee239832506422ce24dac9b514d629e41958a84936b29a453b831b14fd26be4d789a48bb31764a7649af936a26ea4d2c9a5135d2df67b291711b192d165978bdc934f2d141958b7c905316442e247cb8282050c73147bd9a0233ec2228c7c8f4f129426f47538626269a10fc753043e086c70447539c0a0874766474b89d22b7238bc12f02b11c564c1810b14b51c2636f952e884337f475641d783ae3acc2208e0083af111421d8dfe82c3038478b8122815f02bc6318161192e07160bc8ce882c30a440b08cd88317440c699411f802a0fda057c18b18f610840e2821919ce038408f803100de1c2438a81d724561c1c35d81bd049a015405786750e2e1d2c08c804f19c11d2e21081c50432339c070922b087e10e408f803100de1c2438a81d70e0e441435d81bd049a19cc33a8ca519520f442fc8cb10826179c653959f193a07cc92c4717810e3394661873d243233ac66e8467032217e43d3826319d911b6338907e88430a3c338959a838b047c339867104320fe431985f30b7a10846a481c51a26175469f84051a8d07160f9846d0ea61d2c0e244218ce219cc1fc85f30c66047c14780e1081a100c21087170f7a04ec1738d328f7b19c433985f321e234542ea8d408e2f103420483f90ce619d410c87090e2a1c9421c83d11a7910862de84211926323409d85d5190607cc87890ed08d91bce02883d8891f036491544218ce20b9c6454241891e1f2c3de8420823f0a24147811f01b2333c8a18c7a823f047c31982411a02103468142418caa08d42ff411f823e09046678ce1046a1bcc33986710cea0a3c10c805107b210e463d959b24551c36027811884830904667418b8472195431985fe8253011c08c411f84320a3c144811e824710eca72411f806619c46678ce72286102463d81d70e2e4474acd806e815f19cc9028ccf1052328433a86730252004401283d7015e19c4147811f05ce0fe416f82ad027603d441480ed024504a6414828f0ce2047c16f82ad015e0b9c09d80f701ea3284094818b199232e488390770e1a34eca864ca181c2339a0c5c28f0ce2047c16f82ad05ce04ec05780f5105203b4094840b024754343838727024632ca094c28f0ce2047c16f82ad05ce04ec05780f701ea20a4666818b197e41d4a86411f815e03d441480650cea056c08a40af851e19c405782e7194234ca057c13b194220a40328673240a03b41478d03006249cc156812902b232fc057811f20ee1c340c5806f01c2351a0c5c829004a0044339867507f20f5c69e80b38812351a057c2ad016602bc0c6818b1a720b0468a52738ce249ca650c82900ca005c00e86530cae0a3c0bc8ca12a8e04acaa187c8994319c41738ca09f6303847d8510382f23282414c01105220a3c8818c63105204acaa455a198ee05e462f559d8ce20b7c6355103a2065672672c43f19c9567e9128a3f04990b3617382ccab3b19c41738c6a8de7009c00a86f2a1df012c877559b827641fe1738cd8934f41fc0ca8308934b26944d355998cce0c043014b3586420c9459a4bcd8aea519c06a4b9f820205c2509c32514252d7e5af8b9f06362f32acbc60b04612a1e3038a86a3cb4794445559581d2564e022807eab2303a4041558f889e1424a80558d8026009c1eb52ef893a4bbaac5c9151cfd544ea899256ab130f1437e5467818e030c04a809128cd561e10f821d1d0956161888f98889b026c22655838a5e4212ac0ce251de205ec736557f85423e62abec09301220a8483f557b82f6389a6d0d1f31cf135566aa8da11aa2086c6ab4da1843a087c6d04dbd818a030c0b183569b3f025404986029aab35546cf82231b7955e635b861d25d2530aabbc027004a0aaa2cfc68b0b3d2e6e2978533173555d601284ab1daa53e428b4bc98a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x155c58f848923b12db65948ad10642129482f851702be21241ed91c7157a53ec84d943291971c142f688ca94d70c84425497d894a15ac867868d0dae4b840ca8b9e91970c4c18a86bd0d6e1a7c4158835208e1fdc25295ed1196417c28b8849086a1372465c6af0a8a155c2be871795962b747aa8b208e0b1c5c4be85690aae15ac4d884a50d7a524c2b686b7062a0c4c30387c90e0a465c2a288cb159a29ac0988b25164e57ac58d4a6b8d6e57bc18a8b6d062629a492848cb823a181c7b38ed914d22c9c5668ab90532232a534ca6914d53b6621c82bf2b6e31562fa863692fb25f438b8569094a1af4a49856d0aae15ac4d887c90e0a465c35b843517aa13841fb861b0c6d2f5634886870be52db662a8bd52a262db24bec7170ad2129435e94930ada155c2b589b10f92151430385f10d6e25f431b49b1819a24aa4bec60f164e305c59247058e2e15b42b4856b0aae151497f8607094a1af4189831502be35f44248ed9173e0094566870512ae25f41898849094a15a42b68b9f0d7a155c2b58d7d1db200944c48f69062a055c0aa82df082e511a4bec989220225f2382c6070e0a57a24bec6bb12f9262635d86870be225f62e984e08e0b2c6c56f8b4906424e24591873f0cfe1c1238bd2ff0872129435e949306261aec82f85171092138c834898909be248c1ca84772b6e4b84348907924fe181ca5e83131092138c90686bd0d6e25f42c38313062a0d6427182df082e26c438b8f6513b626947b8497d8c420c4c42483150f9205c4011801103de074c16f841718a20564808897ca97b0c4c424906925d31adc97485fea4ff0c4c35e905f109241a42528989062a248c271851708ee56dc93f8115008252f297fc4a506264bfc2b594eb2be31a3476752ff8d7a0c4c8ea8439094a474c9bb84c52be2151497f55f18d7a0c4c82f88490826138a48ec56b2ad653ac34688490c522472af7cb272bdb1874ab555eb95be54344ce52ff8c0e10e425286bd062647548e993772bd24bfc2f88b24a5ff0c4c18a8acd15be0c8497f55e98c0e2c9aaf3c66300c639440db89530bfd0ae62b882b8aaeb3b6428e554f820205daaa2c32b10314d5e087811100514d3e303934e83c7097c0f1452b8a564d5a977c67525dd10ae2159574a54f0c4c95352198dda48625eec46517b93c8636f8f20a80b1504a0250878296421a7f6c28f1fd9536616a94d8aa3b1a34aa7543f810e50faa8cc49d2a3152860479544a6331a9c98c545380ba5282366d1570d99253e1fd894ea41f1b9490753b78a564eda9aec53726b93b8629d8ee0a8570c54a2953858d2a50aa918c53f0b1942f62929230a0670a8c9c25031839e074c0d5951c9bd719ac58b4de7809a42f2672c113022a013c9b8437380960e3c22883d486df0dbc1b986be83cb19740f249c599ca2714202840107fa379a672cce52062102c2038deaa06340c42068de299cb339481943e787ce4062139c27303d95796355905aa21714b41d684e92215578e27b909121995436a22913f2a19578632782f0abbf1dac84b55dd8f060aca8f3d1e72199576e34188bea5e30c1c97893969d9f212426f456f8ade3b3aa72c28f29ca514aaecc60f182d575e08883c7099157569128308aba7042c39c5355a49a4d548a555d1a9aa4f92004c4eb0011573e32682b29f373e6c85655cd8a52059c9e4534f8a624d3aae5c3f10d22127426d52898cd64a229d9c4ed2765572629e8582ab8f16449f255c58bd60f42ae1c66d0b22181c838891aab83057ca3c50358cea40d2adfd13f288956f63c984e0a50b13b49424ce599ca40da8cfd367233d0dee18a86ed06f5522633282a1054605c4a4455bb87a20f5c025906aab731a442704bef8cda19bc5f755b78ce21a1ca9486669c0f182cab349018a82131210fc901043e381aadac5570b0956ce76d90c6ab6355dc6ee55af89c203d4a1155ada22a55ac3679370ab5706c40f68273061156a610a81baab4f11a49504f8582ce0c6c7778f8529f556961ac8f5aa6571644995476b893a46dc262804f07aa00941c9838d09b613840cd814d02721dac4a150b3a1660acaad1c31929f529f61958a7c9c0b0c64702559f8d560a64410559b8ad6553625291a6aa9320349f255478b1e18fc7db85feaa87328433094f0828f015c02a8146aa1b13dc89254fd85b23d9aa72c1cf22ca074aa5fc3330c054df6296937ca85b127c21795370995500e1a287090c494b3e2e894ec9dc74314427878b0fc2500c1784ed982e205dc0cb85169bcb379c21f8de4944f1e3c771472d8e5a289c51a4ecb809e4b3c1eb4901812e087c76582231db1087604b821d120128ae57383ad15d1289e513872d074e28aa396c72d144d4fee585810b133d4fae377894aa75318743d540b7816e1b5a63dd05d08352ef618d832b17791a8e63d84650d454b2e40986450b5503ee07d92caa687157c2c2525986260844ab892f8a45722fcaa693e4a43f1b9484b5219862a548a8e9d1d3232d46968d28eeea3c7011c05451758c823c628b8c6eb0d7d45a630e91438d1a4fea86cc54921b1441e2918549243e140a75ec603049a11ec75e5103804e085c1388d7a9e7710bc8da4f298b4632826c5cf292206362c0f98f3aa20707dc0f88d889e533ca46c381f51e4943f60218080a1e34fac2d650ed8d563c6283fc19d1205) (ReplayFast.packedGroup 6 0x524c4c8852f0e0a20ec19585a328d22ab22e7c97d0032173a4bec717062a2b7238bc6bd094a17bc28c8545062a0c4c4bc897d251e1c5a4bec6bd094a17bc28c856d0a8a465c18a831312f2006435d897d064214bc41d497d8cd61a9c2529493115a14bc41d87f903aa0c6419287f3109e13dc2748aab1302263c5639527021e044437e8395291200a4465d0d3275d17be18980190bde3da4465897d12fe4a224c0c717219a13a48ea8ac692ff14bc29991d5160d25f6189897912fa14bc590497d862625e45698019119619ac18989790d561fe43f985ef1ed2151459090cd09d24754587497b812e09e412448cb862606cc4bc8b2d062617bc7b4854502be06cc18a80191195248e82b864328e9232e8ea86a7251a324c3fc883d109e415c5688ae30e4b0c847f794748bdf0c4c42487a68bd319ec59b45e1863653ea2e7c52f24f106ce18985cf12f206ca2e7c687094a51e42ab8ece83671adc35e83130366173c00c83150bd22e6c5628ad3158e2b2c35385e10be22b0a2f4c6b70d7a173c9b586ab0bd217c42f795110f3e51145818af50bc22c822f7c6ab161e0c84a2290850f3e1e7431c863b0f16411c856872528e917a656b8add15b219bc40a88030bc22b542f785e915be4cac57045e1aa221fcc24484e70b01173e34384a50dfa46dc84b85e10376474c3b5847707e2397a215d047242d06ce18985e503650bb625288ca83671af42f88cc708561a1c25283f709c22124a78414b8a662f2200cc14b0be2052c49185570a8a0c4c1768979003206cc25283150b9e25ec580897d1bea04c44b98c2712fe2efc2748bc292ff1a6c4159047158a3d54581497d89e251ea2e7c9230ada15a418982ed0d2a129435d94f1085e25f442484e10d7a397c22b414b9246155c18982ed12f21a5425286bd0d6e26c44bf813109c226048cb83db0b9e052c31b49818ada15a434a84a50d762e7c6ee85d292ff248c2b682ed0d2a129418986bb12fe21245cf84e1127e37742e5944892ff1294a7889230aae00640d9897f1302302c5ef84f5139126064c08be309d626f24c0c4e709de272a4bfc313003225e449185570d7a465c21a8115136215b42b484a529261f24ac5823f06260bb44bc89230aae26c42b684a50d7a524c35d897f28d217fc04f8ecc92ff1adc62a497d894a166ca788b9f127d25ee56b8ac5160629ac58045d78d76175c169492385da129418986bd20be212449149798d7a1c4a48ed5bf2249232e4bc851685db0bb448e91b1156e0c4c00c88cb12f6247435e82ed198e10ac2528ab3155610bc8d394f1064255d42a288490202262455e84e9109524764bd88cb05da331c35e83130856129421791a729e255d45a48545109224740809257131221444178acf261e2b424bdc8cb05da0c5418984a5155a2b04a78891d8d020c4c424815f0d7a10ac25286b7065620943c8885710321b242a2860f0a2e25e427186370826090c22f48cb85da331c35e83130856006438986af094a55342a285570ada53c44248b9f13122cb45878abf164213a433e92e28e2712942b595f1219d0bb635b86bb0d7a0c4c0d984a50e260bb45814713862a06cc3898ad68e4b1514986471383662ac40d986bd06261a041928ac50532544c2a2905f02be2124a3a90690f224b6497442ed8ad655ac5b6897c80330c4c00c86bd085e1294a9b9226834715aca75868d0dae065405b414b894a524c2b4856d0f91006635b86bd06260c540d98019094a13148ea95ad23a64ddc20981a303762c040a58ad683771a1cade90968347475425286952a4e138407a8ce482972c0c5588ac50642554200cc1b3094a1af4a4983130d761adc2d2958926e20f3c1de83c9123a232c8db810f0e0a474c00c819f0b3207244bc873d28d2332410794c50d9e06ec26b814b21a60c4c18a8359043225ec0d182ed1f55068e12d82190346314412187250e26448c1028f4a8e4b36340f987251c850bb67d28f971b463c3420282ed170d096e12f825b1f89068e0d180311b19068e0d18f4a92f737347e88ff11f4607cc12c8031034506ee10794c50d9e1384adc865f0375232e35b86bd062656249b883c9123a0f3c2f081b3062a1aec8ea8ce5170203d42a28595189a0b84465808116f9232e4db89ab2a26273a382c4a5292646dc92e935704eb033448241b39196475425283130d7a474c35b870511961784ac4891d29260c5435d84c524ba0f3c2dc85b5077a33244bc85450ad215b44d8827528d250dc333802919ca579c0db81b309c253140a5860f0f9231444bd8c17140525ee5108a0f2a26293a4bcc4a520be212426e427586261adc35e88cb0e0a562434a84a50cbe49740668691199213141de85b90bc21abca4985450ad215b426b81bb26ae07bc49d87c918a22df44bd898112f2236c4bf41ef8eaa07bc13a94c4837716d42dc820f037653b4a624cc9894a1af426283bd0b6a0f3c35b831324ba474c2f09589123a524c18a86bb0f2613744d88cc89ee3197c27045e1ab12129434386fd236e425c1e783bd23a6211c2f084dd28921382465c7050bd61c144658f710bda155c4ee4f71894a0c4c35e905f0a2e212427184df072a11dc2f690789db311d412e4b6d8bea145a465c7050d5e0c4c18a88cb15c628042f686b70d761af42ca897d165a2b441908af30bbe2ca433f8b6d0a8a)) (q (ReplayFast.packedGroup 6 0x12c42f7874b0d2a00249c08cdb062a2b644cb950d09ee390c58748ef8ea23fbc25885ef0e961a54004938119b61a5c18a926f021626447338e43036517be583810b133512c63a58fef0ea200249c0831519b61adc2f78bcb11de3bb458384b102ce433c9878b1d07e24b2434d85450c86140c8508e04a19f1a5441688330f161f8440485030a8a4b2436b86d307ba0fc418c860f163a0bc433d864d0b813bb62748ad91dda0c6430e8e489ddb059c1b3879f0f421e2c417931505e12f2e58884e9160923be47784e915b229ae5878321179626aa477cadd1dc62c822f7c74b1fde0c543a88cdb00120c4c2f78b0715ba2c440b390cf164229ac2a29185095205dc78145ef99b6002418a91070bde2b6c48e8b188bdf0c540048cdb1fde448c2f78ae502ce3bb485e45ef862a002466d8fef22461d449c082191cce23bc08681670d3e25944168835106e0c7418f87410fc21fdc3d2817f1dce16041b580db0bdd448e5828ad91cce2c3a883c74b0d2a3fbc3a8800927020c5488390cf1c862b62883c74b0d2a1d440049381062a390c56d50cf8e9604c434a875100124e0466d86b702ce125c34f882d0f161f842818ee70a8a107436b906906320bcc7f8c2010c051d2e3a58fef1566002455a83150ea22ab455b8cdb02ce13a424b9107157e1a349c08e429fdf041c35e91b69f8b1a3472145d78d2a553c0ba92b901a2065ca1d81950bae0fda7cbcaa10052168c4a14f698c821a6a771c321166d3b3e927852a9c0b1adc3148e491c0a54f2733c54914d5390e34f88350fee1adc4b293bd0af937f606e85ee9beb16543334d67863245a266dc1070d7a46dc66d4cdf8fea20bc82148db862600243a88ba115962aac564898f0d2a0c4c46d8acf2bc615142a4897515a5236e1898ac30d6e236c6b3926c99b7337c18a8313158200243a88ba10e961adc555869515962b24563849719b60e8425c87db0eca1e943f990cd23ae15145698da39f0e1b5a66dc313062a2b043a88acb00122b243a58aab0d2a337c5d086b719b62b342ef8acf0cf64b8c4b28d678a8a152418c86d715a5336e18980090ea22e8435e8cdf15962b2456387170e962aac0988d670c0e2b1435b845f0486336a6b3c6a90cd64d4440981d5075620bc2a28ac32192138c1f88ace99b7336c31b4cdf8d7a0c4c3a88107236e359c5634cdb8c1e1874a278ad28e971d44189874b19be336c6b3c4e91595336e18a83130e962b043a886b719b62b2a66fc6bd06261d2c08391b7158d336e1569041252a4b4c41a831915a61fdca97868d219a151405b4c93878252023a5c751062a315408386bd192646dc3a58ad89927002418a8c5515b6059c6494cc98a9226aa649c67d0d3220b43c594fb104a0c648b48ae498ab0c6caa84c0b85be055a5e5cb070a922c125e4c47b086d2f0e20e8600973b10140fd4b9b9ace05047334b6d84a6038ca5181f523012cee0b38b1686bb0d749cf4b3786ce44fc89a4b2f86420d9c3cf879d0e82411c8628eef162d293e9a48b0e939f059c4be49cb841a180208cc025002a04620acc00d002e01740ac49b3989a250c08989b3154127261008ef6936f512492145cb8abe172a4d9c38d2a4d26c62998167092e5334a7d49ab82ce14a477149898d7a16324c0c2890c6d056608c815892ff423438648f781b223da4becdfd13311d4635e86b70b191c5e38b898e8bdf10fc2f7471782162b1a2f7c4630ea1172e2e58e5e8b9f0c644b241b39632429c4d140199342042c58640098d6e1af492e8315062606cc00c80090d2a173c2f787170a5e4a2241dc32506422aaa38bc5ef062a0c4c00c81b300121a542e78691163a2b2c55b952d13f517be189897916420c54189897915ca0c541898019036625e400486950b9e17bc382d46b15a517be335835915ca337cac145cf92f22cb458f8b2f0d4e25e41ac8cdb2b062b8a0a5cac1104a2ab2004c1b3062625e400c84a50d7a17bc28c85450012052c596928d12f22c845698b0f0a5e1aac9e1414b80121af425285ef0a3206cc18980190296173c4bc866b0a8a2c8456989a30a5e1aac31cc4f703a9173e18a8313003206cc35e85ef232e129428c8009029625e44d885cf15ca19ac1898b2115a62afc29785698d560c6c842414b92f22cb2004c6bd094a17bc28c8545232e06cc18a831312f200640a5800915c615a44d88b1f0c72173c55e86cd8a8a544a31cd1d5094a339407a84e115a214bc35e8321134213d4579958907e24b6c9f68b288b9f475425286bd098a013c1c794930d7651a435b85a30e0915a635e84a50a3215140d9831300322b4419085cf0ad206cc9b745cf8c7242b48f38b1e8ad31a9c2e740098d7a129428c81b3062a2b8c18a8313003206cc2a2928d0d4e324c35b8009179620ec5ce4009862a0c4c25286bd292600640d989790a8a1c5c4d88b1f251a1a9c64987f9109e495c3f9856d0ad21adc00484e712fa2cec4d98b93026225cc366860f258525f694686a719260c8441dd3bf0c1e324c94689292bc91c5e94686a71926173e0ea8b1e82971af425285ef0a32151400c866b062a0c4c4bc86a70e2e173c0a587f9109e455c307856d0ad2524c35b89b12585173e38b831506262b044be87170d7a12942f78519232e0c54189897900321aec35b85cf09ee26c48ea84c5071e013c25285190a8a) (q (ReplayFast.packedGroup 6 0x40e56d81671581008618e88b10ea20024189831500421adc35e85450bde1a1c2f8810308ba06cca7e87d50ed6139c78141b38d6e1af42a285ef0d0e17c4081845d0bae263c4cc8993132e152427381b30d43187499a45ef8d0e127442f45d78d6e1af434385f10a8a040c22e85eb1e0606ec247c4f509d62ba222ecadd15962c7422e899b0be22bb42f58f03037613bc583445da9fa2adc4fd83698bc2426ca574021863a17c4458875100120c4c18a86bd0d6e0da401085eb162606ec5778b0909ce2452010c313001222c418e85f10d0e0084782810382ee05d495c8103004a03441fb84e4804322c418e8315062600243a883690d420c742f886b70d7a22c42d281bb0d0e002418983150d763d9c24785d707b651240138021004a005490881d302ee52fc8bc9577046e08fca7e845d01023bec6c5872c8baf1adc34385ef09c2144c2eb876b0faa139c1d58f228fab2b1c56c878915651dae5618ad50f122aba2ebc6b729fa175c08a8efb1d723bf4734813f07fa264a2f7c8491df63bf478183fd15862b54574878909d62abc25ed4fd1325123e18986bb091e129c1368391071a4e9a247c3d1087222c40048313043251241eb8011009e029402281771c2235fc7818e69097a050c24744bd9dfa35fc2028f0283771a1c24e86fd0376425c3c984bd0ed50da635b86bd0be21a1c9c08add15962c445768b1d0d5617ac58d95c315f60da424e86fd0376425c3c984bd877252321b4cb07092e0eac28187e30fce1f543c884bd0bc217bca7e8ab6863b22c418e86b700121d4418a8ae306262b4458b816711b62c5c58f8927117a1e7c427836904f218dc307861d16de2cb2493c319064245a459648db862a1d442a286b7063a002458b8b1f0a922cb434686d706322b8c9c088db240123be66689dc91b70c4c56881670f161f8417882f30c9e0804283841d236922c618e87510012179458f8b17116215142a48975165922c618e85e506262b440048b1702ce0c545718751163e22c4465d201117b1e2c3f082f10c9e203a458cad115c60c6419089031659218e35591a490bf425c3c984de8ff710745a445d78bae3c0a3c4c31b0f1217823fac23f048a16ec8ed86028e8712743a147d18d1a0e3415c83f68e871314a93951b09630e34a24444385ce39ca21ec49d236e549c9ab838d09890c7e5098b94863b12c4335875100120c4c18a86bd0d761adc9c0831d063e2b2c56088ad159222c43548443158e12748db810f098a0e8421e84f315861e1cac483b7158a2b349ab860726121fe43588acf0f3e1d1c348836b0306379c910897a887b10f41b392950f462aac3fb84472a3510f645888ad063210f4555832520822b4c41a868d0e6b1b5c3fb84478a8a4332221c4e9139e43ac86691d70fb6151456987a50d1a368a18fc75100124e04258866b0d7a1aac18f8b1102ce1cd458384970e86110c39f87d1107a060425e8097088e117c57d44438d7a00243a884b1062a0c7418f8add0e6a1d0c5888b07092e059c9c0866b213e415c77385030bc210742a28ab70fea20b43a090ff0302025c221845d15f51fd63fd87f525911fee34b89dd2192449458e897516411fd61f887f48e872c44583849702ce1aac9c0866b074212f43e887db0fb2427c3a388271dce060420e8443012e116c57d47358ea2002418f8b1102ce236418a8add11aa0c749c086bd0d7612748db810f098a044439a8743105a1fec4d990ab156d1fee46c88d50b3a1fd69878b1c8e871e2c3f094fb05e22adc32788bd23091cd646c88d506320c6c21e8ab6863f0c743a8800927020c5434b84b10d7a1aec18f8adb0e6a1d0c2a28b2f16321a343fa8aeb09e623ba3fac49d098a0e848db88d1119a1aac33587872b120edc57c8b1326ae4c243038b15210a40cc18d8ab48e87546c62a8ab48e6b002418a831f15b61d449c08bcb123a381218fc31d0ea200249c0831509621adc18f443d8222127434a952713660e3433188cb26ad0c7e0b386ab0cd63bbc8d287430e7e1d1c3a2882f0faa427c82b87fb0f46273c18f8ad9087a15142a4951b15ca2ab434695a30dad10f62be85050afe13cc21e9400863f059ca22836706320c6c39a8545063d1cd639a951b1f122afa39acab3260a29aa18fcf690a050c763a8800927020c54258866b06261adc39a898f10be218c4cc899b13221aac0b39389234a1cfc3a38745213e1fec3d1944506ce0dac4d18319063e0c7434686d70a8a4334282857f09e610f423192a08e6b0c543a8800906261adc66d8acb15822b2427b87350f421fd41b390cd23ae0c642a28f8915a51cd6189875119b62b2c27b83151582002456484b1105e1cd43ea90410d32051449388db0cf604745638acf093a25ca66dc75100124e0418a84b10d6e336c56e8b111f0a059c7778ab70e7e1d1434a909f20ae1e8c1b3944506322c8436b85450a061414327841d05ea08048da4cdb8ea200249c08315096213dc66d8adb2a1a38167e28b1899b713dc77792b30e85273e2748924935718a47304915a7624a64866474b864226aa258c74b1fde1d440048cdb0d2e0c4c25889dd0bae24544e78f02922b0c4c004874b0962175c3a886971fde2774083813102aa00fc48a45d782ee040c01285d691df4e0456d8b11123a390c58c44b19fde00242588e0511de25f2702c7511fde) (ReplayFast.packedGroup 6 0x1b7c5fe891582ce24542a2868d0c3a1b4a6fad28317f9378e36f861d1bc618da5fcc545219225d45fc4de5969217ca6f1c00d052217cc4ba890316923bdc23c955a8bbb166c2ee40b5883a02d26b9cd6517e135be36f861d0c6e02bc2f990530b3655e26b2c53f12bd356610085fe9953567c2d3888a98cf1b4c2a295cc97e32fc45734c05801a1b7ca4c92c28a2309bc0dc851121112fc65748bd915de14c430e8b4d158630145f88aea980b0eb4303924715e12fc624b93350a8a1ff484f949a90f746d443d94c297b317cc5a6c00d12ea240c0ce86230d161b7c2cd8b491dee54ac82e92030bba0a4431b4a9da69e3c3a288c65d073614448dd4a29862a0e0a4b5c6312a450bee2ca867321ee25ac32e863105f525ae006842f0b2a180c10a94f1126e425417f83cd07764e72463d09507720f2c46349518cc60a8489785fe926f0034a78816f234e10bc18294bf0c021d340508f9c924f08449bd8cb0884b249c21244cb879e25a426540ad815a08840249480819b1a9c0668af4925756ec84a42fb801a38bc2ca864905f64252066c0cd120b1b7caf642fb99420f3410a82fb095923a65f894111809238e48182f91ded235629b855b0cc2196c28b85f510e1233629b855b0c3a4514a61887105f2194c38f48c7801a0f54a78816f195122ee1998666915b00343428539093e04442e486751cc222b4333851d06063c82456c00d0a72127c26285c90cea0e3c21793971bea4dda199c00d0665229e085817c90e3156c8fd46498a761afa066c6df0c3a03343d0892910e10336354861d019a192431e882f0f061a6c5fd90a50bca0c641a68a2917f242a45a648718d5221c45d98d6706c921ee2d094de90e31a340668861867a3c8213ac56b250103363558ac2819315ac26f4063a17e1602030c5292791017e182817480a737946ac400d801a014c7c7405d9b6a16fc6f1401b87fe3f8200bc6651ee1003645d801b10e252d400d8017001a032416a80cd11aa241447488c7114e23342749041105a1d9444583a100c6017420d401790c2003400d80cd11aa04ec1718905002e017c45688c70bae233202fc01b296a24ac47140178192018402f82a1066e0b4a006c01b019a005c00682750276241443d4275803609d249ac1f118cd238e031805f2625223e74a8d6503e63a1243bc53722e121be29c91ce90d31ad431b41e59ae607c46b840c990d207940648e7511c50326434887700be01746cc945112d621bc0f280c9002e482c4a882e690d3223c0f285f110d123e68828707188d22ce1129084911f079417380c890ef21dc459888e91c7017c02e87cb8f9635bc09f8d5e916717c45ec487781921a5c17381e583ca032416c88e910ee19ec0f2806300be138ca93854511662354a5b88c690ef21dc47148b3803622ea443c68f1e41006e891801a90ef179c45d41e583ca22ea43ac6a9293d006e3759231003521c6066806300be24ac271486d86324652435c6072215006e2f6801a83cb464406441598c0e164499440c9917603248a9815903ca21dc43688870a7a1e1c91d922d2b1221ac1d0887110e9221e8a9827582b2079413a886c83cb017c02e815a82b3454c43084af00be0562064c06100be03240f294b326c6418c54e40cb9f5a3e92064c8b3019603242f8906306be23e42f28887064a24da443c05300c224d48f6888691f317c447c4fad8b7e3eb28b7c6eb0c6d455e29490fea28f43dc33091a6a27f07dc6dd51238a7a4702883c215061d283633d867d141943ae2fe860304e2540a867c299156d42ce1aa8708a14f500c1a29142917f0c6c45f9237261d4286004824e9fef38dc0bd8e7c9c9b3fdc72c80e31c993fde06d80dd1fed41a635986bb07053fbe7028a929ef711dca944a278086289c03f80bf243a06a48b74f6d831a3db2710c087011a3882288c51108f20e6a71dcf7b088a38ea7e2c31306113e2634a84e124861994775d3cb228d38369ab84c8944f010c0d485ed03a512b633384ab895a12ac014478f8f1e289c70684451dd53e1637285e503753da629b86e724b93c8e863870d0b753c1622a8ec49e0732c423d8f829dfb01240e94bad8d4e1aac5d64205834a09641024eed8b46083c2ff4eb982823d1a0f1c3130422092a092c18d055e04940f14e698126499a733c6bd070539862d085a326ad390e33a91a09c230c4418449b7936e41a2702c4ed09d22a326d1d289163d336e5018ccd8386299a62ac6df0c6d2f2e32d85fe972b1a9cae14b2fab0e37ea552c359272e477a535caa1291526ce1da8ee092f7022c1289118924f45fca64491b8422531246dc60904fa070c87848b188b6123422b485f90be308c3058aa490bf18243038a968fc718cca6247db88f63aea3eac59112351dae2178e608e5b4b5433091b28e1719fc2a490ac8bdf42cc1b345d789d6429a295c52b091f123c9eb8b068a57264c4cd84e7132d117635486ab15910c760b385e080430c6c38594ae80131adc35e88b1063a06ec18a831300120084081875108ba2b2c5648ac70be22b0c27384970bd62b3429587db0eca1e943f9836723ae0c648b48ad288bb1adc35e88b1063a06ec18a8313001200840818167162a2c1422e94fd156a27e418d87bf295d06ee2f885eb03751176004831d0be200840b38aeb0ea22c444cc84f5095e042c0d9c1151cfd)))) (q (q (ReplayFast.packedGroup 6 0x6ec35e8b9110e22bbc57687a915a9232e336890e90e3068c22386390bca1b7c0dd85410d0a25e23d4c52f0cda033435887a506d627cc13e8a56834718e422381a30d0a19d490f849d2a3a3c8415d82c325c221c42e992428347111c36f81a30f52111c31c831720ea241a288c6df0c3a144479047a9888e18e446585e50dbe24a456a866d0d0a033457386070f520c6479049298a8206ea483c6850c3a3c8499a819d06ae21ee137887a9197002431c861d266a15143428f2106322edc22386df22162ff45c7952317ee059c46546398c722bca471c2930c6d18e622380610c720cf433a92290a420c44471890317220334784866b019a44f45a8463980c21b7c2238aef0c721824303890712521c7c4358a8a9253486418a8e4317c1241e57786390c12295c27e8061088e1b7c18a8e4317b118e631c844717fe2baa31cc0610c72238e1a190be8c732b0c577866b019a059c2948aaf107a415ca7d831912064ccc578459f8c3a19d4346849d22d24b04844887a85ef426c177406195e62b54030890717220c4c17b86090b3e238c548459f8c3a1b7c33d892925350bde030890717220c4c35e84470c7219d449989c3151e182c5f2861d1af612748a191b705ee17cc2cf909897231b7c2238e432a462e445c6871e97231b7c22395231c862f943058a8f171b1a344bc4907a21619ac48380cd0cf62bb44d4c52f1de9241e0668aed120e2bc2030cad50dbe111c577806113522ed438f49a98c0e1b7c4d48ae680c3111c5c88bf50dbe19d418b8bf10cd603343fc882d261e19ac5c6806117ff14e43894bf59722111c3358675019a0c5c2ad90531cb21fe4416930f00c22b0a5c8c44717ea395436f8b910012548a5c8c66b019a1fe4416930f171a01860668060971b03345c68b91120f241cac14bf5888e156c5fa8d6f1cb12fd6066866b0ff220b4223855b261e2b0c030caeb00c22bc25dac3171c852a1e0b38bf693530024721463995e6442c72a863922161b7c2238bf5176e2ed427b89a90c122a1c0048a8097eb18e488586df088e19d43468aef17fe402429c854112f12fc629086be950f181c7218bae935319ac06694e31e32151433d867d150d25e636f89a88c732bcc88586df088e18e429785291be22fd44bc8e428c73442c2238aef15aa1b7c5ff868d001218e47218bf097ff1a3431c8609151a45a418c926c8c7319ac36f80cd0ff242144168319261e240c36b8bff0a8a18e23efc7df0a0d3dae3468f6a8a23144443d455b8a7a1b842ad858697032e046724e598a5214d45f04e57a72a392272ac52f15d92e2e2948b8a9be314d42978be28db71a2c31486da8ae315c406a4d5b9cb2356c21f843b1ca9356e80984451cad014e0298df1087611146ad4e599cb2407422090149b7b0d0c6de8344a21752742234a9da6822bc2223ca9d088e0cf488586851e4142a6371856721520dfa885c447153a0cf485fc9030be542a614986e321513fbea8e8feea1532fbc312940a98cf531c2704a9d953a2ba2055c0e701552a7656a8a9d088e2bbc2f289f32a3a1a14578935518cd429e0e1924d04fa39a640387632075319ea0686df0c3a3be4790835118ce035254ec8ab13ba2a72006c00d1cd13e260068f88895b003425644ab801a12aa775c00d1dd538360068e0c9cc30034730443d801a10f27cbc00d1f2d379e0068de6a13300349ab4a6b801a29aa552c00d1549420600692f0a0830034a5f40fb801a03ea2cec00d0b3939760068e5c9d9b00347664fef801a429a646c00d1919274600689d09f5b0034ab94b4b801a2d2a7c7c00d21012f360068bcc9ee300349544f0f801a4e8a143c00d050d0d1600683448c4b00343124e51801a394274ac00d28d10cee006833a954300345504e75801a501a71cc00d272d37d600692de9bc700348be4d73801a480a3e4c00d0f911d36006874c97df003484c40d5801a0352014c00d0051128e00684a2953b2bcc00684470d1a5034a8e88ab0dbe2fbc5778533153a182430e8ef91e420d4406a8c678c6e0a4452b4bf18c0e2b9a4d4c61d042226a25a7c31922852a7606688130ff220bc3f9904121922a1c2a290cd169e506c5ff4a878dbe25d49838b50935321ec36949498216264a438c5a127a121ae30e842f1e7643dc0dc865b104709bc79047498a6e257a38fc609150d111e48284468d4318742ad887111aa465432e868f298647d4a774651a2ea3a922ebc531075a21ac31f86410c0a252225ec4f11539111e5748ac317e2111c25e93a917de2bbc2f28aeb1aca175c4f98497019a1c7c57845d7969e175c93489a8897b2ba422386a11586194457586df15da175c25e4651888e2b0c2f28aeb15aa125c5f780cd15de059c5578af10b22194238fc59105321a0c0ef882327aa1d22328c2990d0619442f046a1888e1a143388bf10a7e1c7ca4c83170d42003440f86df0ace1f2471c4b93a8862e4a5fcc28f122b187471940618a5220f482b816712ea240c2a283192bc20182223cae917de2b0c6b98de3088e3fbc6fa8609122a4d345fd4915892e1a3436f80cd0c3a319a223cc2b17de03342238bf717f62a2c5fa86092ace20b45fc81d4888f2fbc73a86df088e182448a8a8c888f2bcc24b80cd102620bc86490411d2a033441387f70c3a111c36f89750da61a3c5a84e95819a2ffc9da95cc9ceb) (q (ReplayFast.packedGroup 6 0x20bc3ff91ce93871d944e1527f8a8a1612064c4a50d1a0322933c6ab1e11497601f824ea49f13a4a395237801248dc921c093011e093291bc0090d1a5474627940d0f92556406a522d97fe3c22915c3a10821487601f8817049d48362f6899ca407265c274899a9dc30eec77052018b264bba8fdd24b29da18da5a7c2790c662d3c1b251ed83be2b828bac1f522e9479e2978f14999327c40e18a548ae7332459045718ae615c26dec1a317e5157629b855c97db164c5f6403b8d2e00ea46ac33d1b79175e27485d6919b235446648bf8cf622fa759c63d1d65320e1478c8280bf065402f49278626249a8ecc5630b090ae634682b88acf1b842b34e21811238828e9c4a128093af675e85fea39f19b496551bb8d0648aa872c05521c946be2979310a1031a1caef42fd85fa4202878c60921e11cbe29a872ea1b3148c86c47b781c21eda12bc2572b4d3eb60478fac8d47100c3514eb38d5a3aca10ec2790439469629d942c952712948e9472b84a21caa001c261000503f69cd80fc95132a245494e159c2a50fa787d39b1e1d38163759008953714a457c4a89951238142798a9aa343013c1ec49d789da13e44eb519fa07a477a8cac3f10d221274ad791c4a3231adc123518193f613a44fb517f956e13a4559517d82ba03d40ad50a9893a42a28bac25329cd454e19289ec8daf066436b4f138ae63c4a8a1cb1b227b13a45844b6b8cfa19ec5b5510b82da442c28d86651c95442e0b6851c97ef0c545fb8fec93771f2411a875288e726ec23950a9a1521a3406a8fbf0ae6137a86ec29300f203aa85fce6f2af63bca854c6df2a5e18948a14bdf8a662f7a627c3510e1130ee33e933e82971b4485441038206052a5b2cc3b09d2313a5aed33d16152ce65b284e916b9274e59c89d2a13b00942539422946714d42978a328aa70c442a94b578a6614d45ab4df58a6637d261fc5270a5a30fa84dc16705e92f665ec91d4a0bf4274a8a5049a13246da5acc5350a522d625cfc49d0a72145c28e8b930ada2e7a328c651203b191c25c5015940a1b22809c36106fd3c661898efd97ee091a751c0e723c53976a6290610c5e10da6b7d2251add37de051845a850f0a1c18a837e97ff14cc2978b068c4f12a45ff435386a6189c9fb484d8ad621322c4c4a30b1137d629a8a309adf07a413382469473198c8d749eb947227aa2c4d099209515762ae85889a932ffc0894c0d8dfa14e460684de977f19cc2ca8c4c95072efc3058a8299932b2c1908adc995348946a44c0d833a4f7a47ac1e9175223d2096c2d5068204b41644bff8d2a52425fec60b14ad2fde98d824a97eb0f3c5f8caa112852fb62cb89b68acf1a3c1aa85670dad276e30490ec93a7276c27489d297d7181ca5d4be185422f825f1c5370d7d2f86aea93ae97bf14d460641b9837218025ecc49f0a72474a5e5c6610a2d2ef605e80c10ae92ede18a94e4976b19d43334b938cea127c3334b9186920d2c06a4b8f801209325c5d5171be913362a084cd098e13141dc9098899b150425084a321320f2c2664b89ab2605525c3c53b1f3a145c05084aa96eb091c77e824a96e302bc87c4b5189e213b44c94b3f8cf2148c2a4909293a3127c4e84a918d564d7a543c55710b1284e19b8df693a319d48cf49798d4e437245ec34101a921c61f895268f830c4ca55476f894e397231cc5330a6a2f7a2a9c33b1e1d139619594970a92059c45e884e888f00ec57941a5a84e1b2a01dc66b019a25e45578929007606945618aef088e486443884e51caa20f2272c60914ad111e575832b0dda19ac0668cc910c2181c3048be3151a0c5472141a592f22abc494803b034a1bb419594572b91108e29e925c834b14f43768b8f034a49745c541a58a7a19d494380cd26be24f453d403b92522abc01d8423088e552c0d2832b0cd613945f68cc90aa513962748aec888f108c57784e5088e14d429991b117bd154e5f592870f1643fc41295150c0e057c100954317bd1396335928721fe1394303863889cb1e2c87f88250c0e059c4568be088472e3c5c48b930a6622b49c68b86807724a4557867d224a20b4415878b0efe2b0c19582992092206c75182b30a8a2094a8a811d02be059c2a984e500760696299852f17d900ee0d2820103b2047423a85450cfa0334876935f0c0e081412e876f0b7a1f04211803b07b6138a272c78b2a2a0804412860f150e129477b8bcb16e213922a9d125105a1e2ca8a882502ce057c14c882b0efe19f419582b32092206c23a8ea3031e15142bb8aef0aa614dc82f4553819a111c9af82050aa61fb43b749c3892e32a23d3c5570f4d25e60d181d112522cdc56a4933a8ae161a494c1a315e9241e30394ce915b1bac91848718656411c82b88190a8a53ec0af8fca90c3059c294862c8f531bbc1c1463993ba46c4573462d907a415c412459fa1fe20b2223c5330a522faa18fc62b0c5a03520e8c1d1167e07445de8b7483a30c7c18d8a1316a9068e31c81a3218218e40d181d10d0a21821b7c051238907463d486390d0a068c0e88447068e24142cf43479e420d1c30e86df0cea1504471836f13a11ea65fc81a28377092c8378efc834718e434286df088e19d40d187a9069a0a848528903093a06ec35e93948f5318e4342920f0c72111c3d481a3115a47523d4c1a30c721b7c22385e5293a) (ReplayFast.packedGroup 6 0x26241838a789763182c4f149898dd626245f24ba38d2e0b7c7b244238dd6108a5ccc6650cbe38e4875843701a603040689503154d2e5e84c8b858256055a547ca8f09da03325accb9716b12dee31e926096c740743fc444b8a6a112a4efc4e913bd2d7e31886352356476c1274b43a3b646aa08dc849229e046a59ecdcd1fa2402c7d18d69038d288e5a181d0942320dc3d2882d0f16284450e9317144529fe41b87a5105a1e2c5b18ba3262e2f3a50cd13f2b51275e1e98cdc938f275c5f984f1138d285e8d5863728be3aea50acdd71f5607cc0fb8fd91ff218cc2e649e58dde2f8a4dac88b16be0cac19284b916f612548df4729942e285450c831b89da222a12ec6070c1227920edc32b226a20ac3bf882d0f160d6c92884750cf254b414c9515056608040ed8ef704ba182c61042f1936a2cc430592e6840b1aac33e82990d363bd4416882b106e1e2c3bf87a506362f0417782f1056645cc394910d040a2ec453f431b936a0c6c53fc60b178d27ae50889eb1e1128d650e8b85167a2e6453f827d0c16026c7848c7f190a321c0f9881718b91f8ea3287e293d327a43058a34a78352147d153bda98a46ac10b80d31d754ed61078ebca3271f249a646258c661892887d0d52326092a873d0e7221e081223fc3db08fe18026e3d03d2572137a6dbc8ff1b6e07c46e3462581d618929d8c42901a94e8e11693fd17614e7e3a98172a73b1fe43c094ae90f7187436f868d22d239dc43d86d298271a0c0ef94b124992f0633e829924792e866098b59174222fc5e0539783e20aca9cac1c325e505661d68158a6f702ac31b41b583d606c40da94c290db43342a2886d06cd4dde36f861d0b2a5314135921328aa085a61acc35075a30729abc21126514a8625292e0a1e30f342dd4823904639da607c59121e123a660788e882eb03440ba511b8cda446a73bc6df0c3a4a84790439f873e00a272ece5d071e4182718ce311ced4d461078c38a69b187462a533d8bfe18042d0843681f700a407d80f509bd4ba6ab7804720ed4a868d186d2972f2e5c81f8bc09d072cbc74146d9886e540436c50b98b1e42e2553cecd0bfd0e7e255839e95332a645535145805210d48204df38dbe537c21b914501a237ca2e4c5c926792da631f92f29673163c97f45c38b22170a389d2e925fd1b5e29992a08ad719ec33e8b38819315ac346871301921ad436b80b68a231b7c30e85110da52cd630386b0934f2da459a89a6984b4ddc5ec4aa7984a182c5534c498d4e1aa4624534990261944547533f8cda555299ec33317254cce4348456a6530c3c98089ae97772eec604931916a54956a2295690f3e183c3c5925529894c562a2860f228d4c4e33090f6a623064c8ef819906150d7e184835f26030c240ca830ea3370f6c8cd85fc9aab087c09e8d54a5d3008caba52e7a99e2cc27bccf791f1610246cc4b7787b64c145a0c02725d12cc6598832b064a2dda598cb3106422d02881d3012206409c2009024a2070ff4203902a97a7034c97344b38b2217048f485ac851b20541468ea5100612ca5d2c5a122064b525b4cba517a60c6c5b452e98b424bfa968c3e703a11b2634086c92bba2142618c6a727812f961f192e91c964b42547c6a70d5230c238fc71f17ca182c547439f886a0e7a61cd56d048d303e607931118712d7e2998b3296872d142768b3396be2d0c190832516654c461d383ab1845303e1d483ab181d4c363308d9f09454c262c892f2a60f40bc6f0840320594bce33692f2a60b0fdc23f83db01a606e24e0c9c11b194bfe86585fc99bb39448658cdca5e3009429c84352ae94ba60b991dea2f7064c8bd830a8ba317442ff46d98c5e1b62971c44f0d7d4b7e346862f27f14b666cf8eeaa5ab10b430152cb88f218024efc4f113bd28f66ee84e0947728f42a48a3aa58316e42f94ffb833a0d826e8d2c109bd372e05e83609b930ffc7dc4dc19dee0f6a6dacdb51b8137166e58dc5081610347fd4dc59b92101c6e24dcb9ba2372a959c19709c541e62b1855f17dd3fae95988889d570e3483c476f8b361dba73ccda111120ffc7188e788edf3fac3b7802888430f6c23f91aa83af075c2108eaa9cf339dc1ff8e78a593166c97752c39ac207c46b152c181a245da516c02507ad28965128a2d299e28ba959d58103e642fa922c53526bd44fe0d892cf298936e61f38446927b14f449e4db59b6a36e42058fe09b6b10342038db4911b44fc4468dad03ea3e8289fcfcf227e3e528b1cdad1f82100c7dd5003a48a07cc7fec4091f693f9602783d680db094c0364dd19ffa400a6e0cdbb1fc610247f449c1a5663d8a12cc25904c23702036c0df03ea001e142800700d9219e00d8866937b070c6d24985930a270470389bc9b9f369c6d583fb1b49219e4338db890c719bc43148679b6a0fec6db401b803610242018fde8037006c7f243e787ce219c8b18dd49ad335a46ea84011ba135a62028d6890cf219c1fd8dcea56710247ae52a9a8960b3a61fc66f102a200c1d585ab0c963a923d3c69502621e9a60dcf8f17e1304e61f8c130a46306a293c9950a4e2662950c52918612a6e29a8a9a972f14d42948b96978314d42948bc0a53314a458c528f8a6614a458251f98a662c3a2ced1f90b3a2d2a943c67b0cf22d9266fc4f319be2e0a3dbc4670f6d4a0e34d91cf905a))) (q (ReplayFast.packedGroup 6 0x3a412742f184de5204108934d1b963b12076c2f1007203b418a86972856380c7f686ed051e00fc0d88c5105c61e342ca9481041e4a441de84c325750bc623980ed007251dc4fd89f313ea1224376828f243227e459f876f140503b623980ed05e1104630e94c481db104401c85df0ce61bec076476fa90218748d5890528b51bee33d936b0cd64c3c77a882d105e033427988f685e3104423982f108e6104401c86fb0ce619ac34f882d106620bc3dd88f7128a12243b74945a6d619ac87f9279158a1bdc58148f7a6d62bec87f887515962c44394c5392451104623984110e52182c0db476fa90244fc91544118d3e20cc3dd86fb08e6520489f80ad07421dbc52b8a5f14b21224208476f8bbe182c57f8ab103be3e541148e468e53295c2798a5e8df700e423985df141a28cc4fd8bb113e613cc94490ed140627bc37bc33d22d1176e70389f488e7529401c44239f56375c0fb8ff887c34a2478a82e18d5628720e3d2771de906de57d84f315cd03b657884f3163900e62d286970b2a52040db821900720f241e082df227e002490e80ed07c20c8c170835914463e8c7e88dcd201610340e343e1801252041e083c90ce62d7c32442e18d2e06dc01c82df01da52041e08009243a44fc2ca929307920e84717867306463af49da835904020b843b782970d3e20b41f0878b0eca4f04177872885c344fc34b82df29020f041e4867327422d7c34c86bf089e0b848d540eda90200241dd8595252638bc33980ed0d1a0c8c75e820d1ced0f862ca9481036e0c8c4159047105a1d9401c83c907422ccc4458a7f136a2ad2191c31304223af2076c42f21ee3284107802909563b548d381010bb503268aa88f6807306dca4085951c5e19cc2d28697019200e4076913f0bda0b7c004887b06b208641e9897f211a288c15583232336487459e43238d221dbc333804b094a05dc19140ed836e002401c80c9290221ec1ac82190b2a38bc2d2869725220f141de8c39041e00a416f913f0bbe466c9d0869b05c246ac076853923aa412407a949516fa269459e40ed8b2a52042ef919b227e0d642d28ebb0182564c6b481d1167900e60649481036e21ec2ca86730d2e108c01c84a5001203b41e9897f211a0aac33386770d2207bc16f869916be1afc17091ab23b6143c72d42e19056411c3078633049e00fc6289015142103b60db800900721a5c21180c9290221ec1ac85951c5e4a441de85392a4630e4107904905c21a7c89f94950c6a31445088a051eb500e634b81b708460324a40887b06b2165401c897f211a05dc16f85df2336403472d81d1007e3ac201cd481036e16540048ebd04024ed4064887b28ba1a5c2118359043238bc33985a50cd64a441de802901da0b7c89f90350d3e20b43c58b590ff2177c8cd896b0d7e130c8068fab1fb23a9c80f901b03a2269c2398059034200e424483e10df62cc44a286f692d718c431a91ab049e10dc06080a8860f12a418345898d7a093a064d481036e21ec064858890f755bc025907688470864a4085a507f2106416f913f084516260db94811cba084443d44239f563f6480f81c71bad081630e8205071e46aa183c68d28624b82178c0cd1be23c52102c61d1be646aa0dbc5df0b2a38bc33981b7040a43dc29d86310d7e0bec18b4205a90206dc1e486970bda08144ee8697040a52040db82f1079244fc16f83a1283e20b44158765208e0c1c7d58fd9142a07c440b8ff8860f291c1838a1f141228ec92b4307911627e2178c5950ce6530c30e91ab089e080c18b82f922d1081645681b78bda1a5c5d181b7040a56d44ee42ed8d2e37d45d89289144a13b45214205836e2e8c34b85ed13ba2e8c0db85ed290228bc5478989211a25fca2a82210b2a466c89f869705be1bac50b945b2196418417682051bea4a244f542eda9022624375945b20c206dca2a8595142e432c51785ed211a25fc110919b227e1a5c16f8bb1040b31441839494836f2e8c2ca94810bda466c34b82df1c5e19ac1de83cf0b1247545e093a108461a6c41681b70052426407a949516fa35a40668984836f1624a4083cf077a38bc0db8ba30b1247540118ce502762f049d0859529020ef4211869b1056411c2f6896b149614e450c82ed0a8a0bc460f82048b1325aca4083cf077a2e8c89f869705be17b42ca8e2f0ce626245cc8a2f146a2864014858914963144a4a810f1709292e34b8a33144a4a242798a4a946b4e8418b945d206a3bd45d08a3292d752041e783bd174616542f6919b0d2e0b7c717866b0d5a16245cb91d517824e8434d882d12d600a484c80f5292a2df46b4898492d72e5ca4083cf077a38bc51a81b79c7206dc18b896b298928d6a408b9723aa2f049d08bb10046339409d869b1056411c29c86af077a17b42ca8a1905da151410282f185e24312102d481044244fc51a8205157d2f06a4085950bda466c88a4b97a9020f3c1de8221227e1a5c16f85ed0b2a38bc339898917322ec462894952b2602f40608ebb235618c45e08b9700512f06a408595004628640b983170f1a130c53c4a2f8c3a1b7c50b4589a9020f3c1de8ba30b2a17b48cd913f0d2e0b7c7178673206a0c5c71c8a190946162433394950cee1a6c415904708461bac2f694811312285c6b495c918a2183c30e91bd145d2ec65d889f4931318d43198a16860f) (q (ReplayFast.packedGroup 6 0x50aca04896d056e08346e98361017a06648f18154807725ac01d81da93d74cbca9049a5a92e548418c860f0f8100ee4d2803b26d648644f5938d15f62be478d854905aa578c4ca49a593d600ec9b59135105a1d049c68af72856025c78d82d5134a26524f5c03b26d644d4416878b051e3fb44b68201271a27aa01dc93d2856025c147831500760adc9939135105a1d0433c938d15ee265408590d10302570457c403ba64e3fb4100828f226a20b43c5800b12da00ec4f5cab12a2a2b1201dd135105a19ac303876f250a0eb401d892f0bce2aec9458acf0c1e242a0edc96b13d6076a502c315131127ae00589eb127a2c6c90c8b131e36152416a95e3133924f633a893c93d7002c57e8b090a6244d441687412856025c78d82d512ae060a4f4c60f0c964f924d2c10b0305076e0058afd12d6002c4fe8ab9299e002c0ed828f12da2b324bfceb316d23bd24b5c00b12fe25ac5018ccd1d662c0c5338a990cd614d483891eb281e4d1c595496b92fe26944b59135105a1ffc35389e913ea22049af83a126e22a6a4f4d135105a1a9c922496b94b2181c4b549a5934a25fa4f2caff075a2c2a4bfc00b164e002c53086790d4e25fc9b48ef493af2c3c58185d7164126d61d685b2922713b448949a591fe4c9c94449898dda1afa4bfc60b15f925ae944853514b123fe304860714b1233618c93b91035097612e89e88fdb024404a851a8fb74a2459347a98c0e182c530400b8bbe002a398c60f226d1bfe7179481177e19420d3c49d1c19048629e87430701002e0058595024238bc0d3948087c318d4a9142ed8b2a180c3ed94c4840b19ac102882d0d3218f49d642058eca2d8a090c20505da048400594810b2a17b44bf919b001252042f6921d0d2e0d241738d6916a22ba2102c6ff05da002417681210ce61a5ca40859510f617b41f083a116be45c443b85211d7a09ac10082050d3e20b43c587650e1a2b645878b05158e059c8e6470d897e222c4be46ff80162efca40870d05da00242f6921d069304c40aa42ed82421a5c1a482ed07c317b417389bf1ec90bb600583e105da0d349bb42ed8bda0f841a4948107421654090800b23360c642ca8e2f0ce61a5409882ed0cca0a848e3908927b61d34a6242ed8d2e1a5449f8667092a1cc494382ed13aa1bfc5444731a63e19ac34f882d105e1d949a484b912ca2a0a1f0d4810b2a17b4a2a919b1952002c34a8131294e4eba1a4c5ed06910f4e06990da869302b4090873107a61fb40058349069652042ca8e2f0242525437588cd29b60f821e9d48107a61ea23f6c00b054252041e9897f0fd9233633986331312531417c88768fdb1654717867302623bac02281548e63048400586970e6252041e9859505ce32a492f87a88e6352041e981210e621ea618b85950ce61f8c37592ff10ee516a398c59500160a84a4083d319524eba37dc8ff1b6e369a36cc4190b7519461e783bd1835126ea1b8f2285e312748db951705e10e064b09519093a0bc66718d48856f0b543d44121801638bca4085950242069e1de8bf48243069c090800b0d2e52042f689bf12fe06fe16a813102ad069e2f6800b05e2177ca40908d07a61654005867319524ea40d39229037d069ea4083d3024216540058543034e18cc3f185fd0a1e4c920d3c00b27521654a4083d31952069c8468381066e06fe4eb8045037d069e00582f10bbe520400582d5292a0f4c2ca867319524ea40df81a7245106fe3f1888d037d069e09085430016165433982a1127d0486a40800b0936002c37785952902177c2f6945505e20adc8cd8ca902420c441ba8a87034d126e2ca83cf1c5e0ef45f842b7815a1bbc2ca94811c5e17b4a2a908d056e4bfc3f189d7261601141bc833f06820f8607580d485e31654a4086732856012c78d940926420aec1628390856f1bbc50941bf9bea2ec41f041218ce61bbc2ca89e502421f8c0d3d45b25fd048615080ed866e4c9495c82d080730a6417a400b81da002c55981210072069c147942b1fda0bc4a0441a781da002c57b932700721a5c52d860b25122c3ca2a94810bda1b644ee41218bbe03b4005945503d600e4a4088cd044227dc5858af712d6296a005c5df00162aec33d8ab101da2d5ca2a8039290217b41d088cd155e2944276860b0d3249e44168abf0f861b642268489156d002e07680390d2e19f4328869b105a20cc41588350eca20243fb86fb134a1dfc99385df28aa07aca4085950bda0e8484688cd097e12e44458bb1130a26d4325864f0932126c0ef93e5056e183c2fe94c51ca208040158045001604ec09e82e31b61002e3bf82b302421cc43f6883f13d62964460800b037e069a4f5c60b26fa297a37dc67d0ca21a6c416876501da00e437694810bda0e84466898509da222c37d49b594c6182c57f46fb874226d430589a70df526d652e89a78a6e16324c2cbfd15cd194607693270cfa26144d28699105a1d94a4083a10ca1269634b85ed13b9261607693270bbe51540f58039290217b436c88cd04422694944898514052696276928915e926165818a67165625ae04d81df1c8d23363768315051e21eca158fed041a3b1405e891520251b662ca86ed0c3a104448a85fd051e51941ce88cd067a1b624a2c4ed097123de20c815d22fa1c323b7d0ff158d1bee57b888b15f103b62f680ec88e7) (ReplayFast.packedGroup 6 0x52c9b58ab10cfa01840de8eb30d3620b49af8a590f521f6e30d928a8f531e240a5936b00c206f47598ab10cfa1a6c416935f14b220ac823883310120a3c3d4891516051ea614786ed15f61f6c27487a88fb70a3c57f8ab113ea571ca96860f158a23343e047a993d62bdc90c8af882971f6c50f878900c2052c41685e70f522b9c993891315ed1f6e50f87da829744d4581814b039d287e3c48ab10cfa23fc50f8aff1dee3c5c0a58201158a2c0c82f869a943f4c3c47f8833101227d44ebd28b0c1e571a3edc061037a4d045ac897e8f5324f40e747898a6a181c03081bd12fd110e61d856124ed0186221800b00c22bf22e7c2a71679167e20e8ff08ab3077c59144438fb615642218061001630643d4444380c2002c3ed88df0ab2110c3058a6112d62b342cf85cf2a3a42cc8c9459f801601844b58acd15721e2496b816716c6167c58947db888652744eb800b00c24da43ed49d78886002c030860b14c226ae00490348887002c030855917be110c3d4c9d70fb6159e6b383668887002c03085591356110c3d4914312ca1a7c18c883722d21e94593856713cb5114566456785422792221c9ab0c16156422187a7001601845308b131156159c5938acd24fe1d2a4d5c55900c2002c30589ab16362ae48a1869f25a620d441b8b270fee1e9443649ab80c2002c55c8a610cfa002434d882d106e1e2c3d29317159a06564b68195015e21da0cac1952ade198c00a81da8887002c030811512ae00ec34b84428b9f3b8c593459f92d6002424e853923aa4dc45499517021e4d4472845598076002c0308ade836f002418b4199823a137a030c9ab036e01842e785590b3e4dac944863d16060e840cc49d78cd61e7c3d08b7b0ff126ae2ac81b712d623fa0dbc9ab007601842e7859f15ae2c0c36f861d1c920c641b389650f4206dc41785e7266126ae030803b143d173e0308559170e1564030803b135625ac56b8a59226a20dc3d2914b13e91566512855900c2167c01d8ad713ae2bdc57d868f09d2173c7904a258ab24c7c030859f007644d494488370c121e945a58a1fa26a20dc3d28ad7118751145624559a64e15622b3c2a103291566030859f00162e842b382a1032a28944fa4195a0ee55bc8d68f4f12da28d4008819502e6547c781855908662f2a2b3c5670cd62c0c50f882d261e158457f45679532230c2b38b02953322ac54c45678d1e159c5cb4ba180c2167c01d9289226a182441b87a513562d2e1508ad714b227967a790c312d926ae89a882b208e018401d8ad7158a49fc7aa476f813620c20ccc675069a1a3c150849d0dfa1ad435e8e5680c301842cf81990c870d3444341998a6a167c03082a10332181c944863d0742190c77a867b25922caa321c6a926e22c622adc59b169501865d080610ab64c9a030c59f1742181c01d800b0d2e19ac31e83a1075a0ea4030876f13561aac77a86b10c861d1c3c88bc10c5254ec10082ef0632392435a86fc93572e8c77a867b159e4dc48e288712b9626ac67194de8edf18f4335876f105a4c3c2f389e49743181c5d081990a6a1aac33592890c7a1ac41d0874726e247145d88b188ab74dac2ad8a9a97834dc433d8b15238a2ec60838eee97474dc422e41998c0e4c9c94481990c792e86a678ad2972f1874602459f8b3e2e5a512ca5911fe28925cbc03b121d2e1627e905c8b3f14d43038b970c7a0ea41d6897f03864a2401d800b0d2e0b7c4948ba11e12167c35585e7036a34240ef89e5170a298a2cfc6070b3e33344b58b0e9743002ca878ab312d62aac3558ef50bce30ea5ccc20128812e5e4fa85350c0e18f41d083ad13da27dc78486a926e227e236dc54506321b6a487cad71562554418c832522d22c0a31ec66b250618fc31e890e970f52745814b8592d62b3a2cfc66b15a649dc2cf869a923f49e466d891e97030cdc5f04b698d564bca5b1c99d09ee2c6a394c6750d521aac58c872915a52d465a8942496bf49344c14a8787c60f6c5434b598a6a2bfa17dce2f05f51b863708fbc96af16446094b3d8b4656a2598c49f25e1189e01286268abb1bbc2ae48e38dda238a547c5a125a92a0e24e8c0c90c31aac4304287aa3a42a205cc0b9050d29fe05e8f18949702e45c347df8a521f7a523c6b51ccd1fd62ca87f494870a3c5fb43479df20d1a4a8c30112a128ee2748ece85fb024417e4a3581ce3eb2519c53917024752517c7150c12255a50fd0ff1589286610892a724c5285633a9398807700ec30e928b1429052e70183152516052c2c24a1580764ea401d800b142a1bdc9b58a1904ba27bc93389ec9433285401d936b14321bdc47f8a1f144b070c4bf4a1f94a219f450f459f8a6a167a50fcef512fe1aac0e18a52943b25fc77a81c30d52297250cc03b2752285401d86f7001630645308afd15722b343059266942f2fbc1bf4a15915600ea509cc771a5207dc6814a0d84022f0a4b5c2112ade21ec9748011002a21bc0ed8663273e46b20edccb11e0610da0ccc3ad161d00ee01d800b164e2c0c303896b0cd614d40cc8b2103b6268c27b869f105a43fc5068ad283b7175c58785350c0e284c0ed8ad2942719ac35590ff23ce3bd441684f324ee49c44388af4833300ec0cc896a94230b5450941999606002c5938199134612f449e8b0e941b25ac0edc28f12d9066618a828f1fda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x572597c66d17d50d769f780c7018a030c04a809129fa418c35a86b7233255fc1ae4aab8386295a2eec6290bb92a66752864b11952a2605180ea887b1274819843c94e327e40e18a5c85c31a9c170428d8cda0eac1464a6f9bf62cbc1118ea086830d0409b82c894db4fa44c14a3599c6474a218c0d51d9a4c2c0dc43eb88620edc1f54a1d87562bda502c66d0a620562323d05507aa1322322c6a725e518161508f4e8b6316844db428d851a191432386050b61277e61483ad1879276e7d78fb30806373a4ebd2211871084e5538ecd04264ec42fe49cb8a66265a4e1c42903711676150859c934b1e1c2a0874292a32ea451f8636928f481486349379d9a4a2a495d53d0c0618ac1cd46d78cba198436b4927808a0f5a18fc31f1915247e217892a885b10b40144915885a0ed42d093ce921f277c9d2437da1f60df246ad51d11a9231e40d8de6909735ec2ff82150051209690184f109ee2c1a411c575225a555a40dc027252d1ca60e7803a8daf208ca6145a7885e2f622aec6092729109e0b390bc86bf14cc56343578dda0c542ae431d90364c5442541c782ce44ea0b1c4290c01052e189821112da41dc547808f014a38e47878bd31469040e0a581c702063be436f81630626084450c91b506a210a48c9416382c6040c0e382fd8dbe18748b48f1313020d5a081c1c702c6052c2d2890f06be49dc34d882b106e411c3d281030626084470e8a8f05fa2c8457291af06d638e413c80a503c50bf61088a8f06261e9418e8427166e46bc18c836b061a09e417e442795b62694556431d884e2b72081d2770d3620dc3d2882d0f16040c2d38b1915a60c7455f45a7a88a520c59b4427956e4b14a0c860f04f22d2a1afc90f0296071c121c42f0a76519c2528cc7232e469c0cb845b01462f3476689ca8207040c57242378dd6186c77b8637015e08dc829423f84220d7a0b5c81f0dd614fc217855d212a116c02580a3048608fc31b9543208205ac76641c78296058c34b85a5038e1b7c2138e43062e4bb42b5c6df128e240c4a892c8884f1b5c21385e70b4e1a7c2b5869a8b4f20dc3d281630296071cacd861d084e179c2d386df0c6e2d3c52a45a79876169a213c6d70296071cacd86970b4a068c2138a890d3e20b43b28a5b0f522972213cc2b0d2e182421389dd1bfd1b5e45581c68b4f182434d928f105a4d7c50e86a913f1109e304869b251e20b49af863d0d520eac58241c7829649dc48781c70dae299c2a0869b105a1ffc2d286090b4e109ca33849f0f0e231a36bc14b038e058c93b890f0d3620dc3d2882d0dae245452846d78d4e15043ff860926be4e04a33849f084e4254a788a1f079605bc19941c7a4ee052c0e386d7212a0e845338609161e14cc31e41c782c649dc487869b106e1e9441a87f7029616940e38729104a245630c8a548e5314ec2178b4908b622c489580bf01ce1a5c16f81cf03da31444f146e18a8a451a0e3c6a70c12071a2d3c69b105a4a642d346d78dae1a6c4168a670b4f4d7c2a9c6a91631071e5ff81c682c7154c33a81630296150450245658a76519c466455d8a7610bc32486570caa145c76a90f7032e37dc76645538aa6058a19ec33d1431154e18a814b0b4e1bb4701828f17f247e493b8abf161e117459084e90d3620b43b2855d15a6084446681e3151e47dc58c80a51116154c1d0861f08524cca2aec78b0cda43fc14c89c31632192432b865529e232840af820105e911765fc8e03062a14fc8b8928b0cb21954310833b28123fec9a24443a7021172213c541093e10bc8d295750742008c59c85aa868f1a5c2d285f282c7052c2b28163084e1a341a344278b4e2c8493b8a670e5214bc3048ef482c7052c9bf81630b4e110c2ae8a670c121ca49bf8ef52532109c8d2861b07424e1c59545658b4e159454c8bff0dee2c8458784e90d3e20b43708a670d5a4d7a370cb2109d2247a2b2c5a7121e058c5ff85650cfa1b84489c61d11c63fba370cb2115a6299c58784e913b51596528917f15562adc30486ab23cd15769a2853f0c3a2454370856511c60a2c06a445d8cda11743fc44278aba207c29f88e31c6622c42138bee8a0354843988500919b10bc65889270cc224da19dc2111e9e3c0c8fb833a904b29c45368a6f09d2475a2d3c5a70c364a2c2d3859b0296186c87b85e7153244d441687650d4e4e049af8a5714a229743d4891314b64dfc52945a78dda2a640a59135105a1a9c3368825062a390c46685a718561fe22d3c8251532052c3768315119a390c14791351056411c4198809167a2d644eb89eb0b4e2c1a4ebd18113ae2d722d3d135105a1d9414786ed1056411c419880913d6222c58e89fb0b4e57425acc5a5162a27e42c8952d27ca2b24307821116973bb45ba4b3d956e27ac55a48cd8c92195c32a8a1e904b2a6489a882d0d4e052c33688250ff244d441687ff27022ffc24f8a1f26fe42e48d248258c121bb454c9135106a1fdc41988090296294452f8a6313c623342c893e526fe183c52d84e9104a475c52e4825a62614ec89a882d0f1653c450f815f0caa20944a58a529533052c549c6ef2461289624f8a1fa1ee469c3078c36922744d4416878b121654543078d58921f22b40a548cd94c6278ca968a52829716940a547a987560c6a215d1eb08561ff23c4c211235d052e3c4890f0f12) (ReplayFast.packedGroup 6 0x1b524a4c94915d1032609e80c8914f057c3d6483f8cc645a418094c28fd705bc8a247138b2a14ec21784a505f61c4a398c54925561cc4618479ba3ca525a3ccc5eb0345185e341867f16e5098e5a2930704c62f9230ac5b907a1142e0fa805288ef4ab457a44758c66093a219c6610cc604121d9c66d16790cde6aa833194de3a0a168c0132a150b2e16582d11b2e10046cc42d1880610147c542cb9efe364c2068f8084c71034202902a81db4c940af895b042a0a84ac2955d066e0c441b186ed2752084c0e780ed083a17e416583311c662fbc0b68a1105a200ec72193451856098c9528a75226a20b4417874126ca29c44534263822a073c79c82631d12293c517928885a31bb4165895b264a0c4419b80ed0bf2284415093a9066217ecaae8213039e085486083632ac63cb41318943022a0064749426385d20ab413182d0866356141888e4b1afa2fbc8b7426384c611d470586c50c2d0b4613182e9055a341435f850f25723b4c0c683310f321e6c16884691f850b4613182a10c2a16f45e182d0859703b499280d108ee11e421983b281db0c444ad821505422d245e1955d0426073c3769325066e430417482ad01da195432d85f705961afc16982d5257213f4a9186490a16045401d956300323a247498e911c161fac41f40ed86220a843769585264a0cdc2fe861f01da05b450b40ed8622256c10a82a116922f0c07642138dda0cdc1888595042617f4319837e8427256c2fc955d0dda0c443c693250a1e238c10a82a12b0a0cdc10981970dda0c443c693250a1e55741ce895b0bf208541509585066e084c06884370bda113c2ef9481084218dc992850f25720cdc64180bb2875084e2ca82a1207a084c9208bc303a129d666d8b2690333e748358bbc8f6b06746b943238b2a0844a408323194221ea3cac681056650e440c479389d62e8a26ec4dd06f51d2e19595da86770c6430241e3862208441478fed03c62dd4902881b009206bc15381ad20823c0c19d87b48983458ca9a840d0802369a230cd511aae07c46a943878d3644d4230417583a20e1c52680950006072c550865f0cca45a42f585ed02ea16e42ef83db0ce65024260874b0c6e1bac8c5474b8a8a50241ed860f0bf21d2c60b80091dfa2e1c5de95250a7a338c1738a4f138e3a9a3a5c009049600fc4e28af289831eb4332821907b6472487e82e707ce1e4c60f8af488f72bac57a8ad50e962b0a1c3c095000607440e58aa10bd617b40ba85df07b6030423c84c1070d118633d8c06870f030498d86652392338c1738a7883a3000c04a839d086e165406980c101a22a9c1c38c2103a2484a1c3c003073a537c21b80d10bda177c1ed838703a20ece95c903d238d0e1e1ce84370182000c2ca809501a22a9c06982170546250ca2a41d1986e48ca001c5eb0bda177c1ed8095185a000c2dc85b703a2437c996843701820344230847b23122a9c8af804d14f21694171813b1cf238c485f8bcb1b42222407083871c6a0ecc2df8e3a83a317ac26e8219000616e48b485ed0bbe0f6c1bd81d123124c6c6148795149b18cc11a94c483a30dec10c80030b7245a461685ed0bbe0f6c14881d1200a402c8038793129e374c72941d1801202fc05e80c1086e0094524839b052207441f38dd3049629e42fc908722de41f42714a49862608448364795a5a21e4e8028fd1200e37347fa803304a60ffc0fa94e689bb502416f44c194860a3c2fc8e32800745a42f585ed0bbe0f6c00594811d76030423d87951d8a130443d942b05be2d14526900f1fa2401c6e68e53278203742018002898352048b485eb0bda3aec060879505da002c61685df187a2764a2a8ebb01823b141c79501074231241ed841d1492130426184dd0f2643cc62e8c091802079c63f8a7498033ac46004c099d623022524cebb01823b1424e904b149131fe04d8c890e5d31767588be694933fac5248bca987b52042f68ebb2a0230b42ef83db186e4bec1854c378182034c35b8311264530b62f685df07b64ae40ba94812a02138a0bac5b7184205d4012817302ee02f498d8c298626246c1088633049505d621b81db02e9308686f8edb26c210da60fd48715a929f60e581c9005129d653e8a748a2b14dc28a90f2949b3ea46ea8fd72032408c0f98a4c8ecf17b43b385bb1837205c31b47678ece18da60cc5df0bda0f6a609c25303e2494a606c6670b6e4812602c69529512ff66648ade88331064a4a4b878c621afa2ced57f0b392aae55589f293b32e1c9de48a7985a229c4ec4bf7899e174a5ccd1ad0cc632c2231c64d1732551a20fc463282a107a5fac82d10561f84823850090832fb42dd446388c610ec4204bf3a44e3b125f5c143233a050473247cb8f9651421d8cf571c563d441d88f5297cb376c2008dde97c3103420281f51ffd2f7e13e93a297373aa45cd8143027e35da124c1b124960922516c011145911ce86a84730105128e25184c897b309cca7690a4979f0c641bd4bcb9fee3c025e3ce312b160ff46d04bc3a44a512c1844bc18b3207242dd4bb199c63c424ebd06f13ad2e8e8eb90b112492ce68958b38974314ec2179574972f484c5534b878bee17e47c64b7b887a1d0a5b1c3fb0b8d2d662ca893e969f165487b41a9835232a22e8c59b208a17425a5c43303712cf63378b0892a306a44a84b39aa66)) (q (ReplayFast.packedGroup 6 0x17944d043b5933a0e5c4d085f11326265c2988b94872f1a5c1cb83e313460bfc34b839707c6268c4c186090b4a1da426987eb12fd0e5e1da8397120a268a1dac9990d520e5c4d18769132a149c5c68607169a559477a43978d2e15944c883b51856263c92883970a8a26642a4899b268a0efc3038994872f159434b899118560e5c928860f0a8a451c48389948acb040c9d489a32516183c2b1c35b0aaf0c64a04449f921a127c4378c3d29e1145630387d5100219b443a89051331134e4ca852d0a4e1a844cd447b8a7e40221f2d5c3133d0f8e4d083e3132244d441687ff13060f94610899e87cb260c2d28103226a20b4076898f1522166c34983e5132a149c298899713a200ea1f2c9cb144a0f921f1c363134244d441b87a513220f8ca22898e876b26844c88c2b08f626543038f17133e0ed49a0447b86262194466835b24a2266430785491f06266c32a905287c744d441686a713064d7c1f1899501420f96294899887c749144c1439793422644615835a861b03b408143098bca267a17fd3a902050bb6ae391e9248d05b62978529133656d44cc40b98d7a0c2418682a92a3d02a62cb85ba800722b400140758a6a182c40940038006518403a851528f101d600182ed0172165437580751e06157c2ef91fb015a0744a2f95c9185a0dc40828f2314f101d62ca84371d760e7452685ba800702e42ca86eb29b601d4001816d086e00541ce80a9185105b62ca8e2f0ce621dca3c816d05fe2a9a001c6eb0bbe17b403a83db0b2a536c17680b90bd622ac05f80bd22de47ec30785f9134e000c21b8ebb185a0c64a108e1b004a0e742dd923b1e360a5c8638c2905c6374c0aa89c5023a2bcc9d0835b247a2d5203ad1ab1c5e01d48ec8ecc80eb1d4405e86730172165465880ad05da17ac81a917100ea0b7c0828f232a3e29e2082c011004a3b6c99040758ce638bc2ca88ab0bd602e417686eb29b60f8c3018215196202b4075839701ae02f42bb8f271cea017c180959905c605440a78075020a161401484d3070a36845e5958b08ca10041f24397817a197433284a7233e3dc46198e7485db19cc05c85eb0b2a38bc37580ed05421a5433393cb127e076c2ef80ad02ea54a430191ab042a489431992d928da2e440758045008616ea0bad45f29b502e62ca82ed0b7602e4a62921522dd02e62f685eb0bbe02e45438bbf02ee0bb491d85951e4616ec339863302ea10845bb905d072e4f2c004860322c2155c53c8a8711560b9c8c2854508f62bccac58bcb080e38c223dd58b179638c4203847a8aaf1bac1bf82bb1e3505d62ca82ed0c66188430f85ed11561bac2ef80b9150e2efc34a85bb035238bc33985572a5210dc9c28667073a03540ba800927b60aec1c145578b2a16ec717943d286a29f205cc59505da16ec2ef81a9247622ac2f585ed0ce602e40db82df06b221dc0018603235645843078d5b1602155c7b28a2322060d6c5f445578bbe19cc21095772422161205cc6eb134e1654375826b23b2165417685bb0dd6177c0d488ab1c5e0d8400191ab287a187c05c8ecc85db1bac8f785950dd616e42ab826b05da002c2ef85ed233622ac2f58e2f0ce651544ec8009243a16142b1855f2a021f248d5824f00964c842b2836109ba2d1416f8c871b9915969e58f89057e3ac457945578ce614dc2ab8877238606da1dfd2890dd614841908932876b06f403042fb87920efc2f9416f8d2a51b2050d09505f61b9431880a1079a0f0c3b585f28143028417d85650dd614ec36f94670d6e10bc88588b1018246640b783b5194e00a21dac2fb0dbe1bac29d86b70aca1acc217910b116203048cc816f094a02fc31886e5004e3b841c683b5072617cc5ea859d26b1028629d82fb0dd61b7ca3386b7085e02848a3910b042a292c76642fb85f61e32643d2cf0c663cf478f8a008f1b1e340504819aa1e27b23f5ca6d1339028629d842f245e550c7948f3b0c0618043f5816d0cc23b3428b80a1103126ce35d8659061d1e36217853b0f1a1afc17f91968f1b1e347ce47ed82f2340a3c6c6571daa05bc2b2853b0ce2024c45880a1169208544d980288acb14ec18987ed085e442c2b286bf015e1e3412782470146003431b478d885e14ec18985650d7e1e343f68c87047a3e72643c0af0cb20c4c70e824b1f8a028c3a68636946b133451a45658dd61b7c2b249b3936617ca3f6c53b0fda2332642c59b1ab1320e0858ab298ff324c0054c5d8b2a32c40e481cb2ae210d40144c49892e2fd24b2c6752476546424e87870772156c090473592ca1a7c18c8735106930f602392dc8ed34d343198769131a30f42f290a5133e25dc5ec81df1e7a0dc416e4c3d8ed226344d08103133a177c4bb924b05c6267c3d5c1df1e791da631982790dbe359461e87ab1c92266c4d0899106321da427988250f0e264a61ecd65133609e443286330bd61eac852852f133a264418c834d06aa263c1b286ab0f3e4d7c4c1951d0f9130de37e89968aa315448904c2b86320c94190898d0c0a263a610d24d12ed307e2f5899c945f54a45174c098a7e4b32239d0fd08e53006190835a97cb3ae46c44bc384fa0c947d34ba3881a3e7a5b9c53f00c12cf66c08f0703ea3c2a30bc67b0c2d29be5a28f5a945f417426d4a1782062bca508d59302b5231e91f88c692b71b7434293352346) (q (ReplayFast.packedGroup 6 0x1b941e08add04fe09ec5ff8b07075653f41cb852b00d6574a13fc0cb063218142b9427b81960d9c3cf87ff0faa2bec004907483f30f245838add07822c8455b83250be22bb4065867f0d4e16f446988d70bd62c6c4fd85910756077c5028afb0a2a2b2c0fc90cf06d246ec13d827f0f2a3c740b386110e4514560a58211037a206c9a991670b5e11fc4038fdf0ec62e747f143c98be22bb41e08b210d4e032c2f58b1b00123e1483a85212b862bea11fc313047d0f0606588d906ab547436f861d1e26464a176c2970ccd0b5e987868f106e1e9410e422d86aa1f2210ecf2121864d320fcc51515b9032e1e48b1d074a2c7c52f85eb0be22c6c57692a50c12032c0fc86030bfa09c4307861d16420bb433f84b307ba430432e41f9874a2c7c2f58b1b07922c7452f89fb249a201c3b192a50be22bb42d081f924d20e5c03581fb03be430455b41f981960e9458f85eb16360f2458e8a5f13f6493440387750ec618240e792a50be22bb456e827d045a07e40ff820108fe167c30040cb874a2c7c2f58b1b07922c7452f89fb249a201c3b181cf254a17c457683db043a2b7432e83c104fa17d455b81f903fe032c03582d9133508761e483a5163e17c42f589fb15da2c6c58e8a5f043a1a84924421d8d5a09e41e483a5163e17c41ed8a5f0bd6073c95289fb163a07640ef8ab705ae49a40658c5121aa17e410e8e3c8d5b0e9458f85eb16360f2458e8a5f13f649344038763254a17c457681ff0d4301ac2ce465d874a2c7c2f58b1b07922c7452f89fb249a201c3ba87630c12073c95285f115da2b7413e822d03f207fc10085ff0b3f18cc5f08fa08b3b49a44cd45518bbe2c6a1e4c3a50bca2c7a1e0ca5f13f609f42d28a5f13f64a94734924c85db2adc2d285bd14be27ec95281cf03da2d5c17681df07f63e4a1d2c3a50aa22c6c0818a5f0c120f2458e867b0c862b2c35583c08aa30e9446c8913074a0f2434b8551163a10443218755156e27ec16f87aa8aa30e941e48b1d0cf6297c56583170d56110c57d936b0c163bd2221c61d08224e448d5844f269a4854a4043a596421a9c1e48b1d0cf6297c1d28b1b0c120f064978ef507422ffc9b59381014246921d2c3c914be0e9456e8b1d0cf627ec34d9339106d0e961e0867316421a9c1e48b1d0cf619ac52f88d90b2a52044fd8edb21be110c565943d2a5a107455b869b105a20bc3f083a500ea1abc57d90951622059c2838ee7092a2c1c34a8de72319110e1e085950bda0f24a4090df084206a44fd8aed037a2c7433d8213156e077c34d88332272006e00d81fa8793177c58d81030bbe2c6c52f89fb254a0f24304953112062b7418c89c917bd0f262ef92a513f6297c58d86090d2e2c8489a882d0ee23bdc221820127e62b72102c9dd04090f061d08a5f16421a9c335859507822bec00581bd0a4d0f061d08b210cf21a5c1e083c913ba1c4c899947c8a4f1dcc2cf872e875f18a46bd43a58cd6533c8ab90ff15f62c445128bfe853f1a5c00585ed0e5a277214ed3a90d2e2c7429385910b3a2b2c355867b0cd6236446988d7164249c441688330eca202432e860914be1bb418a83571c862c4458384970f520e941d78821053a0a7c37a928b0f62183c60b85510b81197634b852707421674565866b22ae43fc58891a517fd167657d8607163e4ea4a678b2088872c7ca988b21226a20b458d830d0b3a2d2432e81cf007610bc221465d963e0c3456588d90bce1974588835724322bec58389dd269d197633591568b3b2364304860714be2bec37693a90bce0c541ab8b2115da390c5889135160e1c043d44527963e19ac46c85bd0cf6164429386ad0c12181c34d8a5f15f620b4376831506ae1ffc3b28e43162216bc583947d104a06f424b82d51fda208434a8131244a0a5c1674527925e2c7a28ac0211595134e2ca943d073a10dc06980c101a22e5a105c3130512082c77e449f98ba0c8a1f2c0551bf90f8e03e949508bd0efe17392a8876b46cc005439782da1da4184c995061226740b68397134217942f8899f0a2a264a184c9950006266c2f589a10bda337c4c9416d93460f8c4cb83b502da2674001899b09a60f944c983bf134219e434c8595189226641848b4e877f307c0b6c99709a6264c1f2816d07560e5c4d086710a7e46c44cc897711161f5c8b88803001222044c143b587c6268c4ca849f0bd60efc1da899e893f0f8c4cb899513420e5c4ce80031336134c4c98489208620d43fb924e87c7127c4ca84d307c5127e4d185971342134c24f43e388720f8c4cd80030dd614f44ce8397210226821f1c9a307ca264c21c83e3133a149c2f589a08a4f264c33c916b1705127e1cb899d1326149c001899b0cf20f2434c849f106a26642b2c7f723ad0c2630789a10a4e0e5c4ce80031336129430d899f2192216c41a85450fee469c5c1899482db0e5c4d0830913360f9426989930d4e05b4290853b0a8226644cb854907561c349f18977278e1f5c0af8167083a200c4c78b9916bd05b62c8839713421b9433886bf0012260c304816d119630fc1d08c3687cb134c4c98527134217ac4ce85650a560f942cbc5411f09159645684d31326149c4d085e5133e17ac3728995076a14f48404527872e13cc4ce80031335134e2f889a1072e48321f2c99b07c7265429685a50d4e0f941dfc99d072e) (ReplayFast.packedGroup 6 0x3fe33280ff2aee23e4a114133820e1a1c48b82db023e1c54720821f027e0e5a08fc49d238a138425884de819f041c48b82db21821d548bc81eb22ce07b492580130046009c05f80cf01a6020408f81390492248438a8337072d03f648b82db218203f45ec875522f207ac139916703da492c009802305a2384405f80cf010204e408f824906620e5c5cd8a5114a60cac533411f814e002412340fd8d0e245c16d90c10ce2107c08f84ff076203f4099828b2846138407f885a851701248a090c1122e0b6c34384ff09520a2c18a80a7017a04e44a9428b922e0b6c374828b22520dfa145d0c1122e0b6c34384ff12a504ce07e90c1122e0b6c34384ff0762223c09994230cca254c447891706e20dd437482db2182064c09c830b019e0a3c319937b23ba114c0dc413381ce004414780a681fb430448b82db0d0e13fc1d8909d060e0dd41b88913130217ac147828b0c6647744c18023002212a4a69864709b603f4099907928ca2fbc3008b4b0852150a4c1d423130612947f592b92565260ea1184a5207a3faa4c0c5eb0a570a3c0e74307a182245c16d868709fe0ec4447830709c6136c332852a860f245c34390c105b613fc4c183071db62602183c6e90d0e16dc2dc891705b6430484e8671001238645e081cb04960dfc53e8f7104de067418383609307245c16d90c1240a260676889538f960e5a295c6710d0e1ba4860891705b6216c254912906fe0c54295485b981a508a1d8d591292a01f487e8397076207c4736411f8d0e245c16d90c1120e047c42d490799c604541fb9449093a374242dc68710b6430448b8953130200944834981922e0b6c894940892a70b6c00a83db0dd219c44a98139225203441fb83992b623c9c4adc6330bf9254e01180251db6223c1ba837101fa4c1200ac011002a23e66e1813890b71f2c48b82db072d107e343891705b619c420f885b071a39bc47c950490b7245c16d86872182216a20fc687122e0b6c860841f10b739bc27fc85b0229107e20f811f81060204060811e883f0f6c1cb895307ee5124068841f022a45dca7b441f9d2e358c74e8e9b1d323a7c0a085791cca107c0c984ff1cd5254e6718e6e92672ed42da8646925f12947bd945883cb07944464913a7360db2486c40b081a3eca483c953251523e607a89b7286d236612780432061235e902920a900320047b748d3a06e40e42df8fe8916319b44fe48658e9a0dfa0f2c88f17d6219409f81e4911f223c96181f703ea3a02435cb3d1b0a07c46c1486597d635d2431ceaf1ba9216e24e95ae87630ec47ac482597ca3afa15cc2b9174d03767bc8d9708163dda06cc0d901c203746a740d99b2e036471b48218c664294134895a8833106449d91c481b7393c07180db1ab92006011801d099a28b2094c08f025228d48f147d58a7e3e123d8c29712851e5629e8f848f27148c2a493be8f1b042c4fb476987522872397cb7d072d1cb68db86b5212d1c8e2f889f28b9304440878b3115421722386d2af0d9e4cd224fce2f093d1c063408bc28deb3be448944a182161e4a080c101239509268b38248863f031c18f43eb89420faa2d8c59b0b610d7616c835c86af380c1ab444d8a6a1132225c60b08951ab6050886a8d4303e4863462b8c56322a32ec1d92005056633681588beb09dc4c0459f894e28f22cec68124a915ce0a892348ae348ec54145258a4a218a226c60b0899158e37e89be8aa31ad45bd452b8bd6073a231c32108c514561508c5d24b1142e01888f918250f261538b74878348140b94369a85e2d9a17bc5b91e0a50aa14ec9c51b6a37141ed850a84f7032c0fc827f163e0a7409d89fb05662adc08182e31636177c58e81df04f50ace0fc80cb29aa09fc58f80cb03f24ea42b18b20853b266c13f8b1f053a0f040818550853b266c13f8b1f019607e415985ed053a2c6a159c99b056607e4065940903f209fc58f83c102062c6c01d85b901962c744fd8ab703be0da4576828f062a0bdc125803f1b690bde18c8ab7019608041088acb219e0bdcaed43c18782032a159c0cb03f21bb418a8e4304fe277458f8b1d0cf627ec1e48ab70d3220cc41588090efe50240ef831905661934ae843c98196266c1e0c1f906f70b5478d429d862a040c5c0829c84ff07e42ce85e50be2032c0fc8315027643041b4847304fd0da68b387551fd909fe06581f90bca17c457689fb00d6430458e8ab703be09fc2f583c1164219c4376831511b236cc35f832b03c62b2a13fc2731b1109ee1bd82731e7908165c8860483f307e458e80cb11b2081430d8ef7041a25d462a82910ae108160fc8b1d040a179458f859b0c3643dc5888ef70402032c78b8acb164215cc89a882d02ce1e2c179420583f22c742a880cb03f22c7413d8b2115f63c5c56586ab1dee08043368607040a2adc13f9514840b2bec30380cb03f22c7413d8b21040a4e0c2f28da2840b07e458e869315f6181c33680cb040a09ec5908f1715961aac77b82010b362b745c98297288209fe3c8936b0d6109ee30d8f170dbe55ac5a6420595f607e458e8bff160e177c58d8607075a17942f38205163d07e62de8add07822c840fc8b1f24e220ac41b90470f4a09ec55b92c50c1e09fca228aca84ff032c48d8103163509ee0fc83c1163e2c8433f8add04fe3e420fcc5eb163607e44fd85f115da)))) (q (q (ReplayFast.packedGroup 6 0x55439d8330809f074c0d7804d841e02c201bc04f004900ae4ed8dcf08123722012c2db022500760e992428003007415182a5005600dc000809500520e54a9381128003007433182a3054a00ac01b849d0c06024c0148001071a54940894001806e007415182a50cc6180c0498029040217f4307802b009a0a8414b8695055a127433a923b286a4f3c1f980d9027604c4a8d85c90aa2151488b94fd01ee08d411e80fb11ea0a2c16493df05aa51c40c2811b1b6a371412980db004a2c043c7829d0002014a012cc17004a20b4938411b95e60e1c60b8025105903ee34a88c681ef036400e86630c06024c01b82a3054a00a434a802b05421724a8d923b0bfa002430e8bbd025211d206cc01d054a00ac01b8112809b01043018093005213346714041812a10b201bc02b009e011ca6e802b003a013c0268663008e00dc004824f00821bf435a9097057e0af415d8c0520ba256a020c02b009a018400e804f0cc6011c08880370012093c020942b05ce18cc2fe89c118f62bca01bc00907c2093a015c01d054a0a8c15086630d2a00240158037173e21bca919367191a4baa01bc037003a00ac331849d11fa41748e283c71692466a01bc02b06de00da058c5ff1792180a01bc49d005623f400e806101ee471434a849d078e011457984e1057e3ac2015c01d05460a94004802b248600a4058838d01ee549c3318e510bfa00dc8e9806101b22bca07bc695093a4e9c39640d98c66093c03e82ca8163007415180090056490c251402b803a198c6cf802a806f0edc8e2402b803a0a8c152802b0ca2074a015c01d0546128a012c78b15a6426c58c401d804a00744a185a10b2a168c96482ad001208648e291d5236e1ad401b8135026e4ae48d692a3248600a401583c7009601141278b8f0bee17ec3e48d6f25be454406c837517963fac4f980b1081a562a01bc01d093a47144a185950d2a002433a85b1060e0f1c70e88ba804b00744a185950b464714951801d238a127434a80090cea490c0128307078e22ea012d0c12592250c2ca85f2803b03dc34a89430b46168400e80250b2a4b24004849d043219d44638d6f2486426445d802b009e0104023951712022e3c35a811b0bee17ec07d9097059a3f1c1a18375006e365c0f98f44806f06246da8f3f1c4e00dc4a78f40831301640f98d4f1b3635fc0298d8f04c206247a643759de23cb47128d871e663c9479a818904be0f921a1c49d120203ec71083431de23cb479b8d871e663c947978f391e6a062412f840b08de2eaa1a1c0d9055a02c439181a19ef2103406e40b19b12366c6ca8d7f1b1e068423780b0859b127448080fb0be216c207dc06105ce3cf47ae8f2b1b1a3d8471681f3088228da07bc01d0d2a250c2ca8009093a19d446392431176011ca15401d928616542d192c90d2a002409a82db003a03dc34a83430ae100764a18595003903de1698eb51add0096004849d0cea3e648d68211213203dc61e8de7171d007609a8025003a008c24e80fb060e38344b985f1059903ee09a82a5004a004400e8023093a19d434a94d30c8e488c07d4337803239ca198c41529a50bc601886a2859b04d415280230d2a0efc16642db860e0b6c2548025002200741988fe51ede19d42a0855b05e10cc633982db002204d434a8bed2a110c1e09a86950826534a16dc023003a009484c81350d2a534c2098bbf145907960f282db05150c164478a0085b754744828ebb29590a2e0f28e2f290224142ca864329864d3411a84d282a7054c124d011072d087e6d08bcb0802562a0f2c643275206dc221417b96ba1cd4570416581ca106a099c5910ab903fe149934c81fb144ca8b92dd098d039e48384fe81a70f742074015802a17c448b868705b6430406984ff0bca241a069c91713e60b6c1cb80d313ee1e342778e7e81a727cc913896113ea09fc24484f51f15033e2f589fc802b179400a409d9f763ed41fd8fc0806f12bc0678397013a38846c88d891afe365c6a78d95006e01640d08ee507120594378409d83e63cfc7138ef31e86209404e84d51e91033e02981f31e7e389c2208f4281571d548bc82731c21029e3aa917904e63f1200ac5f1122e0b6c86080fd020e033c00a90fd0156029c2dc8051176e073a055c015020e012405585b9103647c2055c917002a0b6c87e80cf020e4304053d1c527f6252405581df1b69005600a828f019e029c06940ab99062632053c91705b643546c54015922e0b6c06990d5019e362c48b82db21aa025c08390c104f2039c05580a7091a489c9fd894901fe00544e240ff820e489c38a87cb10821fac607895681a7041c48b82db01a656444a9891701a6041c16d9591019e43040c98fea81a750ac0678107122e0b6c09980d3072e07940418081017e004c10b891705b61a1c08380d3023e252409980cf0dd219c479383050602167c07f9495010603041fb8bc681ff041c7f540d38266033c3748687122e0b6c860867101a603fc8948f2681ff430448b82db019e064c083801101023faa069c10701fe05ec0118011004a12a410f821701021c544a480d3111a0fdc33386fb0b2a10141fe895723fe26f20bdc193027202f40418fea8267033c48b82db218205ec099421f895200940088933238905ee0c98397043e0044040888d028621ac0bd8460843f04e405e80831b15) (q (ReplayFast.packedGroup 6 0x224043808b015a06ec1ce81b10162143c70b41b1837602b437b86730dda252c2fc81b10bbe30641318edd0a1e0742131c089010e387c70a8e22837702b42ca86f70bfa41847108edd0dda18cc7934039905a00e400181a1905a0acc3a08efe83270224046819280731e2c044808b115200e4457419391923b9c467415d8326057444a88eb0bd621f404381a111ca504c46e415d91d606ec06d815d0112023404388cf1192125c3ef420b8a52233a0ddc8eb041609fc001815d119e23ac373815d12c619c4044808d04c609d400486bf0a7a253477387e70e8e06ea13ac529011202343368607107a427c93f850484c700244758c091181082e478815d0112023477f873f213e44ec467415d841623c4475815d0e9222d413f8eff0e8a1e8c7c382748417064c10580090d4e23ac044808b0a5e3bfc39f8747208e415c8e68263050e0a2c14e828912310a762f588ea851719b459a42898d4e19c437290091e2e548c472867f0512198c1508f830766183c35892c50c0e2422144c21105110a1e338891104221b948048f1711ca19fc1438663051346b47a7850f06323edc30042879f0632c4307850d258a4d8c47d4263801223ac29d91dc841705740fc8f6911d506ee77f88dd035f000c13d41a18bca23aa0c9c15d116906260ce8bcc830314cc044808703020596085839682bb0054475413f8b4a073a09cc6090272070c094863d074206f409480611ad6460478a86a90d5627e405089ee827318244bf81298a5e09ea08dc85f146e308c5e28a970cda4f3207ed34d01f7438c1bc404d8cea26fc6994047867e22f2014c00105be00a2022c04d03a500a602280f7003a000466b802926ea48ec07d8aef1be2011c0818607177503ee00e80fb1ec500a60148e2d008a00740008f611ec610fc02380fb81f63d7c2008f6481f73d8c0478f5d080e3d92047c38d26e5011e577810317cd011600082df238a007424e800100520114023801d238a3dbc8ea817314f1011e0688047025e064c1728a78808f138c75584de808b47548e28961005203dc00e8001177a01140cd819714f22e241724045a3aa03dc4b0857508fa00045e9912d003a47147b78173093a131cac78009008e0f54028804500c217f433191df04c6111a023c3930bf900a66e9800101f6478c05e811b005245dc397402981f6046c6e9801d000200a49b9838d1d6203f2014c00101f6046c6e9815b021e03dc8f19421018202f4023808f003a002424e867524764dc44d78bbd0252136c4eb8a2f00520fcc1fb95b1073232c2094c65f09b20c2c6dc411b81ee00048f180bd003a1274172814d023648ec9b8910127bd046e00082e5029a478c00e800926e60dcc1c9838d206a138c24e801d20fa32c461240fb811e03dc00e8001093a258407d82e523aa471402988010ef2012c5de8029071a4afc2f940fb9ba60074000815d1ba603ec4e080fd942e2bba07dcdd31ede3b1405e8139049103e6ad883f681ef000407b8bf905f903de00480f70dc60cf207bc0090cea03dc2a0820281ef19d4346849d12d641bc07b853929d62e2c42640f7842200740008009093a03dc35a84c7098a4ca472e93730cc60e3c65840f784221a3400492df14324cf41a8912f1b8e28bc5cc40db8002002400a86dd01b6390c96f952301ee084450c912f267903de000801505f903760dd824680bf017c7bc840701b9036e831868d093a1c3494084df1f8e471202fc1a11b21014e5f991c4809f2cec568401d801219d402789890d6a0004029804f003a0024147805e81b306f488d40c3a2ca093a02fc2e30705013e004903500a6007400082e5009e0f1c1db83c50f0e002470e805f0186031e4828b8d05f9030e0618e39047e02fc10540c394d2569202fc78700a6017c061804f078a002470e801d00020b9496d83c7076e3d9406c84c31ce6036c17e80c681b731040048e39171a0b949888ec1027e27344dc89ad13c2181c98c40d9803a0004172805f009e00241e38675236e1afc08986df01f24d5c063c35914dd030e02f804f078a002470e801d00020b941e383b70a724754a9186df1466044c07e856d01f22a948ef8a6e80bf00040814053809e0074000849d002a1a1c9f086b5236e104cad7404f8bda4714027801d1071013e37e86b5003a000406193e1000200748ca8787238a017c7518b8f0eaa030c9b88ce300a64174a6f8437009e31ea029cea300c2014a061c28f00bf002437e8787238a1ad4000801d049e374c8f180bd22ee1cbc02f801505c61cba02fd3e105c9014e16f8b291ab628dc3d58b5a809f138c060807a803b127400e9371238a575c3c38001001201342f685f11c3a39840d383ed07d6013c029828905221f2414382df03a62f5c03092e914dd014e00e91c50f0e4dc402685ed0012387473081a7279e0fb402985f90496059477e4053803a21a437e404f803a47143c39371009a17b40048e1d1cc2069c9e786fd0d6a0a3c5ba85f90c6d0136013804c803b013c29c853d0002007404880950186031c6cf8ef9173215d432d80f129ed00762f88787076e013c29c804d0986007424e95d7000200a40958c0a809b168c026404f876e0f1400486750d7e387482486311dd900760048675131250241db83c5093a575c3c380090a72130c027801f0039013e004804f1872083c02f80290256) (ReplayFast.packedGroup 6 0x17c3079409063217b45fc85eb15e60d6c57a4383800617b41bc8bf9051e0c547f6824b07064c6ca0480c1177a438c83092591b820e6c94e4383862a0a3c12586ed0ce61afc229906086f31bb43398315281217d43248bf91c060de47f68f1b1486072c0e485b7017a12ac24f906106c210d453543799e3619cca04837905762d621bcd28b094a2fe4a048edd0dda19cc18a85f50c920de42fc851e86f3067424f836086eb038c23382b884df47b455642498bd638bc30e84110b2a1b7c339868d22d20794a8e8f130da609bc37a8e77269a0b7c1808b7f142a4b8419b84d120b209221b9d0f100150dbe87e94950b750d1e0ee882d0cd61fe49448552868713cc5834335866a1e5c15c41dd868e49c41a383430d3e44d42f38b4903ba0dbc4e3813106e60dd4456892e86eb1e9c5a49525115a41721b9c4a7072a54921b7c675093a14f44b095190ab610f4671434791560d0e34f8343068e00041b784f301950dbe1a1836f0d3619ec89a837306860dbc89a85e315e90dce2f68c0686df0d1c000869f0d3619ec89a836f09e60dcc2f38aa90272314a1b9caef02722a521b7cc4b02722a8a1a3c69f0d3619ec89a86971806179c5b24343868609ec0f2869f0d3619ec89a84e909e636f42f38b5c8687079434f869b0cee1274000833f04f613cc0d1878700c10cfe33a833da0de4ffc85184c8866f19cc24d403980723dd2198c03921c9095e01c825685ff00e439042fd807235e2176c03922210b5e01c90f4859b00e438e42c98072460a15fc03922b90af601c9118857300e43e9429d80721dda143c2870b4a1a5c4f98aab03860a7457484bd15ce0a2611b85f2850f0ae414385a50346033457a9135105a0a749af828916920184217852915d50ae609d85a503462bd45748b51097a2b9c4a4869d15d605ac21780a11682247a14ec00114ad0a263048a9c850f0d1c37585a51dee186ca3f81ce84eb2a0454a944514f5098e00185f284171a9c31641ff8ed228aa0ddc1bb0bca29c4105827903761b040c986dd162a297430491eb100e1d8c4fc903b156a07fc035822fa9fa0e5a105c01503761b040c985a50bca2b6c52e81cf14e23f544fc880704fa1d8c10581fe84571b7434286710571082e5d18fa083a341fc4ba41bb8d0a3be40dd861d1e42067499a41bbaa3a464a07cd51d0e12313c07c8bd68363005490741939632064c0d881a3036b17c458b41b18bda1e645fd419395d6064c2f682ff1625064e0c981b103462b6c56485e7036a0b5c58a41b582062d842f38c43117e29120c9c193036317b4575419383461a5c2f38643036a040c16f81928343073c030419396c2310c3d58a4483031e1c582415d8bf21162056c2c70bb1026e1498378811b32b462f81411929022e00181ce81130b9c08a8336810f2c0404d8a64810b14bc2a7857c80730574042882d0d3619ec47285df01160574042882d00721a6c31f9135010e02244b788db11210226045815d010a20b4044869b0cf6239434f85610272259c27484f709e6253443988710345022e0ae8085105a022434d867b11ca1a7c89a808b011a22942b088a109d213dc279889f10ba21c444e408d815a0574042882d0d3619ec4728561011a179c0d140ad82ba021441680890d3619ec472869f226a00044aa84ed1271022e0ae8085105a44d404588f102ba0214416869b0cf623942f1815d010a20b4044869b0cf62394056869f0002158449684e9126102b60ae8085105a1a6c33d88e50c524134046c15d01120214416869f09e613b40008b0681170574042882d0d3619ec4729135114a15842f188a120862272044c085105a057485588a8810b021404487710e820574043808b112a023400188dd02061824321823111e206f494480610142082a046c15d1dfe0e92042c0850e8200e41b189ab1dfe07e2042c0ad011a1f844608193010a2334044c78b0072022404588af239a178417988f111520c64443408d8302023444a81bd0ee200e4043808b045609f443e418183420602046c8c9011a057400587e10d5a064a046c8f101121e2c01c808b239a023404487e11dce05740058741000622bc0508eff12b106063f0878b00720224046808b129a2504773895d0d5a02844b791cd123102b63b8815d0cd6021c0458439015a232429881b10302002c451860b045e1fe413c86a7269a25ba0c0c771037a060444a41b1887206c4030815c836310e40d887e10f1600e4042808b11ba22a40c9903f18ba22ba0d8c4390fc21e2c01c80850112022c46e81930ce616540e581c90a2a12ac45791cd11e20bd434782ec8303021c0459596815b1f0c0d888c8807306040ae81bb007222d40ae913511e254c40564181807206040ae41bb820600e4484867d0d3605720c0c5df015b4c3c4724039916a20b401c80ad0302486446e81a18ee2021c04588950c12496c118418191ba06840c088c883630234043860723a106060ae81030f161d04044808b115e06042998a9105e60b545e7889483430c340ae40ad905a06c40dd93a911ba02b481a81a08377057408188dc83631f840c940ad82ba0c5444a860911e2082c9444039807220b410980ad0362028424f41b1905a1f8433986ed12961484001827b0112023446785050a9215149c988f0815b1bb418887e1015a02847218192815b165433986ed1296))) (q (ReplayFast.packedGroup 6 0x73c08d800f05263fbc08b867101c208beab18cce81c318cc35c91c10ce602bc0e7813b0cea040c0708ccf227a4a92070c673039e351c6998d031a2a31dc6a680e108d20dc440c81f314ea00c41308331065e34e20f4c11b022e02bc13c86730ce219d40e782df2b3a3cf46988cf52ac6206401881f317fa49cc0bd87b71fa629d208dc117015e1ae433986590cae3f249d781cf05aa09a48ac945f05d6549472f845f0cea2ffc339867100c2558c62b87bd0235045e057811704ce194c32b871b01d2004c00f807f211607b414a813121ae12dc0234117947e099c05786730cea07b40f48013004608bc1638263022e1f2c3f58cce84c719d411782c7297108be33a818b29d2045a0d7c3212109068e80380cd0c2a40141fd900a81a7186497a9388819b03340d78af0819b09d406681a315a9033606985eb15de0ae4181827b045e2b9c30383630cda0ae41438263019a0564ac18ae9000211da117c00901a61b9433886490b2e2bac5748549045e544c557430381a60ae42f58aef04c603340048c09206a2b9c0ac8ae8845f034c250822e8573034c2f58263019a2bbc4f9813314ad0a2687482b8850f1e64069427581a61e6457a426381a6395429a853315ce1f5457441c78d5e485c2158fa710a207c440685c2835f179406941a3802a034e0d78aef15e6040c0d78af3038e0a1c181866b03ba20bc06682891026034c52b8af30dd6098c11b861b1dee51fc03040d395de181c579867903ba20dc3d288350fee20ac82381a301a6226c5468a8104ea1c7c1b3929b01420ca4545952104ae419a069c27b15e6077441b87a501a62b54a228ac281a72bcc0ee882b208e20dc1508f17042218148d7831901a62ebc5dc870b063a2eca144ce5514ae148414486390cea39647028c24860706bc494429f84aa038c166428795e606bc0e38aef0dda0a1c14f833b060624a219dc52117fe19d483d430395e606bc57781c7050e09ec0d78aef15e619ac0ee882f019a204c303829f051e2bcc0d786ed03ba20ac82389eb0be6186c2cd8ae721ee2baa14fcaf3035e071c52b4287850e0e5c16a8f1b14ad071e0ee882f105a2bbc3358609019a01d4a88830315ce2ba457580a10b4d06be57981af0676000c124821903ba20ac823882d0fc21d942ca866b019a2bd413d8e551c0e2b9c1b281c729020ed414f83a115d212e44458495237e2baa1b2cae7000609ec1248af51172077441b87a5106a1fdc41590470426028456a8aeb2a422cdc1b590670652095a0e3c00304f6092457a943d1586107421781c715d50cee57981af03ba20dc3d2824914ae2bd402f8ad5288a2cdc19d8ac2835f06bc00b8a56835f2bcc12481af155e19f40018595019a177c4f9869b245a182c13d8ae915ea2b9c5788c492a5a2bac0508ac2835f08641248aaf0b2a06bc00185df13e62b5457a8e5515e24a24a96898526fe2b0a0d7c3b5037a2abc2ef89f3035e2bc2121c0f702f508768d8824282f71bd410e88ab0d1a09ec36f861d1e421b4c18c854502f619ec34d88370f4a4d3413c8365296e2b621c1c31902dd087612485e703460e0c1c781dd106e1e9441a87f711560d0c37a868d05660e240ee88370f4a20b43c586f51476193ca9d8f210c86080418c82ef043a2b021c7c38303ba20dc3d288350fee22ac2f381a306861bd4159886d15bd0e264368ad887071bd408188ab0bce068c1a1827b15722c2456f867d252a1b6ca5b4379854e441a1a2c62f13850d0e276834286071aa4a684245a12215f210bc6e30daa238c1a241cb8612042c57b41c9842e008c5d041afa7b24534987418f831e0b5a031cf6b25420c0c91c4017848a005c02f8063093e246c6149571171a188498d80bd1491018e00b8063082208d49a640d380022752031c245000617ac069936d00be06bc2f68af315c62c045688b2d09120c842ce8063157a00044ee40d380be17ac0d785df002e072447a82450b7216dc0e585ed24e220d441b87f70f4a0de406982df1e7a0e0c137438797062c0a069d271106e1e9441a87f710661eec717867307062b5c56a8ae5091213cc59f8adb0002313456c839f074e034a1c1c383288a2bd21c1c4f3170651145814379958a337c5614245848a005c2dc8379046a08f40ae8ead0c6d0de600b85b70ce617fc8308633170e114c1254245802e16e435e824508bd09be13789f0845b0a44aac4017845a005c339800921425204319863525c646aa1b4c18f007108b600b85ed0ce61654a4091b308aa11443fa8b872355022636f8e49045a18da00bc0090bbe0da400085ed0006017c00585eb011204c41c186730b2a520435f919b002e0de21c1c3690bda1adc3188635049e00045a1948086f3000449f854286d317ac02f82df0bbe17b41c1837906d2565401f90a087074894967924b232218da1b4c5ed0006002c2f585df1e7a0da45008f3d1652077c5a98b5b0912218a1bcc5df178207ac2f5805f05be002c79e8b2905ef28040ef8abc80bf0bdc02f8379062a000c33989890002150a17bc28f1c660bdc8fb80a30bf250ac2dc845885ef017c70182f7008e502217bc28f0c3e38ca02fd28b062a19cc4c4805f0b7250ac5fc85eb05ee115426e887b21c5017e2f685eb1e360b8c37683830bf20de418a8e03000619cc5e0805f02a200fca15845903961afc251854280bf) (q (ReplayFast.packedGroup 6 0x31946808cf319fa486c6788cf500aa119412882c7058232d467c818d12f60b343d9843907b22f7467d404d8ce619c433a956302f601ba003c00718c500f63688277031100ce16f8d2c800f02cc20980071a7a351c019803d1a06062c0b080711a8900f60078d290166179c1fc86730d66073c4a8821922ea3452003c0b3082619cc33a8179000e00cc01e89471949001e0bc80b3001e104c2f384b50d6603243398675009a1c1c3938007039e48144a88219022e431c007808d193e32ac5b68c9c800f001c0368071801e1acc31b860f015a151433986bb0ce218742fc82472ac601be60b8a7480db001c0bc80c9015a326c65a814122e654e4662404d81660fe400786730cea01bc09d8141011a32dc46b807b0099001e00786b30c6e183c059841301921ae422b812300da05e400780b3096a0fe43398675000e1f3488e813100de01c409d808d11ae02ba091c0ad0a8a1ae4338867517fe56d44af8c1080db02cc2f38655244a180a003c00f016612d41fc8673000e073c10c8131022e01b405983f9001e349c0918d24822f02cc1fc800f022d04c60198ce0822f34848ba8d0c80db45d468881231a25001e00784b5007a02bc003822f022e02cc1fc80af00e21c3c3be8707220a1c9c65d8cff1a2205048b9850b0e562f6c0368ccb055a346469b836323e9001e05983f9001e12d401e80af00e21c1c88286691a4231646868cfb1972094c8ba8bdb028222cc003411781660fe400784b5015e01c438887cf0e0e44143398671045e048c6898d01197a094c8ba8bdb0a16050400382192aa2558a064c4d5015902ce08b80b3019a0324202840d1a7d045e05980cd0192003c35986370d9e34ea064c0b3019a003c359863718ea10042038c710d9e31ba059cc77015a003c3398675026211f40598d291a7a0f44877838d230e135421c8c911fca4d4c65f8cad022e032468140b381660332098cd41019a100c6a341178baa02ba003c0df000d032611180c8815b02b408b8c76815b045c00786b30c6e194c32b84b503e604c46a38263001e19c40669303082634a46a58d331a7a119c17180ad00660b0c68a8d39032209540fa82fe84c3003c68581f51a3d04c608b8d47001e07cc09884b5022e099c939826120d1099e00786b30c6e045c329865704c7102469e86cf09b509866a584670276053493d8cad092645b4503422f801e349c63481611a4907ce329865709bd062e0078a12822f194c32b8199001e062c08b84b501c631a20c5ccbd031605e4655418b81ea19d40f98b79031507ce0a68d308317003c35c86730d7619c433a920b27ba34c4680845f049e0b9c01d9562822f1acc35c85830cea045c63c8c6103e605e462f8115001e05348344117845e10340668261022e1f3488e818b0276528c5038263192e053465942638cea23dc697418b881a033400786530cea195c26f84db04c634740c5955301ea482c019807b19e9098e00786b30d7619c417382e305860dfa130c00f081a1acc31b86530ce219d432b8d2b1982098469a84db05c605e405682ad026a32bc68b920b0a163412130c40d019a179c1308d350276003c69586b3029a0b5465791fb005e01b468b42618cb219c469a82df05860b1c9d7422f99d60d8c35986b90b0607ce2bc81f8822f15e423386730cea124c24883f9081a101c21c9540815f02bc08b8c6503ea33ba08bc1f7126902be0078c6919e607cc683407b83ee5302026c00f19e6037c3388c4700de33bc09d814119ea0b8c1638cb4807b0134637803d18c90136019803119f5003e026807b0caa08bc1308117001e01340578137026201ec35c86730d6619c433a83f507e21354066828f0b0e073c5f789bf1a0639c443c94a10cba3452130c00f015e04c403d86b90d6619c433a826107e21354ac88587137e31da130c04d00f61954117c633257902be026800f022e01ec3298659059e0dc4a9f404d80f6195c2ea95b9001e045c33982c7009a14ac67a404d801e0b1c057813b022e19cc338822f051e0134ab18a930e5108be2f3807a815f003c0578131072d02be03d85d50cae56e2007c11700f619cc3388675015e0a4c0e7800f1fde179c31980cd05d6333cab1803b02060d0c53a86730ce2558c89a883504c21fdc33992a523ae08ba130c65521ed08be3398b1283d32d140818a68822f045c0578b710ce20b7c3398675039e33d4ab18bfd103205eca0e8a75064a34b208bcb710ca61964338811704d2099ca364117815e517ca378b7f18c602bc236865700f604c44b980cd0ce6073c13c86710cea333c673956317fa10340bd915b14e903864e98139130d01ee07080e9022e02bc35c86730ca619c433a8657102e18cc2f981cf082e138403d818b029e1d64173845f0e522ca4ab180192695046eab18c9a81c3038423686550526046c6cf8fee823719c433980af039e08bc0578673039e333c057811701c2046c339867514ea07a499d81e901c20ab408b8c6304c63cf41a0826084c702bc33987eb09e20ab408b86530cb20dc416981371a2a098605786730e5207cc1308c170a8a4d1409c89e284c307cc018826124a61d6c88287b90e0e1ae433986710be638a41fc8bef07d225c41f78d3e83d3318c08b81e903e633420f4c67313f9046e3388673039e0b8c6358cf51e7a558c0f9810313f9038633980af03d2) (ReplayFast.packedGroup 6 0x2c4c0dd80c9156a2c6413d807500de27e2064c06d0bd62c4c0dd86e5019253f40b640c980da02b409d89f904f60fe427a806b1b3200fc040893b0106004405e81732b1502b62f880cc80eb010456d406d80822b6c13d8b1700ea2b249c08deb015a01b455a80170492297458c931925a6182c27984e915f2060406640ad83ba190c41b8b190f4a2cdc1b583190c0a297413e89f880eb2c5c03a806d03ba20d441b8ee30fee1e9458c819309e621b203ac2491dc62c62036c041005a040c5b04041815a01040368015162e077437a8b190d4e20bc6f5827b14ba01d44568af88187001c23d40ad800e02b4377831500be2c4c8278015162e1bd40368a9b15f2181c1a340ad808209ea052ce2f0191010603680ed0aee005458b81dd105a1d9437a8b190d4e4e0456480ad16262cbc09c8af914ba0c54000828f160a13a40208013014a092c10080c30c9e0a5c51d84bb019a25f42f382d52899030e00a8b1700da0774416878b0aae0bba020c06d002a2c5c46880c305460a945508041122a3792061c007162604e452e828f0dda41ec18a88d10d2a077441988090dea2c6433c80c30b360ccc58a8135176e001c14786ed20f6028c22a84532666183c30f85c3008e076416940c3800e3134775820f0186114c82040ad800e005458b85772702234403680ed0d2a07744159047105a1d9437a8b190d4e20bc6f58595177e017c2ef817714ba01d457c85ed174a033427980c9160a0cdc06f8aa11176125425d84b912fa0e8416a80ad29ea3f2206fc0ed0bbe017c5bb80cd03ba20bc37a8b191bd61a9c52e807515f216541b983cd0086012473c40c9977e165424e854109963e5a056c59500061bb4a6d809b0632011c5b7860f11c5026ea6c85950dda0b5404d826b086102463078c8480db001c00a8b1702062c4c02f8a5d156a0244582800304f61bd458c86a70cfa02b42f692b50b2a13a434c8833101244e44168765019a4e0437689f90bbe2c5489f952d03be2b24188894b00620324a4081bd039a1d840fd8049044e01b472240c98742113c25c89e90bf902b6001827b160a13a49c0805f14ba1bd458c80ad15f10246001938104f6017c52e86f51632024457c80b3815a13cc057c5ed019902b6305927881231bd458c937f0bbe2b2458a952d13f1023603589f880f71824ac140738386518a038c66d0c0e0a2c82d88cb20e61c0c326939680df139c340853307560c94a8986190f3e1e843ff87650f0612fc25c8109021a192c32784990b5e0ad4a7981c106d101b6279913510561dfc41988090cf210241ff90930b8e171436295ce809b0d2c1e0403d800e1a5c0308029093a1a5419e40338c8605ec0168103168e00cc030923714e6282c13e856b16d64a6a019c17b01ee073a018c5a300460854153837919424bda017c5a30046004c776884b062d00b6156810315be19f4016869b106e1e942b3402d805a0ab40818b26805b19f434d88370f4a1862007c3ad2235001e03880070d7633640168673039e010c73d8657001e030c3ac865309be001c66c86bb005a19cc0e780431cf606ac8878151001e030c3ac80e5247e289c01786530cb21d341698030805b0714017802d19b2001c3298657082e4424003800f0ce61aec338867521aa0454127811a805f001c00786bb006649740174033aabe001a017c007007e001c66c802f02a200b4019803d0fda00b433986712ac500f60078c9b193e088c6fd40338ce22992017c02d19b2001c00786730d7619c433a90fd00fa093c00c802f023500b60e2802c8063001c03c8cd9029e003c35d86b30ce2302c95b8864805b336400386b90d6619d401680cd00620544656858d068500c600386b921fa0f8c030402d805a151433a817b19b2183c35c86b3005e32b40188c170b1a243a018ccd9000e053c00386530cae279a016c02d000e194c32b841709b500be003867502a20452016d561019a19d41a18ce8801b101c06640078d72470400786b30c6e02b4006819d000e1ae432c8481007a1b4413b91990bf226cc70d93db06c60ab40078c6319aa01b4668884519a50036006806d0cb219c4016816f006500b6007800d1a3e01b4685825318da037c13080b307f219cc33a8363050a1dec88e8c470df201cc0178cf90276235c651400d801a194c03686590ce200b4a36800f0d761acc1bf402d8cb2001c35d830b001e1acc1bf806e801b003c9a64007815a003400386530cae319a006c0b300f63f3435c86730cea023400786b3016618dc307809100da02bc00383f9015a15140068d231a1e33f4129803129ce0864026400d801e4d3405681971f9a1acc31b800d04e2024425a86b90caa195c01680c90b1a208c54480a1039100b603680af01660fe408b874f005a00c463e411780da02bc05983f9001e34946888cff191e094c018822329cd032600780b3269a02b40cb8fcd0d6618dc006806d015e02441fc86b90ce619d402583d90b1a0e145de84fd0192350c1788cfe819311ac2124091815a065c048800701660fe433986550cea31c4639846b071617f476680d718ea090421c843f0876316c637804b07b20464ad0408d9036458422d86f280f7001c20d4071801e1acc31b406f8ce619c40f4406d800e02cc1fc80ad0a8a003c33986bb0d6619d431b85e7231e183c5d491fb244a091c0098027009a))))) (q (q (q (ReplayFast.packedGroup 6 0xab4174803301c6475c07084f3019a1e1c01e40e3950a038c4c54147804a032a071c4f70b0249b41b591d701c6095412281470322151c19a433782060774416866b239e1fe44bf83a1037a1aa4020909500c10096081813f066e2584a8c802524750cdeada80410a521aa408181dd105a04fc9af810303ba20b438a8a5b0eca2494278839685a70e8443a91e100810b3e9478346827f04fc03088ad066e05ec09f80610206077441a87f70566028402082d3059d0cde08182a1027e018496489a486634c9c3fc42a58206077441a87f7095e05ec09c82b309d2175c52c90cd05a60a92197c60713690c0e4a3806085ff05ec9ad834685e3002408b42eb964e140415942d382720acc2a48a66859f04e45ff82cf14b508a61148182859f13a42be40df8bce037a166c6e100810b261d380cc84eb09d436c42bfa44e00a215cc79f0f3a1f8482392e5101d0a96050804085271a9c0ea428d89ea475a143ca6714062afc57290a716550a167b4804084eb10cc7c7421b9b4a086c6df409d813a09d47d983fd1f7109d620084071f5d09c60a8893a84db1e344bb4267938a106c06640638e920102003c00700c503e600380f881bb001c06e4263800e275a130c0072b61096e003855084a7001c4214251800e2fda127c007087909060038988845f001c43b4203800e080a113c0070a2108260038be283f7001c70241f5800e19220f9c00721d507a600384ac8393001c6f341c5800e29aa0ddc00720a506d600393ea834b001ca8341a3800e09b20c9c0072111062e003938e8313001ca814187800e532a0c0c00728a505f600393ca82f3001c49f4177800e3a520b7c007286d05b6003922882d3001c8044161800e0dda0a2c0071295050600390d2826b001c7074131800e3772093c0070721048e00385d28237001c8374117800e1afa084c0070ccd0416abe8605042208143a692ca81ef38bc91f40f3800e1a549d38666816314ec020401b81be005c06f85df01ee520486f842101e605ec0de80cd00060d0c61d8699106644e489f80cb0162280c5958abf03be006a058c0df01e602c407b90950082033400183430bbe30ec34c85951892037c2ef80f701e602c484a8041019a000c1a18c3b0d3220d43fb810481ef033406f800301e60d0c2ef817b18761a644168765074203dc020888b161e037c07980cd00060d0c2ef8c3b0d3220d43fb83a101ee20b43b28041111604168eb8b0681fb475c58740f781be1c4c058c0df01e6002c30a800701be002c2ca8e2f0d2e03cc00180cd0bbe005c86f842101ee02c42a184d322be48a4021810481ef001c06f85df0016005c86f8421094a03dc9c780fc820b0b7c1f340f781be002c00b80f722be010c2ef90df084203f64e280cc81ef037c2ef800b0b2a005c86f8421019a03dc1b789c481ef037c83084fd019a03cc2ef800b0b2a005c86f8421265a0414ad989c501ee053c271873d178d03de06f800b0bbe03cc00b90df084203344e280432b6603dc26b815681ef037c89f8f3d00b2177c00580f302f6005c86f8421298a0334319932d1c9a183c61d81cd033e01fc07b94210346096c1378f5f01fa40841fd901681fb064423882c9057e1fa48868f4b0aaa55a410440f7800e291c91480fc81e7037c06680f30bbe16541da90df0b72108407b810912d2457c9b880b0821316e486f859510de02c48af8043138903de06f8595076a16e46b540f3802e037e081806c819318741d1406d80da00b455c406d819a001c0818ab901921bd459389fd01be1ca429f922900da2b3206fc6f502062c9c89a882d0eca001c18a86ed17c60104081845d127a2bf49d98b088193001c37686f5164e44d4415904704f6032418a828f13d6010435f853b19be2bf2064c6f5164e27f489a827b09e620d43fb872900da2b34048c0a123ae0102036d52d00da2c8a03ec69f106a1fdc13d91d7164d01d627a80cc80df001c0f1922880db44d4416878b12160244a8a404180da000c589806d0dd601d403e804100de19b458b93ef03762ad42f28b19162a1a9c1928681115a2be454d8a05034a14f458240ad8bce0332041c28d019901f6041807d0c122c4a03ec07d14b9020e03e85eb00de01b454f8609010501f6003806f00da032403e8c450c0e02b460a40c98bd6001c0368b130c0e2be4056c00920a502361d580cc80df01bc0468061037a2a6c57c860712fd01060208396811b22b40364041808201be03680031625010603a808d00de064c066813b0206077441688370e821e94a228ac9015a1e1c4be928f160a05f40c184f102be0102056c08d00de064c03685771c021a9c54d938b15f1023603781b50199020e0018c4480fb000c036406f80fa01bc083896100d901be036857700de2c5c70084f90d3220d439b808d029101060208adb00da15dc7008699106e1e941b38319258e49e49698227156a1eb452e407d80de04ec0368577008225f456d8b17251e380427c817b0d322c644168835123a4b4c3a0873702fa05140c380f3024e05a2008cd6d00fa0204041858d2b16004405e951e80df04ec036804124d60b7403683f9027627e403580030bca2c4c1c0928f160a25f41d584ef0e7101b6020806d019201bc09d8687241d01be03680ad00da17ac58981bb16321a9c9c0806f160a179458a95c30b2e2be2037c06d0bd6) (ReplayFast.packedGroup 6 0x102057c0910081022629f81b480fb01f42ef80de80fb177c059807d015e0a8c15082371dee186c37594650c6d01f60a3862b0b36367c30d807d0112177c0ee80af0542051c30d876b008201f413d882b208e009409f828f164e2b7c56685491ea904fe057861b0542077441b87a50bbe18dc376813e80fb051c30d876b008202bc77b82a10cca1a4c2ef827b0326179c9fb80cd09e6009403e41478bbe02ce0d080af05423bdc059814702f6080c29c8b4c828f02bc3ed82a103ba20dc3d285df027f009459389e515bd02ce11d8060815f02bc2cd92ef02f21a4c08484950166041645682b28167166c020817b03ba177c0128bf5164d02be057859b02f20104977817b0d26042424a81dd1056411c41687e10bbe009417540af8b3605e40be8693021202bc0ed892b00c248545a486eb26160e6a057c59b02f21a4c08485df0b361ca45a486eb02ea0e6a02cc7870035013602c80b30b2a02bc026817b26f2006a026ca0300b2005c026410380821524aec891a812313a4892856510690136353804d0cd60244057801b03ba20b42ed89e2815f17b402c409180b202bc89a88350fee013405984f3012102ce02c80b30492280a059c10301661e1c00d81dd106e1e944f7944513e2040c05987870036016402f8ba5014902ce026852f00b227d40828a03002e02cc4f1410584920162081c9ef004a27f40bd8a03009a15dc5ff817b05c227dc2748f15224a20b441b87e10f4a109ca22804113e2017c4f1860b0e2627d202dd54d0081016601289fc809b09ec012800313f900ee2f6801a804b040c0828103004a04fc0de805915ee3acc0ee882d00b219ac3038330804b077441687ff027e06f40bd8059065e2c0c0ee882d007604fc0de87ff028e0cbc0b186eb00b2009402d8ac4804b00942d28313054218148d6822f0099058e02c8ad6828f077441687ff027e06f401d8059028e0cbc56b8059027e06f40ee882d0ffe051c197817b1606016409f81bd03ba20b43ff8147065e009441b816305421e24159416383ba20dc3d288c2828f0774416813f037a058a09fc05900c100ee02c803b0dda009418a8059027e051c303819104120bfa0c8c1dd105a06f409f8163828e3acc5978b06828f016457b413f837a00941bd802500b20774416813f019a051c1d68315048214842f3817b184e1d9418481cb09e2434425d8041092a14dc34a82b32bc6398c2a28198828f1ffc2d785b30b22181c2f38afe827f009418a81dd105a1d943ff8059007606f412085210ed216bc09f864b128904fe3ff85b30273181c57b412186260a84050821125f10416000802481fb55f478b8211040a0414547847f0852187c24140e3862608440188b7480b7077441b87a522924c746004059804a0164acd821c80b30484071810303ba0094020800101fa179c08181dd01c604840208025000203f41fc817b03f220dc3d288350fee10e402c805b15ca2cac58783670cf613a4a3994b706d6119c2a5829e80b7077441b87a51056411c21c8679015a54842a483190c0a04e402d8b3f09d22b64a228ac682730ca41968ac080b7095ca5b836b15b1016602c805b0bd2238207ec17b03f220d43fb882d0eca1a5c06689dd0f5203f2090c0e3004a14fc0dd81fb036d038e081802515260acc18a81dd1056411c14786ed06ae390c02089eb05661bd40ee882d0eca2c3c4e78107037e293a05acecd02c502b60ee882b208e0d6c862929f0c1e0b32012c02502061bd42d280ad0c1204e4394881f12ca46c416740ad804a0c342d281030e52294c0ee882d0f1602d452d813f0082059c0568ef70b3608043d882f4815b009408180e30b4a1ca418680b514b604fc0208787015a077441a87f716ee0334a93812114da0a3413d413f8d2e10bc8d28b4905f502d6012830d0b4a040c39480ad14a6038c35381dd105a1d94a8880b50b5203343d484ed0082538418e84a50fd60c6450f82d5147102d62d2802502061ca418680e303ba20b43f080b5008214ec2178129a12a12941839574816b1ca4213813e815b009418685a502061ca407181dd105a1f843ff869714a602b42c7859b0b5a16bc35783a125da296c84a8041092e059c2138507016a09ea056c025061a294c4f185a50e52073c0718697015a1e1c2a08a250252010489881671e1a058413885f30ba22cf2056c0250b4a040c39480e303ba296c05683a1212a0104624813f915a09ea056c10303ba20b43b287ff0b6616bc357864b0b2212e453184ed015904a6012830d112e2e94081912707962fc2071c0250dea299c09c80250206077441686090ee21ffc37a85a5039e29d43948b7323d616cc59583a108be4eac77b40e1883a00f628b804080673f2c02040258206077441b87a5007a15dc09c882d004a0c5c07080e30d562cbc019854104062954a228a6681c700f42bb8139004a294a070c03d0aee04e40128a53007a15dc09c817b14ce040c01e85770272077441b87a5288a295201ec27b007a009418b81ba807b040c0ee882d0ffe20bc03081bd1d6600cc30385b3075a00f4993935f14b500f6303866b05a500ce0818061037a3acc0ee882d0ffe169447f91eb14b22bfc9af8693153627449934025804a04a42d2813f004a040c09c8337028e00cc0208607014201841528af70d2a2742019c1dd106e1e9441a87f70e6e)) (q (ReplayFast.packedGroup 6 0x9a4345897500563bdc17c8189099e1772015c9030c4600ac47188d48057179c2f282031206011c13480cd0d1625d414a945f0bbe03a40e7817716923bdc1d7958f0056133c12883010311011e3118c54801f003c00082111dee05e402282df04e6028a007c045008e003c191800b018e03ac0488049008a084477b8179001e0c8c189824704f24a340238bff063202d4005928d17fe056404f400f808e011400780c7869a031a07ec4890199003e023821100920c6400b80910016003c075c607015902463538060801f3bdc0bc800b0b2206f45ff800f02c6446a007cef702f2002c2c881bd251a2ffc02280eb0122003c56c40eb9dee05e433f8591037a2ffc88d86b112f204a43078f830cc646ba05ad05b0121011e0238211062601142f68e1d01d608b491b814b069602d410240eb8626011c2f68e1d04222a3c02280eb0cca197c33182a105521a8441f85ff1e0650840c082771f7e0b7c0a940eb862617b4050930107820c3a023c04701a3005c0054047819a028402082110092011477b81790b22011c03680bd037a16bc40287d927ce09ea05ec313045a48dc07e814a81130244ac18088813f027c58340a382fa3cf204fd58315b101261088049013e0c4c0fd8003048e028c902935c81470c4c1e4409f80921bac061821114fd0126024819d0b09017e189822f0dd6030c001843710360652024c05f0dd617d4022804880bf000c189835100be38743e4405f8d1a5262024c313045e1bac0618003149248140ca4047875601b2022c04500be1f6c2f94045a8124a2c024860f017a011410680a301a2380c18a8f1b0bce05e45fc8047013e3efc3da83192856017c005859104821bb4171827b0c2e3c1493a826702aa0f748f185c103ea202402088530e16018205ec0450092028c06887b50b09027e5fc809e8147380c49b409f803a012410881030dda0a3c11e809f00a2028c0de805f0016179c0bc8591062a090429080ad027e181c88d40a382ba18da04fc049047a017c5db4049808a0c541208e03051e017c12582471dfa012422992052081011607f80a3017a0a3c18a824b013e3c6ca0482470482380c02f81e316ea206c022920521c6168c0e2850d208102f605f80bd01fe0844075836109b903ae02f828f062a090470186ed0bce489431b85f7041e028c075817b2856437441c805f051e0c541208e030dda179c051820f0c6e17dc91280eb02f650ac5db805121ba17e40c592190032075c056418b803a150a0bdc315013e28a41bf82c5057604240f4930d0a8503ae14783150482017c29e82b7003204540758dd311b103ae075823d02f5028e14786ed0c6e017c8fb80a302ba0f0c5db400b80162c920bec00b05ed021e005808682f7002c182404f8016013a0bcc00b165105de005956282eb002c58f41638016277a0a3c00b26dd04fe00591a88253002c61a4105801623a2081c00b175903de005885e8033002c00c40df80163102065c00b26d902ce00588ec815f002c27d40ad80162c02048c00b178902260058c1c810b002c571407d80162b42037c00b157901b60058b0c80c3002c596405b8016286a02cc00b14c901360058a00805b002c51040258016283a00dc2a10211002e0058025005a077441688350eca1fdc02c804d11be006c030920510360004004869516120c0c02d84a5045e046c0c0827b03a613a4024834916122bf418489570e3253842228dfa80b7002c0168059009a009400d800106062c24030807d164619ec020804521a2010c1a483088037009459380010012087458481bb0036010201dc54900b500b6012803b009a2ae459386f500590166121800a807700ec026c017001500ee01d806101ee002c03e804d004a2c8c55c802d2a5a01bc566403b801601f4026802500b205ec036803b1646237c55c8b27119a54b4566406d808201b4001827b00fa002c020806d227e01640bd804d0d2e021455f8b2b03be3cf402f82de810b01040058103012201f40268ab3158e54b4585406d804a01b455c8787005a05ec5848a93164e006e048827a801701f402680250016073c5918061010a006c55c8787005a05ec5848b272a5a2b3404480a1015e032a042c00b00fa1a5c2f980250016073c030878702f62c245938085008202440824085885e14ec05081288017021463f80cd001652042ca807d07420ed41249271105a1d940568b0f063602ca056c08518fe006c717800b29020eec2ca83731542000c03e824924e2032c2ca87130d2a0104084849517e90216124807d000649c441a87f71056411c0658e2f21be00ec2f680cd084213cc0568a671126021452a8213027e2964269937d0a8a2162042c6790d4e26a427980850a5e00945c190cd0c1a3e449638581064e0dd2056c003019600ec2ca807d0352092434b9271106e1e9402680df028e03b41508163070602b20b1d14b15c9051e2f6803b21be092403e800324e220ac823882d0fc2032ca1e841d085e010409f8ad302ce02947738b0e827f50f4217804100fa165434b95210c1e53148b0921325823ab413540df8076437c03e85ed08420334124800324e220d43fb80cb0b2a037c09f90e1028e010434a84a50316099a0a3c4f3106a1fdc624854926fa2bda09fc03b0b2a38bc09f937909a504fe01d90df0b2a38bc9b3817681bf13cc1c340b38e26) (q (ReplayFast.packedGroup 6 0x1ec33681c302e649340bc8ef7040200ac82841738cda0184353807b100600ac40a404182be0102031c6a70d52018c030416b809205cc056816b00b200ac003800300c2002c353828b0eea1dbc0264173a68a05ae0b586a7000e018206fc0b101b2037a0b5c04900b209ec03d80a5aace1e7c05240af87f202ba066c3df0199058e1fd80cc82bb12140664159880203320a9c3ff0199052e20180cc828f1014066413f88120332033c067019901a603480cc825b102c066406b80d60332094c4ef019904061fe80cc81ff103406640f989ce0332076c4fd0a8503ae27e85748083146402040df8a36010206dc51d00810366217804081a3143c02040cf8a720102064c537008102d6252804081371a447044057a4d20d7201cc0570071013e00b87e28093001c007c0490c1e013c00787c0809f018400b92db008a021403e804f04f60c84353807b2b05013e022808500c201f419080490c1e005c96d86a700f600ac41e909f20ae00244d5822f00da0104027849705e628342834049808a021400b92db00c2012404d827b016a01f419086a700f600ac41e8979009e248a05ac6eb002e002c03086a700f60c4c78b8169018640d40bc8521032a04fc2c880d8813701240208523008a021400b92db00c21a9c03d8793107a0c64192832127e201bc453807c8093005c96d806100f6026c05a827b009202b401d802b186102d604d8045010a005c96d806100f608bc189802b00fa0c844bc40498a5a026c0228085002e4b6c00580610d4e01ec59780488137018403d86410d0219fc03781790bce2d24004821d0002033420e822f015a01b49db827a809301244bc407b8136011402c86090c16002c05687130136011402c860b015a001c03086090016000c13d803b0d5e17b447780b50af6177c0bc867f019a1bb4020807b26fe05b418880ed00da00c403781ef02fa032430786330d8e0dfc4288319101a2d8c3cd40c98bbe17b4066859523561d9c1ed844f10cd02d600380610136011402c86090016177c0bc867f0c1602b4001827b00761fcc3f887e1208e1b1c3078b4f2356010403d841d26fe4aac036409b800e0184042809b00b21824305800b015a000c2f6827b007623bc86687f70f4602968a5804c8137026c056860701a1026e003806101361bac0b580c300f5026e042800700c209ec01d951300de026c00786048137001c030821d00f7010403e80b3009e01ec02280590c12182c00580ad00062e9413d803b09ca01bc04d8427014a01b204dc5df02f219fc2f680cd008a1f943f088550fe642b4363828d0632183c1cb94c52356238c04d9045085204b46f1407b80fa021403d80c90fcd01ee03e8085064206dc03d82011dee05e433f80b50c1e505a065c85701931e94a2240b5a98a1804005841d0c123b9c89d805900da26ac13d407b80fa0c8435786a705e61e4442b80b500f642b42a4827b000606ec005828b015901ee35786410d8601ea05ac3210d5e2f4490b864102f21fec283407b8a061f9c3f2879110aa1c9201dc5450075016e12787428093213c18c8321258a01f4302806e8057051c012d5b50a520102003c04900b601ec05a802500561b7c342856f000e4452050cad715fe2ac48538a5880b702d4012807b0142016c37a802b115617b42f880f7039e05e4065800b02ee0b7c2c88cf725e50276067804c80f7027402485eb22d20c6402086a90dea016c01588ab164619b413f8a6300f62b8204ec61d0dbe012434286d30a8a17c406685eb016a00948b483510632016c37a802b11560274952881917fa14bc1b387a30fee15f42bf84f50802101c24584870d4a483c0648f73100205cc165912b02a2087a064c31906ce1e843c186830fa251241158027052e040415a85ef1df607846f7409d8dbe012434286d30be2033402d85eb039e00ac05a8bd9004a45a41a783510dea02743e883db08fa51243d784d50456009c06b86a5241e0404180813b019244ac0a89580819336d4064890d1b5236046b882591b5e11bc6f740c99f823ff46d6409d809217c4066805b0bd6073c04e80cd0dbe306c2604049a2d200ac37a80b504e60122063c3a9019902de08a89571cfd02d602d81e506a61a3c015861d1df2190c9d48f21019206e418b819d08f2080c06a85212b1e1424020934d01d202d42f88b7704cd02d63548179001605dc2c892f30c12016202dcef906a9012e4fe8a61279a2b7a016c1772235001e1fb83db0732001a012c0250d0a06c401285f1019a031c01686850bd600ac36f8f6700b603e405b80b501b61384078814f138a068c1eb804b0c4a18da06dc02d0dad031e48280250d0a036c2cb8226816b0984a24409f82360aaa02dc02d10420092016c015004b00ac36f802529da09cc2c54025805605e40128045005900963468ef90c3a00940648f21033a4d341349209068a085a012c0ad04920092024c02b008f05e4016c2df01450096015817900164b6c303804902ee0114023802500de01f404286ab27390096022805b004a15a401640498016181c01581790b2222ac13d807d0a5a2da2023c8ab019500ae9a685e70c461b7cab5951d1df2177c2f292db001600ac45580df1206010435480cd04f20c640e887c917de03dc0bb9073075202d2015c903008e09a40e8802b052200242ef8e1d063e0352015c903008e) (ReplayFast.packedGroup 6 0x14c06786bd002e00cc01f82210b720ef41d08007093a013402b948f0cbe01bc0bc86a9009a077c015807b04f602b4043806101fa1394441807d2b56320202bc001006646dc0678961025604bc0a7827b29fe01bc16f80611fd61394055807c80a700b48db80cf0d52005c00e8033231a00fc11083a112c2016413d80ad010e03f46448898808f00fc00e8033005a25840008397292a0b8c026806b1bae01d413d403fa38a00b6016803f0b721bf2016c03f003a00cc000802d0bbe05e402386fd00a60b7c50880bf03da028a029c033003a00b4023803f0dfa013437685df02220004029815102c247ec6c5405382da001c0ad959501f601fa023c02d003a00cc000839712760b8c5be402d805a177c07a8113006600040bc814d227e028a01fc01d00021af4261803f008e16ec05486630cb616642c9805301e242640734053800245ec7cc81a6808f033c35e804700a6005c40e4047802e16dc02b803f1dbe000435e86b5006620748b3800705a2011c097837c807f0074019800117da00fa02bc001093a1a44900816f013d00fe26185bb019e1af400b803f103a014e01182a7035a06ac98094fe807f130c2ef85bb22ce005c35e86b5103a009c16880470ae6177c9828266803b17b42f3803302f200740158177001616443c380f7000e1914030403d80560184042803f27ea05aa01bc17720e500ce2f88033006e46dc06791c512c21a1c2f2811f000e04bc01e918701d64aba01ec5eb00661cb401b85e50d0e047c09791b7019e489c8e28f6f29fe053c0608053003500de01b803380021a1c0d880330012044424e85eb0d0e00047c28597243e38742618263029a06940d384e118720844130403380661e5402b40339f0a00cc00a80070bd6000435a8521019e1504354825d0c6e183c458883d208e280c4f892c513d900ce3ca8001002a17ac08380070066015c01e403397fa4a9453a950f01a6544c0af85450a9200ca02bc007093a1a1c00a90f928be3e1490f80cf029a03ac26f403d807a0544442403d8bd6073c01e85eb039e12742f8868700ae3144446814d01fe00342708da50b2e023a02bc111093a17c43438001030e04d40a080c52132026c1f988471f4a0564211403d8be236ac7e0812d1f66130c7c24037802a000416e872c8037562c44480ff1795000601b801b0d2a000424e86ff0236073201bc01b005a006c1e78001002620748e2402d879e520200dc6950002127400d86b50a4214f40678541005a53f419f8037000e17c420c839704f619b435480751e6e366466d806b0a9209740ea403780361ad401694fd0d2a17c420c85e50c4e001c24e8001067e425c00a8541019e14f435e8057021200f42d88137058e0b0ca7f830b006e4c14a2f80eb09b5015e34a8663054203cc5c281f2807b049c5d840379b1627f2016c0010d2a127419f801b0a82000407b92db019e1aa4290802d02be209c3a2808702fd00b600d8541000200b41109533238900b600081770036150400080cf0a7a1af402c80f725b61aa4016807d05420c2c992830f063208043b98088805b059c0438e12803746dc00d86fd006e015ca7e95270826096a00dc02d003602cc02d401ba36e00dc91d802d0ac60e5c00d8007020600ac000800b020e127402c935f01c21ccc3f9827b0e3204fc0a4402d8036001c081800b236e1bf401b887102f216441d080010f0e03dc015802c803746dc24e801b007a48ec01b951b0b96549a01ed1b7093a00f437e9517076e0b6c0598f96807b4b6c24e807b016609ec02d839700ea00ac003827b00c20a4c35387570a8a152407e803d01b202b2070c02b0016182400392db04f60184149803b000e040c005860925b60184056852d01fa499410387c50a8a1524070844881ab002c03d881510061b2c31f85aa819318cc77e40b98a9251141908167057102be3ff932a80f3003c026813300b101de13d926f00d900fe03783250109001600a876d00da00fc00a876d00320324059858500ee066c00291c10abe01e40574077807e043400a876d003203242c280b302ae0c44083815500f201dc8e0855f015e065c140827502ee5602057c0d506221bbc19c93bb0171001601f8015021a1db400c81572382066c09d81070aee1354095951f2b1622245e591f3015e1f7400241578dde48c4083912b044205542c284d504cd03263b6801500320434377923102ae001c00a876d00320b54037807d0dde018419585850a8a26c4064858c82af041c0ab8b39109229e2086c015008900fe3b6818b002a04ec2bb8003008a002c0bb8059039e182445683d1020a3ed42d98805100e1f1c3ba806d010e02b4086844d046638fc118815d1f6200fc100821a83171db400a8018831301140144181801e05da0bec36b06520c9c2a6829c81b7036405892ff01b600f401194f8809f17ac0018007002e17b4027816d019e02c42ca928d02fa52040de806100b202b403686a70592149a0bed28d074202b402c817b8056182c030827b010e1a9c07e8882809f17ac027401b8d2a006a0b9c6a7107a427c39892ab0cfe10745a48178809f0134003800f00b20184353807b0166021413e8173001616542ef802b02f2452c3cf87a10ff21e0c31d928d211e01bc24e86ff0d2a4de408d90df0b72069c02782e71a3505ce003800f00b2021413e80610d4e)))) (q (q (ReplayFast.packedGroup 6 0x21600a920681070054a10407f802a444a03ec015116d000e16c800280f71b9c00140798d12000a03bc687000501d6372800280e3005456c406f802a2b5a036c01506b1018e00a8ae080c300544f8405f802a2b7a02dc01515c9016600a8aac80af1a940014053802a2952027c015158101362ac8ab8809316e47be4045802a011201bcf8b006e00ac023c01901f1011616e800a807f00548a989f0806f09ec00185f10056000c005803705b20e5c094803e8083182454c403f8216045475b4037800617940158037007600fc4ff88ad0a662bfc00a800315c21a0435385eb16460eb4038403f800600ac01b803b0d4e22b401f80410bd628144fe4041800600ac01b803b115a00fc37381df0052000c8fd85f107a20b247f0403f800600543a886e70d8227d40ef85eb15fa02848fd8fdb06b250845e9821100be0324300403b80061a9c55d85eb157228144568ab0806f00ac18c8033006e27b4299801d157600f401d8a50807b000c35381330bd62ae201bc00300660c942f2803680774a9c2c2403780060054570826f003227c401b8a550bd62b7c0e78bfd24922d5c0a38fc0806f0054001800b0dce09bc00c802b0186029c56b82c92b8a3f82019c015107630ba017c14b1f7500ae0158025804a2ffa015c02b00522c22015c02b160e000c00a802f0d522b644fb802d0be2179452d8b0b001200140dd8af6805f0a14001402b8056001c587402b802a1a9c56c802b13ee296c016d35f27a500ae015802d1566000c00a85a5001238748ee85f10d0e1b9456c857729fa11cc01980ed016a00dc0178605054208441a591ad01ba1f2406891b8806f0054353866d15b204e40d74033816200c405c802e806300540909205017900be08a83970e2e01ac6af402d8056005400182190d4e2b6433685f1005a28c406380fd0c0e0a2c4419085215e1e9404c88c502f900b600a8003001247742f286c115b202c401683670f3a411c3858a40805b005418c8ad914ee1814504402b802a2b6433695132632181c01d8af6805317ac001401d8bca000a00ac015000500662f88002802f05bc5bc400f801e005c6ed812d2059005e08081531bc1003e8148dd9028e4092005c885000500163038004800700040014005818e4cfa001c00f008a000c5ff801d251a001c03d80050052006403082d50d4e01bc0369511109e002c00b807c80530014007804500062ffc00e928d000e01ec00b802f00fa0184036827b104e1fe429287450fee213c05880b5001601bc16a8077271200cc866400baa8a15140144005801e01140018bff003a4a34003807b002e00bc002801900c20b5403e806f009a43fc358832b05321e043c895db005a0bba002c007001e0114017800317fe4a3403d88270e8a021c0c14003807a000c0078045003a05dc005800700f600ac4568005023204548d082d502a21614133836d0bce0f740bc861720f24ee42594005801e01140018177039e0014736402b915a000c0078045039e05dc002810507a23a2ca9980871c7d0076015800f008a005c00e800f008a022c00e803f006e06f401885df001500fe01b801d007e05e400380610d4e00740de807b2612002a01fc06d001e011402c800700c24a3403d8003287a165413d841d02e6499406c87c5015a0b242254037801e011400e85ed039d0076003803717fe0184353800f008a00fc0268059001604cc0bc801d0bce00c201fc01d006e09ec03685ed01f23eaa00ec00f008a05dc00380610d4e00dc13d806d17fe4a3403d88270fca00f403e84270bda00740bb8059000e02b40bd85ed059100f60078045002d00de00380030302003c0028e87008a04544568b39010e38f2019c545008100c6036807b13ba020a007c07b000e4a34042803117fe018435387f90f3e003c0308017288a01f2018c08500624a34019802b000e018403e832100c6000c06a854502d500ce024801680630214946807b009200c413d800700c2016435380a4806301b4024802b07424a3403d800300160eb40568059009a018c83286b1012e1dd4418402f802e040a016c9c902f100a6105886102be037a00ec595016a036a00bc00700c21a9c000806d00f64a340158815100600742f385df001605dc00b401d82f2001c03086a7000201b403d928d00f2002c02780030b2a05cc13d4017811a16ca000c033005e01140198017072e448c00082e5007d005e019802f001200b400b801d093a00dc01482bf1ad60ee40878e1d17aa0722017c017039e00b601980170016007424e802d0742031c48080ac805b001c02b80470066005c005802b005e00b40489072805f00cc0298037002e002c02b8047093a15046b583b91c52412401881b7005e173c307861b03b205040bc86770b22170c8f485ae806300cc00380310079015e0198053006e005c014800924860afc6b580570999014e01b803300020b947958033002e001c0c0403f803a00cc0ba80751ec900de01b80331ad60e84003804526fe00f603d8052806f00f40198017031200b4005801d007e00ac3768007001600dc3548103019e051201ec033002e001c016800b0cda000403780610d0200f202bd243041e398412684510c05014e01981030056005c01b800a808f00cc00b8176807f031c056402d802e00cc0c480f6802f000400e802d12c246342ef8047236e) (q (ReplayFast.packedGroup 6 0x183c005800d00ca1b041ed80750bfa180431b86630b62099401a80970472011402188490035003600c860f0b7a01a4005800d008a0f6c03a86c10bfa180431b91fb0cc616c413280350256010c024812f012e08d411c81711fd627b2006c019001a06f4005807500d21b04307800f0052206431b881700ae1b0403680330155003e014800d037a002c03486c1103216f43078eed00ae07ac03680230101003600b8019001600343608029247e073c2de91670c1e3bb403c91fd00da003c02e800101110036014800c802f00647988f3702b23cd2005c003072e183c2de800b0032005c0168029039e000c094801f004e050c09681471d1a3ebc0008eca804f002c00b8019005204a400f860f0b7a00b40e7802700ea01f42e68636803f01440008282802f006400580030b7a183c00b80290fd6073c00f8fbb005b2ddc1508034803f16f430785bf1f2a489402585b10bfd005e005860f0052009c0e7802d002e01ac6d6801f14a6070c566401f8c1e009c03585bd0542007c01a8092802f183c013800b0b7a020c1508035002e37b42df80851b7500d603a8077026218dc04383f6802f019c041800b0052183c013800300ee01a430886130cfe01540098039006a01fc2df81531dae3f8c09e80171d3901fe0e78fbb1fce3ba4045925321d20d9c17e8f9a80ab0154307801f001600a40e780690c22184c2de80951f76022c19482bd223e494c03f8fe6812b16f4307814b11a6021600f807e810727bc016c00b0052073c30780270d820ba40168321011636b40358060805b16f45bb860f004e01d400980850c6d002e2de860f0032026c013800b005a00041ed85fd0cc2198c2d085b10246512401a9343091e33b403580610642079c13d402d8c1e009c04d80191dda16f4016806b0106024e6f685bf00fe36ea016c09b003200b40948051800227da016c60f0b7a0064049802d0b7e0142049ceed00ff012c2d88ca880a3009c00c8dbb0296234a016c00b05d2183c309861100d2009c04d8019043216f43608ded00aa019c0288fe7005a027c816832100c1014601c85cd205a4004196829c805b009c10c807521ce3fcc049802904ce18dc02887c91f7606141449252804f006400180752b2218da005c095003216f430785fd07b63e0c7768ca90bfe026c00186c100020024005802708e601fc01689ef158e01ac0948cec812b183c04d8019000616f404a8601244a084400080090b6211cc01a89ef158e01ac0948dbb19da16fc26a8dec8153023401540959dda17ec04a409b80060e5a04ac0190cc619841298095005201dc00485b109b62dd409b84790f91024605882f081070004094802a8103376c2df8db280fb36742df8da680d30064034860f00f700a402f807d055a19fc2de86c100c2028c03d80531dda01e40f5806d0066013caed87851fba202441481591fb501ee01482ad0b7a08649248b570386073c0a9814700023e547da958d03d501a600c807b0c22184c156804502760c9404093c51986077c13e87a10ebe1e0c0fe908f056201a414d818e8103000401486a713fa27dc304808d140a4cfc4fa88ad17fd01ee307807b0cfe02740ef8325055a1b0401488df14c201e456682990bdd01ee19282ad0cfe1b0430785a50cda164403d808106ce1e7cacf887f13de01e44f1408183be0c9404082b10b22077c192867f010617148418810810704741ee86cd09c5020619287be80f7193c192867f216a125403b811d216e544a03cc7c11f060c4c108805701221984331865b1376037202bc96d0f823e0c108809b0cc61d4a028c05124f9002e079800a80970b1c0054049829e002a021c14d0015000e001800a80730b0400540358586002a016c4d10175004601688ab072e004401a8219022a02a40148019039e010c0158a0302521a9c299804900723a3a024c5330091010e10c8029039e00641cb8011006a045413e806b0086070c5848129266e452a021ce852b223582016c011006a04540548bff0052010c64c8219039e39b48a5802d0f3e012c3a082288087010c5ff8c9900930dac3cf935f13f9010e10c81cf17fe02a464c8e6d0073089411192b080230e5c0388035022a018401c807b003201ac0948010807309ec2758e7e806b00d400e93fb005209b49aa8956806b0594038400da312010c00681d2804f2f5c09b8c048027009c00980ff02b2376a013cddf2056051c817402380661c1402d40139bc2052c816400d833e009c00980bf0182035c01180e9000e01d4014801d07ee020409d8039010607b40058271029e000449380ab001a00d201cc07900ae000c040400d801a3e047ac8e7f1d923d1c2328255031a03bc15782ec801b00340ac8f731ea63b0c7a08125009207c479840358046004c040813b01ca035c0cf8e7d1d8e3d1471b8f7f1eda03bc12f803505ae033401c40ab815640b48178163205102ae055902b0202409a055c00d02b24092011c0010155007e011801f00260ccc10a85fe815700a4ac680c1004e00741fb8266815319bc01540a19f82051c7dc401780023b2c2da8016811f001c5014089811202340474015802a0282053c0150179012e00a804a814b005414340a3802a09ba04fc01507a5026e00a941c813300546644097802a08fa048c01517a5023e00a8a68811700545fe4089802a2cca043c01528bd) (ReplayFast.packedGroup 5 0x1400e8b2b00ea2afc0ef800f0ffa201c3f787632b8e4c740fe400f800200140038abf001e0074595859100322c3c0468009265616bc58181bd014e008c5698021002609e4307801a802300040078007003a0014595859100322c3c046800900d60e5c0018abf00224cac2d78b03037a07dc053802115a50046003801d000a2cac00c806b072e000c55f800f11e6169400487fd0efe1fbca5795c715a6183c03c400f800200640038005161e023400e800914ce029400a800300d60e5a002c00100320074004800500060e5c035800f002e296c58580112499005e0078019000a000c1cb806b003a00240468129002a298c2c880170b561abc0138738802f000c1cb88050fb2538200ac88100231d74039400f80320014001839700d6007400780170002000c1cb8b0b011a04a400486a70b4a2a643038aff00624fec00f8ace801f000400c800500060e5c0358009001e004418c8321005600040018397011a04a430287170e710046005800925fa485a007c00b0cfe00240078321038d003e00080750a4205a41af4005802e003c2d2800d0012006400e8005258a215c3d28619001100162d2800d00ea00045598abb0cfe1a9c0028ab1002200ec13d401180022acc07c90d90121003e00085a5001a00740078bff0022002438092c5005e298a008ca51007a2aea007c001004a000400c801d115a07fc47f80150d4e006400e8005001e41ca004c019001200a402f4009803a018c004800700b50026000859100c201c4046800900a6182404c85b30ffa1fbc00593e500b2000c0084009800e00a4000803500b6018402f801d00c6002c00c800900b2028cae3807b102218cc9678763006e3f3c07f81fc801300040308071000600241cb86332b2200ca01ac05b005200d400e8062806b000402f827900c201c4005800900b2571c40588110ffe1c0c995874b00de038c0274009800600041cb807500be01840388019011a01ac094800908e637a408b8f7d07a211542c4403380d604a46fc402fa9ae571a016ca0328520182013c00100221c5200fd3372889004e2c891ba801b00740058b23001627fc0058063001a183c005801304321b04473807900322b3c000802b011a007c30c879f0f3a1ffc3c5904708c616ba00fc00b0c1e070400d82791fa63b6485d401b80ea18da00bc0010049004e005800d13fe018c005832514c6182466181c317be1e7c3ce82010ffe411caa385ac801f070c531400d8016007455d400b803200a4000800d001e019413383d100d2002c006800f002601941338f7d014e206405080ff005d004e005800d001e0194360806d0066004a007c5bd0032))) (q (ReplayFast.packedGroup 3 0xa400e809d001a27fc00792c50b22213c3ff934f248e16bc4fa86af037a029c00840138002001409d826d03650046000800513ee001c353804113c5003e00080190151001e0478005800e0014014801d1645001e01480090b7a00140038b270016003c0018ab9009a0c94008400f8002001405b8005002622ac007827a802700040028029164e2c240098003072e006409440138012001455c8325003a0034591804d00234b1436488510c9a5522007c0010052011c58440058002001c00e8019000a2c3c595808d0b2200440078003072e04a400987d7100616ac3578a4f0e71004e000800729c22c3a007c011000e) (q (ReplayFast.packedGroup 1 0x485c456884f015e27d2006c00513fd00260068009000e1b04002802d13de00744ff800b0196485a006c001000e0064002800900260e5c00189f713da) (ReplayFast.packedGroup 0 0x4002801d001a001c0058009003227dc09480f9013a0e5c13d8003007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36417 : (runProg 6 (evenMask 217) (s36417,get4 s36417 0) p36417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h80 h84 h90 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36417 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z7714 u108 108),(R u1 Z5 1)⟩,⟨Z1023,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨Z1823,Z5691,Z1823,Z1823⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6896 u104 104),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4130 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1203,Z5235,Z1203,Z1203⟩,⟨(R u71 Z2023 71),Z6049,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7082,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4332,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R (R Z5371 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2316,(R Z6382 u104 104),Z2316,Z2316⟩,⟨Z3337,(R (R (R Z7302 u16 16) u80 80) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4766 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1657 u80 80),Z5516,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6765,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3574,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R (R Z7760 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z1086,(R Z5125 u84 84),Z1086,Z1086⟩,⟨(R Z1894 u53 53),Z5738,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6926,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z286,Z4227,Z286,Z286⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3106 116),Z7107,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4440,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1557,(R (R Z5402 u26 26) u90 90),Z1557,Z1557⟩,⟨Z2348,Z6502,Z2348,Z2348⟩,⟨Z3385,Z7367,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4797 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5559,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,(R Z7518 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5152 u84 84),Z1114,Z1114⟩,⟨Z1931,Z5821,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6955 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4271 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5327 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨Z3211,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z555,Z4531,Z555,Z555⟩,⟨Z1585,Z5432,Z1585,Z1585⟩,⟨(R u126 Z2391 126),(R Z6638 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R (R Z7416 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z868,Z4842,Z868,Z868⟩,⟨Z1750,Z5600,Z1750,Z1750⟩,⟨(R Z2634 u52 52),Z6828,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3670,(R (R Z7557 u104 104) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3986 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7026,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4293 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1443 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6318 u16 16) u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3293 126),(R Z7261 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u14 Z602 14),Z4644,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1605,Z5482,Z1605,Z1605⟩,⟨(R u107 Z2433 107),Z6734,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3512,(R (R (R Z7447 u16 16) u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z935,Z4903,Z935,Z935⟩,⟨Z1768,Z5655,Z1768,Z1768⟩,⟨(R u116 Z2694 116),(R Z6852 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3735,(R Z7607 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7735 u28 28),(R u1 Z17 1)⟩,⟨(R Z1049 u53 53),(R Z5092 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1831,Z5707,Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z6906,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),Z5248,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,(R Z6061 u28 28),Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z7086,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4347,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1495 u125 125),(R (R Z5376 u26 26) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z6411 u28 28),Z2323,Z2323⟩,⟨Z3352,Z7308,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4777,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z6780 u16 16) u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3589,(R (R Z7478 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7772 u108 108),(R u65 Z34 65)⟩,⟨Z1095,(R Z5130 u84 84),Z1095,Z1095⟩,⟨(R u117 Z1900 117),Z5752,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),(R (R Z6934 u16 16) u80 80),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4255 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6146,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7141 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z522,Z4468,Z522,Z522⟩,⟨Z1563,(R (R Z5410 u26 26) u90 90),Z1563,Z1563⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6518 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3424,(R (R Z7400 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z4801,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5579,Z1724,Z1724⟩,⟨Z2579,Z6800,Z2579,Z2579⟩,⟨Z3632,(R (R Z7526 u28 28) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),(R Z5176 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1945,Z5837,Z1945,Z1945⟩,⟨(R u57 Z2944 57),(R Z6972 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4275 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R (R Z5332 u26 26) u90 90),Z1388,Z1388⟩,⟨(R Z2186 u108 108),Z6262,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3233 u64 64),(R (R (R Z7198 u16 16) u80 80) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4562,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1590,Z5438,Z1590,Z1590⟩,⟨Z2404,(R Z6686 u104 104),Z2404,Z2404⟩,⟨Z3477,(R (R Z7420 u16 16) u80 80),Z3477,Z3477⟩⟩,⟨⟨Z897,Z4849,Z897,Z897⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u116 Z2640 116),(R Z6834 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,⟨(R u71 Z1163 71),Z5208,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,(R (R Z7053 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4306 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R (R Z5353 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2254,(R (R (R Z6334 u16 16) u80 80) u108 108),Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R Z7274 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4652,Z625,Z625⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5493,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6741,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,(R (R Z7454 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z966 u84 84),(R Z5067 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1790 u43 43),Z5662,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2700 116),(R Z6859 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3754,(R (R Z7623 u104 104) u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5101 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1844 u52 52),Z5716,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2842,(R (R Z6917 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),(R Z6086 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7092,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z481,Z4379,Z481,Z481⟩,⟨(R u126 Z1530 126),(R (R Z5390 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6426,Z2332,Z2332⟩,⟨Z3359,(R Z7322 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4786 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5527,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R (R Z6785 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7495,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7798 u104 104),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R Z5138 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),Z5767,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6938 u16 16) u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4260 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1362 u28 28),(R (R Z5316 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2140,Z6166,Z2140,Z2140⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7154 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4487,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1574,Z5420,Z1574,Z1574⟩,⟨(R u62 Z2365 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R (R Z7404 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),Z4813,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨Z2585,(R Z6808 u28 28),Z2585,Z2585⟩,⟨Z3644,Z7540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R (R Z5193 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R Z6988 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4284 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,(R (R Z5338 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u107 Z2228 107),(R (R Z6298 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3257,Z7209,Z3257,Z3257⟩⟩,⟨⟨Z586,Z4570,Z586,Z586⟩,⟨Z1595,Z5449,Z1595,Z1595⟩,⟨Z2415,Z6717,Z2415,Z2415⟩,⟨Z3498,(R (R Z7436 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z913 u84 84),Z4861,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1759,Z5636,Z1759,Z1759⟩,⟨(R u116 Z2646 116),(R Z6841 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3707,(R Z7588 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6002,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7070 u16 16) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4311 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R (R Z5358 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2258,Z6354,Z2258,Z2258⟩,⟨Z3317,(R (R Z7293 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u78 78),Z4692,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1637,Z5502,Z1637,Z1637⟩,⟨(R u107 Z2444 107),Z6750,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3528,(R (R Z7458 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z971,(R (R (R Z5075 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨(R u107 Z1799 107),Z5670,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6869 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3758,(R Z7643 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R (R Z7749 u28 28) u104 104),(R u65 Z26 65)⟩,⟨Z1076,(R Z5107 u84 84),Z1076,Z1076⟩,⟨(R u116 Z1860 116),Z5732,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2850 u56 56),Z6921,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4200,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u57 Z1248 57),Z5267,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),(R (R Z6111 u16 16) u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7101,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4399,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,(R (R Z5396 u26 26) u90 90),Z1553,Z1553⟩,⟨(R Z2344 u125 125),Z6470,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4791 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5541,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3612,(R Z7508 u108 108),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7845 u104 104) u108 108),(R u1 Z43 1)⟩,⟨Z1105,(R Z5147 u84 84),Z1105,Z1105⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u57 Z2933 57),(R (R (R Z6942 u16 16) u80 80) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4265 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1366 u28 28),(R (R Z5321 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2157,Z6202,Z2157,Z2157⟩,⟨(R u126 Z3205 126),(R (R Z7173 u16 16) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z540,Z4511,Z540,Z540⟩,⟨Z1581,Z5426,Z1581,Z1581⟩,⟨(R u126 Z2380 126),(R Z6586 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R (R Z7410 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z856 65),Z4836,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z5593,Z1743,Z1743⟩,⟨(R u116 Z2602 116),(R Z6813 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3651,(R Z7547 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5197 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5923,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4288 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1430,(R (R Z5342 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2235 107),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u125 125),Z7227,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z596 u108 108),Z4623,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1601,Z5456,Z1601,Z1601⟩,⟨Z2429,Z6723,Z2429,Z2429⟩,⟨Z3505,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z917,Z4877,Z917,Z917⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨Z2658,Z6848,Z2658,Z2658⟩,⟨Z3713,(R (R Z7593 u28 28) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z185,(R Z4124 u84 84),Z185,Z185⟩,⟨Z1182,Z5222,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6018,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R (R Z7075 u16 16) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1475,(R (R Z5365 u26 26) u90 90),Z1475,Z1475⟩,⟨Z2262,Z6366,Z2262,Z2262⟩,⟨Z3322,(R (R Z7298 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z651,(R Z4756 u84 84),Z651,Z651⟩,⟨(R Z1653 u80 80),Z5511,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2459,Z6758,Z2459,Z2459⟩,⟨Z3546,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1818,Z5682,Z1818,Z1818⟩,⟨(R u117 Z2761 117),(R Z6880 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3763,(R (R Z7693 u28 28) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R (R Z7723 u104 104) u108 108),(R u1 Z6 1)⟩,⟨Z1044,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1825,Z5692,Z1825,Z1825⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6901,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4136 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1205 u56 56),Z5237,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2024 u104 104),Z6050,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3033 57),Z7083,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R (R Z5372 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2318,(R Z6386 u108 108),Z2318,Z2318⟩,⟨Z3339,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z4768 u26 26) u90 90),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R Z1658 u80 80),Z5519,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6766,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3575,(R (R (R Z7474 u16 16) u80 80) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R (R Z7762 u28 28) u104 104),(R u65 Z31 65)⟩,⟨Z1088,(R Z5126 u84 84),Z1088,Z1088⟩,⟨(R Z1895 u53 53),Z5741,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 Z2856 120),Z6931,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z289,Z4231,Z289,Z289⟩,⟨(R u121 Z1276 121),Z5297,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3115 116),(R Z7114 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4444,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1558,(R (R Z5403 u26 26) u90 90),Z1558,Z1558⟩,⟨(R u62 Z2351 62),Z6506,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z7373 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4798 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1713,Z5565,Z1713,Z1713⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6796 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3618,(R Z7522 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R Z5156 u84 84),Z1116,Z1116⟩,⟨Z1934,Z5823,Z1934,Z1934⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4272 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R (R Z5328 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2180,(R (R Z6234 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3228,(R (R Z7195 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z561,Z4532,Z561,Z561⟩,⟨Z1586,Z5433,Z1586,Z1586⟩,⟨(R Z2396 u78 78),(R Z6654 u104 104),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3454,(R (R Z7417 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z877,Z4843,Z877,Z877⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨(R Z2635 u52 52),(R Z6829 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3672,(R Z7558 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3987 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R Z5970 u16 16) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z7038 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4294 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5350 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z6322 u16 16) u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3294 126),Z7266,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4647,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1606,Z5487,Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z6735,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3515,(R (R (R (R Z7448 u16 16) u28 28) u80 80) u104 104),Z3515,Z3515⟩⟩,⟨⟨Z938,(R (R (R Z5057 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1771,Z5656,Z1771,Z1771⟩,⟨(R u116 Z2695 116),Z6856,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3737,(R Z7608 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R (R Z7736 u28 28) u104 104),(R u1 Z18 1)⟩,⟨Z1051,(R Z5096 u84 84),Z1051,Z1051⟩,⟨Z1833,Z5710,Z1833,Z1833⟩,⟨(R u62 Z2792 62),Z6909,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),Z5250,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,(R Z6062 u28 28),Z2048,Z2048⟩,⟨(R u121 Z3055 121),Z7087,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4348,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1496 u125 125),(R (R Z5377 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2325,Z6414,Z2325,Z2325⟩,⟨Z3353,Z7309,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4783,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R Z6782 u16 16) u80 80),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3591,(R (R (R (R Z7479 u16 16) u80 80) u104 104) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7777 u104 104),Z35⟩,⟨(R Z1097 u30 30),(R Z5132 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1902,Z5761,Z1902,Z1902⟩,⟨(R u117 Z2863 117),(R (R Z6935 u16 16) u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4256 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1282 u90 90),(R (R Z5313 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),(R Z6150 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7146,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4474,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1566,(R (R Z5411 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u62 Z2360 62),Z6522,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),Z4802,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5580,Z1726,Z1726⟩,⟨(R Z2581 u52 52),(R Z6801 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3633,(R (R Z7527 u28 28) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u118 118),(R Z5177 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1949,Z5842,Z1949,Z1949⟩,⟨(R u57 Z2945 57),(R Z6978 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4276 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R (R Z5333 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z7203,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z574,Z4564,Z574,Z574⟩,⟨Z1591,Z5441,Z1591,Z1591⟩,⟨Z2405,(R Z6690 u108 108),Z2405,Z2405⟩,⟨Z3489,(R (R (R Z7424 u16 16) u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z909,Z4852,Z909,Z909⟩,⟨Z1756,Z5615,Z1756,Z1756⟩,⟨(R u116 Z2642 116),(R Z6835 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3690,Z7581,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,⟨(R u71 Z1165 71),Z5209,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4307 u26 26) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1459,(R (R Z5355 u26 26) u90 90),Z1459,Z1459⟩,⟨Z2255,(R (R Z6338 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7278 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z638,Z4654,Z638,Z638⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5494,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z6743 u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3522,(R (R Z7455 u16 16) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1792,Z5664,Z1792,Z1792⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6864 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3755,(R Z7633 u28 28),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),(R Z5102 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u116 Z1847 116),Z5727,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2843,Z6918,Z2843,Z2843⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4189 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),Z5256,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z6098,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),Z7094,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4380,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5391 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,(R Z6430 u104 104),Z2334,Z2334⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4787 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z6786 u16 16) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R Z7496 u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7799 u108 108),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),(R Z5141 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1911 117),Z5768,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4262 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5317 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2145,(R (R Z6174 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u126 Z3200 126),(R Z7158 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4492,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1577,Z5421,Z1577,Z1577⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3433,(R (R Z7405 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),Z4824,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5590,Z1735,Z1735⟩,⟨(R Z2586 u52 52),Z6809,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3645,(R Z7541 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R Z5194 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z5856,Z1959,Z1959⟩,⟨(R u121 Z2949 121),(R Z6992 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4285 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R (R Z5339 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R (R Z6302 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3258 u125 125),Z7212,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z593 u80 80),Z4582,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1597,Z5452,Z1597,Z1597⟩,⟨(R Z2423 u43 43),Z6718,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R (R Z7437 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4862,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1760,Z5637,Z1760,Z1760⟩,⟨(R u116 Z2647 116),(R Z6842 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3708,(R Z7589 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z166,Z4027,Z166,Z166⟩,⟨(R u71 Z1172 71),Z5216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4312 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R (R Z5361 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,⟨Z3318,(R (R Z7294 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z647 u78 78),Z4704,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1641,Z5508,Z1641,Z1641⟩,⟨(R u107 Z2446 107),Z6751,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3531,(R (R Z7461 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z973,(R (R (R Z5076 u26 26) u84 84) u90 90),Z973,Z973⟩,⟨(R u107 Z1805 107),Z5671,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6871,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3759,(R Z7669 u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R (R Z7750 u28 28) u108 108),(R u65 Z27 65)⟩,⟨Z1077,(R Z5113 u84 84),Z1077,Z1077⟩,⟨(R (R Z1866 u104 104) u108 108),Z5733,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6922 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4205,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u57 Z1251 57),Z5270,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2093 57),Z6114,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7102 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4400,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1554,(R (R Z5397 u26 26) u90 90),Z1554,Z1554⟩,⟨(R Z2345 u125 125),(R Z6493 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,(R Z7353 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4792 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5544,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6792 u16 16) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,(R Z7512 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z5149 u84 84),Z1107,Z1107⟩,⟨Z1925,Z5782,Z1925,Z1925⟩,⟨(R u57 Z2937 57),(R (R Z6945 u16 16) u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4266 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,(R (R Z5322 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2159,Z6210,Z2159,Z2159⟩,⟨(R u126 Z3206 126),Z7174,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z546,Z4516,Z546,Z546⟩,⟨Z1582,Z5429,Z1582,Z1582⟩,⟨(R u126 Z2382 126),(R Z6610 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R (R Z7412 u16 16) u80 80),Z3445,Z3445⟩⟩,⟨⟨Z859,Z4837,Z859,Z859⟩,⟨Z1744,Z5596,Z1744,Z1744⟩,⟨(R Z2611 u118 118),(R Z6814 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3656,(R Z7548 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5954,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4290 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1439,(R (R Z5344 u26 26) u90 90),Z1439,Z1439⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6313 u16 16) u80 80),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3263 u125 125),Z7242,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4624,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1602,Z5462,Z1602,Z1602⟩,⟨Z2430,Z6725,Z2430,Z2430⟩,⟨Z3506,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z919,Z4883,Z919,Z919⟩,⟨Z1764,Z5646,Z1764,Z1764⟩,⟨Z2659,Z6849,Z2659,Z2659⟩,⟨Z3715,(R Z7600 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1187,Z5223,Z1187,Z1187⟩,⟨(R u71 Z2019 71),(R (R Z6042 u16 16) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R (R Z7076 u16 16) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4327,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1478,(R (R Z5366 u26 26) u90 90),Z1478,Z1478⟩,⟨(R Z2267 u43 43),Z6370,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3323,(R (R Z7299 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z657 14),(R Z4761 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1654,Z5513,Z1654,Z1654⟩,⟨(R Z2475 u64 64),(R Z6759 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,(R (R Z7467 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1819,Z5685,Z1819,Z1819⟩,⟨(R u117 Z2764 117),(R (R Z6886 u16 16) u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3764,(R Z7707 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R Z7733 u28 28),(R u1 Z7 1)⟩,⟨(R Z1046 u53 53),(R Z5088 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,Z5696,Z1827,Z1827⟩,⟨(R (R u117 Z2771 117) u125 125),Z6903,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z194,(R Z4140 u84 84),Z194,Z194⟩,⟨(R Z1207 u56 56),Z5246,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2031,Z6051,Z2031,Z2031⟩,⟨(R u121 Z3045 121),Z7084,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4342,Z436,Z436⟩,⟨Z1487,(R (R Z5374 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2319,Z6390,Z2319,Z2319⟩,⟨Z3341,(R (R Z7304 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z705,Z4772,Z705,Z705⟩,⟨Z1659,Z5520,Z1659,Z1659⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6768,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3577,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,Z7769,(R u65 Z32 65)⟩,⟨Z1089,(R Z5127 u84 84),Z1089,Z1089⟩,⟨(R Z1897 u53 53),Z5742,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2859 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z292,Z4251,Z292,Z292⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6138,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u108 108),(R Z7128 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z518 u43 43),Z4452,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1560,(R (R Z5406 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u62 Z2354 62),Z6510,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R (R Z7398 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),Z4799,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5571,Z1720,Z1720⟩,⟨Z2560,Z6798,Z2560,Z2560⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5166 u84 84),Z1119,Z1119⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6963,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4273 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1374,(R (R Z5329 u26 26) u90 90),Z1374,Z1374⟩,⟨(R Z2183 u108 108),Z6238,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3231,(R (R Z7196 u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4551,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1588,Z5436,Z1588,Z1588⟩,⟨Z2401,(R Z6658 u108 108),Z2401,Z2401⟩,⟨Z3456,(R (R (R Z7418 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z885 u26 26),Z4847,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨(R Z2637 u52 52),Z6831,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3675,(R Z7568 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u26 26) u90 90),Z141,Z141⟩,⟨(R u71 Z1158 71),(R (R Z5206 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5974,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7040,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4295 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1445 u84 84),(R (R Z5351 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2241 107),(R (R Z6326 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7267 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4648,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6737,Z2435,Z2435⟩,⟨Z3517,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨(R Z1787 u43 43),Z5657,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6857,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,(R Z7613 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R (R Z7737 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),(R Z5097 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1836,Z5711,Z1836,Z1836⟩,⟨(R (R Z2795 u53 53) u56 56),Z6911,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7088,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4364,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1497 u125 125),(R (R Z5380 u26 26) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2326,Z6418,Z2326,Z2326⟩,⟨Z3355,(R Z7310 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4784 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5525,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z6783 u16 16) u28 28) u80 80),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3593,(R Z7491 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R Z7778 u108 108),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R Z5136 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),Z5762,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4258 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1341,(R (R Z5314 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z6154 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3181 62),(R Z7147 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z525,Z4475,Z525,Z525⟩,⟨Z1569,(R (R Z5417 u26 26) u90 90),Z1569,Z1569⟩,⟨(R u62 Z2362 62),(R Z6534 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,(R (R Z7402 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4811,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5586,Z1729,Z1729⟩,⟨(R Z2582 u52 52),(R Z6802 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3635,(R Z7530 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),(R Z5185 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1950,Z5845,Z1950,Z1950⟩,⟨(R u57 Z2946 57),(R Z6982 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4282 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z5334 u26 26) u90 90),Z1390,Z1390⟩,⟨(R Z2188 u108 108),(R Z6278 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3235 u64 64),Z7204,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z575,Z4567,Z575,Z575⟩,⟨Z1592,Z5446,Z1592,Z1592⟩,⟨Z2409,(R Z6698 u108 108),Z2409,Z2409⟩,⟨Z3491,(R (R Z7427 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4857,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1757,Z5616,Z1757,Z1757⟩,⟨(R u116 Z2643 116),(R Z6839 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3691,Z7582,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z162,Z4010,Z162,Z162⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5994,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7068 u16 16) u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4308 u26 26) u90 90),Z387,Z387⟩,⟨Z1461,(R (R Z5356 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2256,(R (R Z6346 u16 16) u80 80),Z2256,Z2256⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7282,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z641,Z4666,Z641,Z641⟩,⟨Z1633,Z5497,Z1633,Z1633⟩,⟨(R u107 Z2440 107),(R Z6744 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,(R (R (R Z7456 u16 16) u80 80) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1793 107),Z5665,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6865 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R (R Z7743 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R Z5103 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1848,Z5730,Z1848,Z1848⟩,⟨(R (R Z2848 u53 53) u56 56),Z6919,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4191 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1229 u84 84),Z5257,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7096,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4392,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5392 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R Z6434 u108 108),Z2336,Z2336⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4788 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6787 u16 16) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3610,(R Z7497 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7808 u104 104) u108 108),(R u1 Z40 1)⟩,⟨Z1103,(R Z5142 u84 84),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5772,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z6940 u16 16) u80 80),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4263 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5319 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2149,Z6178,Z2149,Z2149⟩,⟨(R u126 Z3202 126),Z7160,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4494,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1579,Z5424,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6558 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3434,(R (R (R Z7406 u16 16) u80 80) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z853 65),Z4825,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,Z5591,Z1739,Z1739⟩,⟨(R u116 Z2589 116),Z6810,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3647,(R Z7542 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z5862,Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6993 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4286 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1426,(R (R Z5340 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u107 Z2233 107),(R (R Z6306 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3259 u125 125),Z7221,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4587,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1598,Z5453,Z1598,Z1598⟩,⟨(R Z2427 u43 43),Z6719,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3501,(R (R Z7438 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z915 u90 90),Z4866,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1761,Z5641,Z1761,Z1761⟩,⟨(R u116 Z2649 116),(R (R Z6843 u28 28) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3710,(R Z7591 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z178,Z4030,Z178,Z178⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z6010 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R (R Z5362 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2260,(R Z6362 u28 28),Z2260,Z2260⟩,⟨Z3319,(R (R Z7295 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z649 u78 78),Z4732,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨Z2451,Z6753,Z2451,Z2451⟩,⟨Z3534,(R (R Z7462 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z976,(R (R (R Z5077 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨(R u107 Z1808 107),Z5680,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2757 117),(R (R Z6874 u104 104) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3760,(R Z7688 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7754 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z1079,(R Z5114 u84 84),Z1079,Z1079⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6923,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z270,Z4207,Z270,Z270⟩,⟨(R u57 Z1253 57),Z5275,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6118,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7103 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z493,Z4404,Z493,Z493⟩,⟨Z1555,(R (R Z5398 u26 26) u90 90),Z1555,Z1555⟩,⟨(R Z2346 u125 125),(R Z6494 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R (R Z7358 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4793 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z7515,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5150 u84 84),Z1108,Z1108⟩,⟨Z1927,Z5788,Z1927,Z1927⟩,⟨(R u57 Z2938 57),(R Z6949 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4268 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R (R Z5325 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2161,(R Z6214 u104 104),Z2161,Z2161⟩,⟨(R u126 Z3209 126),(R Z7178 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z548,Z4524,Z548,Z548⟩,⟨Z1583,Z5430,Z1583,Z1583⟩,⟨(R u126 Z2386 126),(R Z6614 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z864,Z4838,Z864,Z864⟩,⟨Z1746,Z5597,Z1746,Z1746⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,⟨Z3663,(R Z7552 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3983,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5200 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z5955,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4291 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5345 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),(R (R Z6314 u16 16) u80 80),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3291 126),(R Z7251 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4627,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1603,Z5468,Z1603,Z1603⟩,⟨Z2431,(R Z6726 u104 104),Z2431,Z2431⟩,⟨Z3509,(R (R (R Z7445 u16 16) u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z922,Z4887,Z922,Z922⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨Z2665,Z6850,Z2665,Z2665⟩,⟨Z3729,(R Z7601 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z189,(R (R (R Z4127 u26 26) u84 84) u90 90),Z189,Z189⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R u71 Z2021 71),Z6046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R (R (R Z7077 u16 16) u80 80) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R (R Z5367 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨Z3326,(R (R Z7300 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z4762 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1655 u80 80),Z5514,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6760 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,(R (R Z7468 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1820,Z5687,Z1820,Z1820⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3775,(R Z7708 u108 108),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7734 u28 28),(R u1 Z15 1)⟩,⟨(R Z1047 u53 53),(R Z5089 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1829,Z5701,Z1829,Z1829⟩,⟨(R u62 Z2789 62),Z6905,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,Z5247,Z1210,Z1210⟩,⟨Z2035,Z6059,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7085 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨Z1490,(R (R Z5375 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2320,Z6406,Z2320,Z2320⟩,⟨Z3351,Z7307,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4774,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z6779 u16 16) u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3579,(R (R Z7476 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R Z7771 u104 104),(R u65 Z33 65)⟩,⟨Z1092,(R Z5128 u84 84),Z1092,Z1092⟩,⟨Z1899,Z5746,Z1899,Z1899⟩,⟨(R u120 Z2860 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4254 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6142,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4464,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1562,(R (R Z5407 u26 26) u90 90),Z1562,Z1562⟩,⟨(R u62 Z2356 62),(R Z6514 u104 104),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R (R Z7399 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z833,Z4800,Z833,Z833⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨Z2566,Z6799,Z2566,Z2566⟩,⟨Z3620,(R Z7525 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),(R Z5171 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1943,Z5830,Z1943,Z1943⟩,⟨(R u57 Z2943 57),(R Z6967 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4274 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R (R Z5330 u26 26) u90 90),Z1375,Z1375⟩,⟨(R Z2185 u108 108),Z6245,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3232 u64 64),(R (R (R Z7197 u16 16) u80 80) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4560,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1589,Z5437,Z1589,Z1589⟩,⟨Z2403,(R (R Z6674 u104 104) u108 108),Z2403,Z2403⟩,⟨Z3458,(R (R (R Z7419 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z887,Z4848,Z887,Z887⟩,⟨Z1753,Z5607,Z1753,Z1753⟩,⟨(R Z2638 u52 52),Z6832,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,Z7572,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,⟨(R u71 Z1161 71),(R (R Z5207 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5978,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7044,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4296 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5352 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2253,(R (R (R Z6330 u16 16) u80 80) u104 104),Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z7272,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4651,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5492,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2437,Z6739,Z2437,Z2437⟩,⟨Z3519,(R (R (R Z7450 u16 16) u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z964 u84 84),(R Z5063 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6858 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3741,(R Z7614 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7740 u28 28),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5100 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1839 u52 52),Z5715,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2825,(R Z6912 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),Z6078,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7091 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z470,Z4368,Z470,Z470⟩,⟨(R Z1498 u125 125),(R (R Z5381 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4785 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R (R Z6784 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3595,Z7494,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R Z7787 u104 104) u108 108),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),(R Z5137 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1905 117),Z5766,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),(R (R Z6937 u16 16) u80 80),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4259 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R (R Z5315 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z7153 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4486,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1572,Z5419,Z1572,Z1572⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6538 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3428,(R (R Z7403 u16 16) u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),Z4812,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z5587,Z1732,Z1732⟩,⟨(R Z2584 u52 52),Z6805,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3642,Z7539,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u118 118),(R Z5192 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1955,Z5846,Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z6987 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4283 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R (R Z5335 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R (R Z6294 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3254,(R Z7205 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z580,Z4568,Z580,Z580⟩,⟨Z1594,Z5447,Z1594,Z1594⟩,⟨Z2411,(R (R Z6716 u16 16) u80 80),Z2411,Z2411⟩,⟨Z3495,(R (R Z7428 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4858,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1758,Z5631,Z1758,Z1758⟩,⟨(R u116 Z2645 116),(R Z6840 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3696,(R Z7584 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,⟨(R u71 Z1169 71),Z5214,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7069 u16 16) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4309 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R (R Z5357 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2257,Z6350,Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R (R Z7283 u104 104) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z644,Z4691,Z644,Z644⟩,⟨Z1634,Z5498,Z1634,Z1634⟩,⟨Z2441,(R (R Z6749 u16 16) u80 80),Z2441,Z2441⟩,⟨Z3525,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z969,(R (R (R Z5074 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨(R u107 Z1796 107),Z5666,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2706 116),Z6866,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3757,(R Z7639 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7745 u28 28),(R u65 Z25 65)⟩,⟨Z1070,(R Z5105 u84 84),Z1070,Z1070⟩,⟨(R u116 Z1854 116),Z5731,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6920,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z247,(R (R Z4192 u26 26) u90 90),Z247,Z247⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R (R Z6110 u16 16) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7099,Z3071,Z3071⟩⟩,⟨⟨(R Z490 u90 90),Z4396,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5395 u26 26) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2342 u125 125),Z6438,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7333 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4789 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R (R (R Z6788 u16 16) u80 80) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7502 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7823 u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z1104,(R Z5146 u84 84),Z1104,Z1104⟩,⟨Z1919,Z5773,Z1919,Z1919⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R (R Z6941 u16 16) u80 80) u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4264 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R (R Z5320 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R u126 Z3203 126),(R (R Z7163 u104 104) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4510,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1580,Z5425,Z1580,Z1580⟩,⟨(R u126 Z2377 126),Z6578,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z854 65),Z4827,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z5592,Z1740,Z1740⟩,⟨(R u116 Z2590 116),Z6811,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3649,Z7546,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5899,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R Z6995 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R (R Z4287 u26 26) u90 90),Z334,Z334⟩,⟨Z1427,(R (R Z5341 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u107 Z2234 107),(R (R (R Z6309 u16 16) u28 28) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u125 125),(R Z7223 u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4588,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1600,Z5454,Z1600,Z1600⟩,⟨(R u107 Z2428 107),Z6720,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3503,(R (R (R Z7439 u16 16) u80 80) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4867,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1762,Z5642,Z1762,Z1762⟩,⟨Z2655,(R (R Z6844 u28 28) u108 108),Z2655,Z2655⟩,⟨Z3712,(R (R Z7592 u28 28) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z182,Z4042,Z182,Z182⟩,⟨(R u71 Z1175 71),Z5221,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z6014 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R (R Z7074 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4320,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1474,(R (R Z5363 u26 26) u90 90),Z1474,Z1474⟩,⟨Z2261,(R Z6363 u28 28),Z2261,Z2261⟩,⟨Z3321,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1650,Z5510,Z1650,Z1650⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3545,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z982,(R (R (R Z5078 u26 26) u84 84) u90 90),Z982,Z982⟩,⟨Z1814,Z5681,Z1814,Z1814⟩,⟨(R u117 Z2758 117),(R Z6878 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3762,(R (R Z7692 u28 28) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3833,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u65 Z29 65)⟩,⟨Z1082,(R Z5117 u84 84),Z1082,Z1082⟩,⟨Z1893,Z5737,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6925,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z285,Z4215,Z285,Z285⟩,⟨(R u57 Z1254 57),Z5290,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7104,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z514,Z4420,Z514,Z514⟩,⟨Z1556,(R (R Z5401 u26 26) u90 90),Z1556,Z1556⟩,⟨(R Z2347 u125 125),Z6498,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7359 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z811,(R (R Z4794 u26 26) u90 90),Z811,Z811⟩,⟨Z1706,Z5550,Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6794,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7517 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,(R Z5151 u84 84),Z1110,Z1110⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6951,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4270 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,(R (R Z5326 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2162,(R Z6218 u108 108),Z2162,Z2162⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z550,Z4528,Z550,Z550⟩,⟨Z1584,Z5431,Z1584,Z1584⟩,⟨(R u126 Z2388 126),(R Z6634 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R (R Z7415 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z865,Z4839,Z865,Z865⟩,⟨Z1749,Z5598,Z1749,Z1749⟩,⟨Z2632,Z6821,Z2632,Z2632⟩,⟨Z3665,Z7556,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3985 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5958,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7022 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4292 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5346 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z6315 u16 16) u80 80),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7259,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z599,Z4628,Z599,Z599⟩,⟨Z1604,Z5472,Z1604,Z1604⟩,⟨(R u107 Z2432 107),(R (R Z6733 u16 16) u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3510,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3510,Z3510⟩⟩,⟨⟨Z926,Z4888,Z926,Z926⟩,⟨Z1766,Z5653,Z1766,Z1766⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6851 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3733,Z7605,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1199,Z5234,Z1199,Z1199⟩,⟨(R u71 Z2022 71),Z6047,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R (R (R Z7078 u16 16) u80 80) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,(R (R Z5368 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2310,Z6378,Z2310,Z2310⟩,⟨Z3333,(R (R Z7301 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4763 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1656 u80 80),Z5515,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3572,(R (R (R Z7469 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1822,Z5688,Z1822,Z1822⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6895,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3776,(R Z7713 u104 104),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36417 ok36417)
