import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s35573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 8191102056431446442020) (lf 90117)) (node (lf 10625612834976808763408) (lf 819738698689445912) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370084) (lf 1103512763877933126) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 79791760533807327459983364) (lf 83569997447179) (lf 1071961177267748926) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 105557411659816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 8412724213885960978504) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 8781388844198808289288) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 954863185621057590) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 1144040757645852712) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1035951066711900256) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 7453160222693544607756) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349909) (lf 1117009263874179083) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259563) (lf 1035933474257109044) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 1103475377529241626) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 891794097059708948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3482023) (lf 7231916401692590342182) (lf 1597573)) (node (lf 1335331) (lf 8043645190834743672856) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 7822338327135587500096) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 630578721601978376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 125351036780551) (lf 891817186803892286) (lf 1269899)) (node (lf 10920940892388331913224) (lf 900825483422728232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5167947789) (lf 954875278302806092) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 8191120055436793167880) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 105560230330379) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 8412535047308448284716) (lf 3691405347) (lf 3691405347)) (node (lf 1827015) (lf 1103472077786349576) (lf 1827015) (lf 1827015)) (node (lf 3318163) (lf 7305703363693911605260) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 1026943867054456843) (lf 1269907) (lf 1269907)) (node (lf 11732696719070564040734) (lf 112157300195380) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967070927) (lf 1103512761327796256) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 8781397859094644441110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 8781541983078813581350) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 8486484164185122619456) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 6493929528659879837704) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385041) (lf 94565113888775) (lf 385041) (lf 385041)) (node (lf 11068262641749675245580) (lf 1117002666804314152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 9372062994310682837068) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 855758702970912776) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 109960223342664) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8043735273822407524396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843401) (lf 1103472078054785036) (lf 1843401) (lf 1843401)) (node (lf 3260687) (lf 1071933684510949388) (lf 3260687) (lf 3260687))) (node (node (lf 87971266199692) (lf 1117018059967332363) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551833759) (lf 125351439925300) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 134701315325990) (lf 1843421) (lf 1843421)) (node (lf 3195205) (lf 891795196571336726) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 864774700399067160) (lf 891813893100847152) (lf 13221798021)) (node (lf 1026915284114751620) (lf 9150611964845915668504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 8043699260418551283784) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 828750301493461000) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 125353386082356) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1144030862041055272) (lf 7449468971) (lf 7449468971)) (node (lf 15101173905) (lf 9372062998708729348180) (lf 15101173905) (lf 15101173905)) (node (lf 2089087) (lf 5682263784414951669772) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 112159515033676) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1144008871808679980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1103478675661520916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 774702701744554008) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 9150485880549023481910) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789635) (lf 134703463465030) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 738678306798600224) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 7231916400593078714404) (lf 548871)) (node (lf 12953329823) (lf 981868287690702872) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 1026920777712959542) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 5460866824533992112136) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 110510650499205) (lf 1143997877296545816) (lf 1071964475802632260) (lf 110510650499205)) (node (lf 22542605918217) (lf 119852807651368) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1026930673317609544) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666396739890462770) (lf 7010510420318724866056) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1319057) (lf 100064887128118) (lf 1319057) (lf 1319057)) (node (lf 11215908654132681310224) (lf 819749693805723692) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 186922681647172) (lf 9371981942711529554020) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105569) (lf 7453205258689818394636) (lf 2105569) (lf 2105569))) (node (node (lf 12416393365) (lf 1008926169741606923) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 918844280247222324) (lf 12752142506) (lf 12752142506)) (node (lf 1810645) (lf 1103492969715548186) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 1071938082557460500) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3506547) (lf 882806693175001126) (lf 1597575)) (node (lf 2886000675) (lf 7822320290746845429784) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 8486421113790339317824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071983720075411622) (lf 6493920521460625080328) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887652990688889487364) (lf 126453166161960) (lf 8191246189211708604484) (lf 9887652990688889487364)) (node (lf 10994736873683535806474) (lf 1008911876090232872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980237) (lf 981896876067078220) (lf 13758980237) (lf 13758980237)) (node (lf 8523817079) (lf 7305703361494888349704) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 918844284206678088) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 864785693569187884) (lf 12282388627) (lf 12282388627)) (node (lf 1630359) (lf 134702523547656) (lf 1630359) (lf 1630359)) (node (lf 3178761) (lf 891813890684928012) (lf 3178761) (lf 3178761))) (node (node (lf 14698143899) (lf 123152416636939) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 1026937269984591924) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1103489671851704356) (lf 17114587295) (lf 17114587295)) (node (lf 3408183) (lf 7453277321781414592534) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 1071947978162110502) (lf 2483200005)) (node (lf 29140078370853) (lf 8486457120597125791768) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 7453160220494521352200) (lf 7449960523) (lf 7449960523))) (node (node (lf 647215) (lf 1116987274916986924) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1008918473160097832) (lf 97318390243469) (lf 97318390243469)) (node (lf 1958095) (lf 8412724220483030745172) (lf 1958095) (lf 1958095)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 954875280248963148) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646745) (lf 1103486371706159116) (lf 1646745) (lf 1646745)) (node (lf 3227925) (lf 675621314945531924) (lf 3227925) (lf 3227925))) (node (node (lf 120957017686156) (lf 126450951569419) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926223028272) (lf 1117019159478976564) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821409) (lf 1103489672254357546) (lf 17248821409) (lf 17248821409)) (node (lf 3260743) (lf 8781559988681230073878) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 918817895927611416) (lf 1071957878195994672) (lf 319495)) (node (lf 30239321546787) (lf 1116976278525526040) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 9150503904843137646664) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 7453205256490795139080) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581133446) (lf 126453166161972) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117012562409111592) (lf 11879702699) (lf 11879702699)) (node (lf 1843345) (lf 8486529214475047567450) (lf 1843345) (lf 1843345)) (node (lf 1720444884563509310) (lf 6272559594774731063308) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143619751945) (lf 1144026463994478603) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 981884780365135924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350171) (lf 134700107366420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293467) (lf 747678908983590932) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 954846689523728408) (lf 10671579287) (lf 10671579287)) (node (lf 1153027619828400288) (lf 9150503894947532996662) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1035953273856082082) (lf 1103489673596534846) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 747685506053357600) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 8191237164420267802660) (lf 286739)) (node (lf 10805780625) (lf 83569997676568) (lf 10805780625) (lf 10805780625)) (node (lf 46734412161093) (lf 9371981917422762115126) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 6124949611188743929864) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803497552822404) (lf 100064618266664) (lf 1071965575314260038) (lf 900803497552822404)) (node (lf 57727112241161) (lf 7113965608) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 9150620998433449492552) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 8191102041038283653128) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1144014369970962486) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 981879282806980652) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 1117019159479009382) (lf 14295916693) (lf 14295916693)) (node (lf 3187075) (lf 6494001588452941152268) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 1035947767908483083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465551409306) (lf 1035937872303685684) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701915) (lf 1103478676466827296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 720658410730946582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3424633) (lf 101166210678822) (lf 1335443)) (node (lf 11476967587) (lf 900803495471939608) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8043735284817523802176) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 7305577260705321746440) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11611021453) (lf 136348770959400) (lf 1071964470836527172) (lf 11611021453)) (node (lf 11745452195) (lf 1116998268757737512) (lf 11745452195) (lf 11745452195)) (node (lf 14832738445) (lf 9371954907919625748556) (lf 14832738445) (lf 14832738445)) (node (lf 8523800631) (lf 891813890416492552) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836929063844724740) (lf 981894675969933323) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347856916) (lf 7822338316140471222316) (lf 169328347856916) (lf 169328347856916)) (node (lf 14161600663) (lf 1103492968507588616) (lf 14161600663) (lf 14161600663)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 14832378011) (lf 1117015862219309152) (lf 14832378011) (lf 14832378011)) (node (lf 140200686117039) (lf 1026940568519524404) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818464) (lf 134701181108260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 999900282413105174) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 116557292929035) (lf 999900283755282474) (lf 10000343173)) (node (lf 55528894275589) (lf 8412697165899917639704) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503794375) (lf 1026926275271098432) (lf 15503794375) (lf 15503794375)) (node (lf 13355938164155175485482) (lf 6272586614173472079880) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302673) (lf 109955995041803) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 1117004865827602472) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714439) (lf 9371954912317672259668) (lf 16040714439) (lf 16040714439)) (node (lf 25233924200) (lf 8191246156226359771144) (lf 25233924200) (lf 25233924200))) (node (node (lf 10268893331) (lf 981896878281670732) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 1103503963892465676) (lf 16711950537) (lf 16711950537)) (node (lf 3227927) (lf 7231844334202947633172) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 1117019160754192486) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 8043645207327418089526) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 134702523875376) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 7453250302382673575962) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 981868290710913048) (lf 7453376415266868084784) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 918828887084204072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 8486457146985404858440) (lf 13490512009) (lf 13490512009)) (node (lf 17114718383) (lf 6125057697579801018376) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 136347495333899) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 123152416636968) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 9371981937213971415130) (lf 5704933443) (lf 5704933443)) (node (lf 1153061708850118878) (lf 7231790286609372577804) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101715094462613) (lf 1008922874092453972) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297241) (lf 100062672109620) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253867162) (lf 1103475377260806166) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 909828289731313684) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 83569997578264) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 9150539923744552026166) (lf 6644342851) (lf 6644342851)) (node (lf 6778806309) (lf 1103490773510832196) (lf 6778806309) (lf 6778806309)) (node (lf 3359067) (lf 101165808025632) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1071946878650482724) (lf 1106053)) (node (lf 15100813457) (lf 8264961083723387158552) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021381) (lf 8412616123096857378880) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 7231754255613330292744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 109960491499560) (lf 130854232637544) (lf 221195)) (node (lf 57727649128457) (lf 981884780365135912) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 9372062992111659581512) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1116987273641361452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 1103463281693196296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 828755799320117260) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 1117012562409111563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 954875276826345524) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357382577569822) (lf 1103490771094913056) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309873) (lf 738672809240461334) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3539321) (lf 7305793449980110340134) (lf 1089541)) (node (lf 12013854883) (lf 8265060162915189489688) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 954868681233039424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 5682272789415183171592) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758472325) (lf 900814492802809900) (lf 999907975907491910) (lf 13758472325)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150621000632472748108) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 1071957875511640072) (lf 2040055) (lf 2040055))) (node (node (lf 10268876933) (lf 1026930672914726923) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 8486421102795223040044) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843413) (lf 1103463281961631756) (lf 1843413) (lf 1843413)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301))) (node (node (lf 10805747853) (lf 125351439925255) (lf 10805747853) (lf 10805747853)) (node (lf 17114325175) (lf 1026943867054456884) (lf 17114325175) (lf 17114325175)) (node (lf 15101321437) (lf 134702523793446) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 7453367393773962166294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 774702707851493400) (lf 891806191687614506) (lf 11074117765)) (node (lf 94569074278532) (lf 8486511163792654336024) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 9371981922920320254016) (lf 1646665) (lf 1646665)) (node (lf 827469) (lf 6051252706886319079432) (lf 827469) (lf 827469))) (node (node (lf 1433739) (lf 116557292929076) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 1026937269984591912) (lf 4228259887) (lf 4228259887)) (node (lf 1695945) (lf 9371972926716181774420) (lf 1695945) (lf 1695945)) (node (lf 2105589) (lf 909801898499457032) (lf 2105589) (lf 2105589))) (node (node (lf 100615985488019) (lf 1026932871938015243) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 9150611975841031946284) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1103469879568367636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 6125057704176870785044) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 139646433312779) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 8043681236124437119030) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024035) (lf 1103503966308384816) (lf 6913024035) (lf 6913024035)) (node (lf 3244363) (lf 6125057710773940551712) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666230281) (lf 1026904286984699928) (lf 891817192172601406) (lf 22541666230281)) (node (lf 127005875298467) (lf 94565113888808) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646729) (lf 8265123239698251857992) (lf 1646729) (lf 1646729)) (node (lf 1958065) (lf 7231862342004387381256) (lf 1958065) (lf 1958065))) (node (node (lf 9731940489) (lf 864791193341919286) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 1148553160883421374) (lf 666609717644263436) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10805780631) (lf 1035944469373550603) (lf 10805780631) (lf 10805780631)) (node (lf 1116998273120780440) (lf 954868679756480564) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305051) (lf 1103490770423824406) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 8191210134026410508308) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293663) (lf 8043555118842196099096) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 1103512763743715396) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 882793494874718240) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 747687705076613156) (lf 155653)) (node (lf 10625756950164884619280) (lf 864774695634239512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 134703731245130) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 79791760605864921497911300) (lf 83572212711448) (lf 891820490707484740) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 109955995041832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 1008916274808094792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 6272640657369000624136) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 981884783385329718) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 136347495776296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1117015860944126048) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 7453178237092054122508) (lf 2105593) (lf 2105593))) (node (node (lf 10805780629) (lf 1117009265149542484) (lf 10805780629) (lf 10805780629)) (node (lf 12819259547) (lf 105560230330420) (lf 12819259547) (lf 12819259547)) (node (lf 15101305037) (lf 1103478676064174106) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 8781541973183208931348) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3359091) (lf 7305703377987562766374) (lf 1138823)) (node (lf 2617548835) (lf 8412580072309605793816) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8043699256020504772672) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 125351036780555) (lf 8781541996272953114686) (lf 1400971)) (node (lf 58826892337187) (lf 918839882200645672) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495237412451287052) (lf 9150539935839179931724) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 105562445267008) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 819749697295401004) (lf 3691405331) (lf 3691405331)) (node (lf 2023647) (lf 1103473177297993736) (lf 2023647) (lf 2023647)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 1117004865827602484) (lf 12953575607) (lf 12953575607)) (node (lf 17114587355) (lf 1103473179177041956) (lf 17114587355) (lf 17114587355)) (node (lf 3506485) (lf 7305676347593705472022) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 909818391173873702) (lf 1409392645)) (node (lf 1351717) (lf 8043735262827291246616) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 981890278997311552) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500509225) (lf 828744803935240200) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1144024264971190312) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 8412697198885266473044) (lf 1695947) (lf 1695947)) (node (lf 2023655) (lf 8781505937789120135176) (lf 2023655) (lf 2023655))) (node (node (lf 30238247673875) (lf 1117002667811340360) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503480342) (lf 8265096202707324796972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2040033) (lf 1103475376589717516) (lf 2040033) (lf 2040033)) (node (lf 3293455) (lf 6493929535256949604372) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735316) (lf 1117018061242564708) (lf 120957017735316) (lf 120957017735316)) (node (lf 9371810785588483047582) (lf 1117018059967332404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101304993) (lf 1103512761730449446) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 8781541974282720559126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 900803497418096664) (lf 909828291610361904) (lf 1105927)) (node (lf 125355869642884) (lf 9371972893730832941080) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477237857281687620) (lf 8412634141893413404744) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13503516619794991923246) (lf 7010483398720960593928) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 125353654517812) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 1026940568519524392) (lf 4228243495) (lf 4228243495)) (node (lf 1679505) (lf 8412724223781565628506) (lf 1679505) (lf 1679505)) (node (lf 69826438225983) (lf 5903624713299868942348) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768341) (lf 1117004866834595916) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 864791188308672564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 134702523645972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 7010510426915794632724) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 83566373699608) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 7822338321638029361206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 134703731900490) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 6494001599448057430048) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 792723701350400036) (lf 155659)) (node (lf 106113677910169) (lf 1008889885857579032) (lf 106113677910169) (lf 106113677910169)) (node (lf 42336097181763) (lf 9150611981338590085174) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616103) (lf 5534653800828964536328) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 684626317392527492) (lf 94567328481320) (lf 909835988728627270) (lf 684626317392527492)) (node (lf 57727112241189) (lf 123151745187880) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 9150611991234194735176) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 1450129) (lf 1116992772206690358) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 864785690750517292) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647124) (lf 1117018059967381604) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105537) (lf 720652913172807692) (lf 2105537) (lf 2105537))) (node (node (lf 10805780617) (lf 1026940570868416602) (lf 10805780617) (lf 10805780617)) (node (lf 12752142490) (lf 954873077803057204) (lf 12752142490) (lf 12752142490)) (node (lf 1810637) (lf 1103472079396962336) (lf 1810637) (lf 1810637)) (node (lf 3195179) (lf 6493974572352735019030) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3252619) (lf 891813892429758502) (lf 1204363)) (node (lf 3422871587) (lf 8043681219631762702360) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 918839884214009920) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 828743704423596040) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887797105876965343236) (lf 9329000488) (lf 891820485338775620) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 1026926274868150312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 792708308187611144) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 954873081225707592) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 9150449846254446313516) (lf 1466531) (lf 1466531)) (node (lf 2023575) (lf 1103486371437723656) (lf 2023575) (lf 2023575)) (node (lf 3211529) (lf 999900281742016524) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 123154631311456) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372719) (lf 1035944469373550644) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 1103490771363348516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 792716004769005590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 7305703380186586021930) (lf 4630683653)) (node (lf 55528357437477) (lf 954846691000483864) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736542807803314182) (lf 1008911876761583680) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7181459531) (lf 8191029983444245594120) (lf 7181459531) (lf 7181459531))) (node (node (lf 81605370723245044590002182) (lf 1144008872681259052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 1026932871938015272) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 882780300735184904) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856673923078) (lf 954875276826345483) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015777091751) (lf 8265123224305089069100) (lf 105015777091751) (lf 105015777091751)) (node (lf 2039961) (lf 1103489670241091596) (lf 2039961) (lf 2039961)) (node (lf 3277077) (lf 828747003763834900) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 126453166194790) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 136347495776308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 1103490771766001706) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 999881587628425238) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 918817891967762443) (lf 7305793455477668479024) (lf 581639)) (node (lf 30239724216359) (lf 1143997876692402200) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 8043735289215570313288) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 8191075019440519381000) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 9060565044) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1144034160575987752) (lf 11879702695) (lf 11879702695)) (node (lf 1008919579920498832) (lf 1026940568922259546) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1720444884026638398) (lf 6493920523659648335884) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261021641035644936) (lf 981901276059746388) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1103469879702585366) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 792714905257377812) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 981868287690604568) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1103490773108179006) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 792721502327144480) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 7453376408669798318116) (lf 548883)) (node (lf 12953329817) (lf 1116976278525083672) (lf 12953329817) (lf 12953329817)) (node (lf 55530505183301) (lf 1144014369366818870) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 6272523563778688778248) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 900803498022609030) (lf 100059182333963) (lf 999910180299456586) (lf 900803498022609030)) (node (lf 26940786647049) (lf 136347495333928) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 9371981927318366765128) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023651) (lf 747672311913824264) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1008900880973856812) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 9372063008604333998182) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 828753600296828940) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 119853881704459) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 109958276907060) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 134702523744288) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 7231862349700968775702) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1071957877524906022) (lf 1597587)) (node (lf 12013838499) (lf 9371846792941266337816) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8265096213702441074752) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 7453151213295266594824) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758505101) (lf 139646432772107) (lf 8191264204709729747014) (lf 13758505101)) (node (lf 783720904639398026) (lf 918844280247222312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 1026932872340865100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 909828288926007304) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 981894679258415176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1387137825643986964) (lf 8043699245025388494892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716423) (lf 1103503963624030216) (lf 16577716423) (lf 16577716423)) (node (lf 3326217) (lf 882782499758440460) (lf 3326217) (lf 3326217))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 140200686117023) (lf 1035947767908483124) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 1103512761596231716) (lf 193520556818464) (lf 193520556818464)) (node (lf 3350935) (lf 101165136936982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 126452897726475) (lf 101166479114282) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8486484142194890063896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 9150611986836148224064) (lf 15503777987) (lf 15503777987)) (node (lf 876645) (lf 828747002958528520) (lf 876645) (lf 876645))) (node (node (lf 1433745) (lf 109960491499572) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1144026463994478632) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 8486529211176512684116) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 891787499989942280) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615985504407) (lf 1008918475777507404) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 1008900881645305900) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711753881) (lf 134699570495500) (lf 16711753881) (lf 16711753881)) (node (lf 3277079) (lf 7305631310497920057364) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1144040757645852683) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 8412580088802280210486) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806307) (lf 1103486374122078256) (lf 6778806307) (lf 6778806307)) (node (lf 3490121) (lf 999900282681540634) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 981868287690473483) (lf 891809490222497840) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 981879282806915112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646789) (lf 954873079279550536) (lf 1646789) (lf 1646789)) (node (lf 1144045712428351662) (lf 6272631650169745866760) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731785) (lf 136348770959412) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1117015860944044072) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 1117012562409242714) (lf 1745107) (lf 1745107)) (node (lf 1153061708850118846) (lf 7305577262904345001996) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10268893333) (lf 1026937272333533268) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184537) (lf 1144014369366392884) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253801626) (lf 134702523662358) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 1143997876691861528) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 9371900852629469298742) (lf 5033746499) (lf 5033746499)) (node (lf 7047258181) (lf 1103492972534120516) (lf 7047258181) (lf 7047258181)) (node (lf 3391835) (lf 1071957877122252832) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 828755801064947750) (lf 1138821)) (node (lf 15101075617) (lf 8412535036313332006936) (lf 15101075617) (lf 15101075617)) (node (lf 97926090784102505085681668) (lf 900825485704495168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 112159514787880) (lf 7305793463174249873470) (lf 352267)) (node (lf 10920940892388331929636) (lf 1026920777309929512) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5167996997) (lf 8043735291414593568844) (lf 5167996997) (lf 5167996997)) (node (lf 1859763) (lf 7231889363602151653384) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1026926274868150283) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1144008871808237612) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1103464381204840456) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 1117012563684425818) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672815) (lf 981896874993221684) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321435) (lf 1103492970118201376) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3187075) (lf 882796793409601574) (lf 872488965)) (node (lf 15235080355) (lf 8412634115505134338072) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 9150539929242110165056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273269289) (lf 5903633718300100444168) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13758734477) (lf 1026915282369413164) (lf 8781650087062056714310) (lf 13758734477)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 9371981929517390020684) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7231979435594699227144) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 1026930675532202056) (lf 14295441557) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 918828889097732140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1745097) (lf 1103464381473275916) (lf 1745097) (lf 1745097)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 125353386131556) (lf 14832378005) (lf 14832378005)) (node (lf 17114325167) (lf 1035951066443415604) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 1103489671985922086) (lf 1843423) (lf 1843423)) (node (lf 3506497) (lf 882787997316579350) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 83571943833624) (lf 8781541985277836836906) (lf 13221601413)) (node (lf 125355869642914) (lf 1008889886529028120) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 1116998268758081600) (lf 57729259987013) (lf 57729259987013)) (node (lf 827437) (lf 6125039683181291503624) (lf 827437) (lf 827437))) (node (node (lf 1695883) (lf 119855827861556) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1035944469373550632) (lf 7449485359) (lf 7449485359)) (node (lf 1843407) (lf 1035944469642133588) (lf 1843407) (lf 1843407)) (node (lf 2105565) (lf 999873891047030792) (lf 2105565) (lf 2105565))) (node (node (lf 12282159251) (lf 1026932874555457612) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 9371972904725949218860) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1103472078591655956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 7010501419716539875348) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 1144050653854679160) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 8412616117599299239990) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 134701986414640) (lf 7181459523) (lf 7181459523)) (node (lf 3260747) (lf 6493992592248802672672) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852274697) (lf 1035911486239457304) (lf 909831590682116158) (lf 40133852274697)) (node (lf 127005875364007) (lf 1116987273641295912) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8412697192288196706376) (lf 1663051) (lf 1663051)) (node (lf 2105521) (lf 7305649318299359805448) (lf 2105521) (lf 2105521))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1144039658134208552) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 1026943867457142880) (lf 1794259) (lf 1794259)) (node (lf 17249067257) (lf 8781316788803793485836) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715094462601) (lf 116555346771979) (lf 101715094462601) (lf 101715094462601)) (node (lf 136351858475160) (lf 981890277923356724) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853205) (lf 1103503964563554326) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 53328528744465) (lf 8412490000317058220056) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 1103492972668338246) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277151) (lf 891800694129475616) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 8781397866791225835556) (lf 286725)) (node (lf 87046201075363972919787536) (lf 918817891967991832) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 134155788124324) (lf 134705073422430) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 79791760605869319544422404) (lf 1116976279532273688) (lf 999906881764573252) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 112155286732840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 1035927978913873974) (lf 1187977) (lf 1187977)) (node (lf 11215841098488869093392) (lf 139646433312808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1144037459111002208) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 6493974566855176880140) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094446217) (lf 1144030862645379156) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819194011) (lf 1116998268757737524) (lf 12819194011) (lf 12819194011)) (node (lf 1843421) (lf 134702523695130) (lf 1843421) (lf 1843421)) (node (lf 3408169) (lf 909808495569223700) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1204359) (lf 3391859) (lf 792724800862027814) (lf 1204359)) (node (lf 2885984291) (lf 864774698452910104) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8265060184905422045248) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 6051198663690790535176) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 125353654517800) (lf 1071961172301643838) (lf 1663115)) (node (lf 10994466657705893576714) (lf 954868679756480552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980293) (lf 8265123241897275113548) (lf 13758980293) (lf 13758980293)) (node (lf 2007253) (lf 7010555456314998652936) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 1499315) (lf 7527136367765052981292) (lf 1499315) (lf 1499315)) (node (lf 1826967) (lf 1103475376321282056) (lf 1826967) (lf 1826967)) (node (lf 3449251) (lf 792710507210866700) (lf 3449251) (lf 3449251))) (node (node (lf 1794203) (lf 1035951066443415563) (lf 1794203) (lf 1794203)) (node (lf 12953575599) (lf 1144026463994478644) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 1103475378200330276) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 7453250300183650320406) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 999890383721447462) (lf 2483134469)) (node (lf 29139809902627) (lf 8265096191712208519192) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 7231799291609604079624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385055) (lf 94567328989228) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695943) (lf 981901274113589332) (lf 1695943) (lf 1695943)) (node (lf 16577781943) (lf 7305793433487435923464) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 1117002668079775816) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091763) (lf 8412670155297269645356) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843353) (lf 1103478675124649996) (lf 1843353) (lf 1843353)) (node (lf 3326223) (lf 828744804740546580) (lf 3326223) (lf 3326223))) (node (node (lf 120957017735308) (lf 1144039658134208523) (lf 120957017735308) (lf 120957017735308)) (node (lf 1581121) (lf 1144039658134208564) (lf 1581121) (lf 1581121)) (node (lf 2105569) (lf 1103478677137915946) (lf 2105569) (lf 2105569)) (node (lf 3211591) (lf 8191264178321450680342) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 900803493189845003) (lf 999900284157935664) (lf 73735)) (node (lf 1368103) (lf 1035911484293300248) (lf 1368103) (lf 1368103)) (node (lf 1477237857281687560) (lf 8486421118188385828936) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13503584176538449985582) (lf 7231844327605877866504) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695903) (lf 126452897726516) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1035947767908483112) (lf 7449468967) (lf 7449468967)) (node (lf 1843401) (lf 1008926170412744794) (lf 1843401) (lf 1843401)) (node (lf 1720444884563640414) (lf 6051198665889813790732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 13745439023113) (lf 1117004865827602443) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 918834384642424884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350227) (lf 1103489670777962516) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244315) (lf 7305658332095684329492) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 900803493189976088) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 8412634131997808754742) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007363) (lf 134705074077790) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 828753601639006240) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 891813892295540772) (lf 286731)) (node (lf 123705863954585) (lf 1026904284635496472) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412128323) (lf 9371972910223507357750) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731273252903) (lf 5903588682303826657288) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379382255801213173892) (lf 9060122664) (lf 999907981276201030) (lf 7379382255801213173892)) (node (lf 26940786663433) (lf 125351036878888) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 9371972920119112007752) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 7305658325498614562824) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1116992771199516683) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 900814488306352172) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1144039658134257764) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 6125057699778824273932) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416458905) (lf 1026940568519524363) (lf 12416458905) (lf 12416458905)) (node (lf 12752076954) (lf 981894675969933364) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 1103473178908606496) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 828750302432985110) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3375481) (lf 909828290939273254) (lf 1335435)) (node (lf 6644129827) (lf 8265042148516679974936) (lf 6644129827) (lf 6644129827)) (node (lf 125908377247941) (lf 9150503900445091135552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 7010429355525432049672) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 136348502523944) (lf 8781541999571487998020) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 1035933474257109032) (lf 11745468587) (lf 11745468587)) (node (lf 14832738501) (lf 8412724216084984234060) (lf 14832738501) (lf 14832738501)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 954873081494143048) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 8412616112101741101100) (lf 1466515) (lf 1466515)) (node (lf 14967005383) (lf 1103489669972656136) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 101164465848332) (lf 3227913) (lf 3227913))) (node (node (lf 10805797013) (lf 1117015861950873696) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372703) (lf 116555346772020) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1103492970386636836) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 882806692101259286) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 83571943604235) (lf 855785095679164458) (lf 4630814725)) (node (lf 55528894308389) (lf 9371900836136794882072) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 9150593972437638709312) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 675614717875765256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 100064618266676) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 1035940071326973992) (lf 96768634470540) (lf 96768634470540)) (node (lf 14966972619) (lf 1008922871877861460) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 8781532959386884407304) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856606773254) (lf 981896878013235276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 8412697176895033917484) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101239449) (lf 1103490769752735756) (lf 15101239449) (lf 15101239449)) (node (lf 3162391) (lf 6493974571253223391252) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1117019160485757030) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 139646433312820) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 134701583761450) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 1071939182069088278) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 954846692946640920) (lf 7453367408067613327408) (lf 1122439)) (node (lf 56628540153895) (lf 819749693805658152) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646791) (lf 8265096218100487585864) (lf 1646791) (lf 1646791)) (node (lf 16040911023) (lf 720650714149552136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 9329000500) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1026943867054456872) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 9150612001129799385178) (lf 1728595) (lf 1728595)) (node (lf 141304358887615) (lf 828743704692031500) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261025489527668744) (lf 981901273039798283) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288719513) (lf 1026920777309929524) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 1103472078725873686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 855785094202769428) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1026904284635398168) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 7047258211) (lf 1103503967247908926) (lf 7047258211) (lf 7047258211)) (node (lf 3490133) (lf 909828290536620064) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 891802893152731172) (lf 548899)) (node (lf 15100813465) (lf 1143997876691959832) (lf 15100813465) (lf 15100813465)) (node (lf 55531042054213) (lf 9372062982216054931510) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 6493884492663606050824) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 105562176487464) (lf 111063023288394) (lf 1138699)) (node (lf 57727649128485) (lf 139646432870440) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 1117002666804592712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 5570224147) (lf 954868679756480523) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 1026915279751774252) (lf 11879686289) (lf 11879686289)) (node (lf 14832803989) (lf 1144050653250650218) (lf 14832803989) (lf 14832803989)) (node (lf 3219847) (lf 7305658327697637818380) (lf 3219847) (lf 3219847))) (node (node (lf 1270031589404983306) (lf 119856096428122) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211759) (lf 1117002666804314164) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701855) (lf 1103486373048336416) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 7305649325995941199894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7305766428382346068006) (lf 1597603)) (node (lf 15235063971) (lf 7822338305145354944536) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8412670166292385923136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498665) (lf 8191020976244990836744) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552868493) (lf 94561490010119) (lf 909835983359918150) (lf 112711552868493)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 999900281473581064) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876947) (lf 1008916276754251848) (lf 10268876947) (lf 10268876947)) (node (lf 169328347742228) (lf 8265060173910305767468) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966907031) (lf 134699302060040) (lf 14966907031) (lf 14966907031)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 14832328853) (lf 1035953265466703883) (lf 14832328853) (lf 14832328853)) (node (lf 12819292335) (lf 119853881704500) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818464) (lf 1103475378334548006) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 855766399552307222) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 83571943735320) (lf 7305793452179133595690) (lf 13221568645)) (node (lf 125905692565667) (lf 981868288764755992) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 9371972915721065496640) (lf 15503843527) (lf 15503843527)) (node (lf 876621) (lf 7305604282303086018568) (lf 876621) (lf 876621))) (node (node (lf 1695889) (lf 112155286732811) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 981901273039798312) (lf 3288719403) (lf 3288719403)) (node (lf 15101190349) (lf 1026937270387376212) (lf 15101190349) (lf 15101190349)) (node (lf 17249018041) (lf 8781541966586139164680) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671562903) (lf 1026932871938015239) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669463) (lf 8486529189186280128556) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867118911640) (lf 1103512759985618956) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293463) (lf 8191075026037589147668) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 136347495776267) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 864791191127326774) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 1103489672657010736) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 101165405372442) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 8781541988576371720240) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1008900880973791272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 9150539933640156676168) (lf 13490495625) (lf 13490495625)) (node (lf 2105583) (lf 6493992579054663139336) (lf 2105583) (lf 2105583))) (node (node (lf 3288473609) (lf 139647037456436) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1035953265466703912) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1144034160576118874) (lf 14698586323) (lf 14698586323)) (node (lf 1153061708849987774) (lf 7453151215494289850380) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 88520954929289) (lf 1026937269984591883) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532897432) (lf 900825483422728244) (lf 105565532897432) (lf 105565532897432)) (node (lf 990912328639266970) (lf 1103486372377247766) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 101165002719252) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 774702702281457688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 7047258149) (lf 1103503967650562116) (lf 7047258149) (lf 7047258149)) (node (lf 3440987) (lf 855771897110446112) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 7305676356389798494246) (lf 1204357)) (node (lf 106113677861009) (lf 819738702179123224) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681079912863791333380) (lf 9150485886046581620800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 116557292929064) (lf 882809987549134910) (lf 614411)) (node (lf 10920940888539839889416) (lf 100062672109608) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1035933476472012864) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 1728711) (lf 1103466580228128776) (lf 1728711) (lf 1728711)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 1144034161180262490) (lf 1302683) (lf 1302683)) (node (lf 11732696719620923834398) (lf 1008918473160097844) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025195727) (lf 1103503965234642976) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8191246172719034187814) (lf 1409359877)) (node (lf 12013887651) (lf 8486421091800106762264) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 6124994647185017716744) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 1035922479140667403) (lf 1071965570348154950) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1035937872303685672) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1117004865827848268) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 7305766411889671651336) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 1035937874518523976) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 9150503889449974857772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040021) (lf 1103466580496564236) (lf 2040021) (lf 2040021)) (node (lf 3211535) (lf 909804097522712588) (lf 3211535) (lf 3211535))) (node (node (lf 14832377997) (lf 125351439925259) (lf 14832377997) (lf 14832377997)) (node (lf 17114325151) (lf 123152416636980) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 1103490771497566246) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 7453376400973216923670) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 83572212269080) (lf 909820590197129258) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8486529178191163850776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1144019866924957760) (lf 40136939708425) (lf 40136939708425)) (node (lf 630829) (lf 6272613635771236352008) (lf 630829) (lf 630829))) (node (node (lf 1302663) (lf 119852807651339) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 116555346772008) (lf 3154468903) (lf 3154468903)) (node (lf 1679561) (lf 1117009263874359380) (lf 1679561) (lf 1679561)) (node (lf 2007261) (lf 1071931485487693832) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1035940071326973963) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1035922479409578028) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 1103473178103300116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 738671709728833556) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 1144050653250650123) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 8486403093894271664182) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459491) (lf 134702926594110) (lf 7181459491) (lf 7181459491)) (node (lf 3293515) (lf 7231862355198526914592) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40134926082057) (lf 1035911484024225803) (lf 999903583229689918) (lf 40134926082057)) (node (lf 819750800901554310) (lf 1144008871808172072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 981894677043822664) (lf 50033081294923) (lf 50033081294923)) (node (lf 17181819056) (lf 8191093033839028895752) (lf 17181819056) (lf 17181819056))) (node (node (lf 11879456909) (lf 900819990360948790) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 126450951569448) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9150612004428334268512) (lf 1728707) (lf 1728707)) (node (lf 2105599) (lf 828744804203675660) (lf 2105599) (lf 2105599))) (node (node (lf 10268893321) (lf 116557561544788) (lf 10268893321) (lf 10268893321)) (node (lf 1116998273120780440) (lf 1008911876090232884) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853197) (lf 134700241584150) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 882786897804951572) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293657) (lf 8486276976612030644248) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1103503967784779846) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 828759099465662500) (lf 548869)) (node (lf 10805829785) (lf 954846689523826712) (lf 10805829785) (lf 10805829785)) (node (lf 8338874188302428700867) (lf 9150593966940080570422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 134706147213416) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869320014209030) (lf 1116976278524854283) (lf 107764488405060) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 116553870114856) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8486529204579442917448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1035927979182309430) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 1144050653250650152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 7305631306099873546252) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876937) (lf 1008926169741606919) (lf 10268876937) (lf 10268876937)) (node (lf 12013887643) (lf 1144019866924613684) (lf 12013887643) (lf 12013887643)) (node (lf 14832804045) (lf 1103489671180615706) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 999880488116797460) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335431) (lf 3424627) (lf 855785095410728998) (lf 1335431)) (node (lf 6644080675) (lf 7527172385566955733016) (lf 6644080675) (lf 6644080675)) (node (lf 125907840344261) (lf 8412634137495366893632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 6124985639985762959368) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 126452897726504) (lf 7453376426261984362564) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 981890277923356712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738507) (lf 8412697194487219961932) (lf 14832738507) (lf 14832738507)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1144019867529101376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 2023623) (lf 1103478674856214536) (lf 2023623) (lf 2023623)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 10671579283) (lf 123154362876000) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 1008922871206674484) (lf 12953575583) (lf 12953575583)) (node (lf 17114587343) (lf 134702523777060) (lf 17114587343) (lf 17114587343)) (node (lf 3359031) (lf 7305703369191469744150) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 8781650069469870669862) (lf 4630618117)) (node (lf 29140078338083) (lf 8412670144302153367576) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 9371927879724791709760) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13282196222757233557544) (lf 7305586267904576503816) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 647199) (lf 1116987273641295883) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 981896874993221672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 9150566961834990714964) (lf 1827023) (lf 1827023)) (node (lf 2023607) (lf 7453367386077380771848) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 1144024265575612488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 954857686116761644) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040009) (lf 134702523580428) (lf 2040009) (lf 2040009)) (node (lf 3195157) (lf 7231799298206673846292) (lf 3195157) (lf 3195157))) (node (node (lf 120956615032972) (lf 126452897759334) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738356162593) (lf 126450951569460) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843361) (lf 134702523826218) (lf 1843361) (lf 1843361)) (node (lf 3227975) (lf 909809595080851478) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 900803497686532120) (lf 101166881767472) (lf 188423)) (node (lf 25841275035683) (lf 9371981900930087698456) (lf 25841275035683) (lf 25841275035683)) (node (lf 1477237857281671176) (lf 918844282260521032) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13503584176538181550126) (lf 7305631303900850290696) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 126450682724363) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 119853881704488) (lf 7449600047) (lf 7449600047)) (node (lf 1646737) (lf 9371954915616207143002) (lf 1646737) (lf 1646737)) (node (lf 1720444884563640382) (lf 6124985642184786214924) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619768329) (lf 1117004867103031372) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 954863182198259764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350219) (lf 1103490770289606676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277083) (lf 8191102047635353419796) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 918817891967893528) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231053472) (lf 918834386655871030) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 16443179112) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 7305658338692754096160) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 101166076461092) (lf 548875)) (node (lf 123708011454623) (lf 1035911484024455192) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 1035927976967716918) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 6051162634893771505672) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 900799099506311300) (lf 9328558120) (lf 108864000032838) (lf 900799099506311300)) (node (lf 57727649128487) (lf 126450682724392) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 1035937872572366920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 7453232278088559411208) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1116992772475125814) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 918828887084269612) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 9372063007504822370404) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371))) (node (node (lf 12416393353) (lf 1026940571136852058) (lf 12416393353) (lf 12416393353)) (node (lf 11946770586) (lf 1026930672914726964) (lf 11946770586) (lf 11946770586)) (node (lf 53332690034767) (lf 1103475377931894816) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 7305631311597431685142) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3408249) (lf 999900283486847014) (lf 1597579)) (node (lf 11208532131) (lf 8412616101106624823320) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9371864829330008408128) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 7231790284410349322248) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797121270128132100) (lf 136347495235595) (lf 999906876395864132) (lf 9887797121270128132100)) (node (lf 11611234467) (lf 105560230330408) (lf 11611234467) (lf 11611234467)) (node (lf 13758931085) (lf 1008918473831350348) (lf 13758931085) (lf 13758931085)) (node (lf 8523800679) (lf 882806691161735176) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 981894678989979720) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856932) (lf 900814490588217388) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967005335) (lf 1103490769484300296) (lf 14967005335) (lf 14967005335)) (node (lf 3260681) (lf 7453340366678639755276) (lf 3260681) (lf 3260681))) (node (node (lf 10805797005) (lf 1117015860944044043) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117047) (lf 1144030862041055284) (lf 140200686117047) (lf 140200686117047)) (node (lf 23623114846) (lf 1103503965503078436) (lf 23623114846) (lf 23623114846)) (node (lf 3277119) (lf 891813891356016662) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 112159246352395) (lf 891813892698193962) (lf 9463472261)) (node (lf 55528894341157) (lf 8265123213309972791320) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 8486529200181396406336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 6125012661583527231496) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 109960223064116) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 112157300195368) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7453376393276635529224) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615582834835) (lf 981896874993221643) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 981879283881033772) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852233) (lf 1103492968776024076) (lf 16711852233) (lf 16711852233)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 1117019159478976523) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 7822284278442500816950) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1103512761998884906) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 828753601236353050) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 981868287690473479) (lf 882802290967740464) (lf 1237127)) (node (lf 30239724199971) (lf 864785690750451752) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512009) (lf 8412670170690432434248) (lf 13490512009) (lf 13490512009)) (node (lf 17114718415) (lf 8781370829800298774536) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 136348502523956) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1035951066443415592) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9371972930014716657754) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84122774184073) (lf 1008922873824018516) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 1035927976698888244) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 1103473178237517846) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 891813891221798932) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 1035911484024356888) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 954863183674900534) (lf 5033730115) (lf 5033730115)) (node (lf 6778806341) (lf 134702925938750) (lf 6778806341) (lf 6778806341)) (node (lf 3539285) (lf 999900283084193824) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 8781541981979301953572) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 7527091320773662916632) (lf 12953329809) (lf 12953329809)) (node (lf 55531042086981) (lf 8043681241621995257920) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 109960223064104) (lf 122058139566174) (lf 106507)) (node (lf 57727112224777) (lf 900819985864507432) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 1144024264971468872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 6494019600652427411464) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 981890277923356683) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 94565113954348) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 1103458883646619656) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1117012563415990362) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 1144024264971190324) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 1103489671583268896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 855775195645329446) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8043699234030272217112) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 8486457142587358347328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 666607518621007880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988677) (lf 94561490010123) (lf 8781560015069509140550) (lf 11610988677)) (node (lf 26941055131685) (lf 981894675969933352) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9371972922318135263308) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 101164197412872) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 1026930675263766600) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 1108007568218308758) (lf 1103512759717183496) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195149) (lf 891789699013197836) (lf 3195149) (lf 3195149))) (node (node (lf 14832328845) (lf 1035953267949748324) (lf 14832328845) (lf 14832328845)) (node (lf 12819292319) (lf 1144034160575987764) (lf 12819292319) (lf 12819292319)) (node (lf 23623114784) (lf 1103478676869480486) (lf 23623114784) (lf 23623114784)) (node (lf 3408193) (lf 7305793441184017317910) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 83572212170776) (lf 7453376411968333201450) (lf 10000375941)) (node (lf 125905692565637) (lf 8412724187497681911832) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 1035933474525855808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876589) (lf 7453178234893030866952) (lf 876589) (lf 876589))) (node (node (lf 1302667) (lf 112159514787892) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 1008922871206674472) (lf 3288719399) (lf 3288719399)) (node (lf 1695949) (lf 9150611997831264501844) (lf 1695949) (lf 1695949)) (node (lf 1153058410315284664) (lf 8191264170624869285896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282175639) (lf 1026932874287022156) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 1026915280154820652) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 720657311219318804) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 136348770959466) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 7527172402059630149686) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 1103490772168654896) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 7453376403172240179226) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666164741) (lf 1008889885857349643) (lf 882809992917844030) (lf 22541666164741)) (node (lf 88859811120685952352403462) (lf 1026915279751708712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 9371900862525073948744) (lf 13490495625) (lf 13490495625)) (node (lf 17248936113) (lf 828752500516749320) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 125351439925288) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708313116862) (lf 8191020978444014092300) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 101715631349911) (lf 1035944471588290644) (lf 101715631349911) (lf 101715631349911)) (node (lf 136352328261814) (lf 918839882200645684) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 1103489670912180246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309861) (lf 1071957876316946452) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 7527046284777389129752) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 134703328591940) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 7305793446681575456800) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 828759099599880230) (lf 1335429)) (node (lf 8265006124671624741008) (lf 7527136356769936703512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907571876035) (lf 9371846814931498893376) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941351) (lf 8190984947447971807240) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 123154362794024) (lf 7453376422963449479230) (lf 1155211)) (node (lf 10920940892388331929608) (lf 1116992771199516712) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5167996941) (lf 8412670172889455689804) (lf 5167996941) (lf 5167996941)) (node (lf 1108019663920054450) (lf 7453250292487068925960) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 1035933476740448320) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 8043600165833586163756) (lf 3557187603) (lf 3557187603)) (node (lf 1728663) (lf 1103469878763061256) (lf 1728663) (lf 1728663)) (node (lf 3293443) (lf 7231916387398939181068) (lf 3293443) (lf 3293443))) (node (node (lf 14698143899) (lf 1026943869403299936) (lf 14698143899) (lf 14698143899)) (node (lf 96114251527134608588390430) (lf 1026932871938015284) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114603743) (lf 134700912672800) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 891803992664358950) (lf 2483101701)) (node (lf 15235113123) (lf 918817893981454360) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 8412697187890150195264) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738601) (lf 6272568599774962565128) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253969) (lf 1035922481624170540) (lf 1071978764487688286) (lf 253969)) (node (lf 3288703013) (lf 109958276907048) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1144026463994724428) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 8191210127429340741640) (lf 2089207) (lf 2089207))) (node (node (lf 954846693886673028) (lf 1035937874786959432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 9371864818334892130348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1745049) (lf 1103469879031496716) (lf 1745049) (lf 1745049)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 125353654567012) (lf 14832279693) (lf 14832279693)) (node (lf 140200551833775) (lf 1035953265466703924) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321377) (lf 1103492970520854566) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 819738704125280280) (lf 855785096081817648) (lf 13221666949)) (node (lf 125355399856260) (lf 1026904285038542872) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 6493974564656153624584) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 123154362794036) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 1843405) (lf 1144030862041235540) (lf 1843405) (lf 1843405)) (node (lf 17181868252) (lf 5534689831825006821388) (lf 17181868252) (lf 17181868252))) (node (node (lf 6715326495144419672198) (lf 112157300195339) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 1116987273641803820) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1103475377126588436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522841) (lf 6494001592850987663380) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 1144050654123114616) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 900819988146356278) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 7305649331493499338784) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79790579942186610048679940) (lf 83571944275992) (lf 104465953521726) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 100059182432296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 9150566955237920948296) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 738665112659066888) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 918834388870463542) (lf 1187981) (lf 1187981)) (node (lf 35737416622121) (lf 1117019159478976552) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 17249067233) (lf 7305586270103599759372) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416393367) (lf 1117009264881107028) (lf 12416393367) (lf 12416393367)) (node (lf 136352328261784) (lf 1026926274868150324) (lf 136352328261784) (lf 136352328261784)) (node (lf 1810651) (lf 1103473178505953306) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 8191246162823429537812) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 774702705905336344) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 9371927874227233570870) (lf 14161600707) (lf 14161600707)) (node (lf 134155788370116) (lf 134703462809670) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p35573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec2cb50dd80aa4372912c2f50ce5488e0368053011d48863a080caa43f04440ca520182161314074517d82161d4626380e882df45f4056408b82de022a3a5c81b0e951cfe03280cb00ca1cfc41587512402051a90ec3c70401486e3718b00a43303fc0e452178f861ca28c1d1830195458616e9160a42b042c90852138f8a1f5e41e87d6a423028c17480e889270294249473b80ca032c39d883b0e52020c0028262a2df0c54074474da2de1d323e3c0cb0e761cfc41d882b0e521f1c0408007088d125e0528496a41f01c417580e8a2d30ce48b4520d807602b23a1c0cb0e861ff440e8666a3ff03d425b91fea41702c4168520981ea12f430691fea40f032c39f872d01051d163a280caa40b1b8c1d0414980ca059c0a452038c9a121a900c33704f947fe14c845f0e33019438c51fd8e76032a131c26304e5209641f88250d1147ee0328289007e01fa8fcc72d0f2d47de0b380f3051a0b5c8b451f580ca01042308080a3e70f1c18451f18dc6199a8f7c0bb059d45a6032918f0ffa1e041388011000a45a28c7c0650e621d548c75183a30609d28f6c06502ce052a8f5c6e3073d1ebe40d87aea3d3461c3b24197802e032c0cb87128f1f1ff43c751e784b6097c8f2c23105991f363d987cca2fb45f406551e380b20b1c8f0c23104b11cf639e80ca8e2b032c38a8194a3bf03f418c51ada35a08028eec3130599474e0b391d2830306041bf51db80ca03b4054808123b31cb439c51d78226051a8acc07122b10a9604d82a4a3ab0c041e751d380ca03cc0e78201028e47468c38770a39f0c4c12c51cd81fa0b2418c51cb90621ee28e4c059038d471e3fe871ea38b0bac13e478790421e1a8e1c1790a6d470602781c8a37f114429b514f89de453a8acc2eb22b146f688985b08d9b1aa436651bb908a1fce41f87f2a373197c33e4831906620c28dbc743019546d629e837e8fcf20fc3f34841908621048a451b3899203a28d8c06f03de0d340af478b854e032c0cb878a8f1320ec3c451af8452184413b477d90561df28d6c7710e5b20ac39651a180d20a348d051ab80ce05228d4c167040145fe033917ea34f07948d2c1090b8e087a8d1c32f228f451c36647958f161e5418251a1807a01fa39bc83d0e6d457e8af8304a33f1dec8cec83d0f15460e8c1877ca337086c1f4519380d2464a8bec73b10761cd23bcc0f1057a0c12391c04f00a2071a390c7cd01961c8c3a247118ef21e0438887210e521f2c8be51998e7e032a38cc0cb0e761cfc38887190e521f1c8bed17d0105465e41587c6a32b1e043fe87caa32708a4139519187e6113a8c7c07f0006051a8c6c7370f2b20f43ca518b814a462626180e8a30b46140655181a302032a8c3c82b0ea146163a8918390561cfa8c0c74121f6051a8bfc0cb0e7e1c643a8814c8f331c843cc517d800e11228bdc83b0e9945e6033803f01e6059c8aec07f01964574394517780e20d2c13e476790361d9a8b2d1650ef145d60ea8146a2e70bdc1b3517190761de23edc06d01151d8e41e87628f8720ec3e1471d81961c563b18197907a1cf2004c1970ec61d9c38a871d0e7a1f6c0658009090545be388876d040545b60688318a2d7032c39f87190ea205223a9c75310361dfa8b4c14700fe459e3a6916590761ca23a3c83d0e8d43d605290f4a2c71c843c042638f02032c390874284b7096c00f8262a2c308a4138515f81961e4c8aec83b0e75456e03882f722b308bc13e409180da02428abd0cf0d954556010803504b1438e02a90e2a1a71aa486951538dfa19a43795151847208ec34f511b8b16446a8a7c50b0e4f1fb43678727106d45360ab8366a2971aac31b86caa2931aa43745147905e1e7641f879c8e4b20c439287b90791451640387270f760f2a8a1d0f7006d4506118805904b944fe35886e8a27b07f41e5513b87960cfc89cc7b50f4f210c3d351378b5e1f9c41f88028f3f1e7c1e587250f7144d642088430f3544ce2c486dea26315f436f4827904e1a223f4c8330fd144be35a86f28ebb1c9c3ae512d8fca1fc642187f0a2571fc4421882ca2531c943d5833ea24f1a243fa8833104d44961c5838d06560aca891c8330f3d44861f3911f862e0c3c07442198b1602cc10c81c4a23b08fc17a82b2a237085c05981c4a2331a3486b511785e20aca88ac5af222720c441988048bff1a8c2ff51118df61b5a887c6b1072e0cf2886c01d006610da885c23304620e3a884c38b071e441e051823105e60aca882c5350a5a049a881c06d0206022a874c3fd21d11eb605284cb07fa125a1cec3050ef220ec3c9430785b20c1c1ce879310761eb2880c7010dbd43fe03986c308ad43f63e490fb90361d4a87cc0db01c200da87bc233046a1a7a87ac4cd092d43ce0c68554a1e301b4084818b08f20232877c4d301d116ce2c885b2a1b70404036818b21b543b60c18554a1d701b4081808ea1d30294265848e8b7b16f42dc86dea1b302941fb90d8a1cf1314872c07308d20fd422b50e380da041423a808ea1c3131c2d550df80da13142378456a1bb01b408290db88ea023286cc4a50986123a86bc58b0dbd202e41f880aa1ab188486050d38d9a434637390cf905a43364218840a1971a6434a862b0c4a0be413e50c98c861b42863c6ad0d9d431627b84f9006d430e3678681065d430611b82f10509) (ReplayFast.packedGroup 6 0x1b7a98dc68f0dbd4c660d28570a5f719c433792faa62f19c407453158d9e472e8e583caa627026404e85790b024c4a987d30f0b1627264ae865513914c4e4c892f712f14c461c983caa61f4c24986c9b52617194c4e448bd917a195c4e453098d461b7a983c18903854c1617a930384620aca980c7f525ff20c436752fd898e4bee27480e8a5f31c3436f52f789de158a37cc6bf0df14bd603487cb232e458c8cc800d04e54bce04e84bb10114bc62be8574a5df017412f52ed8e6e1f12975c29925d30fcc22f92e788924b9690b80828ea3079c0848750a5c7019c41490fd02994b86021806701de02a441192dfa2f61cd296ec6a304bd4b6e02080f50532118404152d981e21274023816ea5af16140e452d58082117422492d3a42e0202968c5a1259f13ec2b7435f81520d7c10152cd8d3e43dc01b85e104c14b2e1e381d123594b260ed8339028d0a9e39b919d054d1e5615b8794a58f11e4049461d807602aa200c6170c3a1a7a1ffc40107fe1a7a38ac09b05be1c52962c45f0c1a02148b2d16504e5475e19c91d70ea609c2961c3fb086d4b061f086dea57f06f494952bd898a115a95dc13f0b12071295cc66f0de14ade11191fb22ca09c295ac70b07c94ace03781ef01d14ac62df821ea55f1afc37f859f0de94ab68ec80aaa55707c40af52a98cee1b7a938c10324e14a9e0bd91b1003a1f6a938c05124e14a9694b83c2a547461c0a5522b80de48aa950c0e709d54a7e2ab8198a53b1c04379529b85be1d843c4929900220aaa94cc1d703294a5e192838ea52b0e9c07452938cf61b7a948c2ed03e645f2877c1f321dd4a3e1f68446a47b07bc037923ca51b080c055835f8e6e1dba1acc35f06b21a7a945c2d70c16198a877c2fb21dd1d263a48738a11714a4845528988724a1e01a825ea50b0cbc3ce87b707914a0e8d590fb0e354a0626284eaa4ff1ca48d0527d87aa0dfa924d2490e5149ee01a8438a4ef20243a287290f9a49da93cc301040149de0418007088d47468e891aa873b0b5c305839d04e549d63c187cd089549ce8858258a4e306143ed51e9a3d20662937c02704b149b60de86dea4d71e641845269a1ee0982933c08324cb45948b052638b921b7a930c0530fb5497e1e98374a4bb045c0af525b83aa044c8d5525985f6495e26880e8a4ab010c054525388de488a928c6ef05f60f0a88cc427223217fa927d1610ea645d2926d1870291492e8bd9174854f02a400282a6a49345ec0a4524781fe12bc05e524587ea10ea917c739245b461c8d5479585aa08943ca82a687f70fec1fc869ea41b01fc8b391748ddb0bec37683c2a4131bfc35f859f0de1480e03f872922f646aa900c7a70f3547fe40385aea3fb042427551f78e6e02a28f9c77f21f605328f8c16722e9476e363836a86d31b1c1b1436186c21a5c1b45195a32a11228d7c03b01514646089814c8e7f01c439f5183898247c2004c09d001105be04b816e84c701a4131517980d2460a421c09d23fd20fe16b92088e2301ac388483d839e45e241dc2d923e520ce04e9202905701ac8d7482989724642413c09723b5208e0e7922e904301cc9004149839e052240fc1cf23ed207604b920c81070194041407f80ca01fa042c065010902060328080810f0194043419581320652138c06904e102b604b80ac815f025c05742a981360aa2153c09b054d066604c8198889701ac225444980d61122054c0970151121604e8484888f01ac223444f80d6113a226c06b089909de034827684e701a4139427580d209d20a6c0670299052e033814a828f019c0a34483813a120a055c09701550aae04d82aa890f0274243408b80de022a40dc1772459205e4198826901f20cc40747ab90661eaa3adc8330eb51f8641f87e08e2f20ac38b474990561d22404c83b23f91c3e41d870e8fab20ec40b47bf90761f523dec7bf0f791e963df87a48ebf1efc3af48079012201a3fbc8090fed1fb640487ec8fa720243e94811904220423f1c8210fc51f4641087d0901b2084406471f90861c7a3d9c7b3103d204e3d988128fff1ecc3ff47fd8ffa20723bbc7fd0eed1fee40d87fa8ee7206c3b94713907a1c4a3e0c83d0f811dd641e87748d1320a4344471f90461a2200bc71f002d1c6e38d80168e2f1c5c00b47138e26005a387c70f002d46b60798065235945860349160a2eb044c0339174a487073490f524181f2013c3ed51c580e2471288ec0a32239445e0519116a2231a84888448f814a123a05ec09f017918063518600a1ab01c486a427d80e209f2248c0a5092112560528494850b01c4142428180e20a0213fc07104fd0a0e03882828567028c159445780e6115a0afc06f02bd0236036808c812701b404946058d461812301c6a30c0514663528518811f01b404746d78d421b5a875c05321d5436e02a90daa18301c4860523f8dfe1b7a91ec2fb236548ee03781e302ee057a8d6d1ad00fd48e615a8258a43f026490f47918f4220843c851a181ea468291bc2d901ee0f1c181521d81ee48728ebc1d700d20ce48eb52358b5648ce27d8574a463463c3d8c7fd0f611f7e3d987de81170144045476190761d828e3c09701e20af402280a88f03005c8e38780a45f043c0b18146a45b01c40f1835102bd48ae0f180e8a45300d421e5227845e097a3a0c14f024d032e06587411036)) (q (ReplayFast.packedGroup 6 0x6f416846eb90ea01c403783c506ea1baca2ac39328a91bae33e865f0dd647fe8ff8848a8eb15fc0d281c2a8e71e741985471926a218c0fe8912a8df01cc03886690c5951b63f3850ea8c744442a5854728c6038406784eb0d4244062c59100a8d709b443d54698b1610daa33d0d709d551961478e74a8c71ad4a2b8374a8c3396c1478e5ea8bf0a4414c8fe2a8bb0ea41f3545b900e16d2a2cc57f0dbd3dae7b58e2905223d7aa2bc07100de0ee4a2ac32506d5514e89b8508a39f006401391cf06e9444635a9110a8a30a341449006a89f0054227544d80e601c4a25c5df0c555126039806d1d620a34830544780e201bc1d78360a88b459c0a5544385ae4bd2a20c2d704c51c463888272a27707540eb913aa87f0c941c5543d844650ee172827281f3013c07c808ca87343e422b543789a2115aa1acfeb051a3fa295cc6fd257150ce07280d502f2087aa18c111033150be36086f2a85b0b6c0789198a857454413e47dd890a198c3fe87dca85315640cc520583be0b9c902519183aa4642a13c06703ba46daa12c4fd080a1a7aa11c56d21d1508616e8276a83f076c0a6541d8afa1224968541b81f2023aa0cd1cb0da1505e26784050921505633486bd0de1504e35586caa82313cca07c6c70d3d4f4e02880908cff19fc34093d2a78b1b041d793c4a81b07949ba540b8bbe17fa4aec6010bfe01844ae54098b221572a03c0bb0599501620f842b006d500e1cb83caa8033a1c814845d20554ffe80d902d0c9a40ca9fec26d20614fee2ef84510c554fe635b93f78e0e1b5a8b2d1650105454e35e9152a7eb1c1c9f9c6b90dad4fc605280a127df15fc2b953ed805a09f29f5c6890fda14229f4c09f0056006c050813f038d3f4e2c88fd2a7cf04b49f153e58d4a4cba9f1c3310f4a20e436753e1813e006c051802d04be0b3a9efc09f01460b329eec80d0f414f6e18e833088ff027c05093da88fb12ec3a1419788fa11fc0cb53db8b0a086c0e253d9890215729ebc4ef0a154f563509132a79b0294050857b27994f4e28593d186624f3e3d287eea577027c015801b01424aec0e053cd89ea15d29e5c21306f54f2604f80a3059d4f1e01d807ea78b1c0437a53c3a5ba0b3a974c4b725d14f062ef869ea77f0b3c9dec01b005a097a8eec09f01464772894d129108d4eee2c8855ea46702940509232a77300ec04091d91039085604f80a10b0a08540e253b786260fa29dac2f1046e09fa9d9d1f52763459c0a353af85d64e8a9d6c05b01794eae56c8ac508262ad29d4c23d047e1a7a9d3c69f047e0e3a9d2c7f3100616c29d1c22f04fd1c3e03482230e1d4e8608383db06314e7e25d83f30c22113a9cec61108994e6e24884970afa4c7a9ccc09d097220229cbc29920614e5617181df23314e4e07880f71c194e4635786e6a71f041c9c6c1e501d14e2e083938983ce03a2930c10124c14e1e1e587b70f721e7441890c2908321044165385a6ea03a4050838e92af4e14494841512ad4e1620b8411126d4e0e1be81e527054b4e9698446a707150c10f52e589a21bc21a1d2e508990cee19d868106854e062ac8482a6ff017409f537d83aa044c0ca537b85da0c629bcc73701551fe63de87f8a6ef1934332537581460bcc0745373a1b23bd29b8c2f704f94dbe08781131dc14db6389872aa3ef47dc395516b80ce45aa9b5c76303294da60ea922d0eca06529b3c061006d4d9611282bb05494d8e2f286c50d3d02d605a82cca6c312fc3048448a61b132c9865185839e46140a5535f8b5e200c40287e71062143c285845b0cfe1b2a1c1c38325494d7629c8541086d4d6e07e80bca6b3448c3dc535787460c941c4533f8b1602ec0e45335908a17544125323a19a1b92987c5b1100e21224e7c63f0d95264638386de92f31aec473c7030dad21f62ff84090a111f8698789910fc2273c4bc87e1139e4cf42a5887d025a239a4bcc53d12f14c4e17983c2a61f15fc3f089cf13931a844e4530d87fa115a21fc0bb05a110d621a8021087d272638186de936b03fc05e49a580b612ac4aec3f7086d1f8698687e1134a1c2499a882f0fe61f844d2931326111f863f089c8917b02ec99147e1917a027499a882f0fe602644da87e112ba25e497b89910afa02ec4e9c1a5038d257698789d30132027404b933f268226442bd8519081210b4251895ca6ab10b428c535382ae4d463638536a69f1b1c1b2433f863a0e5c19f53198d3218042ff806107f210da985c58d229126d60949319134a4c2c4c888e70b0a26d44bc86a5269526d698789d30d52026404e92f709de1fd489188310fd20cd4365850d048617d4204860513694d36363815706c94c2e98c89a50af24c2c4da86a326971c2436f534787260e2a98cd31912f204a49968129263225e49a3933d132216bc9a4c58d266d4d1e99e84fb13214c662799318a68b200c2d75319a61e274c35485890d9e20dc40385af0b1a164498c8990a687178c01b53418b22158299fc099013a13b427a856313214cf604c809d25ee4cee27787f50fd2142a99cc4fb266f15fc98c5335a61e274c999c6a90d9d4cc641786cea65f1c2c36f532d900620143f388310a1619fc367532b83fa16da987c6fd261d4ca609e8518a64f178c2f08036a64b142c0949323839207dc2db5321834a4c7e27d8570a2df0c348b7531d8d16) (q (ReplayFast.packedGroup 6 0x3e146b389a30c2252847c4489f90ea01f444f499f896e52522dac5b50a861baa2dac06d00e2389c71a84450b6a15144d68e370c1a1d6e31e89a32926267a2dac5bb1c65111603685ad088a1bac2da8e351c6601b40388e271c6a01cc71885ad0dd6116401480190a7e148c71b845b0c1a38bc21d944d0eb54d563e4919721f6466400591aa9c67116407080cf09d6126403685550b0e4d542798519094a38cc03680711c4e01cc7188e371ace18344d989cc8b6b16b4375844508b201cc03685b51a5e3ac40c485550a2a484e997837e8b6b1114375948b26be52aca5692130c2216d2a56c65f00e601c43048629139a190c45354ab88b21bac03694870aaa1454a4694a79dba116c766548d8d4a5282909c07100da3a4a2dac2e5097e197c9af86eb088a16d422c807300e201bc03680631c9a18a40e794872426214c76581fb07da5232a4fd197089d4d7e222806d26bd522e222806d03124d7e75b845900da11140388e870dd600a400c845b0c1a3abc28b843b29261d6e4e6935f12ed16d603685b5100a20c43ad816d28ee06240c18e60a8ef21548648884a827177c30051858a2a1b7a4d9c6370c7a26ca8b4d4771d251f4e3e98836a1534bcc394462d85c645a2222c62d291611147c1d0a900e201cc314865f08b21bac0379487031215543528515282611747c1903b0cf251bca52906f230a3fe2a09c6eb0aaa1a9403880730c52197c037903f1f8219e4a3794a520e63fec8c2c0f5051a0b5c0b381cf22d222148698888a15301cc22c86eb00de118422f94a7290e06248548fb70a46059ca26949e888b18b4a458459088a46142309413294d52a610f84ad265d529e3758073290e06246f88ff70aaa1454a52541388c21164375807300de521c0c48fb702ce504aa51d2ad00fd504e442863710f5461622c80731bfe01bc7e086eb0312155428a94a51ff6059c43d8885222a504a222c62d2916116437580e1019e01c4037806308ba117c7c194a31bee40ec857818909d615542c394a51ff203cc0b39213110a21343088445230a42c484e90d30dde2222a52d32f2909528e316948b08b21baca435213939a21ec9af813b12ed3e0ea438fba8c5b116407080cf00e218b422e845f293a3da47be84eb094a12b424c8f85096e0fcca508f8905ca184432487dc9ecb1e7419a4d6787e612dc07080dd0c0e51bc2d585572426113a316c45901c2033c03980711eca359c7c084eb08c20a447bd84ad0c5a3e0ca50c6750dbd527e442863d10f118b60398f8100e23d9432f860b114e18a631686930c51521606e80cf2909527601480190d4a1a8c21d8d64a91701cca458f6f9ede3dd622f8f74a937116437580732935522e22c86eb00e6522ca4dc5550a2e5266a4c846108ba423aa4cd08308be421aa45c4590a7e39ac22f845d08b2038406784eb291601c481890871bce0a34256929320cd522e37588ad26be2272735c073211a148c735544980e601c48158291211d39ae07080cf09d601cc6f080dd2916038406784eb00e601c48158de10afa39ac9498675211e18b4a2490910c16229aa4bd04f05724182a4ac097007602ac39c87350e5a461c404807f04d6051a7a9c07300de3e3c0b28f52a6ab13cc2c39354a9271b0ca2654918d521b92a47c6fd0dbd461619c82e323095236390844ea91716aca44c6fd21ad521e0c485170aa951be35e946ea90b063410f5213a426120aa41c3f30905520627785090fca1fc4921855ea8fb20bca3dc79d065d51ae19c9180a8c703740678161043e3d3a3a4c0ab0e9204ca973c015000a4b9aa2ac70327e54c8e20e87c10e553d3e037806d1e9d4b5639487c3088d4a1697680aaa3e71aec1b793f6a26304b428748918672224285fc31d250942e61f692d4a08f47e4182504582ce3f2e42a946b10bd3d3e75f8f4f1c5601bc0368f9f82c6390a7a7c06f1d7e01b47304ebf9d7e059c0b48f449d7f3d3c0b28f8c8dd7518c2a38ebf0dd53de68f982769eab009400c813e9d7f038406e85ab0a461a8447386d51cd70384067913109d51bae29e86b911ce151c37586b900e601bc29b869900e218ac75f8f9f02c2009400c813f1cd63f2c0b281671ea939ae037806d1c9641147354ebf9f3e058406e80cf00e601b40128019043e0f4c1b7813f1ef23b4476d8ebf208d3de60398fcb02ca3de47c38f7f0672411e30689049f9701cc0378fcb1f7e117c1488896a08b058c71a4ebf80de01b472583391d7d3e7e0b0807100de01b401280191d223e7c0b2813f1ecd40f685c9045207a182482350b9a17e42e430590baa17f183430890be8dd7152c3754801a6462002375c6eb239e4fd442f887528c62224430839723fe44fa8e7c07100de1aec19283668dd721d4a3188890032009c36a86d30dd6473c42f825f28aa513443d86af23fe1ba28e7c889239e1ac42d78801219a46e437251cf866e473a375d463111221d436986d50dd651ec430836f10be1ac4a3e947fa3fe1b92a3ec07300e2197c316887b0cc221faa3dc2fd111201cc03886790c5a21ec357947910be515442c86e8a8ab01c40379454a8f30e5c89f88598792212e3de884a8dd721d442a86a110b61bac430836f10be0c74358806d10b244fc42288470f3a1eac197833d05120a2ca3bc2871d55216618e839307ce07dc2da88030f3a0cbc12488590dbe) (ReplayFast.packedGroup 6 0xa447fd4f5588c212bc7fb4e2f821e38ba790c10f249138be92491a09af338bc0e7806f00e6074c7df8d79088a06b42de806f00e601c47ce816901e600f422c80e1019e13ac24c8fc108c20a447db807f095e1cac77f87370b8538be22281ad08b203840678e2f09d63e247aa90a90b163c828c2d187021e208c13487169e4312640b480f3007a01cc03186df252619d48c28461052201fc394872b0e6e170c7908f391e620b5c25292f31e6946160b4803d1e6e41cc2e191d9234142a609490838dba07227aac0e1019e11642758073095e12a42588f55207337c42308dfe9eab05a4079803d00e6018c36f92930cea3d54172903908c20a4485390a900fd40e6172816901e601cc03190b520e64bcc93f4f8981c2033c22c84eb088a01cc0d680711f123c54257903908c240fa7c4c06f00e601c47ce810f01c2033c2758499007a170c92687389eeb043c0a44f55a15a118485e4e2f888a06b471787710e5a05a4039807100de3d547ce810f24593d560b480f323f6268c71ac0730032009c96e8daa9c6300649374e2f8b5a11140d6816901e6080a222c07300da34bc22289a38b824d2a222c06d00e601bc72381ad1d62111473381cf021e058c8d5874f08b2038406784eb09321cdc036807300de391c733810f00e23a3409480df00c6009c99f88531c3612bc2548ec51d9e012c1f788df05663a7246fc09b04521c4a429c0430b8703bc055444580e601b4697845901c2033c22283dfa90a0f7ca334511805200642c08f88888b01b403985c90b86484a0fdc6990a3106b6039806d088a06b42888e352106237c0fd8e3103123d5428a932f236907ee46f807100de01b425e81fb1c5e3a2c7228ecb03123dd40ee8e6510a63a9c33c8f55294e14f4a5648538c1a0a3c16b80f725ea113c0078015288107ee25e88df00e201bc03683ed08b638dc72681891eea07747368e9303f619d48c28f5483f701cc038806d0c52529c03182e50c22268c43d8853089e465c0fd9198a6ab161c855c4f30a31420e28881ad1f0301cc0368f809f0b116c7364e358a2206b4039806d1c6a3e067578eb09c6b161471a4f7d80e601c4729c6c30c5538d628888df2695252622c894891bf01b401280190d4a237c68c45119ca6118471a85110b8a1704a2b451188b2394c2308e35035a1114039949900e63e042c681890a2214f47aa4511831225cc039806f0a213dee19c881e9edf1afc4444f51857a02b2729c073035a38d48418f7b00e240e40378fb71be2394c85582911ea2059c7ba8ff69ea3062442a4e5380e606b471a90831ef60624038903900de3edc2e38ff702ce394c14888549e8f18dc31e887b281621e2729c1ad1c6a01cc8554e359ede394c22e81ad00de171c71a8f4702ce3d4271acf6f1ca6058471a4f6f9ca6058422f845d035a01bc7b78f7d1f0a3e1e0b38fba9f0b25cc7fc8f75837652927b7c0732931394e0d68073293206b422e845f1ca606247be4e53888a06b422e845f1ca6077425e884d00e601c4031903b291a41bc33c86291f0e42c2288c5550a22145429b932f0d8e0de2729c06f1f7506b60d689ad88b200a400c80e1019e25be9ae84ea835b06b4012801912de137c0d6845913590f761ee86de935b16d425684af294a0722414c07300de1a643498536835b11642da807300e201b4a3481ad1d62512436f87030cea423c45686291f0906b622c8f6f28d201b422289ad1c5601b40148019086e129475984af093216d475b83f300da01bc72181dd00e23a1c25e80630c1a20a43e287d7090615647299293035a3a8c9c9828f288526b622284bd08b200a400c8f6f086e12bc252807100de018c22f8f75212a3ecc8188f2d013a0774076935520ce52340b089aca6ab01c4818806f1f6600a400c8437094a4254031867921323d54172939f02c24d527b7c06d00e6145c7b78e2aa8d3116401480190a2651a2a4dc69d0d2e14daa46c0f5051a0b5ca45c80922d61ca4001807ea8db08a4131536585ba4d928c9c2dd2325515e0398dff0dbd4ade14492b6a6bf0cdc1e152139a5e1b7a846c8410d993e262c184369f0f184443d4f858c6e229a7c1c5b50dbd39ae24e84828eb70a1ca2045b58052006435286a30875111622285b500e601b43ad85bb1d6a3b440c48edb08b626b47644973804a0064352813e92af0694a1f494992ae25242098972913f1b04a2b475b888a16d43ad853908ba01cc2dd889f21191d6e22285b50b761d6a71ac5391ea926b628b8f5492df145c46fc189027d1d6e22c85c10b8a14e43ad9085113f06247aa475b80520064984843a888b16d422286eb135a38d43ad89a30c6e1aac365882f0f3a1f9c735845d113e526c29f896f0a1a1a1c19888de9cd7111471a875b13461bac4d686370b6a1164038806d1d6e3a4c0c486110aaa3e0c76e475b9c6a11142da8e6b0dd61164039807100da18a43ad8eaf031215547c1c51529193abe75b845b1d5d1d6e4d6845900da521c3ad8eb69cd71164039802900323e0ca4c8517292610ea44fc189113d38d62da8e350dd611642aa81891cd538d671a84450a7e227a71ac5b50a2a1a94375807300da3ac40c492129c6751b441745b58b6a11140398f7f1f0216ec37589ad0eb718dc3ad45b5888a116407080cf00e216d422e845f293a3df47b48f870b7613ac24c84a5095a)))) (q (q (ReplayFast.packedGroup 6 0x387a46fc1cf00e201b47458ea71d920b5c07b84bd22d52146070802909211536205870f109e3d4c133818d02c206b4087807100da018c2a68851096e0fcc46f8e8b1cca3a9c75d82d7039e03dca3548df821e01c403680630096395c72d8e5f1cc60b5c0ed92c9067246043a793930e26237c1118e5d23c6396272bc04b021e01c40368063039e395c7528e8525920ce4171874f23021c4c46f80ef04463a5c70a91e31ce9395e087807100da395c74482d91acd395e0878e4290a301b4428454d88161c3c133818d02c206b4087807100da018c2a68e691d1e3b1c0e783ed00963e143b188df1d3e0e149be8e569c87073c7214d67839e359a4a4c2590c05153620582670e1e213c7a9818d02c206b422c80e1019e3c7c2a684eb0b8b162c259454d8b8217142a686df00da1a8c69684b312913c7e25b810f00e201b478f85bb134634cc68f8d231a4e3e260ee8e429e3f12dc22c80e1019e01b427584b11e3e3eb40e78faf1f1203dc7554faf80e201b475582d71d253eb60368e6c9f1312dc8b54f1f81be0374038806d08b63c7c7458e651d4e1b7c30681cf01ee0a3c16b83d50dfa4d7c8bc484f9f120274036884f09522146763845b1db1213e22c80e1019e01b4275884f0a9a268c42884111a593e2604b806d1c32116c7104f858e9e46aa7bac203039e043c8e84f538e1e102c22c80e1019e3dd42e08f529eeb01b49498f1f9a6a116c696499f80da3e14732470f84ce0634205845908ba117c387899f0eee3fe24cfc70f0816117c133818d00e23fa4387840b08be1174133818d133e3fe4785c4590b6a3ccc782c4ad2525267e3878267031a102c0d6899f1e1603b407a8f049e1711647998499031a05847858f1e9e6703840678029003213ac2a684369e3f117c7f54f0b88be3c2c8d08f890e55267e387840b08be1174133818d1ff11c3e205845f08ba06b40b0810f08b20384067806301e6073c38785c109d6126425684b1094e3ec47178f331e3e267c836470f8816117c22e81ad02c211647d78e2f1f6e1c3c3bb8f750cf637dc36f4f7588b21ddc837470f88b2038406784eb0932018c717845f08ba00f40878f751e663c7c7d6870f20113cce0e780f3021e19e479990b1097e52527bac45901c2033c27584991c5e117c01e85b51eea1d3c39b85c325263c927dbc0f302c200a400c85ad0b7615343a684df086d1d360e7810f0e9a38c485747778b6a1dda7d7c40b08be11740d6816108b21514079803d021e0384067807109d612647d78fb1094a3c5c82187498b861d2425b83f30e721cd48c387610f7e38c4a4084829f6301c481d4faf81c2033c2758071095e40ea7d6c0f3007a00640138f750e9e1cdc91c80a88e1f088c144809701da47ec394917b22e21c3c8d58443018a09ca7c0c7e70a113abe86b84369c870b5c6b3c0f722d526b640387ba8a231a741b54267835a04a41338f4f02c201b4205845900de14447218d7308ba26b47d64511835a099c0b28f8100da099c0d681651a5204a47a784591ace518c28892629acf116401480191d5e10dc2898d669d5f162c6b3c267035a01b40b28d29265d26b607080dd019e171ca5484ea84cf102c03689ad04ce3aba4d6c1ad00da01bc1338e43021e01c47438d29081611643bb8e17008626b424c84a5095a3acc1f98faf1f6e1d3c7d881dd1d6a4a4c75b8d671d46183414788a69f6f025c038806d1d0e037c03180270e6e1c4c46f82231d3239dc15982b5058602b40788ea29f63099c03681ad00de3bf4721426f8086025c08781cf0b8603bc39c8735230e1c5c404826f028d3ebe4d68499035a01b413384591a521ddc70b804300de390c08785c71cc225be0e7922f0b851dde07080cf095e13ac38485110dbd099e205845901c2033c039845f04ce03b407994991e5a3fc425785c709d511163bb825284cf01cca4c84590b6a102c22f80e1019e00a400c8267212a12944b742678816117c22281ad00e240c48d0906723f6403c0378fb3021e00f403f845900c6027425b83f304ce1d3c7d78ff11046073c8c2826b23313ebe07080cf0b8e13ac7cec58b2525099e0378fb300e240c406f80cf00c61c4c46f826904ce414c8c082c3039e076c18c8ff107ae41fa222c40b08be06b401e845901c2037c067807300e201bc03180270e561cdca4c90311f6611142e3810f09d6126425284af212a3cb41f980ad11be0ad415990529f1f073c77ec10f2355111603681ad025201bc0c884590e561cdc01e80e1019e3e3c2758875093212bc77e84450b1a1bac88a94769dfb3e342e18efc9f1f1cbc3b9806f0b5a16ec2228f8d1f623c860e98202888b06b4394917b021e11147f78e3183ba46aa222cf210359102e03984451c62526422281ad00de01cc7188faf02ca01c4815840b007a116407080cf211e0a442e384eb093212bc79480ed29453e2601e93789c63102c22284591c620f7a7aac58921550f7e07080cf0b8e0f7a7a9c58b09d538c622c80730b6a40e26bcc4611be1102e22281ad1af2102c71880731b32116407080cf1e0f268c2754e3180e63d547fd440b80e601bc7c7810f00e23f9c0948f53007a1164031802900323c1c04b80ed1f121ce405480ab056a12647188fdf23f6088c39587130e8e102c0998ff70a0a10da7c4c0731e0e03b40388fe702523d4c01e872d00fe) (ReplayFast.packedGroup 6 0x142298ec6990a6d2df695c86fd263923965bd8b7d170a2e1c5c085910cc22392a0dc4ff02b64d42a0ac4ff024d50462c8908ca7fb018412f53e5877a4e529dbd0cd2155316e173816e98af316c62b8bd5246e2aba9cfca91178e2dc491b8bcaa73b008412f512ba2561b2a9cac6fd263a1bd29c9d32f0d22138c94a838aa71f0c4416849918d422642420c8410d9d19462ea86610ca14e0e1188602a397138c9ba4f778fde1e949ed4f73a396431a7b6cf6d1eee1b8c7b9537983c203a29b4c36d06c14d7e0d688cea5d720bc36552e384be0b42969c50f279e0cd2967c1ad12554b2e5d4865317592386470865311d54b2617a867ca58b11b4314529d8d6a1bd2946c50b24ff1a1c198526fa18e2dca3eec4bb0fb9498e25b92ea86bf03bc1af525185224b1238ac1d70e294936267939aa493517ca1a5239812e50b291bc63927f948be0349394a3af077497143a185be0e827a8c2e323ad0e76147839c808b01147a8522d83b250a2909c6a52821474625f939ca30b0bb49c7515782264da2897c2df054920ee07b883a906712ec419482b85c220aa413c03b104d445e2bf92cea16315ec7db4f8184723e023a6c1ed0e9942be38593b6a1570e5c89f50a983e64942411c06710452076076881c9f5b1c047d6506d8dfa5052821c04f2835402637d912e9fbf3f7c80480bca073124c24884f507ee1462804c01f00420acc07384909fe318443884fe7834a15c434e838e9fbf034c06a82b3006a12427e0c69707113eee09483349f6f06944d94fb1845e09f27d7c32506c53eb61d7942e9f130bac1414f858062007412f47c78f8e000400792d29f071afc94e4f81868e0a027aac22f05013d4e34d862a9e8f0cbc34385089e67073c316c1670c593c7e07a87109e171a741b34eaf87a64e0a752c3db0a253a260b4803d259539a615b92368e234b9c3884e6389a607cc37785aa9cbb08a4a104e57a12a426432690529c87326c32e8b409c771b142ef86249c5f0e3c16191089c3f105c20a8ab290eb00ec43a4e1d8ea6052a70cc17d2481383611182e304e126ce27a8570933f1a7c1fd896f8bce00da472c6a922ae1b9246fc237222d21d607691f700fd1d36266856d0b55144e08389a3043d119e3618624881707bc1e143df84261c041f2426f85d609fa133c611287506b6037806d04de099c2058459035a119c68d83df1c75119e22c845d0a26117c03783df1f2106b6233826f081606b409481f70e9a21d43ad845908ba117c03787771f7521d622c884d81c2033c275474d88ce116407080cf09d606b43a681f702521d6e2c581c88e9b09bc205806d00de11643bb8e4508b63932233c26f08161164233845d1346144e03785b51aed119e037806d04de346c4d1426f84de099c22c846707be171c35286a10aa9119e13781ad08ce0594426840b08be1174289810f0252116407080cf00e21d3427593550aaa1bac7fc903b03ba12f40798e2f22d641bc172867921611d360d6846702ca102c22f845d0a2616b42dd8ff901e61d32233c51304de06b4133840b08ce058c3ad85c7133d1d6e09484590eb63d542aa475b88b21a8429e86eb0b1a20a47be887488cf144c13781ad08b2119c46f85550dd61d6c2c6882891bf04a47aa47d18b1214623adc06d0a7a3df4436887b0bfe21e420a86331d95119e13784670a862212233c26f0a263d1c36888350fa214e44368467082a21e4369c6a31345165e27785088a2711642da8267081606b407080cf00e201b42cb86d302ca1d6c46f853d11ca144c72d860d139a26cc216853909d5144e28984590b6a14e4a5248e580e601c4314867502ca116446f85131f05237e2da8029003210eca49887580e201b43ad88750c1a0f7c72d487592ee04b4472475b80da0f7c73646d38eb614f4133875b0da6165c204826f00e601bc436854310ea1bac2c6853709da14243f388030b6d1d6e13784590eb616d43ffc9a30aa91d6e13785970a7221d4a3b8749906e201c2db459784de099c22c85970b5a1d242aa851327ca0dfa3a4c4590b6a099c01480190daa14f47574597835a058c13788750a8606b40b1826f10ea11640e78409021e102c0148019110a14e421d886d23561d5c3ff875b0e921b3c25e859710a320bc2778f808eb71a9c355944d10f51d2613781ad02c6221429c886d109a073c204810f081601cc03886cf105e20d441687e70fa243343a488890dd21b9432f84bf05ce18a48b5887b01e61824233474980e601bc35f859f0a6e13b4284470f8dca433c36745c384461d6a2a6c70b06fd09be20581ad04ce1c3c137854d0b8611642da8409031a05847998499095a4a4c021810f00e201b44288e5b1d1e03bc3a448518086029c03688511cbe39a49c984b707e64de43e2844f0c1a39b2428c043021e25ba2e1c18d02c2043c22c807100da1ddc70e8e0d1c22027425b8f0b1c8638522a6c45904de1294799426f8e1e099c0c68161035a043c205845901c2033c0368f530a9a267c0e7826f09d6126425485c31c3248bc42945c388b2038406784eb095212640e7810f00da012c22d8f850e6e170c710484f8d1e1a2c29b426f82c20634427899f021e16b42dd88df07da012c42881cf00da1264254826f018612f49468e1e84df01c403680631cae3a141378e149caf073c087807100da03dc9468e111f12)) (q (ReplayFast.packedGroup 6 0x22f405d8255059d4cc618e88252661528626184928ff31fe499c847b294252cca5c94a30ca652f632b8b50a973194ca9c54b38ca652be32b8b4ca943194c9c9c65716b51fe699c87f90626130c24991cba80e0ab48e54fbb917a501a3fcd33929664e4ca5094af0ff2194c67e47f9a67211ec45e80bb280e0b3c17e82430ca6314c67687f9286a07dc3fa933f22463eeaa57d4b9267211ec05d86530d5252bc67154b98d5222f405d82cf048652e2a50c47b2a1a543c35494a10ca652ae32a8ca6a72752cc99c94bd267211ec05d94ab2726530aa5ec47b297a194c5e154bda97a530e3298bb8a97b1aa4a5e94a10cb22e6aa5ec6a929422ec2a59d53f2a8252f499c87ad117a02eca03830d2966530c3298cfea987194c67784ef298555063299540aa8704b433f55418caa32daa9fc653178954f6a89953b8986125aa9cc65716b154de32b8b26aa6b09b480255338d2e1a6c3125531a7a2143a53ec24d14f954be00f91c4aa5b18a42f391c4a62307dc988552b8ca6195c58a53438c0a18042189342aa531a6c88455278b96090c30055258d3617fa9e0c6c72781548e4e48d0aaa43093ca58d4f1218d51f6a3e86cea637069498d40b381660714a5881c6aa2307dc1e74b87aa222e1aa8fc6b50de1547618e832e9fcf15fc7f3551b8ca65452a89c0350042544a587c6570caa2c3aa8cc10b06314c6e98d8570aa2f0c941d1838a9677545c32d86591675545e5ab865d1965545632b8655166d544e20283f712914a3603785368cff19fc94655118cc22e02a87c6550ca632b2a86c6550ca632d2a85c243059d542632a8ba4aa0f10142f45505814a50142ff8605080a095c01b55038bbe18042ff825707ee43e4248550189861242a7fc3b90d821bd293fd27f0a1953f61929362a9f70ff42658490a7232a3c54a8a910cc24e427e0cfc10de953e65ff90c719ed53de19283b7071153d60d68934a9e712a494982cca9e30c74a3e40b5a2de02d407454ef8d861a7aa76c6430c6e2bd27dbcfb7055e4b2c7db92e2a9d750ec36754e9826e00da971c0bb055e53942c386a525264b8aa73c0a507ee145c01b81a1038d539601094e389ae125aa70c5b122261b2aa6fc6bf0d3d3ede2c38fb6a653161c2179328a9bb1bec94e54db835a251aa6cc1ad1285244e0d689129ee70e5c7b954d7835a2502a6ac0e502bd534e1568ae725721bd41c083bd29a3138c9c249ad935a0f3aa67c7f3268953360198021027d532647086d0a98b198467454bf82520cc2a56c31d066551a605d858b267e0714094819306621a1c2b14b05825a0cc2573c029295922f699c88bd055e0ab405d858b259651a4a598ae7160a52fca6294c90ca6532c26f8cc8a9971aa405d858b08f61644367882f106e1fcc40393410b62064c0fb81c4a9931aa405d847b295f162c27794aea98f04b48a754c5a98a194c66c54c581761eb427786532986137c67f54c391c21b3c86386a70d5619fc6068d09025a1894531869926a552fe2c589c9297a52fc3298cd6a97f194c2c589c908f652fc26f8cfca97f13bca5f54bd8ca6343a582c2ad23960abc9658b05298652f43298cc2a97b1aa426f80bb0ca630fc67194b90d9e090c417883911c20b443ce87bd0d0e0bf419894bd079d472e8e584d70052125aa61c65319dd2c162c589c90ca633b2573d3390b1602eca3482af2596272445e847b15ce2c1466f8cdd19aa162ca6184df1999530e2c894c3268250240c98687038e071409481f70662516c3d154c38fea20c436694c18c7e2b72582d2cb09be13bc2c580bb08f6530458286a9295d2c1605d8d0d1a0a2384368863f16095306277858b139211ec6818d15297f1644a0487f50fe61fa440185b10a1652f60fb8129267d2b9e2c580bb28d20abc96589c9117a33146758cf519e61aa457394b909be3392a5dc37f1b4d52e6367882f11c21e74343832e95cf093457354b78d620e5c37354b58d5a1b2a103c109040e03a2a59c0bb0b16029426784970052138c33a80e90dbe067434881c503ca0e2aa34d39516fa4f941c2849728d2071c0e28033004252c6108813e917b0abc96588bca95f1b3c41787e70fe6142c97b81290326071a965c58b0d461b7c05d932f0e124c9421192cb295b038424b5325898617fc202849691c3162c47052cb8b1602942118431092e00dc06a80e50342071c0e28135043d238641788370fce201c99248bd817611ec96594ad117a194c4708bc52726137c5dc539389de162ca1a87f50fe61fa44019324917b52b4470847b09be2f342c58bbd286a4cec3f98129100622f28e5c58b014a135c2719393033a03a2470c8e10b162df49ca93e5239552b65da94ab8ca62ec2317c6c30c5d4bae2ea86ab104a4baaa54c497294f10141fb85fea94b08fc1188600a9471aa4a50d30128695276213940aa24f1754893528d8d9e20bc3ce87e72519526612194958812180aa40d47d0da14cee99d9434a8ef20c4368546b899e509424b5469892e00a49ba54678bbe5122a2fc2870c29515e1db8364a8931adc3125443880600cc35086b90a6e5094192815e8ff333b427783cf0ff25022a1dcf65105d50d62779408a25713bca0486a9225550b635f92b8a85300dc196942189fe1a7a896c6b525712e1629b81510aa92dd6277912d25ed23965c28a8116ea190c472512da25a) (q (ReplayFast.packedGroup 6 0x55aaa6ac7ad0926535429b557187520f92ab7c1c3038e03ec10f54e3a9c612caab6c2e9056555ae38083a9224a0e3417a86f2aad30c941dc86c125c60daaab3c70107521bd2aacc6a3291d32f62c48cbd09ea42c40d28575099a55544a4c5190a4604f47db8cbb0d362522aaac42d29eb0fdc2484fb78d460cac2f1869e997b555465e8b3f085a3eda59fd4f50caa195c59f54f596c2197465f4cbda9ea162465e842d2ab2272459e55598b121a8c35495670caa195c5998591265e2c94367882d219a52cc8558b392ab22c72ab3c6a90d9e20dc4039563297f16442d74cbdaaaa52fc2c489c91f6e2cf665e86550cae2cf265ecb5f0cba32f2a5fd4f52aaa52faab2c21707cd52fe2c48fb72aca195432b94bf16655596a5f9563969e197465455259652197461554bf8b221aa4367882f105a1e743f990cd0dd20e4ca5f855f032654941c554bf89da1a1ca5f4fb78b1212cc2ff86050d321a6c7db910890b3216437354e98b121a642f185e129d21462ab0c249065d54a62ff95290c0953d6aaa94f52ac22cd632b8655166955662ef955aa9eb162421684b309ba027ca7a9558aac3269c5a989ab2ab219746575559885a54942c486a3085a12cc05c85ff0c0a1a64349910903424b32aaac0a5046a13343a685ab2a9b038c0f99124aa831a8c86b54bfa97e14628d1c2432345158e0c98562aa7b0c941dc838aaa470c941dc8388aa3f0924a8e55158bbe180a9dbc6fb2a3d304e35486ad182508d605a86a50b02556411a94a09f7750ec3684235816a161c352948f04692b9e1c98724846b2b9ca9e8235016a556445e95152aaa32c423d95230d523eec32d8b29169e1644367882d106243345be90ab064a2c8a7ddc6a919d631447dd8591064a1b3c60493b710593eee3548fbb19d554f6aac953caa6f3d944224235aa9a08d2a8ac7032a071a9486b4a75849e093453a54f385d619f211ad559046a5282a73c37b07c952e632b8b18846b08d4573c0b50b0e1a945734235846a5564a5c4cf797fa31141cb8cf6a97354f4a5c54e58b2242aaa5ec24f049a29ea11ad559046a52825d9c6a917022eec5d98a0f0b2250b60fe955ca81316440fe93938b62444e8899332a64b01f40b652e391be0e2211ac0b52ab2161c3528235264a4b8ca794235846a5564a9e952a9f6f06cc28c4cbb871e0e2c17982b2846b556405a8235294232c63528aa18b0e4cba11ad559046a124ca1680b50d4a2a842c0c58126952a863299559046a02d424a83f70806162428c8129006a1014019847b0caa2a846588fb70d5232eca818cb69f6f195436794eb105e090c3ce87f30c060cc4aa08ca70d0e5022658c6551962543c35495370c052a86a899514846b194c11a4a738c7a2a82217c24f14e508d605a842f0d4a522411a442f8d4a1c2486b4235816a161caac86a5046a10bc573cfb729e510bea9e92fe846b556405a842f29ca3edc05d9325280e0b3c186825f221608d4195819d0712484c1e1442faab202d42c38ae708f64e4ca9e9561085e12aca73832b2ac652f2ab0c58708f652f4ab0869d2ac74ccc4188b7d295d558635485190cae04ec5a686cf13f6164441b945b83fa516a9c9d53d27254c962169324aabf1aa4a75555da37a1b3aaadc3252425556685880b4aa8f04a49ed55378d9e090ca1d4cbb8d521aac65d54c184922bb24cfc6c3133d4bfe32995368b8703dc2e151cb80c2017428c40b5a67254f405a4fbba5fe2df62c887f5108e4d042fad14903264d1a05ad5472aae17d45be8cd5016a196c5a340b58bea2df466e85f516fa551c05a8cdf0d523eeca6086ca9f7720e43de882f0fe61e742fa8b7d175a4ce4aa391cb1872331423d8fba96fb551c5be95578d421c0c86b55498caa194c64f55458d420c9435d869ea7074e0c15954698d224cbaa21c6970c55472e18991ca96fb51a499c8b7d28851c9639286caa8d34ce4a34953d898652a2a34d3392a8a194ca3454d3a22a1b32a68c3250721532e1cb90bea8d34ce42fa94a11986336466b8cc90cae532c5a24fbb9f7651a49f2c2fd2a214e5618090be9f831a8caa44a6f849e093453745f5a67217d4a9e8b7d816a130c5738497006a555c33882b30dfa435c2c58fc10d224f94a6840b58dfa4ce457380a50b161b7c5be939527ca1a2c1dd94d30169555e37e86f10d16435aa9ec5f52672510ea168492a2571ff43e545f5a67217d438186a10f5a1b7c2c58493092a03942a594428ff304b428545f5a67255143fc93390bea54f489553838bc64e0a965cbc70c722a42895c47b117a4b2c895555596be196c68552cba596548e67d94cf8cb62d4a965d4350b22533a895cb4f0cb633aa45ecd0d0cb62d822fac5f526722b9c05294a10b163eec45e86df0d220e3c0ce84d722dd17d699c92cb0db61b6499c87f908f6548c2fa92931f7517d623d8495006a00841fb95510bea404632c8cae8beb553c2c8912b04be17cc2fa9010a25744acaa9c6591979554632c8ca8aa9f196465f55238db633ac6869523294633ea3fcc7f92a9b4ce438186a121ae5282aa5c27d0c5555262c286deaa8f4ce4a5047f98ff24ce4aa2c4df2941530e030843a8ff34ce43fc94c32a7954162c5932ea987530c3fc54b38cc21abc37252cb95ce4b2ca5954c3a5964ce457394b3892a00d401984052a0a2572965d3392596) (ReplayFast.packedGroup 6 0x32ec980958b003e00c42a9813e967315fc0d2869d0d2e0cb42ba93f7099a0dcc2488021027e03ea43ec3330a5e1c1c3518b3910f92cd62088b2ba26e165a43ec87d100a0ccc2978b352242151c3839541167e064c5954b3f9662305432e8b3f165e2eac20887f50fd2165a890c65510fb2014199852f0e0e2cd4351887d16731ad4ab583a92ace16342d386eb0142448436f487d8e0e55048f98b391656064c43e4b398e0e55045958193262647cc59f8c1516624e1c32b8bab09de1ac418e9127167121f665f8ca919422f9c5d584ef063a1ac43fa88170fd2172c43e55298d0e5582a93c55306e94f4602d81c6a59b04b49e893d68a5f4b3419986a30a5e4444a92c54b06e94b3619992cd2a2715fc4e45335a80a17fa966c333100a27242c592cd26271adca0594130a8e018498c8fb704b14b3619989c90b164b3459a880526262cfc60a8b31270e195432b859109de0c743588b2516724cd485552cd966a4b34199543786960e22966c8051392162ca1b83250d764b349898b0d03425134ac6928ca86f2cfc60a8b312a4a4e1c2778591063a1ac485588450f3a2094a93951ca62727242c588052b0a151c4bc86bb064a4c64aa285e1223a50dc1c48e63069a14da983c38f26260e2a939c18d260d14be37d8325077255a4a9194ff2012447429794de96572caca94860100c249ca966c32525992cd6a898b34ab1b177ca05860126325014228822f0c55561638183250cfa042c18c83b505d20e22a89d55706670ccc402951318e155ae1d4956aaac70f0c8925513834a15fcab1933926021a742ba95132af313342485301a6020e3aa88c6cf27c620e409487bd2a22070aab1cb2b0bfe4b34215841f0d3a0cac19690f9092215d2aaac58d267151f62ef947caa9b04b49eb550985f209f2a5cc1572ad15266118956ca8fb114423353c18b1a1bd29ddc1fd079d31c61998c71161d4e562c693918d7e559a638cc7106664e42890c19d036244823f1c7e30fd54e469ca8b3d182a4e1c35693908e4f1ab4393539f8b1a41b29cac80516614e1e9c3865d0caa2c8a9c8c4ef063a1b3c417879d0fce209419785970b9652629c3cbe70cae2c72393c7270b2d4e0e0ca87670e352cc6598865d0caa2d1a598cca10cae2cc2587cb0f2b0a2c5a638c33318e22cf298ac4ef0abd4c0665d801f006a0ac421b938281f7070c0e380fb0179476e0ab91da9c87007c01a843698e31a8c63895692a461b041dc83250dfa53fca17911d0a5e1a7a638c3331c860c9463892cd96564424300528d8d464f02721c80506662cfc5e48e43222b1644870c6a9198f44543674c7183262cfc3548b35182a4c045d54c15aac6195432b8b32975713bc9dd4b35966a32bc32e8b5296d32eac5b44bc9993a19546664bab8c6e18e455a4ba58b464ce2199c3330b1655625b4cc710c862b6a5a4c32b07111d6e18e86ad06790cce199858b0d464cba199c805259a0ccc213858b095e1d6a595c69b0bc632ea3adc1c721da0712199d2cd034a06748708333084e0dfc0c69487095e1d6a472c8290c011fc618083c8866755049668423086202845d2819d034a064c2138409100a02d44728b69251a1a5c34986a70d8e0e2430083c30dda0e4c12182f7095e1fc4199939f1cae2cac5ca8bc90c762a4a595c6cf105a43349c886430c722e42199c687066604a43ad81f728fa2cac60a84ef18890cce34383330f4a20e436792d316572fc461d8adf272a2d22472d541259a108c21880a1174a1a741c483930d32180434a84ed034a064c2138409100a155428e851f2a1219d4233824304b208bc1b387f18fe204a43ad81f716564e7c47294b912924c52595cbab182a315c32b8b2a982b0f2c3db87bb0f3a201ca8e8bfd182a16cc6034bab92924e1c367882f106e1f9c4038509186230f42d98c328fe31fc49cf94b912921b3c417882d0fce43342869391175648dc5b347f1aa9a0cd43cd87a30fe21fb42868ccf198e4eec670554d929253aaa84c1b3035e410c0c8528d834202847db9439251a55e2966d529100a06940ce90e1034202842c586a3016a12cc05c85ff0c0a1a6434d869310524b32a74c0d72a9952960d68862a4df02840119580974b52945d24cbdaaea0e225d9c02704820ac40744ba5ab1a55e25d1c0a101ae03641e19580961b02840168cba92931aa435686ab182120162c489c912922c342c4955910092c362c484f5216206942ba84cd2aa9201665e8949086610a4212842d0b121a8c99794e909e614fcabe8b69173a2e8c4028b0c96d31a8ca0994930d8643dcabc4805967a2da42d78805106249bc8a58bb296d32e94a84859116d22824ac78b7a974b2f342c88bb497472e8c5d28a0516ca2ddcac7c1fd1ee553a62c486a3265e25242198425064a13cc29f86c72ab655f47db8cbb2af20674070958e961b197458649498b1255642c494e909ea42c40d28948a9d3162429f86a3265e55f42ff858909e6146409e81370bc61784a7490f92b230374ac7c5ab10512e765ce86551779563606f82b2ab1732ec0e181c7003e085c05e5589aade0e2cac3c1e50385561632e8ba0ab071624aac558187160e340519574aaff0284051838caafb033406b957b843e4aeaabcd575006e55de0d08cbaaaeb0cac1968036aae7028404f81c6997b1624aac8cbcaad70e341c580a30d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c437941318dfe4bec37840fb89c2135407440b381f60cccacc833301f60cac059813119d6162435295931a1614fc52f83951a1a1aa42c886cf265e20dca2d8c50872b0cac19980b30d4a1d2a098c3332b2603ec1958d0b1782103c1ca89ce81670cccac980fb0656342c0988cd51a1a1aa420c8c09064a02cc67584ef0ba102ce19280b288330cccac980fb0656342c5ab8bc1262652c2195c33306561064348855c8ba71c2c1f34419865622d4098832b083203ec19983950ba60e8ca8b86c725c6064c1b688170d521b3c417879d0fe652bc2c88bab0abe2d145d4952915b1205e5e28cd92a86298a2e9c32b072a04c420c80fb066622da2aed5052a350cae20c80fb066615742e98325065622dc29f8816916f195ca958b4516422d6c5a684ef2946192c99845d38aba106407d83330ba6273c29f92ff0cae2d6c5a6940913f5205e97f865716422d6cac789fa8ba7157420c80fb0666205c32b8b4516b62d3427786a90ba3164459d455d866604c435294892a35106619980fb2b2654e207dd5930aba0c9407d8653177a340c5a99521180903ee2ae865301f622dcad4840f0b120c94348833308324cbc60986cf117a196c4168b4f16522c8c86694e488331574329869106661d2a207c589064a0c6c34e81a5266e15d42668b5502524f8c5d28c1281f71574192840f0ca604c460988b701f6196c5a78b61118623045a38b2309de164499886cf0ba2174c417882d0fce1fcc86685970a162eac8a4841902562eca07dc55d01f61a44190c57f265d03ee45b855d064a103c329813118260c6c07d86cf105e1e743f3959d065e0c842fc85969767075c9c149bb8b2226ea5aec87d29a9122e385911f07d10cae07d853f2afa1624192832d06561a7485881a50aea2e942d291252ac604f406f80d3006e087c24580bd03892d562c48519038e12ac81c4a798d861a7c4b7c5e512dd273e85885a3139d15762ae94ce939f1a9427a81a5274e1b1c2f64817816617b22aec8b7102e56a419986530aba1aa42c88b550cb6273c4ff94c7259a32c4ace49cf8d5214fc5a384ef0bea273c53c4b558b221aa432d8b290d9e20dc2fa880709de16c4ace81fd0a7e27fa2aec65306661574352865b0e962d8259dc5f50d9d2c5627785f5905e20b43f990cd0bea157a4ddc70b105a20dc8668807229216c41c981f729cd22de329865b162d21063548840916b1a942c4932e902f205c1ca8320902f205c36388b50d4a13cc9d381a5064122d640b83210167339c0d284fb267215fc1c58cbb0aea16942d083b5003e009c01a849101664e1240bc8170dc217b4190c65b064117b60d285ed2671205e199855d0d4a205c60a94891179205e85881a50b4617b62d29306872b2c341ca455d82620ccc45e440fab260cccad4832287e30c743588816872b06941c791091976237c0d2838f047e00d41c583a70afe4ce427d85a10aea2ecc88d849081f715fc0d281310d3a0c9419693370aea48cc2d085a52ac6037c06995972ad2124401080fb017a060c0e2424789fa1794a77413182620cccacc840f02620ccc123956b075206941ca855d07e2454c5ab8b4d16422c545aa858f89de1754998455dab42091a1f8d56b033a02841d48701259a195ca4489bb0d161bcc337959a872b0ccc09885ec848f103c09883330bda091c5ab8b150cfe04b44fd8ba5169a13bc1ca90c7266220bc2ea864b0fe62d549cf855c872b52e45904247881e0ccc09885ed116a2e9432b8bc1137226f4675867f025a297c12394b91811091e277867f025604bc35690c7063a4cc44178839259a1e743f387f30f7a162ca8e8597057e091c1f883cf0792544438b81ff03f20e540c991990b1e4c5245ac65718a11d2e37e8b3a8bdb2d1432b8cd4881f04c4ac9833306472d6432b8d0a8263533c5d2959d2b52196c09883230cfe04b419084ef0ca6454c4ff8b5d297217349988b228647194c58b413187520ee4098832109de194c591831d266217c42f694808643194c5a7413196222c5c45b88b516162c2427785cf0d5a431c41788370fce209440385970a160c84191840f08321c6c3a5932b026156ae37e86f4ab53564c5afc65b0ca62d7aad3c6fd0cd241b4948867cab4b1efc39a55a38dfa1bcaad0c6bf2ace169c1d487010de655ac0ce80a1113e566aa17c6fd285d567e318863f15dd4cc63569330ab3b196c3298b46ab3719c488f956501d156665a8865719f5533e32994ceaaef1c0c9ea52e3864a4b8c7d74ce7806255da5facbf5072e339aab4c57f034a122cab49574ab2f087c893530f86ea4442582c31d160922f632988bc94fb093c53e442f849a10ba59dd0d716751ba698786e894fb29f458d55958b9a2092ac9c3332aae4b32ac6c3710dad562e9d29314900320042d85585a15644d689a951ca24b070cab780e303ca44929d3d3a7197555a609c80b9038d551612589e2820304040e45359a27a4d6419854df84da185294ec6fb2012134c94e5387803e00c409f525780e6495a989c24915ed4c060d29588a5a7040404952cdaa362cea893c1c3038a448602b813ea1a304b49694c7185f250aa297c31d25990cce297857f13920cca59fd0d10d9d2ce607284ea961f13f4a6f487d899a124a297c52f18e1201627e869e8a5f555c5878805066614bc383954110fa06942bf93391672) (ReplayFast.packedGroup 6 0x1a8c98c81570d8e0c942c2857f0d3e41340c481a1024d563e2f088058d8e20123a0c1350e81535649483771fe603f4351958f06ee0c94a6a558f886e095c09c82cf276a562619291db031a3e7e1c281c08beb16442fa435586aa1a7a2cdc59b263d3afe75f8e611f3e38aaab5c54506fd558e21284f70a3150863619420a10b0284051838ea0ef41dc84286e32111442e052910aaa7316ac3a6953783e60e2a0c0c1c50302071aa95c0cd01b20c62a94c3f30c9a18443ee54f986c6476c1bf54af8c6e2c02a07c4fb281d3a8e91a8572842301541084b3981a22ce25ecd0811d4619f254cd33316d220bc41687e7219a165ca5b8bd90c862a62a28d4db122653640d690d322db0e5c47d4aa981c645b24cfcc170c862aa2494c6a313461c2c35191330e161a8c36f899f042e162c38589290165510ea8b837a992707a408f815e933f1c2c07e80b3062642bc16683e707460e141bd81c1026a03f418982cd0702324c12b91dd0b161c2c3519319210219f40678ea3133e502a9d6c6a9266620b486691b90dcd494603085fea2170fdc01b4cf7892a17841fb860299e3504c300860526321a4c8738537291a042c33e4c9381fa2fcc0594c1f95ae09b46654bff801620225f9c31305a10e0e649826d158503f61c186a3265e06f407e90af1fe52fc65ff859717e503f61c186a3265e06dca8281bd17e203f41e889a30e16307c0594cc19a2a195466040fd8e160e2c1f3869b062603f49d6860297e30e0c351932f036e268ca82870b00b2442c5f84c1f81624202603ccf116052fc612c80b112530c4c84043838da60e0c3028bf104aa02c405d8059125216241c185ff0d32178428c813720f92fc602c8c1e97d32fc467b8397180e16445f4479f8f3e0cba87cc66112793fce3518b0c9edb055c62c934f1d6b0bdc13f4c4785f619ca0cdc19b0386078c09349299fe601644948c1f870609642f185fe867f1ac419f4b85983e311a494c6a313463db42f18eb5016e02ec04f8b85034600dca6b81ad0caa24a283ed0f909d52e1605d8f6d1d6a178c05b80b10706502c04f92bd0d261a64826948d1709413687c9591006d3fce1c18604834715fc0d14f6d870617fa0d1c50303463db4abc85749edb15fc97185710922068c87c4eb5870617842ff4e89833e15c2678c65515a11dde34b944d2ae90e0e35189a3016602c43518383084a10b44d1805b013e3a2412a877709d655d48628cf09d1302c43518383084a10b44d1805b0c021a6434d85e309d633c62c490f919c304dc0d08127038605e4ac446ed835a344c44b43838d46268c1c194130dda0b1c05946ed8bbe504c35189a300b602cc05d80b104aa0b2421b931928a242041fa94fd0cda1bb413e9442934b20c43f486cf29f2165c67043838d46268c059805b017610dc1fc89a50d46268c05885e10c020b2484086db16aa0b1c834824307ea00d415a840909d619d4a4680e701ca12d413f8383071230b41e14383a0860e0c1c681af036633c4884855502c22bac7b68ff31d121b8c826905f1d5a41e481382e101ea00f422f861125ce4942744d07d20ca3ad47448fee99e333c484b5081a95e19f2834c377064a0fec1a783889fe741a48408eb91d123fcaa93d3330e1e20dc40385b115de19845784aa9955216445535521aa6e1b9aa88c6c529d3528c34f545189d6039c26286291c7609f25dbc03d01012ebe5d78597176d344e6898e7728a23ffaa73c4f525c5535636383faa99f1b1ca1054a3864e528a923c05b248d0d261a4869ea97314ac28f869e9d47034c06a86729a27344c75154af899213aaa51c329006d523626384eaa8b706b444b515f85f209fa678ceb7212a414c833907f2062019407a809d09720b540ef8cf0967f1aa459f470f8d521c3a8a6c069291943262f18600a18718e449e5039886e38ce2f08600970f2e1c5c14d1385260a1c7434cf1851a457a673ceb718bf419c1469030989b1b1c27f83290d3d2fc65f88c4c987b18dc5414aeb95d62c1c64c863b1a252bae5b48c3d0b2e2bac31c8cf0987b1fbc3f687a5106e430c5cb90c9152930be3678e3316d1307e60f8c2f082230f262cc6c7229921463688ce710a240e2616d3530aa92fc65f88c2c988f317c62c8c1f187a311c428914a9d47407ca288ea28f8f01ac3e3540980be04fa622c15d26a12fc6622859118992fa65fe8be917e22f8459a8c06823b1eac423411b8236047434f53a7aa4e1b5a9cfc0d501ca087a9c1c589262706340e44211811e08440485109a212407c1488ea2a5ff07140c181c6a5c715fc2b752af89fa101a94ac925226b225431c891ca24b44d4a5b4c3b84da443a616cc2d188a30ec59a8c1ca23702c40e25109851e0a64743460f8c1e1c7a376c38f071206743765039a9022eba673d481176d31a605882cc982b06740db80e905de0b325d9c3a525292d86361862696ab06942ba4b538d4a2c325a7c0d301a20f0a5a2c37f06cd2cee26d84e927092c364d180b2939f0bb41e148c1ab4e454a45ec3b922a50cce20b8332916f167c836481786ea1b5a3a5c01b027e55ca37fc847296d17461d492ae88331064966459d8b364ce22aec541016513861db80e889ab150c059441989be02ca207c19d29d1086658680b3034a32ec10c802701d212242ce9116872b0ef40ce838a86671054634432b8776)) (q (ReplayFast.packedGroup 6 0x2ec2e24b558afe2d52022c0f100893c9e07792548b3715e42cd4197813a065a756c2e7230511f604e847c9ca7019c8c04e41839a44ea719c77f0e5e01fc00282729c5f137c248408d80a20232678c05f086d338608491b2998319bc98b4c5785de4e2a1d8c3b3076203a2617c591227d3056058938e980f01540484bf580b6017c0e04bf1813e02942594be982b60d9a5ecd4a3299d2e8e34e934e970b1154335846695d7028405180d701b24a949374341aaea00dc09a81a109fe0d024cfc5e1084a17fa1c1c57f0705257681c8604925305a40b18e4090a31d8c39547ff8afe25723bbc61f0d3d10b610d92d687074b8c2ba92d103da03a20c0c6c50c5503f6aba8382816b24a407e80b50302162421684df0b8a08d42ff874d0d36071497f91a70715138636290c529d106067f981812826095405a940b086610942ef89290d46268c27087771efa0e0a270c5892ae604ecabe418192521a8c4d180b50b123fcc0c08325210a0a9c27086050bfe090c12b86990bc20e0c28c94db26be5364094955e89c33fcc1538181064a421435189a3016a24a4212843307060094067907c870716248628ce1006d0a9e2f182550c0106067f980b50b1224a407e8181054e181442885ff04ae095416685e117462ebc156899e854f24a47f981810d46268c05a858901fa1094219853f2afa0e0c16682ad054d0e0e18682a7059e09545f842a7855e267c5d74181a9b653640d6945b21862fd205ac0b528160604211858b1fe6504c12a82570bbe03f435186df054e0b3405182ad09ae138c33a8b6100e209f42708bae854f06043518f9c830302d47f980fd0302502ca098257086e0fd42ef931904aa1a8ca7e82a70d464a4a0c0c0b50bbe502c7f9941304ae10dc1fa931904aa03f43518029005e53f40c082a7859a0ab413e8e5283030c5416191590c5618a434b866b182a38ba05ac0b50d461ffa05ac0b51fe603f415382cd055a1a8c4d18aeb05a2095c11893b501460604a6c8929070656444cf8baf09fa2e140d28b55091a081c0e24b8599822fa4603905f204e0a3c83f4aeb854e161454cc6db17b1257691981a3006d214612a825712b90a9e7f9885104aa095c153818129b225762ff869b0bc242145f848518c0a0a9e351929303023fcc35182a7275e43ac12b89a3125210dc161830d056a03f42bf86a320d233040b0959117d2214459c83c2854f3fcc0c082b5125203f435182cf276a0a9c4d186010d361a4c961813900aa071c0d28385198205841c191db17d22142153c9291fe603f4167830d03020ad43518cc10c021a6c34992c3027201542c2857f276a05844ae95932b222fa41538eac92bb4ed4ac48376854f0e141e1821183ca07020c0c211016b03f47f986a31346162c49482a70b8a17fc05a92930d36178487a874d059a17b40c093b518b10a9e7f980fd12521a8c4d182a704aa095c2c58161056a108c7ce82cd01460ab49da83832b22267c5d7806d29b6244c0d6916d10a10e0e1bb8181064a33c2153c58b059e180430280a3055e4ed434d86930bc20e0c2189343209a01bc2f68367290e4c4a108c2a701fa08440d292fe84233fcc07e8929054e1a8c5c2825704aa38cc108895d059a028c4d185ff0bc20e0c826499f870a0f0c0f281c492bb4ebc2ff95910d3617b462b4211854e2e147198ff304ae090c35189a3056a24a407e85fd263225745aa9293059a4ed4ac8894908120584367882f105a1f9c8668f2716d230bc2cb8129038e07241c281f704223ab48848aeb133e2a6437195269e4f10dc1fa8161211e42548188f2d20ce4bfc25b809d01e20e141c3907f258614ac2918fb3212e077419c92a3245d38ce7f9825504ae1a8c49480fd06ee0c9436392c30302069462b82cd276a33c61c291da98af421435189a31c5e17fc0d085e120992e1615386a31fe6268c0b082b5125203f416782d1276a0bf430086050d3617842048437027201540e381c9034a0e140fb91db06ee2524ac98b690d9e20bc41688390fce43343de859718ae0f3c5c24c5786ee0f3c4cf48519d5a41fa153cff3054e214412b82550bfe16142bf869b0bc20e0c842904c97eb06b4a2890f929ad2fc6aba8037034238ba5d7c03703425602428c2a70c090e0e34d8699034204d41a0c151024d0a9e1a083f507ee10247f994d5125216142bf86db02c20ad407e838304862f6418682c321d64ebcac889490d9e20bc3f382a7175e2fc4575831d10a10a9e4a486cf105a433441787e717b22fd41538b691532165c59c83c31d5a0e5c3718bf929662fea153c2fd20a6423c84a90311d6e3cb44d28725013601ac25b82dd01da0e64153873c97eb315c4d28b690b2e267a4d2c6791cad0e0e719834188125354494857f02c23fcc15a80fd086e095c09c8055059e0b449da82fd17ea2e14ac88949134a1b3c3dc882f105a1e743f387a717e22ebc18e83cf065e07dc0c8814106820e0cac9828b295d2fd67f980fd086e095c16793b5055a01542bf840929aa24a42c286db02c20ad4999882f105a20dc3f390cd100e5644ac98b690b2e267c54c865f19e2102c75686e30b5e2fd2756cf27204e3ab41488874933f315c620899f2965564e818900f1d6e3cb41448874ab230c9462c558f967216aaa6ac92906ee0c94351958f29aa18147f9825504ae24a41bb8325210a) (q (ReplayFast.packedGroup 6 0x222c14a8ea8a33f181c06c802d04fa3a3400d947b01463a741459365233e464a9b2c0a31d3a027c9b28e1aab6756d4adc95b30c6a18cc2a38898ab67036400d802d2b662292adcc9c30c6a22c2768c02f0036259c21e8481279a266a72ac9c301b6035c052802f0036028472a92350b5615f49e68967087a260c20b8ec49cab028472a80a51da24fbc4cd55b79daa182c74655b59152036400d802d2b6709fc746828b28f7097c73d543b8c7e0934a1d86cca3b3476440e51c383ca1a343458f7d2b6603a422a947b238556ce346868b05ee0bec31354c18dba48d405080e8a3871a2c34791c2a8f743bc3125287845e40e28a3c80b28f61a142fd422b844608ac1974b138d5a451ca8e4a8b95162ee41258b1296a30184943843a94eb29d4a608b50ab6317ec342832eab5f1a8c029825f0462096c82190eb059956b63298a4aab53485c4d955a184460b5c139559d8e5201fa255c4ab087954a60ed8efca573169c95c4d999b3236846c78d8d2a52366aa71c6dd0d461a9400d802f013e033406d92330876538c27555998d461a9492254d5840e03a40f694d486f31a841bc8ddeab2f1a44842559588de410aac9c66d19c15646336867cab131b141b554df8d66537aab9d2011f1219f2899d0311f660ce483f456b8d4a44ca201c4030ad6125aab8c2af071d49ee00f927aaadf0d5c13e555f8cd21af4aa9c4510c492f665ec803698af134c62b55378d7e16a437a516983da54da812c57d0add402e80591691cfd402e812828d0512402a812d00305264092723c0651c8d49f636a927c9c8f019c0358e46aa4f0a541438e92aa1b147ca154303a6d20a4c18153b7a76e4a4480454918b225242a7ec04301de02a432e8852a9eb01644da54e98952015c4da54db81460bd467054d58dba070a83cd0790c1a409aa57c2e304e93fc625f8ff0a64701041f7849d264651460768082a807401c8079067050e40c2803d007052a0a2c80f5007a00e0a3c7ff484b9096500aa16c021011d29ee57c8a93049e29ea9f6c24904962f0a584cb0916da09245904b09849a092c58453e39386232412788f2a7834fb4074538f851a3c5a9b4c03f26d14e2e14c8086a6db00fc0404e33851a38ca8fcc28304fe0d4c8a84ed19da215647674303a3f20c0a9b4c29300fd4d26148860d0e214c5e1718808a6030fcc25b84489c5300ec0404929898653d243cc879125238a297fc1631dd94b1e08292c6a5c7014c2ff825ea5af08dc178827ca5a355bc0f181c2a547014409f526f821611bc04746458c1650f43c188130c89495697a8449001f003c00a8262a2571824227912b0cc5481e26085aea4030be414151a781ea411c041426180c209828c4d2012a39460e2f284530c55460634c85710aea1014abc516d899a123a89dc3130ba544a6030910a98bf01d48848c5ea1f301bcac0811f006d43d6308860b211d3c7e16b8f1e9fdf1ac4894913e9f1b5434aa98d0a9eff0ab40594f6f83c2028408491889ecf0fbc026871a9e8701949034e61807a0444079819910a20202550c1dd1df9273605182f101d126ce25b83f3088d262e08881cd033125361ec86de829b07740a6489190a64b7c411487982d2059c7a1484d86da511a2bdc57b13651a9e1c993c08c1f03d404146038c0621e2291c84d0d4e1bac291860e8d4f21342c686b90c1f1a9c36386c30d7e53644e6853b0c1d218635c8924909b213401280190d9222444a6886112261b1c29d8379027e518a4a6c84d1efe22464a68935035a3d9c4488e61154215244c54e6190e216447b748918d8e1a9c49a86cf10721ef4364884d01ba033c038806f00da05840fe913d043e0f3c1bc8e611fca3e3414688909ecf3d9c4a64aa18d7e2a827b3c695269125364a6884d1ece3dfe2a489129ecf1b1c4a686bf0d4e1b3c41690cd035a3d9c2a488fa9ecf42ac550c549128d2536363884d129a06b406780dd043e1b24012801906f23d3c09f8aa10a7651c2550c5231fdd25364a6884d10c221041cb86c710bd253635f86a7126a21344a649bb8afe4c024bbc1a507152536493942d11112366038806f26d1045608a810f0a15213646c884d0d7214eca6c484d8d8e23644a681ad0d4e14ec47d831d12ee21349aa812927c5213646c853b1099262e2c8892e92ef1afc29d86b90d162a840148019016a10e24a6c53b26bd236635f86c30d8e1ae4353852311b22734307c8ef12160c7449a89db12fe01cc0388025003253642a48885027e183c99c89968c1f04b42c8954d09de3d9c7bf860f0fc9236629186bf0d4e1a5c49a894d11b223d4367933911b6164458a494d8d8e06b44a688fb12021524aa1885e929b1a9c49a86cf105e06b435c86bf0d861b1c18e897721ea25344c58549125602d42779595126d262e41787e713762614aa68888929b1a9c367882f0fce06b4349868b12d624bc2a48871025a143c20485ff2a0a262c20b894ca1eb1a2c19049778d9e20bc3ce81ad12ee24f42a48b0510f5430e35f807300de13ec2d18536a12f52dc08e910ea0fb05940b18e6ca0d301c4037905f8d361a4c1b34e23a6da020a4d3c06f00da3d241488e2292a71c2c189867c926b06b449a84dd12a619544d341fb83f6180a826c72d010140e6310915e8f03088c3c08e0c8743075c1d04f8f82c63e3a7cec7012ae10cae37e832a8b8b) (ReplayFast.packedGroup 6 0x1892154c4690bfd085610a93e10ca6196c462421585521da48ee82148ed3121c01188a5003600b412f86c901b2033413e837728064f2418c4215842a02ca3a5c6590caa26fa327c9510caa2652154c2a92575156e2c2923e8553035c06682a91172087a23fc023111618fc31c88bb282622fa154c6d30046139415486430c7a2292154c023127618fc44c422d84b2504a0b8c84b2155008e015893f02e2008c4cd93cd0afe1d2a011c17108fe035c066957b127e008c2ab817108fe26c406d80d701424aecabf83d30752277c2d58fd2804724fc23f81710aae26c406d80d70046029404f802f0036028c05088f3090e4214ac0957d2576243c18d839307520f5c1e989df0b56164489f8fef20ca424c7959051108e4df415c855b07e21da4116864f0f1e0aa20b8c53f127e260c7098e0b02e2137406d802f20da115a705ce0b13ad38e635180cd0dfa502c33e84691e0a4a02709c52102e1260e49f817108fe384c4c14e1b81b6035c05280a11d45384e29093f09307275c4d889df1336260c705c65512cd260e4c184ef0b22162c5f8840928a524fe0b8802f0056006c016893f0a8e50e249fc47f019a006c06b893f0a96087c04f80a1038200ac29e813e98bf0a4414c8f5e927f00bc011801b0142152c9fc8e0b2b0111fe49f847f116e00bc00d8aea93a309f4313493f82e200bc00d802d00561504a1c492d8076191ca2888130e6505c60b8848728aa24b404f80a1127d24b605180a12afe0e3c34b8e1291930a4414c82971ff905c60b8847f11734774059417182e222e4496802301ae036c06680d92782028c050838f11fa2322496c02301ae036c06680d9278222c418c837718bd22e605180a129a2036406b80a301421f7c952454fa32e26ca142c60d1da905c6243828502e200b48e2892c82e305c42a785658036028c01680a1071e096434d86008a9f0a1445c80a301421594abf83a9071e0f442a7869727ee27422b2c8c90e06159404f80a10dae24fe1ba8189031a070245cc8b9019a006c04787db0aa6232604f80a3121e274445888f30d6609b418e957f07260b3c19e8243231122e606c80cd0036023c3ed8319119255fa142d57f127e0a1445c49b7a92e3ca2142d3df01b200b414280cd0036023c3ed82591192154c458837728052326016801b04b2036414280db0752154c623890f13ae23cc46489df13a222c412486612a6922e6abf893f27be386c1d4801b005a09644db88c9117e222c37d86b5274e18ec45c4e1b927e55fc06c80d7014602841e1838f0a9e1a5c4e88e13a7ee0dcc705c3d3257524b605180a1125926de04f80a31c2626dc70782b71c2926de15c82bb1ce925163b381988a9f036406d8673005a0a14adb860d0a9d24fe06d80d901ae008c06680a301424f04496c38f11fb1a5c7a948d39dca17dc778417182e2033400d886788f2023a3efc0a301420ee4a68417182e2121e05180a1252d120ea328e7082e3121c70d81710a9e18344e884830ed7036406d86728a9f036406d867301b200b414280a51d1e028c2a7417181b200b414280a5014605c43b58e8f0a9f153c74a860913951dae30689d109071834052802f0036028c2a3853d127e10ec22d8e9b1d8e3b3416e84b707e61934895417182e218344db89d10a8e1daa0b8c0d9005a0a140b8848313a11dae49f86411151120e017801b0a8e14f449f843b08b63a2a0b8c0d9005a0a140508e4f01ae00ac3b58e3d02be120c0888e2702e23a1a241c0d9005a0a140508e4f014a3a3cabf86ef1d2215640ec84828ed7036401682850142393c0ea8113014a3a3c241876b08b226cc9b587c48ed700bc00d876b0c66116c4e18e8b0a7a10ea3b5c94511fa152c29e886711a614bc4964483814a3a3c1f984b70142393c017801b03321d943b591970fbe111c241845908b6126421c8e8a8acb1a5c842454f9d06193474a4487814602842438697071d121e2b2854f090e050498e957f01b200b4315956f2109159605280a127de3954abf8e0b01b6036406b8023019a029405092352982159436180a3014238e434d838e9c730364016862b2ade1a7a705c0a5014215e42ba869d2109121e3038e1b090e14942a793cd0aae029472483f3096e027c705802f0036028427d844f25e21f1421e87d71cd639122a7ce5501b6035c2dd85aa890f55fc05280a30142121c7288e9f1c7e3a842ac8e38890f121c72a957f1c72035c052802b0a9e3b5c725815f0a96277c2c885451361392e052834d1d65153eabf8e1b0a9e38e606b80a50056028c0508e39071e057c2a5869d0aee266a71cc0a501421b141a6835d03021a642bb88e71335153e1f984b70c0e0364051802d01421b0c22787cb22c6153c1c7869b2a95153e19b835d1cba393c2ac8e90890f386c72580a51c920fcc0508e39097a156404f8e0b0c0e3a5c2438483093212742a78ed11c893a5e25e949f0fb1153e0528e49013e382c017801b0932127472284390a9e10f2739c6b711cd39568a98e552222275c05280a31d323acc334864d1d71395633480d9005a45dc3144e139c2639cc15e8e969c3756cc70d8e550cd23a7272ace5513ad3a760518e9d014a3b3c76a864d13ad39560528ecf1386395426f84e512ce3b444a284131d89386e04f801b014600b48cf91f304be39ec167809f1c36028c74e82bb2a56)))) (q (q (ReplayFast.packedGroup 6 0x134032810d00660074012802b00621b74347830d135a07cc8c28de50ae2361404c86dd0d461a940e282c50176371c21e848f044a377c6f18f670ab225124d6cd730d161a441b28ddd04fa36e414482231ea1054602683130d4205441bf85b50d463e146d3819b86261a841bf80ad1bce0a5c0cd816502d235cc6c9893983c646920cdc6a313da27942fb84731bbd05460a886910d1e1b740cd4151861a0094015868b0d1e20848be81510a6d16d6350837f1ac501361898315003a0de4026801d048b1524047414f829e182c3068e00829f370c3048dbc809b0c4c18a801d06f205843518f85021a00c41868d2109420cdc0a78d1b0cf202b469a8d370b6a347c0e781470eaa458c026824504fe348c305828b28790916346868b2aa501360868313062a00741bc84a1029e346c0b08337061a02b42da8d1f039e051c87d8d350cf2019c3518f851a4200cc015868d0d161a84352843b1a5a01342fb8b8f191631bc55d8939048a18e438d8f67190e1034698862518c62084254899b935a345a2dac6791a6e34d43518f851a4200741bc8033004a00ac34586d90d421a943a88d330de216d421d8d2d0bee32346458abb0dc618e469591c3190d16d6012802b09b2081a250c6a106ee34a21bcc7db18b5083635080810106058414b94ba815b0c4c056820d06f21164346868b0d2219e431284a11bee37c422f8d2d04c24b1c821817d11220d9a250c68d041a1a2c33c8625062602b41bc84590d461a8435283150b6a10d487184d7095e137c250837f1122260c051921102a6116434586910d421a94347836b252230b24c1c6a30d4a0b3c4df94c291234ed49d782ce894337846f3845f1a510de6350837713be37846ef845f21c634a2106c0ad08b21a3434586a1061a0c4c33c820d06ee377cacc90e7003e2742106c20d004602b422c830d10420de4186820d0046208433c898300e602b422c868d0d160c5418982b5112234b462d959921ce055c03088c10942189a448c30d041a008c410820d03960cdc4c180ad08b20c541868313056a05744d888911336052a62fc37f269d08364c180ad08b21a8c352830d06260ad46fb8d3513be10d4acc89510cf2019424c84a5003600e46a98e071c06208407684bb039605bc1db82e71bdd02b63508313056a02b403a806508ba11846ff89df066e317c1bf817f031206341068d691b3e043c41192e121f6354c16282c91b9a36c4540809b044a3d9c7014c5f815a2bae2308de6815b02b44c18d34815b1a8418980ad06ee260c69440ad88b61164346868b0d2202b469792c70cf2222cad7904302fa18941b393b5059d02b619b8023061a0c4c4c1867910422bac62d81530159316e350837f1a512bae69b86a30d420b141648d251a4217dc5408d310c9a2bdc3218d0a950312a4a7d49df8d420ddc6f343798396254482182c9058a0c541868313056a37246d48d2d1bee026c14b86791bf20b842948521136222446fa899b02963bf426083371aca20f41bc81831b2d26fe01a80212785224606b86a30d1a1a2c36c86a10d4a35dc290867921ce10d4acc89510de2189c26f801f00c2017c2aa827d1122355a4d8c6a102c226c41bf8d7293631a84352816102ce0dfc6c985c70aa9266e87d872f0eaa1ff43a787751306116415a89b113360b1416489511b9236a401f8225052e19e4290807f04a637e46fa80f30c663ab46cb81e51bd126c63a7873701da46ba4cdc0d700e61a8c346868b0d421a9418a82b51a96439c21a95990cf2230431384df00c21554250c99b059d02b60b081cb130608340a580ad1aa6118468b420d9a3611846be40ad808e10244c18459062a0ad43a78737135a1284056881d01de347c1069280935b1d3c39b80e501ae01cc36e830d056a126425980ad103a0ff40778d1f0ea207849cd499ba5ae0cdc9da81cb02c2028c4488545250212644d6959900be346469c899b1aad26b66a58d2d1aee266e40e92df029522460e588758d161a442a285212502126443a91c3031a0d9243ac129066e05840c8834b10ea350468b8d551a7634fc6a88d49052e130417386e3116620f243ac0431336224468d8d6d052e21d24cdcda11a3e36746ca806501da130462d498388b20c54028c08f0126014482186dd031607224a8c05b2b3124fe1709376923f241c807903105123ada483c90705220a2c73b49079ffe0a5c74348f3871e07ac1c448e991d223cc70a828f1c2123ce14882991e2123a6792938f1c4123268848ce691774924a308e6c9173222c24144b181fe12c4a4648a585160a44740489b91363f641488e5891370a5c1458e5a8b7b1a842de84c72a26555cac748998b56386c074488b831e4b1a3b4cf6b0ed238dc1468f688ed3317c1478e268907402c3b488c90905212e5408a6f15551da68058295052e0a2c74245658d76563223fc1fd135a16c2130c103031e024a116c10300aa023a10ac43b006a0982011c02d0036033406c80230d921da42b2847f056a0c6410a88a904fe121c12c8377200d085623f8215056a006c016822c88ff08543b4856508fe212c017801b123e1af4575484b813e028ca8580d901ae121cabf93df07260f0c17e86bd11d242fc483447f803600b412c847e8d7b22dc35e4565a3ba159410a4769804618e445586371132137432a889a8d7b177c33486bd1c72) (q (ReplayFast.packedGroup 6 0x4d4346868b0d221a3c18a830d062618949d78891276a09fc141809f003e08841bc84ab06ca4a4429b44ab831e062468d8d2f1c8e34846928d190092026c08788230e9e1c4c1f683f31a5a12ac69842c58d46489a0a3c1350626051c691819b1b71051e0a382c50b6919160bf8d288b6b0c4c09a8c5b02ae1282162c147062a022c0fb86dd02fa49040e4419b8d420b120a3c147026a1a8418982b503360dfc2da8d1b1a2e4b840c48d188b6b0c4c350814703360b160c7837e84a7008422b419b826a013434586910d4a0c4c15a83670942351c6b992e11ac6053e0c392a2828f04d434586910626051c0a783672b2a12820a7c69105920b1404f81350d161a84186831306fe0ddc0b0836b029e20840f595951a36349469a8d1d0516493a0a7d5951a41051e33c80ad05920b1409a8313028e11e48214147828e1a2c346862b0d42348468d8d251a6e34bc69a82230516073c04d84bf0c22053c3228aad15fe098c27281ff2b3d051e16e82e51b9d04d612980f303360c4c3508377028e0d341a5833706fe058441582c5026a02b49b6872922f645c42da92b7018a0a248b0814b1ae116d66b7882323e235740d98d7e84a7066c18986a106ee051c1a58253066e0dfc0b0882b058a04d401f8d8f1b1a0a248b091710e5225120a3c25306261a840cd8377066e0dfc0b08135007e05fc0c485b51b2a35646b581db021e051c87d872f015a367c14b80848b6b1dd40cd86a106260dfc0bf878b1aea03cc09a82250b691e2e079813506261a840cd837706fe0cdc0b081cf015a51149b6477586261a840cd837706fe05fc0c48253066e058441582c5026a00fc6b88d5f1b1e208c07987748b6b058401f82b5225e1e3439685b48eeb43ec39785b5815a0202129c19b0d420c4c0c6837e833720ac3c5882b026a0134352831304a644840cd85b484a704d449c81611b2603cc09a882b058a371c112803f056a01fc395877504a626b44d889831bbd26c635186a508e610d24d6c983095e377a4c1c5f71bcd2516056808492730a5c6f3482b815a04d401f86a106260ad4415816106fe26b40768de7052e47dca28482b815a0c4c15a882b104e26b2415c0ad056a20ac41381891a8d20ae05686dd056a4c4c4138d468fbb133c248473b8d42251209ac7dd0e760b0c4df86a30d4a04d44c1806109ba10f209ac6a30e764ef43ee8135061a02b441589390cf2355426084bf1aa238d43a84939815a0c4c02681350e7624e415a882690571f7439d82c3137e1a8c9de81350dba1a3c18a830d105619e46a989b11a9e130ca80849709ba271c0f081e70ae1271e346868b1042483c312814e936319e46aa82c30d1a354c6a186a3277a1a2c186864d136220846a686250c124ebc4e3814f09b205424d8cd550dba1a2c36c868f03c207940f38d3d0ae21bcc6a48d510dc6156467a482b8626013409a873b12720ad4076882b277124e635086a502c20dfc9bf85b502ca24e46b9482b8fba1cec16189bf0d464ef4032830d062612644158d431a9619e404d80411aa63554a8082e11a9e0fbc4d6816101021ca43e1880926c2072c4108d4c935b1a841bf8d46905712643ee873b058626fc3508313056a5404415849d104e05844a2c37f1bbd20ae41586a106fe378a39dc7dd06260ad46a080ad0e7520ae0b08826903b1a84a5d47dd826a1e2e1628691035e0e3a255c05b0d461a942554135861a0c4c09a80f301da362c8e68d3e8e771cec41344ab87ee12aa39dc6a102c252ea09ac68d0d160c3418982b50cf202b409a873b1b16365c6d091cd058634fc4df8d8f05c21e2c26e846d2a0218946cd93af093a36623c5c0410d421a943c5849909be20742aa873902c241323c5d5011b3612743268c668e7704d405686790d1a1a2c18683130e76181c313862500e213140a8846d03960ad43c591cd045e456496e833702ba00e402e89b101021ca4395917b0e6e20ac0a587dd1aed20ae6a98f271ad11f768fa87290e5645ec39b814b1aae3c9c69d478b839636c46d4878b25ae0cdc0ae8d6d02ce052c8b391f48f1736cc35186a5059e36941708a811b5a0fbc3268c8918e6105c3ee473b815a19e403286a30d420c3439d8071275e09fc9da8db11b6600d41108da50f164af46d5860913591e2e33c8db305c2026c15a84dd09b254040a88dad0396193425d878a8e7704d40568679061a0c4c39d91cd058626fc4158945004e006496e482ba57a053c6fb89df1c0e37046e68dff066e0fb425f882b0c2246520a7c6a30d42053c4d6cc91157a18fc64349458cf202b409a873b05861a4426c88f302a11cee35186a51b6236cc6d18da90c160a4457a8abd15b6137420b8acc826b02b433c86a30d1a1a2c352830d026a10d423486250e7609fc9fe8db11b6636ac6d182e505223fc239dc6a30d4a007c914420d85ca0a4439d41518d460c548b79211013e4efa09ac0ad06260ad424c84dd095e260c1618db11a8200ec40e87390e5a0832026c6a106260544026813506fd0136012802b009a45bc0a881190dba1a4418a8313128a0714162838e928b04d426d821e809b01343518f851b4e00fc0a881171ae6009401580310d161a4418682b501ca25140b38d93230a06e41b28ddd1a8e09f407680a91b721ce414483390efa38324a2c0e502a2045c6b981191b0a07543518f851b4e) (ReplayFast.packedGroup 6 0x1ee77c8eed1336197c071820d1dce01ec76f835104fa0a0c11d852908cd0836305829105ca072c1d08edf03c63b8c079820d08be199e2948ef287430b940b38ee303ce079477b8eef067209d43c187b31d5901ee0b38ee303ca3bbc0f38ef70dc61304776865f00ce0e8403d8ef90df220f44598819232e113403c8ac308da3bca1d0c1e51dde0b9c0f38ef70dc613040f08ee10132072c07192210e8a1ebc3d986670c0e0a0c9da833707423ba2459c1e51dde0b9c0f38ef70dc61304333883d81c634e4303860904fe3e04779823b0a651f1e19b80e304fa08ec141865f1a82119a201cef903eb38240798eef0396038c06e80d71a7207d477d883d08060a5c7728eed045e3ec49d78dc906a60d1c19b86070c323bcc34f845f0f8e3bdc0f68ee126de47c49d9875721f63bc43e6872f1aae02042818007089212dc9b94403907a07d477d8e0901e63bbc0e580e501c6019469c88b3066e4564772803f240209f496b807f0c0e187c3108ee90e5a45447798d5d25d212f477a84031ded22ce70480f3039622cc772803f1afe01fa459c1f51df638240798eef1b923bcc22f87c7010e3bdc39481ed22f647c4770483d9c1203cc77781cb01c63bac16c83c705320c0c19b926b231d0c0e7048eef078e0b640798fb11dca0c0c15a82b71dd208dc15941f59c1203cc77781cb01c6373c0fa8ee103da3bdc371883d1dd60a641cf883b066e1e5c7d8872d26d23b9241ece0901e607d477081ed1dee13046e78eef0396038c06e80d700ca34e441e82971dca3bb41178fb10f8e4ebc19b8353068e3bcc30d869f024a355c77891f527662ffc394483d9dee1304459833722b23b9441e8e0ba5ae026c77448b39dde3bdc37184c10cbe03cc0e5918f0ffa3ab430386f9275e22cc41e8ee4873f03cc1e3829924620e7a6e4c0e30c424e8a3e3c0f30396117c25e87c705ce0b6477d873f8cf23baa0facdcf0396382404c81f51de6182425f845f0e321cfc14b822f1dc907d60fb8141032607d469c852d0226373c0718e090e7e12ec77a8dc907fa072c07180dd0046382469c8fb1066e4ecc778806121ce442ca51861b299d1cfe08980990396038c39f4dcf81ca034407180dd1c12030417082e705b63ba47778eeb046e50340f781eb1dc63b7c77081671b2a3726772803f052e483419b827c9b2b0edc8ac426380ca0b94305826310120014ace439d80e6008c074937505ee0bb47748ee71dd6026c1148d9501ea0e74a204dc785aa370e0858eea95b7008c6d98eef1b862b6c7744db385b20b9c6d94dc385aa0b846d9ceeb1df6042c264920e9b5b4b5c7744da58f9243ec0a54da3820e48aa6d0c88b1dd9366e237942d21bd366622c846108ae0fd47784d95804618343058ef324b23bea13bc1db00ce0ce46ca919922fe1df400882769b2b002c0068f789b1f35d41024d8d9dbe0d747774d8585aa0adc1824d7fa2ce47b26bac16102ce057c76f42a585aa0a923c5c06d0ef61dfc8ce90fb029646ac19c936f1dde028491181eb26ea3b940748ee905da1e2c7754753802600548d5875304e51f2e3e487cb21f6458c8d58d71802209ca6b7c06d020603a26afc1d105b220226aec09b05be46620bbc1771dd9356616b82dd1dd648547744d5787f64d9a6aaceed06a23b7a6a4c2611dd9350e3068ef89a8334e411d82390a6534fe0f285129a770f6c7764d3786a23bb2698d52f011d34760428291052e3b9c673cfb11dc9316e0be90dc95b74b5c540c34b1dd927de04d946c93a30a3c77c49c7831e3bb2494c4a5125126fe0118ef89363129477849ad8ada1eb21cec0bf0c160a3c8c987830f6626b43268ef5073a1eb24d6d28b133712fc2608ef30a423bda4a2c09b01323ba41c28ee0841b182c4a2820c873b072c1ce81091dc607340e9899a873b132c039860b051e4dd4774822923260e748b882b70e523b94a7d84a51de24b6c9298e0893373bdc2b68ee093073b7c29a8ef6928b000400691649273208c776489182fe3bb2411c8231dc648ec43ac11f1dc20764415c5251ded208e0e68ee10f1b05fc649417b82f63bb23c5c225054b0adc15244ab816207220a7c14f0c420be426884ab078219ca3bac9fb0bef197451d45b58cb227da299c5270a3a1a7a296c52d0a664542255c6212401066e2d2819a894303cc8d443798a920dfa122d4a3269d066e2bf8e8882a31bf4a9b414f8c420be4268814f0dfa19ca0a7c2f90c421344a9b8672826b0c4c09a804d029e316c68f818d026a34a40a7c313033601346c980ad83164b1a028ca3b025a2e7a026c135009a1a941898051066e02b4250414787da4d82056c14f062607dc09a86dd062a4704122837880a3051c09a868d0d160c3433c80510a52189444882831c320d446944051815a19e40a3807103ee04d4351868b0d221b6418a830d06260ad425584c508da054406b81cb00a21bcc2da877506f249bcacc84a11a6a34dc6908d2b1a5a0d942fb8189191a1b8ca6a8d328eeb1a2c36c86f308da1a4435082b5003e09f413f836506fe063c0c485451a6a346494080bb10e916d691191cd058a346c68b805d25c23462028c071098a05442368135062a0c3418985b5003e09f41a5805108da00e40e58135062a0c4c62d8d1b032205842a2814b00ae017c4cd92808b6b49bc250834b1a5112ae33c814700e2))) (q (ReplayFast.packedGroup 6 0x3543b08eef08ea3b9c08f81230eee131c261857701923b842618ef5098e3bdc2ac84c51df618a477384c51de6184457240c9819238249538eec90471d84777888b1dda0d34411488b9116133411a488b823e3b8404c814f096a11d4773806924421d9c0868ef5245a20aa433c199096e155c24b8ef4907b001414782911dd635bc704478b892e12442be85708eef0094015800501d646ca3b0c11f072604841c5462d8242047c26084bf1dee441477944759a6e11d230fc61b0c461a7a27fcd390c1e3bec25f860701323be422f89390e3111d6018827c829f11d4169803104fa11d427f8efb05ce053a30bd1d71dbd13fe01582d3004a11d4019801d006234e4aba84ff04fe183e30c877688eb3b9c012840385ca3bec00284c91ab10e7e0ef8823069a3bba1aac6e11dc6073c19b80cd1dd600140b38eed06963bbc6d9839f1df109d6146860e84c70ca4091835484470bbc8d9420d82f246920fac81b1dd907c619c8e1d295d05362908ef281930a4477c400581923bac0028e0908f23522064cef9000a38240568ee3029a3b9c0e5828f05ae03dc0f8845908de11d47798ef10c1a0fb492a9275019107c60a68ee705ae3be414780051c12072c07280d121c6024c04792231de2234c0b080211dca088c3028abb08b63bcc0be90df1dbe181c3c5827280f743ec0a440059df20534773829103e203cc77181e303c2079476f8ee11dde0ce403d81f51ea21d5487d800522c61cbc1068607295d01ee0f880f51dd601ec20141f184ea05347738291039607c4779860d08be49541718eef0c2e187c8b3808683e30534773829103e23bdc13a81cb0c5a3bd404e82630c2e3bbc917877d0ec21f1e2948ede8ec30b8c19c8271002245fa30bc1e503de3b8c0b38ede84c718b477a809d029a3b9c14881f11dee09d40e580dd01ae34e41318efb0ec247d403f8ef100720fd487386c30a3a185caba869e8ec30534773806903961ca49cc82d70e7d18b61fe814d1dce0a440f880e50f5a06a49cd4275829a3b9c14880e5018607c477b84bd09723bcc77a83fd04ea11642308ef1094a38bc59c4275818607c477b84bd1de61d8439484b91dea0ff40418039008211b477884a526ba2ce20f8c14d1dce072c0f881f303ce3b7c3168eee819303240a68ee70c1a12f413a8ef703e207cc76f83391ddd1d868b8876122f603240a68ee70f8e181c1398275002220f476f83391dde07940a48ee2907b072c07281e903e23b8477b84b91dea0ff440cd29f092d1f1e8bd80c3029a3b9c0e588191dde1f1c77b81f103ce3b7c316c62d1dc520660f281ef03d63b8c76f936f02911f1e25c8ef50f6311b498646f981ee03d477180ad1c11187e0e581ef03d61f1c76f423985b60c2211bc0f526d10836042846108be3bc48738ef283eb078c0f08edf22ea3b820a6c14d03ea382469b820c83eb05340718d3903ea01ec77d8eed06a20a0c30f950c83eb08dc0a681e31dc603cc03281f11dee07bc77781f50396038c03f87310e5a1e6411c827d25ae08bc7748ee51cd2357477584c1080719e477d42399a6e053211bc14d01c6037406b8d39007e01047728ef1045e09fc13e86c506b605646ab414d9b4205320a7ca811ddd05360a68efb1dbe382403d84030f61053676f81f501c6053c13e86f9066e08e470481671dc63bb40f081e703ca4dbc77b8eef046e053211ccedf015a3b8c44592fe829f034400f814f138e1f6a0a7c2391c123b7c0b3814e846f1d3c3ab919d0f9a2064110822f046e3b94774912f056a0adc9d08eea903309fc81c86071de63be425e845f08991ec677181e51dde079c77b81e11dc207d4071823904fe09f437c8607066e3bec8ba87550ffa3ab211ccee303ca078411c82370721100e70481f501e6059c3d88efb0df208bc772803f00fe1ca48bd8403039620623e3d36f23551ec6704816701e6072c4cd87c70f620004001803f1ca63b9416d84031b2a3baa3d8c16703ea1f1c07981cb0f6201fc00593b08f6301ec03281f5039603cc3e3920d22ba3b8417381eb1ddd0836071827d01a2007c43341f581a2038c1068edf0f6207d441e827d003e05ee0bd87da907b08346aa47b1841a3b7c06880e302c21ec470487db003e34dc13e47b1841a3b7c0718eed07420d447d8420d81c61ec419b8da11c1207d403d816700fa3bec77183a103c2079c11793a326de3bdc81c86071de6053425e820c8f63038c13e8239047634e429980e304fa08bc77287b11df20a5439f4819a35607ac9b747b181c609f411d8467050507d677c8e090396038c69c883d052e3bdc7728eed1f620d441a58347066e0d4c76f8eef03ea3b8c0f08ee126de45d43a787550ec61ec49168199240a3bd42ab946b1df51be6071827f1df240e4779827d066e181c0e580d10df22064704845f107a3bdc25e8d371dbe3694226483d83e207cc0f38edf03ea3b8a40ccef90fb64374029951511a627b237cc0e304fa054c76f8ef9066e09fc30381cb02961d5c87d87cd0e5e271c704845f010a001c225414f9c12072c1178ee5007e0e840a78eef03ca07bc0f58ee31dbe4dbc0799202829f08dc11c8393029e3b8c0f08390829f08dc77482df0726382411783a101363b9401f8065039603cc8ae814f1dee3be40f881f51dbd053e25e814f1de50e8677282971df108363ab87cd0899) (q (ReplayFast.packedGroup 6 0x3684704829906060bc477482f91df60b4c07380d900e2032477a864d04e64b6c7788061006e0fd4779845f157d0c0e038800523163bd41a983031de50d4e0388005098a0d4a181c071000a0c0c77b84c706a726fc074430380e23be40bb8da11c12001401180e909923bec30482db10860c0c7764343856a237a0bbceeb02ee3be2181c39f03ba3b7a111d2d722b20b3a0facd751dc507c6ad4808282ef3684704802302ee181c29a81f11dce10b49d781f51dca00fc1118ef30c12117c77d8083099e1ca41aa8ef484470bac22441f182ee008c002860b0c1a3bec77982ef24ad05de6d08e0902ee01c47738291114e05dc03980710cf218a20bbc0231b42382406480051a7205dc14882971dce3b94776920f22b208bc1a98351096a0d1c0f88d571de2131477990b902c20e647528ee282ef15a477d80231b42001438883031dce18a4111921101d23ba40bb82ed0136464c777877d0a42266c9178ef686071c442b48efb0046368470480c9000a483c25a84551de6117c26184c715b63bd477b83f306061f34399839122b23b9401f8343010a07c40b0815e8723368470483f306061f3439987c90f5e027422f8023000a34e419b86c5089e14b438c808501e607c40b08ee306ba0e44289471180461c44773842d05d64ebc77281f50686112477941f59b42382406480f303e207d4771471da2a209fa1a1cda11c12117c01f84b506851c462b48efb00463684704800505ca088c90880e91dd205dc8c991710e521c4477984bf0c2d1c466d08e091b323684704808300824394778422385ca008c6d08e09000a039c25a82230c2e2084779461788be1c42111cda11c12088c0f845698046001411445359b42382414882971dce4ebc772452d9b4238240648d390006010401f8ef11dca45641178d57066e0d6c30b44ff820a366a23ac6db0391113e0ee81df1b19112669c851d23f23bb2216c00507ab042c907439982ce35521a4c17f02be147c295834887233bbc1e291ea844703cc7718005072208320f8c1f11dbe008c37c8eeb000a01d40bb88211de6117c06180bf0182088c77b917d098e01c4773883d0c1a1d4c3e58448844707c476f80230df23bac002807502ee2084779845f018602fc1cc8223089a01c43068ee68733117c3e487cd21f61ccc0a58e31066e000c68e43918df23bac0798d3b1dc507c60798ee30df23bac00281611a7646920bbce090df23bac17782eb05d23bec7738ee90c160a448c987830f9a05dc779845f23a105de70486f91dd60bac773829105de3bec30582e91dd2464c3bf87af05da3bbc0798ee303e205dc064800502be14d419b92051ded07c60798ee30df23bac0028edf1dda0f6c0f88161234907c637c8eeb05d63b9c1768eef05220bbc77d860b017e07c2111c00501d6008c37c8eeb04463bec41080e91de6130c18183f31de90d563e189b28607117c9b04273800a01c44e68ee90e621e6439487d500ca008c074920f05f20bdc7758efb1dde1be414c84bb25e608e41cc893e84cf074c9cc42298216088a0bdcee31c1205ec114873e82f726fc002817b05de45f2114c1670186031c064800500e201cc7738ef3103e3dec14684b7035a0cdc7778ef5010e42a4377872f078a08a43b9936f1dc2363c2d6827282f73b8c7048eeb02f612d400280e904ce3b9c1c8830306aa4bf419b8ee31c1205ec06384b5000a16ac1ea855726de3b848f491ec860738240bd816706050f5669c842c87233b8c70482671dce05ec69c86ef07220f54216c74d1dea12dc77986210a5a09fa1ead36f04e63b821c8c00525f9099e0bd8005103e3dec77683371dde42a41ea826726de3b8497e8273818e398c2ab91e90291099e0028d3925fa398c2b486de845310b43a6417b85f20bec7738f7b1ddd032606481a11dc1003e30889d1001d053e6a1800fa5ea003c22740c980560094064819300660074aba94148193053c0868033023e3b8404c80c910ea099c77d82ef05f23bac77386f900d205ec77985351dee493477a922d09721c720bdc0c904ce3bec17c8ee707220bd47748229029e007406982ef1dd605ec6a1827282f70a340bd8e08872303241338efb05f23b9c034811f1dc20bbc77586f910ea039c04c814f021a00cc3bd877d0ec6219c8cc42678192099c775811f05da0ba4090839084cf048c09080311a72099c77384751de6187c0ad828088eb099c77386f908ea38243168eed023e3b840908123029e00c41a884ff050118b614c8ef888eb0324069801d02f5099e4e886f90a4a3bdc260887500d2047c7708099029e46648cb91b722c614a47798611289e099a064c02b004a001406480e908ea16660848ee288eb166477d862d023e3b840e687611dea00ac0128005019203a407584751dce01a404c814f021a00cc910876710311d862cc8efb097600ac0128005019203a407584751dce01a408f8ee1013204840a7810d0ff63bcc882878b1ded16662cc802b004a001406480e90ec23bbc0918121006634e462384011de61fec77a84e309211fee0158025000a032407480eb08ea3b9c08f8ee1029e043425b882b00d202643c5c1d924421d9c91645998056009400280c901d203ac3b08eef08ea3b9c034811f1dc20264091814f00661b843778ef703b21e2c77a84b90ab248843fd85988eef20f477c40c99046) (ReplayFast.packedGroup 6 0x9d680082911cf9054e0a9832528ad08e69ee85fa84231794229862483eb14a41b3417b898612a42494177814a13349c4414d86260f8a043c071010d031e5d280b480f70b043c8832e801f06841c782c7038100361c98b3e801710843e8400785f64e32002c1eb0421000e25489b500425402000c003066e00347738001000e371c6d64003801e3b7c6d08e0900163b8c0b38001000e03ac0028eeb05aa0b640018ee91dde3bcc77c845f27160e14394924b1dc100360038001019e100a005c109000d000e00082d91dde0b5477482db1df60b5c7738a8121a90006003800b021200046d08007001a3bd477181771de6003c76f8e0902f63b9c001872922f645c4273930d0c0e35c40a4400d801e3b7c6d084bb09720532001cee302f63b9c0078edf1b4238240b38005000e3bac063800102ee3bcc075807f001a000c77890e70c0e01ec719417b818e001c0698ce7001e3b7c6d08e0902ce0014775800701d64da4394878902f607d4774417b8e621e640028eeb000e03ac1a18304818f000419b80c71dce003c76f80071b423824084810b1dc6207c77540c7866e031c0078edf000e03ac6d08e0902f63b94084810b1dc63bac0b3944526d105ee00380d302ee3bcc117827f0c42266c77d4177801e3b7c0038da1097e12f4084814d9df605ec77b400b9b423824002862d1dd50006000800b1dce05345408da11c12456c1d0414d80163b9c000800f1dbe3684704814d02c2059c7768ee30696497a0a6c177029907d611282a4829b00040058ee7128a003c76f800701d63684704806522ba000c01f8e531dca0cdc0a6414f839e1282005c00f1dbe001c6d08e090016059c2cc400b8002003c76f8007128a053c0054177800e003c76f814f839e1662005c00b1dd6003c76f8da1229a3822005c00b000225140078edf000e041c77181cf01d6368470480652915002e00380d501a603343bb400180023bac002c10b000d00060058da11c120004149828d03ea3b941178ee68003001c0758da11c1201940078edf1dde076c00091990efa461c0028ee7067208e4008941e800b002c6d08e09000a00fc772814d845e001c064c0d304f90016005800f1dbe3bbc0ed8da11c12019400380eb00020324002814f22b900366d08e09008205da000c00b1dde003c76f800701a6026c000800d1dd20534772823103ea05dc394917104723ec47734239867209c20fac00701a63684704828d04fa3b9a0bbc00701d6368470480c9000a01fc0a7c10903e90536005800f1dbe3bbc6d08e0905260534773833911250536705800b9dde001c6e1814d00160cdc0078edf000e368470481091dc60f1c8e9414d801e3b7c0ed800701d63684704806510121db40078edf03b6001c6d08e090212042c7718eeb078e1282043c22f1aad003e003810b0cce3bac0078ee710560b5c6d08e09051a001c25e808703a61662043c00701d6053a007c0c9000a224469b815e800f003c0038ef300e605dc0438ee705ae3684704828d0df2019400284c5029a3be401180e905ea3ba404d8239233227dc396860725b6439c7784239829a001c7798073098a001477c802301d20bec13a414d9df2053477a809d1df6001c77984c5001e05dc0438ee705ae3684704828d0df20194002860b073a3bbc13a847d25e645e41cb8793047109d677781db03be260a0a6c0071de61ec43038087000e3bcc0bb8efb029a3bbc0078ee705ae1be413b87c6829b001c77984c5001e36847048177010e3b9c1468005073a3be2007c0071de601cc002899b1df6003c77b84b91dea11b48c5866d2619003e0a68007801e031c003400f9b4238240bb86f9010e3b9c16b828d1a86185c77c4007801e01bc13a84b7097a3bd40038ef684eb05dc0438ee705ae3684704828d0df2053a003c4c71b423824002918b000e116422e85bb136213aa003c177010e3b9c16b8da11c120a3437c8ff11df63be417a860d1dd2464c3c191710f9a1ca4225800704e9003e0bb80871dce0b5c6d08e09051a1be476f8eed0556181c0078efb1df2008c22f8617097a3bdc0bd85bf05e23bbc87783d329090bc61468339295e1dfc8b890fb0e52507c0018274801f05dc0438ee705ae1be400742ab82ee021c77382d70df20aac77d800f897e003a155cedf02ee021c77382d71b42382414680051df21324306845f0fc23c7c421883f1dea3bdc0bd85bf05563ba48c991710e524b6c7788473094a13aa155d4db005224f426e957884e7019493b4087860605dc6d08e0904e618b416982f91df60bc477482f71dde0d5422c80e70df23684704800507220aac3948793010e20ec18481611dc60f148d242ab81361be46d08e0900ca00143c487bf0faa20246af866503be075c77186e11dee3b842df85ab05561d342ab801510663bd21c8c2d305f23bec1788ee905ee3bbc1aa8da11c1212fc25d84c11de63bd477b84691df23bc496d872925363b8426e942286ab368470486f908b2026c03280c90c9a3bd44948ef10082020c39487310f3220ec7768ee310363b7c0ed8809097e3bcc26e94fa84e70c0c1788ee905f23bec0bb86f91b42382477c829904e63b943ca8d850c9a1e5c77a872d12524b6c778427382ee0c0c77c8da11c120a6416980710df2032469c822f04e644a477892db0e621e641828353856a2c32139c22f02ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x504c21d40c980da014c11782c508f2023c06480cd01a64e8c270861b15220fd45ec44e180da014c11782c508f2032404780cd01a64e8c540861904be2a4427086c5162e2c6e19292c2962f01b4029822f058a11e4064808f019a034c9d18a810c32097c548842317b1138621284e09503014c23c808f01a64e8c1178a8101912b6e04b809d1e0520164028bd895872b0c7de84b91f7d2b0e25e84b71f89140e34f85018a06140401b4a9180a6097c2ef92e291271a644494a81845e38ec12f4a7d80b2097a428c98b10a201fa539c0f50532411c96d4a11a18e433ca5b40c98192023a4fbca7d152a092c1268b1a93a3426487a9030939b55d498349c79e2a408c15c901c937f07bc0f192b5155101fe01e80f302d201fa4d8c09b05aa46624cdc70128b9234e46982a72809260e34b869b0c4d0c8e5af83228df31be41e54833a79e4f5a3bcc6bf07ea20cc22b4045808a46343bc46818d0251ca476c8ed1722190c54749738b9652524a2c6ab0c721b2a353c8030f6e07f489e86a70b6124fe2ea94de927345ec7c748ed8c7230f2469c8d30bfd23ae475863f0c863062475ca731555234e99382570c092306153933491671b241bb424581b2528c36391730489229e07693c6914b12ec8bf4893824e25ba448c39306c9205e2a5881691173d5c83e8f908e331a6c38c48759992219e3298ccc908756b4523483f8b1a210216fc2e305be406a41ec37f0e3120ce2d392e4833f04240cf473f8d5e1cfa29ac1cd0a6920ae202924c90470a4ca93481f83ce4ac20d1c031034510662f584188ef71dec8a9481b851a4e5a40cc4b729051d0e236874284231b0c1084801858e45022dcc1031a6112c62dc84b0841b078c10647fb81da38a23f8c31305951f5601d94508f971b0c8c147c788f20c0a3dfc6bf25711ec6385959a8f2f1334a9c438389f60e0a3cac0a52ad1068e00e81a28f1704ec9c145ed974a17b23bdd46f2b4d1dde07a92628ec315fc98d474d8c7a53b23a1c4c50e391a5602e91428b7b0ae48d7459b88da43a42cd9280828f116c0a345af8d2a3c2a17bc1df0dc61d0a098c13d026e25ba063c2f70505013602680c70ec22f2c47588ed11824b2a026c131177a2f340268591176a15fc0988bbd0ec22f2c2de8bcd009a16449908bb4809b2f340268131177a16c43b091131795031e3b08bcb018e0e4c026878b0e99031e0638bcd0d7e1bf40268761179604c45de91530dea2f1c2c686ab29c1031e3b08bcb02622ef437085bd0f2a1d845e5804d02622ef48de86cc809b1d845e5804d0ef601345e68761179616f409887951779013637e80c717821e2c5c18131177a07f450881f70cb2196c5d08b17267e02ec86b8139009a479c16840c78eee1f9c3c58b8302622ef40fe8a1103ee1d8429f8bad0f622f1c3cb88371072201c3de87bf0dfa1afc3e38b93018e2ed42cb93d7082204a45d0933f162e16bc2c686f507261fc454847c782622ef43c58b8303fa152450847bf82622ef43c58b8303fa28443b087ae8f6304c45de878b170607f4508876111d623b446087af8a9202d23bbc761179623ac476882f0f2e2f1c46087768f2f1d845e586ab0d9d1d8638193d5175a04c45de879717421a843c58b8328b22ed427785471726104428487e71006152c3b085b68f2f1a8486b47918f560cf23c5c78b0b1a04c45de8791179a1e562c8933917691e469ca878b826202cc47688eb0f162f343c88bcb02622ef43bf91f30d622dc23c8cbcd02622ef4354877e8f171afc95c878b0f220ea489d47918d7e4ae438583d30412566c7c1478b86261c2c1f190af042e0ec23c4c6b728ce512ca09877d85f23ec22dec58d179a1aa42de477b82622ef48708bcc8b7b16f45088131177a2f342a5877c8b7b04c45de8bcd0b7a1dec3bfc9530cbe51fa3bed0e117951dee09880b28b7b1dec2a385bc8ef72e0c0988bbd03fa55745e54753a76a0e22120c27904811d36a0c8b82833f13240034131826214e45d641318262150c5e5413189be2e842a08b9308221d4c3a6906d178e23ac47686ab0d7e1b3c41787e70b2e2ed42cd819f02611d3626f8ba10a82150c3a64777a6662f323b0c1fd1421160635285808ea7139426f8ba10a86167c3a6c0b50cb22f020a6c70b02990856030821486d30da40af473f8baa198430a472183a60744846471d8b8e47f2083c107043d1c661b2836705ee1c72388cfe51f36059c74346f9a2720cf2333c3a3064a4d32332c3a908931124ab3429d8f0a0a72326c80f29bd0d0e03583428ba7447c2e94617aa4a0dda2b4c4770869157e2af81c5034a398c0e485690c2e268a316c1ad29b2434c4a346178a8a25ca2ccc1cf040515a617d81f30abe07140d28e6301424bf22afc57f0b0a398a29ac1691cc114b634d8329064e4cd2267c59329a512861d881511981109e213860488931c041f283e318ae1bca216c42d08922b2a23ec031006a390c9a1843a889f2e2420b8b8a88934eac2168411157510b670f93aa83e311740f8442189724e02201c05d23910e869128c4707110e7e32c86551a190e7635f95a28733164440043918cba19645a643558b224e942af4239849a08e419a4343828e12fc3904303830e4f4a178c05301210b0632c82ab8ca632a2152ccef298a33aa13bc277209240641448edc84ef229474a82972009) (ReplayFast.packedGroup 6 0x5294013c5490052009c2c588690caa21fa014c0290a82148c0b0837b00c7037c038806f064a0e8c1b540298a82009c49a80e100e201bc03680630052009400c83cf02c214ec09f8f4f0362162c2bf848f01ba0de448588ef12fe258c4cb812d1c563d847a28f7100f201dc1358269028605140cb437982c20064012853b027e3d3c0fb850b06f22332285c16101c200a42478019004a14ec09f8f4f03ee0de47a781f71202240c096932d1ee23d2c2ac85b0879f150401386db01be14ec2a4885b10da22142bf887109de0f3c1f2839301ba217c8639331105a172c3d3875b1efa3f2a06ec0df01c20374a2385ab0dd90f3e49a80df01c203740fb837910be1444a2385aa86f31d2486340278a76009a067c29100e601c47ab89a70c56411205ec07300de526a013c541126a037c05e81f7004e033c44f83a92722242c2c6955d0d56454c48240cf81be07dc49a80e101ba033c2c685ab034a545c48593931221033e0fb893526721444485891112061aa42c8955c804f033c06f80bd042607dc2a08935004e221444486ad272a5572013c0cf017a07dc2a0893501be009c35690c7106e201c1bc955d0b1a4ce49c8899d298e23d21bcc0df130a0ea41bc402781be084c0fb897f13b61c041d486bf2186009c37a8997288616340c9958a819f037c05e821303ee150449a85ef019e25fc1e79339132e14bc2d943cf8d621b8406f893501c203742c685ab0dd206941c994690715033e2a080bd218e20dc40383cf03ee033c49a43cf8a8224d405e81f701be084c2f790c7106e201c2d9882f0fce01cc037933912d60f3c276850b025a236a2f7c6b1110a55742c68591267221c2288c0df00e601c403786ed0d8e4d441e98510879f148c29b402781be084c442870103ee1afc8618997004e0f5c2f786f4804f01c40368019004e0f3c68945ef8b1a16c4297c8030fce5534477437981be1c0435f86f5019f16342d840bd81be150449a8025003202f42a4813f06f63d3c442886d10be033c7ce8888819f431c41787f30386064c5d5947510e102f62a48025003204fc06f81c90032033c03880270e16137498486df017a097c09a88b906f1144e0b381631a310f3e96e86de86f301c403786910d160d9a18cc0df06e60dbc0d6807300de1bac291858d0a8e14dc96788fb26be529427d852f125d09661d7836a81bf009c00c83790c0601c403680cf01be0c6412c848286f3218430180df0bde209406e81350a260de443d88970c5a1bac2c683cf239a11d42b5933f00de01cc00c802706ea097c2a3931926a1225e2f783cf004a46d49bf487b80e201b4411c89b1fc239b41448fe886f30de441181fd126a2186412813513452096301807100da00640138483104a4b744d148259046180c2f7837901ba033c038806d126a087c0fe88ba90470f3c2f794a50a8e0dfa301c1ad112e180c2a388ac8c5b17bc1bf83ce8c070f3c364837f0bdf15241e785ef06e206b4a6c889726be180c0d6824d126e090c1bc807100de01b4411860128261a6c349893d06d618e43558ae68c070f3c2f7935f06e253640d688970c0624f431c89450d5620bc41a879d10220cbc342831b113e251c41286130c5a1852412c661128118b60d6889f127a01c4308862d0726476a301c1ad0d8a513449b865329ad17be0d686030bde152c4a1462f817e0202301c3cf0aa60dda2f7c8b3079f24742f783cf122621b22f7c5ef123a216c1e7c549079d17be48e83cf10c215042a48523126a01cc038806f110a17bc2c68cc70d521ab4355888910be21ec1b090690dde18ba2f7c07300de1bb429b882910be13b427d86ad063a52c48638871048620bc3938825081217bc301491d82c20f3c0128019122604fc2a09462922714ec1e746ed80e601c403785af26a10f3e376889502522184a6c935f079e19fc96743cf86f24d7c43094d9035a14e429f947112260f3c47d46ed90c253641bc81f7035a244c37688fa922701c4037836120d20e4c0d6807300e20f2c3dc883103021b3c355893c8ddb4d7c1e7d0c710721ef4a5883cf04860bf437648f78a2e502244ac06f00da064475f94a490c3473c43046ed80e201b437648618a8e037c06e911107860de4888807300e206b447d8947072e1c0c48986d70d6e41e449e437990c224741bc8019004e524c12f437986f201c4036891f1129218630388610d924a541bc88f700e601c44e848f780de0de4038892707260d8447b892510c1249e32f837900e601c40378b7111ee0d842d78b83124e1bbc9a8492790c2434c4934b838c0e44d44304b7190c20de40388925a46e2252489c07100de44ca430c9250e060de443086d686f3244c2a3837896bf085c88d4b1780be4f4257fc3870d3d19961d4957f0cc92b065608aff1a0e19046484aff8c7618d46454ac195822be43198afe95231a6c34b869d0c5631c4a994a8ba76a3eba540c6a31f6e50a2311c67d2a32034e06992a08967178c117860089430f040a8439d8d7e0cac37e839d0cfa1bc41de917c82a712841d8839c80ab041482184550c4201542a2852109d6054c2dc867d0db608d4259415388aa063c082808f003601b413d80e90c46054a53aca7515151386050937888d71b641f442c58caa318a064cced0b2233f202ac46b07ea4af4270846b00aa03241fa853f058913862358c06858b)) (q (ReplayFast.packedGroup 6 0xb2c53e82cc801b136c0744005800a13cc35286c5001a197c33483570e1e163402a86210a6e0d6c3074055800a003432f866906ae1b2429f837f167e0e4c3628360801b0014011853f058a00141088023001a54cc2fa84f30b124ca409e851900b61d0c0e4400d8d920dfc362800d0b1a21042928890801b0014108853903ea09e413d84f30d8a008c006941b0a6e00dc0118589027a146402d80610ad602cc23a82d1273e368a006c6a50c3614ca002c1810b1a001432f86690e1e0d5a002c023058a14240ab800504f60844011800d2a6617d41a3845500aa22da006c1810b1a21041c986c50a12055c0068365031a06242c6884107261b84263889b28ea16aa284c00d0d921552162c77b06ad0606192887f0cda19ac836800d0d92008c0c082790c42186461684ed0d1e20142aa8357040e04e4162435786ae325c3298c8c86af190c1ab42c5a66620bc3f380b3267e0b14321863d085a142456c418190fe19b4335865f20da003436286c90046233c1b3836b06fe0e4c59f88d911a619fc103812911ca30b434c818091cb008c28e83b70166239407480b12105233e0ab855490ff003436286c9004608442aa8157000a09ec48586250a3a115402a887f10aa187c1a388b7840e04e40c8487f80461b6433e83d5095704d45544005801a22dc364855503ea06240c6862908aa055c362898306d62d8401184ab01d200140f5887e8957042c48084aa800b03a494080b9000912ae25580b2916f1b242aa81570d8a260c1da836a86af18f457d400d8a8a0d5c32f88b7001a163438788b391ea2362006c5450d920dfc1ab865f0d8a233c31088fb0a6e2e8c00688b291f70d5c2a286c906fe233c28f835b09be10d40a1842d0e76183a467c5450cbe1b144598b3f07260d861b083630a5223f2459c8b711b223ec467435789be10d42a288b70d920dfc0a1842d0e7616ec0fa86c5120a0d741ab88b312171a6430d8536920b10d40a1842d20ee23d454a41f58d8a18a44c181f4828718fc3218a2f028631ba481ca830c7e2e3a162c2c5191218fc55f42c58ca60b1247ac8f5119d240636d867c91f714e447ad54311a523be34c8531030123962008c2c91b71a5428c48d9972e18f45e248d398ee18f466c48cf94c618f451948cda62251d2269d3c509a63eb2039c36d00e5230609b803688930ebc22444fd89fa2182459c53308cd22b605b8438913f02ec2c581c4913b16cc640470d8e1a086c1f340c58b16031244dc32503da0e2a44cc6fd0ad5225e31c8c86819f02f40678b2c88931b041b684488b4f169c074478b84861e2a44ad51d27b6090c094878ba67e4f9421f413b831a04ec2c48519267e1e2c02d84389127324c968488d83d6561a207c3a92afe17bc104913b081d222618b8152910b0ea4abf87012aca054e3df815289c31a84a44401980321382281c0190a050e7600c839c90ff0064449466580321992402c019100921ee00c8a808d2b006434a48718032234a122c019048921b600c89cc90d300644604131803204c20cfc019033d112600c84488a5b00642964177803205da23ec01908f9218e00c896e90c3006453c45d38032174a0a9c01902a5217e00c918a90b700646ab4229803208a2003c019000d215600c9510909b0064993483f80322262414c0192851209600c93b68fff0064ac947b18032536a3cac01919790ec600c83b08ea30064670474980323dba376c01919811bae00c8c568dd300643ff462d80322eba1a0c0190681081e00c8206870700641c140fd803203f2301c019176503ee00c80fa8bf3006459d45f58032528a2f9c0190f2917be00c87b08917006424545cb803255d22d7c0192b01158e00c93428a5f0064a02452380325032288c0192421142e00c93848a0300648b7447b80324bea1efc0190ea10f3e00c90ee872b00649484379803245f2199c019223d03a600c80e8806f006401b431980324312135c019219509a60cb81ad80321afc19587bf0dfa435c3489085072a138c074419781be318c32a8c88828b196426f8b888287550c5c740e1882e289a06fc6590ca6319a06ec5f90be65202067c6571911031605d85c5038e11ec2b140bd8cb6194c59740798c7e18c455e407798ea0ccc6454073875e0f7a038d1450b6d01be00c8fe7266e0abc280406d81da4adc8fd80c52761009e1eb8d3e804b006405d843f061a0c542c5933f038e135c270401980ee009c2a380270dd6163403780df00e201b401280190a4601cc8f993f706e606b49af945b294a14f441489371256120c09f824d025a0f6c71280cf1eb101ce01386eb0b1a2394037c02700de01dc29e831880df037405e80790486009c039806f0a8614f435c86eb0b1a14dc27681ad10c624ac47d88cf025a1fe49e794ac81bb473c01340bd8a8e009a03cc54b004d01de2a1802680c70fb420d4027804e018c2a4945a80c7018c01388ad111a215429d95431139018e013945a80531c348cd4027804e536403c89350052009c03b806302c2037c012801906f604fc10d889480f300a4013807702c216b42aa4077916a037a031c6c700c500a601394a50a8a00a401380df00e601c403781ad00ee23ec1b688d9109a16bc9a98393107e251a03bc935035a037c039806f218e148c03b80bd0a6e13b427d892f272217d44a34077926a1ab42c68cc68053) (q (ReplayFast.packedGroup 6 0x1bb433e46398c7218fe3488a908c731b0c8b488f3055e09ac29b81ef19260e2a233c4670c52179c96b805489170dec3df815301a2085c2454151877a054231bc4ef27b1173e00285ce8c4b001460686311821173e60186311801083eacf820e8b9302cc2a081308b1f19e4a96862485ef130417b436586ca2c843298b2286cb195c32d8c0884171b0c9fd413b96721d42093c1a10c5a071c1c781c3024e02c42e483d92866148a098c13b02621b242c4820a82770d9409888ed02762da2105c14300f104ee09886c90416050c2c5857f0b9e18e4098813b157e163c55b45cf991e195463245c386262212250c3b1188d0d9609886c904161a8c05a86fd21ae18dc3218afd0caa2b32105c13100f1050eaac80b48277001454b863917b904c60a186a51346050c42d84a10262162401182a706ca267c07e4131827600140a1858910b61a9436f89030b8604c412194b10415170e09d81968263008c0128131087e02ec33b822316c1128645a814286af31a4840420b800a2f6c31f84a08277050c2c0874d0276082c303863d0c86173c47585c306ad04ee002885b0966254c33686c9028621847d884f30f9604ec1bd486192a619ac3858bf301fe540c275485b816616040a1483d8d9e20bc3f3879d0bbe17fca09840904863d1a3bfc79b0f4e443a3bcc4fb10c1050e0a1874d8d92008c3bd80b48287050c105c0230ef5050e10581431165167635687788287082c2ce9333105e1e740a1459d8b3a1d32105c3570e9a181c2ce820b11d64ccc41788390f3a1ef42e783970b86190c5c7951d052a0f222e1d333105a43348558a1109820e5c41c87bd0f4e20bc3ce8a8d1146547419f875b1ee60f240e785c28b9f001454d864317b5082e011895309660c4c385866d112e0f9c10587508b3b1aa4002863d0c7e2a0c54b8ab5157e4ccc2e7882d266243342778ab70b3a4ce455c858d0efe42ac4754779863a4f9a3a6c35708f64ccc417879d0832050e0a184a1151a2b6458289ec8c4719ac22a862887cb1c2c1f283e28943001454b863d153511ee2a280b287cb0f94105833288eb060c0c483e488af4ed43a6408780b201740e44005800a021c011847484b314bca054005919a021c00286a30d92008c37e845709e614fc4cf847b086617d490985e3109a23640ad825888f7001446684570a7e13cc04386fd0d821a8c36486050bfe43dc34d88d904b2056c23d42598d82096441e447b810e0014351845709e61b04302899f00461a543e84457810e1284011847b119a021c37e84570ef2001436488db1c864c648868c2d10b6180434d862290b7021c36080050d46008c192885a91b7021c01188d3877e128426b4457810e1284011845708f711ec9044457800a233404387bf09420efc2ff85e111a6115c2f1869b0d321b2461686238aaa1bf446c87bf0942008c7b691db06da1bbc31185010cf9234e01184d6877f0efc338942e83eb10940fa48cd80461dec04346e98d46503c2f186e89123161497c4319806a00cc01083188e9b09fc17582ca83eb177c21981f4810f021c2a0874c86cb00742198891133e1a8c01185ff0d321a4c46d4319804614bc42685fe810f1b24002874d010e2334011852d0d8e0c641bf836502b621c40594319800a1d340438023063202cc36380230a5a254c43882a722be234a46cc27f22be53ca469c15b06d5233e2398604810f2334002874d2816504c011852d0d92021ca05842b09b2504c27383ab075a082489d91e126ad23362a4874c84f71b14336827b0c4d22de32a804c912f1c2c1c983d12759224601186050c0210cc426487f85e2301c3024423884617fa2b1c6050846158a259d0af0046254c0cf814c86cb0d9c259836490831b2405a475d85d647e226bc4e309ae03a2259c4b31d691d3636480b50009021e2ef86c50d46008c9468c4d010e23bc5a24579919a255a1e6c58d0b224ce45d84005800a01e427283cc8a330c9443f45098af21b7a1e6c00500f2008c1e6847587721bf436094ff0656226c0c043cd800a1d3423a832506c22244284820f0a324ccc0fe883710721d7440387bd0b66210431c8ce912ae26ec1c98129079a0a640b64841800a2244107874d0a1211d428c81fd06c24ccc41b88070b6621045714891800a0d843a684750c6218fcacf89ef155a07f49998837100e16cc572884192ae0e4caaa884090ff1d4c8ed474d800a152403c470f8c7233a230dc61b198e567a30dccc7041d146662786391555097601a802104b911d6002807909ca001403c83a32a2e4d5c01184d909ce3dfc0ce80190ba50d861b08474841f083c576450993da18e452e44f58c6218fcacf8361222a2b9223acafb0c7234221b0c6310c7e2c02107c63919f1066e27d819a80f31d3403c874d112e2aea002c0050d8a0d8419283a3041e4d5a1b0c005074602cc011895322761ffc1d6836087571c2c01183332b2203a21b0c2092275083e27484db041e237c1b5815d0a221c32107c02312a619b407483ad041e44ea1adc42f15110c661d683ab03010b1635284f50d3d07d6352831910a9060626c81f4800b00142a4818084f30e7c65b4211876a0edc0744181800a136419284510d92008c1bf818104f608441db81f4842309ec1928023269e05740fac4e701d10606364837f0d8a008c314836306ce19b427392b280ab) (ReplayFast.packedGroup 6 0x54749ed820f05921c3c1218129072e1a8c535855b14b601bc52a873b89de1c9c4b9933083f7220c02a8589009a54749ed820f0592090c094839314be07ecab184330c5a0abc27a44f989f2015435686cb105e1e74007804d160a1cec42d951f15b91cee27c8b528e4b2bdca8f8b5689f3003c27c804c8d031d3466a44f989f2015435686cb106e201c417879d001e1b24a8e8b0504861a049e486d3024e4cac666468180aa1ab4365882f0f3a13e4582800f0d0233541648adc8d03015435686cb105e1e7441c87bd112a20b43d388990d02083c16483971a191a0657b85a98cb22b3a27cc0550d5a1b2c417879d001e2abc27c8b290a47547c02644f9801e248c02a86ad0d9620bc3ce86c909f23144093804d160a30e227cc00f155e015435686cb105e1e7402682c9849a5472007c00f05921b243298a1b0caa285c1e6c58b09f10b26164800f0799109e36888390f7a20d43c38426879b01547f983cc884f0c048ea8249054205a47dd43cd879a1b44417883510721e743c387bd084e2c243298b2116da0c048ea833502d20a82213ca9b0cb629b21e6c65317a50b262138055079a1b4441b8807001e1b24369957d024e4cac16444f989ba050a213c00f084e194c430442780aa003c1e686d1106e201c2c08653265630021e6c00f11f21b2402a865317a6049c5b18bcf0da204b44178681229e53ac5e882430afe233c0a1420f8d5a547439282870eb5040604980f927a60402007c3cd0d46268c1e686a3001e2c32043c13d026e2132007d57d00aa1ab43658837100e20bc3f383cd0d920df4093820f0a46090c0438b13084e15542c5857f2afa13e40078129037e143c9eb8f2d093a2e6a291c6c9079a55f409388cf0aa9109e503932b174d083e3648055079a55f409386ad0d9620bc3f3879d041e090c043857f084e04a42aa800f84ae0954438803303420cb4007862d071e4e7c273852289f321c484a80332a01109ea568b7927ae2dea043c2550286556443881a1065a021c0729306841f1b2402a837d079a55f409386ad0d9620bc3f39413084e4324140820f09f215fc67b86550b522ddcaa18a1e841f083c213c58b084e050a2d4caa5186e1e54136902c89f3050caac889310e244cc00e803303422234436420faafa049c09494cd2a0215544388605212a068c204850f0f29049e2c4856b0286083c43882a7133e095c27c8137065a049a098c28d02610f3632985a9079a1e04506889b1772150426f8b8f17522e7c21a84110e76268a44dc0550d5a1b2c41b880726551e061e686530b52015435686cb10721ef4417879d0f0202cc26f951a8f0322543c09548879b194c2d480550d5a1b2c41690cd113622642c08bc517720f34855489b8ca616a402a86ad0d9620e43de882f0f3a14e45a98899112a1954a878a3b196e0e5c89e45a980aa1b241be86530b5230d444d88a38caa309a44dc4f314462aac29d93291832024403e8eb6912f29bc425824b161521865f68b6d2a86286a42dc9ff160a2d1a40fd55119d51e5661084811861195e32b865516491e0632a8a3b2a862e7a2d4c0550d5a1b2c417879d14462c145bf45a78b52169a3bcd3d308ba3ada387ccd5160a297a367c6570caa2c7235ec0b101d1069e01581a68cef0edc44d45bd8d26242a03cc079158111f607685bc805b00b423e46438d7a1dea31cc109103d068e01981a28c6309a464644238bc2108a27bc09915b5002e27b800a8c4b01948ae461b80d21e022e7c0651c45172622f934883e301040f8400f865a003a23ec01f08f916c607b8d5e8b1f22e4a01450baafe43e227ad57f0f2912ce604865b1645119e8508ec108ba42721ddc415082628d21b0d2330ef10c1e1de83bb0a15031620480c480df15fca3a89d303ee02dc2d8858d00dd0b2650c8b6b2a862faa154c20b2a1251f2152c2c926b509ae30181a6841f10a430241e5878e0c1a098c2d7234d015602a84dd0261021e019801d0c5a2d3c0f240558b9204c400286c90046139c26c80870262172402a820f04d604c42e4802310e2136427382a50cee190a152c13109b2139c2e48023188e069a135c0230b9204c426c805510e209ac467832d0b5d09ae2e48055000a04c4011887109b2139c33e89010dfa09ac0f2c033003a069c0d0832d10da0e3c0f282c7038909ae4678130841f0a9c35180050bbe0aa4548826b29dd015609884d909ce172400286c900460154043c4b306f6084c301913a80ab04c426c84e50b92008c23380550a020544107800512920d8430d8591033613d4387858e80ab04c423384d909ce1724043805502a2190a02ac13109b217249128c4716920152043c13109ca119c107800509b2172433e89010dfa25241b086cf0c36164441b858d100e16dc0fb86250486021c12f80350922445c27a82a50b9d189600286c906ee008c16882cb016e4b5c803806f0b1f13d45714467800a04c423386c308a2163a233c5c90262119c09884e709b2008c33680e90b92001422885490c71119e002845108cd173e00289490d9e20b486685cf0c4a0134a9f8a1116fe18c45c04625905a4334a7885cf800a18942e7949117f218c45fb47cbaa1e33ea3a6c659194106a60d4874d0ae61a748b4474d835215d233bc3bd034d16be28082c311e5069e019801d0f2a16bc15681a701d1190e37e80230a02)))) (q (q (ReplayFast.packedGroup 6 0x233436486010d361a649e488710d4606843a086930ccd210646688410e321b2445c837f11ad199e0ad837f0ccd235e36083b91516548a45cc3b90a310fa61b6821307d1021e34c80870fa11c6645c8ff28ccf1a6438c432786da199a120c327048123367f9800f1173170ca0987f112a622ce264922491472f5c32a8bde8b47168c9c8489b82060b4244ad1d9114d07b60f680e891271b0c414488d857a3ca2374c6a3281e178437445098e121422445d3b5286d21e643c865b0cb229c2441cf631c5a0a247ad487994ee1974565427584ea0a5c1458e9082b31b040ac43c1909a140a0acc3c102b20daa430c0550da1216e0bf853686730ce47604855996a33b42408d0a907b3e241f342a580b20a923cacfe11f32059c73f4791821613aa3bcd08f0ef2421a03bc64b00ed1d9e95587668f1749ec1fd85e88ecf46c437a475b90f23d3472f81651f1501c60fe80708e970e44653473b99264c1c393c1ef07151c961c488f3078517ce0b38fb48a4717cc2918e3688cf119c3928ebb08be426a392c46108b63af2070ca2901c228ba38fd0a52146117c761460b8c16182481a471b8d621b9c3c888468c97192c66b8411082a32d2325c413082a328a246c65b0bed101e32584068337066c24683828d9f1a5c34e91be8a6314c41b346ad95ae164456a468388a618fa340ca2b14661644516464b96ba00cc24a4227844e2c0a321c28d20dd17ce445816902ce3d22299c5330c5513f6a1084fd006d17b6019843a8bb73fe47c38eca8b6f16242c58434833f0fa40cf83e28a4741f472643399c9a0ce4749448d891a03a2286c50d0c161834848450da05618248194285850a3a343048e9489f347149b883e68967017c21d42858c160a1224dc45d207d109e2539500881b408422e9022870f0b0ca4c4365807a00ec000420581e60812197c1050125089e568848115d1083e84890330c1a4262103ceb506cd07ee2bf9308832b4d8c4318854825f1b04ad5406f85261892007c06f09be003a037c12f00de003c36481950a4630220cac12f00de19645f3400f80de04bc60286c9032a2f9c1e6806f025e003c29f8bef1212015402684b30cfe176c107812918261a1c8d18024832b01bc097800f0a7e2fbc36486591812109c5ef80b50822190c607914b105e1f9c2cb8ba517f504be0078545032a192c097419589f204bc03780550da220bc41c879d0f7a194c1b28bd318022db45f6820f0cfe1a1c094878b065d04be007806f032a13e436486550d9e2f8c47f8b650cfe04a4097419580de194c32a8be480df07ec369806f032a013402a86ad0d9620bc3ce84190e4907ee03780b281bb1a0c286406f832a1ab402a85ed0d9620bc41c879d0f7a01bc44a804c80df0e1c037800f032a17b435680550d9620bc3ce81fb105a1e9c02680dd063a2c4c4d582432826340457882071876341206ec06f001e06542f686ad00aa1b2c417879d03f620b486686c9009a2c4c12180dd0e761d6c4ca812f840e1eba06ec53f12fa081c3ad8cdf29ca3312037c00f0a7e065435680550d9620bc3ce81fb00de32840268caf12c232cc35680550d9620dc403831d01ba1c9c2f9406f832a01bc32c8cfa80df003c0ca86ad00aa1b2c417879d03f614fc340804d0cb226e44de874b0d5a01543658837100e20bc3f9879d16264f6c095812f00de207c27787272662103424d82270e3616dc97b87672485195e2bf81a5230117ce037881e8bdb003c2a28195001e14fc61c86ad00aa312c36585f3185602ec47084ef0bda310a2f9c6ad032a1b2402a800f0a7e30e4365882f0fce196462885491836050c208857f0b2e310a23dd3d70b2e04a406241958d9206541e6847a8bbb08d427d90248a83410c743447b801e11ec0ca854100aa003c35686cb10721ef4417879d112a194c2a2853f0bda2ea45dc85dd176117b627d8b550be617b2325c6c9079915062a0847b001d15063648541079a06522a0c195001e015429f85450a82194c6248c3f186a1776277820e8bb71afc195815109ad15069f086ad03365074280843f04861b2c417879d0ca654745bf45238d46156c2a080b4832b06541c3c545001d0656059800f00aa065429f90c7105e1f9c3ce86c90a92050c05a857f0caa0e1c5cc88d717364f5c0948206870f2c4c9ed824302524f241034195801e14fc1c390c7105e1e7402a95490caa194ca878b9f063a2c4c9ed8049025204ac329895512b2256c8638837100e20bc3f9882d0d5a01bc65384ef0e3e176c2ee864b0e2e4bdc3b28e4103290e1e1c38656884f1524007438780aa003c29f85230d921d6c32a8c2116ee308c2778426840f1efc0a886bf06561e0412b82550d46140410380e9068202c42f08b0f03820e1c1664781a792140490580e88eb7068c2bf92330e1f21c40a145238ca6228a27cc53f001d109e356831d107a4bac614420f817653220fdd5470099049e32986551475003e02a800f03f62a745ea8a1d024e2c8c213804c824f003c0fd8a1d009a049caa18bee824f003c0fd89090d92049c00781fb00aa2a74368882f10163024126865929023eec5f38685025217ec204935483f7003c02a86ad0d9620bc3ce84f913e207ec29189fe83f7003c27c8a2513e2015435686cb105a1e9c417879d03f60134525888300aa1ab43658837100e20b43d3882f0f3a) (ReplayFast.packedGroup 6 0x1cdc2269033020a3a1c07f8f130076042c80f80eb0152471c23e8fff056a4c1480d423f820a3a1c03280ff1e2600ec04b81091fca042c80f80d1019a36e40b0871102d225fc7b081170a521494815852f205e074c31284690e521cb43e185b111f64a3c2239027203640a41f58359047e017c01b4625820a3a1c0848fe50e2205840b48f610a52045c47b940088d303ac40d8082889b041474380ff1e2600ec08480eb08d2113481786252802261404089978a4a1c424c2c625205612fc226902f0216407c16d81051d0e019407f8f13012e04247f280eb0e52265c40481cd1f9d189622685278a4240ba226c4690216407c16d865f020a3a1c03280ff1e2600ec04b81091fca03ac26081d324721cf440491970e5a1cdc3b6844d2802269c31285271ec249e4793452782123f940e980ff1e26025c0828e87098203ac085901f05b611a4814806524721cb432f9197089a50044d38985019a36e402e85291f3614742938d6721ee043401b83fd205a4b6415a9154934f041408485290e21113674387fb0e2214a4226902a933f0ad498149978e561cdc394810b203e0414743806501fe3c4c04b81091fca265c2d8902708fa26761c2901a932f12fc25d902b135a40b24c2c0971d0e019439e8737203e471c7ff446982123f9423488eb83a6073c81785251f3511a6234902b097e042c80f82db020a3a1c03280ff1e2600ec04b81091fca03ac06892390e5a23ac312807f02c21c444bf8f6102b623da475c1051d0e042c40d901e88d3042c80f82db020a3a1c07f8f130076025c0848fe501d603540668db908d20fd487f85210a5214748178f9b0e2213040e986251ace344c08690f711d525fe7f28e870e2205a492e8f6092fb35a436f4973881217124b7c2b5016525aea4e80b492c7001484643c184aa095c1e049619eba38dc1448f6892b7059444a43cd8b1627241e649559a22255468883cd0ca6341a4aac6551971252643880b4928f0ea44a984c9188d251615682cc92871624043814281bb1fb406e4941816644ec49ec1b1265d10862b6916c87df0fbc24e84212b4a02aa49bc0e51e0d24d65c08a0f03fa2eea2afc3cf013e157a226d28f089a42243089028925f174c495c21701d1249e12d8db1124b29ec49293ed297a2c62492caf927da2d62341c02f0d0613f2491c6a322010476358833d023a44fa48ec31d072e4d62353c12d0d4e1a1e3ce87e706621a1c3fc41f58d8a1a8c0fa8b1a9227095c12a803692230dd435d837e86cb0d94040490b92162444769828f1d19244614c828d207d242e8398ea90522408a484d4a72a0124162ff85e12a01183e17c91f90c1e0d1c31f490380d6027425b9198909707240e2811925451996332884b16fe0924593415f8a8e024c04880d1003a057a2d9c1fd0b6519be243866e91ff08c40598709260655b496448f991f2116c2308e6690f71a441c7443389e61094219887a91f703c44d848f99fee117c73248f5a5ae120a44dd39f23f9041e0e48107038d17b600e85ec8ed3490444d80928eb71d6c291876911760a6414781631c7923ce032806b1d61209633c88248a5f40ac25e902e8857001486944299cae275a120c2af04810916215841f048a14ba043c429010e17fa477d3b51d6a0e222b1c2a7006e095c2b1424582b622e4122827e83c3164489b93d6820f078408348b98d8e22e2476c70b223123ae030803691cb2dfc0fe8a0c91af17fc300806110092336318859118f522f6047891e885f22f446b435b89de0d52125c35b085e092c58847198e3223321acc51f06b123364f0824d13e922e61948be8912f509424a48418b1204f458b87d0906f10545cc40fda65203f238cc24f2a890036085800c8cdf0c940ca46658bd6225a2f3c01b005e10ec5f845d181c6039433943d9829a003a179d0f7006d053602a82f30b1617442f3814d07b20f5ca03843f21ae0e14118840325b905362f382130ba21b241bd814c8bdf169c34a45e785e6174405d858b038a0c4c89d8385280d174605984df05e5169e01a939c85e717ac17985c309a50bce2f582f30d9a20bc3ce865311ca0132269c25b024d103e78b86111e6d0eee8508611206d0ece1368bbe873f169c9c843439476291c2088a2e81c30eec070419b805e066a0acc32902b109062f3824085ef0b9c17b433388b60d0a155c66f0bdd049e09382ab09a63eb420793c48557049c38086c905560c4c8ee8c150eea0ecc3768952855702cc2e88126843b0ea4abf87010d7e1efc0a981510cca0ccc1bd821d07cd049e02a81270cce0aac179c39f0ca632fa155c1270cce09e2093c12710822334179870b0d521c6445a88b9106e196488a82aa906f219c32c8a39298e3292093c841119a0bcc38586cd106e201c41690cd0cce1c6445a812691731c2c1898213117244ea093c7cb11d623b4aa49543024d23b652f954319a923ae189870b04260fa489d88eb17ca0e4c6178ca691cb194c32c88e5159d23ae32a94bf19d523961648be691c30db41d1814c919b233446dc653009922e61c991b921a50bce3f8831311721c3417983ad09b61e02466c667116e2e7a45cc58504361b243f8913b215e0e14939837a9083199c966477587ce4f2c1f14719834a1d84a2c858d0d224d1c84645b59b6237041448d34891b1dd424685b48ccf504c4208ff30e32)) (q (ReplayFast.packedGroup 6 0x3e3c7cd4199a05601ac0048f61000e08fc817852f03a61cf477e82d31f3607a442f408b898608fc6dc808b1d0e11e4783408b833240ac07981c30e521cbc3e18773000e08fc0e690292062051c819867911d60b7c80f885f243a022a0e6c4c3000e08fc1fb8473084213ac81785ad1e41070e07980091ec200f48158007089a02020ccc1f700123d840038fcf022207340e18e87007a03cc10187710ede1cb43b18081033208a4a00420383ee070c74380f300123d8401e8fcf039a130c003823f040616b4275845901021cb417741c38986002411f847909d617040e1430380123d8424c84a910a63c4a177c0091ec21d9492142df800e0bbc17d901f243a409a114c55721b106fe5508f9a830f1564a18418388e2062c049408b83d6409a004cdb913460022008c7fb01da4ab2004d03100223c4c0c3902900121164003846d20560fb43e38e870ff6209c39482b50f864d8481986790452407a008c011030e40a40048db9037e53a40dc81b3056a3f9436f92931f9e07348188675203e026481980f705b629cc19981828023061c814823f0022022c7438041205a002422c800705be3c4c3fd80ed093a4ab216fc01102e61494817902d001211b481584b7206208fc0458e87030e40a400381bf037206cc7f28fcf0ae603cc2ac90b913d6143433c88c880233e6c816800908b2001c3e3846d1d0e40ac00989b31e261f2487d81b30021061e2398009a8aa002208cd1f52061002608c90290012001c6dc855521da061c0b98fe51d0e3e6c079804106060204394917b24b63f3c0da81b325263c4c80f82df104d0c0e0048555030e3a1c08c862485ef0c743bf93da8233002411f830305ee10d408c854b09d61efc05a411980120464a0442f785ee40ac7438007095e3c4c252902d023711340094119822e3e6c08c8fcf000e496c3a787370012443424c85ed05ee40ac08d855521da061c7f28e8701e612bc30e8f128237001c11f8db90a961ae4046811b1d0e17f4818891f08be279217bc00900be49140a4c3f5079a10da004c007047e002428b81490a764a04275948d205e539c3e394010a7e1efc34041d9936640aa0c1d02b08de3a1a0a4c009047e130c29d84ea817301544aa4063857a2252008d25b1f9d002624c800903060042009c3f3096e4b543fd40119fca14143e385171d0e40a423e80f30082001c04087290e5645ec3e08063083640ac009852902923e6a004c53b0b0e145c9e98e87000e36e481492932062232423089e4800f001c0088fe50b8e02e4743816120620024230845f205240ac3a185290b163e6c0b28f610a2e27242aa4009800e00447f285c700123c4c05c8e87007603b46dc81d905ee1d0c24c858b01561ce439683592526407a17bd0332062008c0048f1301723a1c0768065012e00447f281611b7218a42868abd1192009c81382f7205e18e418783de83b3002478980b91d0e00ec07680111fca19e4264901f23fa0d6424c92ac800f002478980b91d0e00ec0088fe5047e116423684732062008c26c81d90cf2001c80f88c9204e0b648d382df856a08a615c82bd203623fc7ff41d989ba40a4815903108b2002478980b91d0e00ec0769033028e1f143e687370e6602ac05487d5093a0ad4483902d120a0974a8040b982c24b1a004c0111fca08a405c800921e23a1a004c229095240b424c80111fca06bc7e781b91ec204440de8db902ca3e6c10681d90a4a2534960902f204e407c25c855905b203d4004422985be00447f281b91ec206f411f8db907d63a1c01e8743205608a427584c309924a4c81690332062407c3048776845300447f281b91ec20fac74381651f360834292902f0e86078c04f903107de08a41eb83e1054a40cc37b850d258a409c48f921a87df00447f281b91ec20fac7438743205611cc81483ed206211640b28f9b0a4a14bc0d78fcf03b2078c01e80990222027c80f88c901ea173c7a192e705a61d4428643eb82c2490216fc0110b8e3f920ecc1d90a4a40ba11ec11711ed05b617a82b2810714a481540578eb205b2008c16100224b1c743401183ee01d43888529002201d40fb871107d61c9c1f5807503ee265c297902b002205a47b08711022e03cc0b0823f1b7225fc363851f297208f4789809f00ae213489088f70a7640a4a008041251e1f3439980830bde22f211ecfcf0a5e40ac81781d301e600ec08b809900ca08fc47b823d20524a3c1f7919705be40b21f5c07503ee265c297902f03a605a47b0871101e605840d98f132056045c01d83eb205a23dc11e90291366127494243eb812e07a408b8065047e23dc11e9029251e465c16fd19905a6217a008c325002108f608b88f700ea14a4a00401180223c4c03a81f7132e05a47b08711022e03cc0b08c93114e3f3c01d902f07de08d4816401180ea07dc4cb902f03a605a47b08711022e03cc03288fb03de07a47e785290a5e40ac04c902700ae027c6dc81bf002208f401b83eb05be111c8cb919905b20b9c80f92a920650b7e11f8db908b250042578936802340ac04c901b05be1c546ae91b7002600448cb878f225e111c15a9247280123ee0b0832512fd0c0e23b8302914f23dc814481b858e4c0a1acc81b0fa908fe08580ff020a407c7898e87047e0d6440d88a68c4b40a423ec461206111a6743902b089b117c81843598e56) (q (ReplayFast.packedGroup 6 0x3f540769301096e1f248cb90fb23223ecc1ae907f03ae3572025c6a30086177c467822f0552313412c4043919e3d549d180d9045e09142ff88cf045e1a6c4774009801211dc3024013a1ea083a008d07920fd00262a48053020a1f6a003c00708da004a003c0431d0e0044814847d009e40bc0048f6100863a1c00980671fca001c6dc81bf21f61cbc5db87fb01ea012c789404f8a42004a008c0431d0e004c0338fe5002240b40048f61047e36e4262804f1f36020478980ed0a421d0c8178499097207740df82df0e9e3f3c3b18186810312bc08c404f8a52004a021c01300ce3f9411f81828027019c7f28043002605d49634013a0563a1c22680091ec20044816902b00ce3f940038db9002626cc78987cd0e662edc07a804ba57e407a021c04b00123d847cd810f002240b481583f3096e01ac0338fe5013a013c3a787d70e6e20642428081205e15647e781af1e26010c05580f1015e1c4c80f82b504420a8cab6901a81033e6c025804f0e9e1cdc040808b01063f3a045c0671fca00247b080a1035e1bac789901f008603c40554083800e455a040d02b002240b41f984b70096013c3a787d7090a1924819404f802240b48158f9b0096020c4d9845907e612dc02780091ec2043c035809d000e08fc718925b2a5240bc7e7902724463ffc0248081090a1f6438b82251339020611f80a1079e0044040408380123d840878011205a0fcc25b8007047e1f143e487d721f61214718925b2a5240bc7e7902701420f3c040c38527fd013e7cd902b002240b40048f61000e3a1c01e8469010626ca025c0091ec23e6c008902d205612dc003808120521274789804f1d0e5004025928f01071f243e690fb0e6618bc77e404f80ce3f9402790f0810340ac0338fe501063c4c0458080815b16fca46408b802240b4003811a810712640338fe5037a11cc38e84c9139218a4818814300f1020686d8e8680cf022c0e98011205a00247b08007010640a402580bf00ce116423c846d1d0e40ac07980810e5a240a033c0832052022c008902d00123d840338f13093a214c39c8737230e04440df902a80cf02fc041808b03a6004481680091ec2019c81580ad120604cc8c380ef2801019e05f8011205a022c25c81d3013a14a40df8f9b21f6019c0609220826702fc04581d3002240b4056854f120504664d19280822302fc008902d011612e40e9809d00d602b439e40ef9c32070a060c0f30a8102fe06080091ec2020c814804b002240b400380bf1f3603bc7438529205650041ac40ef817e3e6c077901f0222406c17086792065044605f8f9b01de407c16980832052004481680091ec2028c33c903305ce409c0f7882120563864789849d2062214c976814681df08fc16c82d505b6409c80d9033014648f205fc011205a020c81480091ec2022c7c780bf1d0e080c789904300123d840878011205a12e4003845908de0f8481540bfa1f61cbc06080832052001c08c40838116074c0fb80091ec2001c05f845901063e6c0878f8f0e9e461c87d87470ee21cbc07780c10b3208042d690e31d0e064401e807f02660bfc282901f0aaa19ec9f940ef8116020c7cd80091ec2043c05f8459002240b425c81d3013a001c8b58d6701e6407c1168e86810702fc8718e872062117c04140bf817e3f3c05080ef03d2044462d8e8682230044816808b00123d84003823f00ca00f407980810e521f0c13382d301d213140ec40ef80123d840038f9b01de3a1c01e80f3010224e439440ef817e3f3c2398011205a43741148f13095e06dc29f854b028615a205fc08b002240b40048f610ab214d44c58e870eca43748c3817d0385029e41d85b10f25022e045902f0a4240ac053902908b640c2053d02f098e029c2dd823f09d6022c008902d0a4240ac2578f13017e43740be8228817f1134743408b811640ba056c0ef01e61504789408b8a4240ac008902d0012022c7b040a78a4240ac008902d00123d8422c808b8a4a26cc05f8f9a802300440888526802302b478980a71fca00247b082ef2052012c003808b093206647439401002104460538fe503a602b478980091ec2130c0778007047e11b429481bf1f361d3c7ba87370b5a0c0c27540ad895202b205fd0fd1f1d02b60538fe5047e36e4045846d07ad029e0048f6105de40a402580071b72029c78984c309521d0c38e902b08b211e40358e87206202b4169817720664b142868147097e1f8485c80bf022105de33a926c82233a1c00391970f9a466439980f5010a407c1528906815b130c0538f1309521c7422c874320560bbc81480a500123d84003823f02ee1d24915902f0a5e3f3c7cd811107c1029e0568e8701da029c0048f6105de40a402580071b72130c199902b28020fb4008836509321ca43e190310896143433a945909250cce0048f6105de40a402587430a421264817833301550f8671887570f9a4a3a1ebc4cb21d214242754359ab520202199c739230e06fe0048f61000e14a40df42ef88e60bbc26184a501161c747f242ef894a53ea16fc09700123d84003823f021e07748b58efd05a61d3c00c873710a63f92114cf9b040700247b08f8f0e9e1cdc24f8852833300247b084a906063c4c39c8737012e03bc8c382031f9e066429481c28407001c92d8f9b039b05f4963419980123d840cc85250387) (ReplayFast.packedGroup 6 0x555c63187030c6203ec5ed83971912544c2b5854318f631bc6408481185e46eca1a40fb81f607beaab819681f718c464586a9000a1b2c0f7882f105a0e4c3f990cd287e064c07d8709190232243188197014a31ec46685610c92524207dc1ef072650fc0c986310d520014365882f0fe6065c07d80a52a06320463d8bab18dd00a63188313215e516401481f7113a31ea07dc1ef07260c9406783890716067449d82ad1912195407d8c6283df18c44b181e71902137c0cb41e78b1a4ce446641d9858622cc33e41d7879a075a0d3c4c9034d075e4a984c923fa251c89d404f8fce1fcc0274159877e21c40ac818083ab2e741e688db1771021e04380b483870c344a241bf86260d5a0d4c79d059106662078f40832337fc22e8df6830f0dfc10341779ff63fe422e8e6c82eb0294a9d406780ce00260bb800902ea236c50686d3030d05de004817682eb02d40ba417782ee2834abb80b4830f01340338a150322061c0cc4067809a019c0ccc655140906460ba804d0322282438181fa8323282c2c88653141a502c50791ff2965061e5038067142a282c20480a51412060e2c88b2a8013151c0c18a1311b62834007837f0011060e46d8a0d11da22dc50241778bd605d646d8a0c82934b5c8ad82ca828f180c108800e826704cc25c84c1216d04ce85984bb21750496928860082370a2c70841199e1e3c5c1448e2082271abc42c4111874e0f9a055ca9f15620e5c58340a581561c2405280b2815f14344e840ab814a02ac0574101961229fc536824f153503e64fb8afb16b609245e240f182e608f2077c9251b4d005638c801481831b7c05fc691071102be0d2887b161902ae2be80ab014a02bc36f869119760ac411a9169043102be2b68234815715f405740a5814a15f405580af8dbe1a3c5aa40ab8db202942be86fd0e12386c05d80aa814b1774244856d014a15f41e680bb113e079c280843f0806479a055c57d03524a4c4a284d6811303e44254083855a0e941c6406780ce2174469406780ce2174041877b0112283c50086fd13c60dec1368007018e0f8a044c083001e284a041d11109c621740a98374810309b40034067810213840338a12810302040078a13261e020642e888880cf21743bd8a0f0d56001436588390f7a019c18b93c51f5a19dc376406794060bf41e483930cf250ba029d5731191013e277847a8087014c4b78b4310ce3324021804f0d761a844b8832500ce222c1538083072650fc1b588d7199a047c2f085630101020e4338cc90086019c665804f00a60dc45228ad70106151c636887f00fa18ec7604083809e25c41da83b7199a195426b8c9c80cf25bc5a1804f064a219c6648971251a502ca0983f90486020c48982c3024a0e3a029c04312f2013e56b896f1686010c5f580670e0e02246658c1f009e332431a8ba7049a0c4c02995732005013e4b78b4317d62b5c0448c1f1996010c0278a450a8e31b431d807d054e0a04749808b85e21da2027cbeb0112307c4b78b4300ce010c0278373000e43047c482ca8113010c2a38043199a194c664940b28261e24030814880cf21d4044824300ce010c38186b7102d0226021870317d6504c60f95730c2e001a042cec10be63fd2041c08312de2d0c0218ccd12e2194c4e48cc92816095412b8473095a07d2041c0430e06014c0338083064a19f426483a0810725c44698bc88103195464e40679866332c56b804317d61acc60f8067174e0c74a8e87a10f3620443d3833d18760e4c66890090cbe154c6368ccd0c7624fa033cbeb1eaa307c1ba800680a725bc5a18053128e0f9a029c05323e6010a029cccb15ae2fac7aa8c1f009e2914930805318da18ec03e8e9280a7151c021404f97d6307c7aa804306e6001a021c043009e3322021cccf00aa333c333824300862fac5898ba6809f333c1ec80438086334466688750caa1a8ca448c9c808700641928ccd199e0014366883510ea20440218ccb0cc21cfc215826507261b1c28c837f06c5010e351832512de2d0c4b894130bbe095446b40198e16333443a86550d46435c64e401593f6283412489ec80270404425872301120062004c0430416233c00485470d46116419b88b9000e004c0298015000a0c644aa860d0106013c54980811e32385c794916100ce45c401b872900720174042853b000204b456f4083808622e44678013002a0c6448986c7220e3eba040c043001200540028007066e17ac22c80811d3245843c188130c8d020600a80050bd6116449640678d8e08cc29890f6802b014c0218007066e002422c8eb7009e0054796804b20a5014e02188cf002622e436386a300b2213443491550bea52e41b34015809e002475b80430416233c0098007066e17ac22c823123c60914796908700761f541c393230e521cac833909522e21f0416b8271002a107424c8904809f013c0ae8157008600244648013117214b41b482ed0301013e02180130d8e14b41b340138086001c19b80090142028c04a809f014a008c7968eb720a642547ea80ed05ba004c0278fb32132075408988a4809749943ea40138012010c105804b000e013c2948012809f036c06c804304161f7c339404b814a008c05188a9139626944644043919e002422c822f0086181c22882a9066e23cc02580a10146027c05280231e5a3adc8299095211e))))) (q (q (q (ReplayFast.packedGroup 6 0x246c09b882f0fe6000400786c9012a026404e80b3064a250c1e689150cce4bdc12b86e9122d04de43080018002275432989c1079a19544b2400d83461c3a000c00d0a860002083c12d1239020e83d8fed078e418a000c0010165006625489b48003555c2a595132942006404b81070002027404d8f1d09ee0e14797813d02864e7c7848083032e04dc79d4197813a025c37184c91e7d050e00c8097013a13dc04d8f1d070a3cbc0ce9513012a16ac79d89c90a02020c0d88f231e120f1c48b8591123104f627b86a1013a025c37d94dd0dbe06c47848137826e21ac32a8880826f027404b81630a4a3c02083c019047a13dc0da89c881634bdc4ba4019803202ec058810712b2194c4af41078caa19644de40b18e0615ac05b80bb0132027404d823d1fa20b1c467895c810725a432a89d880f707cc41f4019836e2722006c0190a86003400c8585074e0e9497c86910bf100364788019043644ec00c870d05fa025404b809b118e22bc124807b06360e2c1c4819d05d2003200cc0950132027404180b11332041c443813713024bdc3fa912300321124478890d0426266c457951f118e0c44185839e8033027404c8083003202c44cc813713024bdc3fb884913ba041c4438327121a30bc1c98213227602ca09bc0830162275432a8cb112c9041e04180b1133223c408388b5130102c62a580b1026e1c1c350853d21ae252c32a897a826f04dc09e88d50b16264209ec09d01322dd4208854711a104de04e809925ee1fd43f48b750e0e1a84aa690d710d610442a388648163152c38386a111ba21cc29e854712da24c409680b121ae253a058c09d012e02c200cc083135e262429e854b03aa006443b8107825a4cf207ec54b00cd02c6208850f0fc6128a041c57f0b46026404e80b3034a020c5af932f263e1a446c49169099a20fa050c70b04a624ba01bc6a50aa9002e45a8037001616240e380bb2aee056c00782a91f1900de29f800b09e6210409b8517116a55dc2c4853b02864f840ca80fd0a7222640ad8107038a02c401b948d216100de094800f056200dc1be80a112aa18cc9408200820f226c07ec89f0b8a18e411a40a1805e1b0c4318453080d02365af8083033500de10c8c1d193232145f0891d1729002e00581b3027a14fc2c488990a76056c45a8037062a0c34111808d0a7a050c2c0800f06ea04a4050891f0586097c1198724814308445588b0715e62a4c48e8a9e806f002c0d982d1027a04dc05082c5006e15ac381853b0b12050c2d3400b916a13cc3e885890a7214fc0ad80a10a76002c15481970a7214fc2c484f3017603f408382c4832f10e40cb91cb020e0b42005c53d09e61f44007800b084a3e32167c0a3004610a2162d1e505a10ac65e18c5314c2302c67e891d1a1d0aae4588081121d065601b85cb2ae1056e2c486a50d8e056c27990f70552472c12f415b8a7e14ec0ad84f30fa216240ca8325055213cc35282ab05a2016c9b1843f08710aae3529292832f22b43e8419582b60aa419286c709e61a940ca800b2426065c2f4419582b613cc3e882a9064a1b1c352878b2425056e09e93c90d8e13cc352819502b64544460415b82b61b1c192836b2426417c352851524fa1b7a0cac3252426056c35280350bca145436f819520be1b1c19282aa832b0c9490985e5006a115a0add3c905520c9436384f30d4a056c0ca805f07f610e401b8197a75247ba0cac15b27920aa4abb832509e61a9409e85290a4a0ac416281950ad617142a680790402065a162c3250d8e1a9416280bb112d0b160ad82a909e61a94167955b0cde0abca8342b1827a16240ad82a9064a1b1c27986a5058a0d842b7857b2a0e06cc9d482ce8557115c93e836a855314ec2c495770285061e0ad832900621b1c0c38c5e854b178495742a38fbe548c3bd86fd276a1b0419283b929fe14941b5428b8bbe557a143c0050da1094e10483e6845f358c36f411b845e29f208cc1190236383c1488f0c82370a5c08d40d5863a105ca98409380d24c5a048c0930122035412940c7818e20f2138cf8526fd099e3e5950f2021096612c82671fc60a547f4426785160a1c7f542599fb63f641478fe0849f10347424245861a19c433e411d863a56141cb9479050e047211fc41521a108f64e482350afe21f2114c4230b4d009693f8129004a090cad842258d461bf4a2c40dd849a0cd411c80dd0f45086610c8a30844316b405941d78da6075a10cc2190ca600a210cc655079a289a108c21113da194c4f842118da6021e04387030d46435c10840878432021cac189f2810f1b8410c8857010d0866107821193ce19544f8420f89ba15520bbc8f902ed082e41993da82eb05d4a80415f82fa057a103c3290e8102b608480ac8407216c2aa420188b21de2037c03f00dd07ee2ef86a3054e049444984fd064a1a0a0fad537055503ee07d8ab30caa2afa0f3c6d3005103ee1e680290ca62afa067c0050d9900a606780fb1832079c6458c890d422e3c38595130ad607d463d8c6f0fea1fcc27787e9100600a43fc8373145d079e07d8c1906261c2c3188c8900aa1b3441787f30ad631bc0fa869103f6079c640870d074a0e9c2fc41fb905a43343189149162a0e4c4bb8c7a83eb1c2c2b58c6f28b254140fa8c7b0c6e318a0fac9a303ce320207dc0fb078a07d40078c8a83eb) (ReplayFast.packedGroup 6 0x29e00080a682db0004941406f800201ba0acc00104e5032e00080ca828f000430d41458002359a0a1c001284d04de000922e826700048b5412f80021d12091c001101104860009198802f000400b411f823e03ec1268144823f047c4178286823f236c3298f65025a1604639410d87261dd2040c44f082620da02cc4d509c2043444c86e100b211642a5811f0212042c4cd8080821b167c2a594dd222204341dc8374823f13aca46912c821b1b8402c8459021a5374056913a821b0ea400c40cf85922b52040c0190d6a1bec329808080e7092c11f40598032016403982690a8e02c6676865319e50206067804c80e71bf43698073010231fc60b8c7d01621954a818c60816331e45c686b50dfa31ac353854b0431020636980b1010202ca067cce5188633143538a5481631374327408185161bf4058957301021ad49d3408192aa2ba41bb808117f9030e37e824481630a9c37e88d902b101ce03984e7075255fc0a940738da624cc3bd81d7016501660a1807300b2199c5c680590486248c02a82a31626228a039c14300b23fcc26c84e723ba254c1d881a710e101660398059131e194c4ca407380aa01cc0a68ae317ee52d45d8831d105e1e74ab085c3169901663808059075e07d47d640598d92122a00cc01919de0f34655865519e9012e136863b0352093414e402b83fa04b401087592649008609686868033194c67a4003819e02c433c852b097a12d425c80210a520ad400c802b00060164025851f0c1d012e2c684b5097a12e4010852900320ad4015800300b205fc025862b0cea030ca5c812106921d9c2e840c3869a098c09785d10691012e25e858d096a12e40108529056a00640158003138e01d44858929018620ac3c68337023e04348259073009641aa08fcf371e363cc4020846124cd043625a84bd09720084a0b84990a520ad40158929018600ec15c9059026e415202ccd4d1b960ae46eb402b85ea0acc01a8497014a1f7200cc2b520c200649828003111a403200cd061056a413c4db82b700324032010d08b0a5241c4010802b021a0484091811f1fae14ac6fd82b50d3e447482b82b91e6a03fc923923d214e427c94c90b50eca1cb496d40218a5241c401081470a5241c46fd82b50a3e14ac099905705720adc79a9013013e016417941338a56147c0bf91b10a5237ec88e813306922bfc0ae89a3032e05b459c41978a8e0df41f386db224d05b66fd867521ad051e2948dfb02fe0ad428f852b0a7214ec29e814720ae44741a4955b167232c41be41479bf60ad415c82b71e6a404c04f924729ea1a549aa4021806a14a415a851f0a5600840b69056804300846fd82b505720adc79a9013248e0a94934413383c61ec2058c0cf0a52033c0a382b50b1a130425e81330006065c79c905b05720aec83a84c1097a424480b8929215a42f423080b1294e0972058c4b5084e12441ee84dd016203ea0a3c58d098212f40998197096a0ad40a39091036e125c0528490836f00d401984050566038c1a441978a523802067c4b9097a13040678fc91f86051e3d680a529f5033e06782b50b1a2b0c25c86791f523f1c14c8196819f12f406781470cf23e9a0a3c2b5028d06d602a8924826714a40994197832e3c049238fb908da3f1c23080fa832f0ad415e82b91f2e4c147d24147828e3e8c98280031f2a0af477f4147856a0ae415b8eff1f2a006602c8018826f4ab496d40cf87fa1f7405287ac8097118402540b1897a130425a952b155202c414883d51f4214a482040b19f9a14a485e40a18e6a53f204ece931da6184476e409b898e07b204cc4e710e213641354097875a028204aca69012a194c5304095812a0f3452040958caa29a2027c04f2689000604a8001012e19644af40978ca60252000c0950ca6000405883c5001e026c4b788c3012e000402a86d1105e1fcc04c809d25ee02944c9409b813620bc09b409b8fe6160c04c809d014a264c9a592f70d4a25ea04bc15b12f5025604a80970132051c4ec80b100020f1400780cf105e1fcc4de809d0da602944d493411325025600080b1078a003c04b8099028e2764067882f064a1fcc4de86a300aa025404e86670da626a49a08993034a255c0d18b0d1faa0d3c1e040978002015404b94771029025e0a381970fc206d404b865512b1025e00080b1078a003c3628055013a025c04d86a30bbe504c13d8325036e225c82e881b1e7906de2ef81252816504c351800101620f1400786c500aa025404e809b064a0fec2819501046241720dac00101620f140078147032e1f840da89c5036e20bc06741b7813202743f980a5131a4bdc9a089750b0226820dac0010d9225aa0cbc09d013619444e28655079a25a20a3c00101620f140a1c2a3001d04f636482a3043902c609b813d028602c43858001012a026404e8097013602942bf81a5265e34f43b086911b12360426689771fbe051c1638c14816320bc3f98001013202740cb88b5036a0534058898c836b1c2c04e809726ae545c1d18801070e169c1f381751a9e24f20cbc7f30e16000404c809d032e194c4c9812725ee540c4bd41978e16026404e898d25ee15ac4ba41438286065c7f9419b8ace08d20cbc70b00020c4c3648095110a1dd405a83a5074e06020a1c6d30d46545c1d18940827b04f4369891b0ca6248209ec9210ca6)) (q (ReplayFast.packedGroup 6 0x4d400380a3013e008c9de80331b6237346a9802705761dac46288cb117e19847034007800e040c36e86d90026007c0188d6f0a220bb4060403181ce131c410884e803f0734003401381ca038c00381350dba1a945548015003e00c48819241002500c607283e503e613fc427401f800e04d400a8aa9003e1a2c34886a107a20dac0c7837a802b1a840aa815d06f626fa003c01f0062001c35081350d46096c40e837f124a042c345869126f60d8c00740078d4200c4351813504b60c3c00f86dd0d161a443528007002a02544928d211b4e4e841e88d8b06d605a40ae8d5b01e24fa46d484d7030201da00ac031026a1a8c26986a10d4a137c10740078d421a8c12d86a506f634a46d38007124a040400a8289029a2b642ce8a8c8063007c09a86a30d42058401883c5061e0c5cacb815304b6152403c8d350b6a36c401f892501f2379c9d08d9f0e4246b2018c0310d461a844ef854900f100ce09a86a30d42008c9de93e31b6100c609a8691003e476c1768c5906da477c351825b02ae0cdc0b086a30d4215240c480791b8234d46b48db11aa635f4087806c803f04d401993af05d61a8c352828304fe007c01880350072152409f804f1a4234a400a83512742346c2898d1e809f152409a805b000a013a02dc1350d461a844928095103a369c6ad816902ca0f6c1a88d6a809f0bac3518de71b620d449d08523002900e635186a10d4a007403c843b1bee34d495e845d1bfd00ce1378103003e023c2a4910280531644027401d803a00440f7401d807200740f385eb00b60f6200ec05f005200cc01c8029003a02d202fc03901be02f43298c8307b20134143882f0fce1e7440580550176020c639867f00be5322041c15b07b1017e283802480b700a408f8545043100e600880290ca63252019c2a3016900be0138cd70df61a8466a86df0caa162c64f4027803a009c1dc91530a31009e09e86c906fe10ba00bc5d90bae111400b401d827a003a00dc285013900467f98001854e026436986a300a6006c00880010d2e1a6c192832d0bfe0dd4438843311ce1552000c00122d21a8c3698099054e014c00d81fb098e16ac28083a1014a13ec48089090aea27240d5870e8037028c00d802f01b2121c05640118a96014c3d7400180a60a9c04c86a30022121c19288d70bc2177c0008913283600742a58082803b061c2a392bc80030a9c3518011064a121c46b85df11de178434c86d302b61b1c11a805301320ad44678605081200cc18a830d035202ac01c805b0862017c00e80af26a6311429b8c2d043e14040a08979069a009c0438823023203ec26482770002035c0fe8b8680031b4c10c8001016d03ee0e881d506be035e096913112c21fbc3af816b05220a5c7ac40878da6021c07d80d715e2195456440fba262165c1c18a8881af1f9c401932b154619545574027919e1b4c06b80fb010e132438f802715de01c455640d79046220c2648277004e24d409680b7947a195453240af919e4af2055c011119e056c1e6895c806718142ef85e105a24af402d941b10990046153801126e20a04abf81fa802302640078053054e00cca0988cf0c02181434c869b0d261784057830d03524af429b840b0e76152c0bf8955123e02ac00840af85960b4495e82ad00b614dc205850a8067014c36980b727be07ec05780e3022e00cc06b4117a7be095c04c80531226068443640af80a6026400780b727be07ec08b81d90e060ddc4aa81250cea02bc23692bc824b00cc4a44117a7be07ec12b8053054e026436986a30e4a02b419680d7845221c454c89c9016902de12b82a701321a8c18682c30e4a1a7434b869b0bfe02b420f83f50a6e102c1c68c930a9602d2056c7250d361a5c41484f501ae0f0a000c63b0002009a041c69b210a1a6405a88710342081a029c6d30dfa030c11280530d321a6c34985e10bbe421495c80b701061bd41de83070302140495e84d7027603fc16882cd12260e1429b81170381020e84286a3291e030c15386d322d2398c0c0850109620b4412b862c80a7089404c82a3001e030c37e86d30bfe185c0a887bf222252a409281750cd2398cabf81810a02438c26b8053015a020a0bad111059e0e72092c6fd0546026430b91110f7e1afc0a880c3054e09f409285ff0d461bd48368955055606dc280882907f603fc1c082cc816f1bf433e86f3072a1bc2054c0a502ea08d4a1286bf0f2d020e5588227010502668ee809903f6075a04cd1dd013100362bf83cd0019000633c95190f2240f40cc809d056a12d40ef8065007603b40548735024600041739048804f182c1dd401d864a1a8c00e8657281d00760f682570cce007400f8197090e1a8c0e281c7054602dc2a182d100860bf44e4870311b221c43028565035207d40d8943f004e2fd20d8c1b1104619e40fe8277149629343308a4883eb010c4f48ae10d5a11fa0f6c48703da21340fa8201090e07b44268325032e06841c781c70e0607642a3895c8403121c0f6884d0bc2178c0cb86c90682061a0fac1a12a7907b619284870d460a9c4024197832e095ca094197864a065c2ef84870d4613f20e3cca30caa33720e2c1c5187219541e68c20838b30d43298c38836f4ae437e80e90dda19f417686f2835343ac1168604834f40ec24d8e92832f095412040938ea2254a000c0010125) (q (ReplayFast.packedGroup 6 0x1a4417c80150062028c04d838a80631b7400184c70026139427380bf002b1bbc17d807a8027004c00f801d002a1a8c3528013006600c45a880071a4e348414a8d3480671a8c35284af086900c635286a3086a12640098b511a2e001c6938d2105a2011416b82d51a46237c692401f8a42000a009c0030a42004c00e86a30d4a10d400f4013803a007c24c8003000e1a8c35086a50026375c2dd84af0aaa35340b08031112a0ad415e82151b5500c60038dd7052600cc6d5401389be1a8435286a30dba179c00e845f0aaa05840018525000e1b6427184a5095e00fc33e8ddb1afa380c1e784b71bde0b640ed806f006636c2001c00300621b7435186a10d4a013c0098435095e137ca4381c8802700c40018013006a00e402d86a50d46007426f846108ba001c36c805f0cfa37fc216828d052637049438db080bf001c6ed405b8006007401a8031002600e4230804f0dba1a2c35086a50d1e080c2aa81891b3e016c90c928080b700c400186a10d4a15540c4801d006a004c01c84610dba1b644be801303a6000c35086a50aaa0584018868f0d16080c294801d006a00e4230805b00fe1ca48bd8efd1af9016e01880030d1e1a2c35086a5040614a400e8035002600e42308d7d0932000c018801d006a004c01c84611f1e1d3c8c3873710a6354c00384a91bb6004c0e9803501e6019414682931b621a8c8f1811b1b6a36fc25c89b08073013c00386a30d161a84352868f1baa365c01c849909be080c2aa852902c206246bb8d651f1e1d3c87d87370e5e214c11b91a11a9636a408d8dba8073013c6cb868b0d421a943478039040615542949281031235dc07f8d651a963e3c8bd80a0807300e402d84b929f637ca02dc04f1b2e00e42948d7702ce136c27480071baa007403286dd0d461a84347805b1bf237dc0118299014e37a417d80e903d615c46c3859b1be615644288d650312025431e8a5080b714a46bb81670b5a074c0038dd501ea019435082db02461db402d83c52ad500e600f801c8027000c00e8031006a1a8c34586a10d4a1a3c0098d7b0a52080c01c8dfc802738140038dd9003a1a8c352845f08c20a646fe8df5009e25441fa84351b3a3544a61849902ce018a001c031006a001c36c84e708da11cc33e80031bb237d470280f525b60a643988799109e001c6ec806d1bda0b6441d83091b3a0f141064003800e1b6433e847308da139c22c884f028201b40018dd51bae374c1f684bd03be111c3e291970ec6004c079803f1b2206e40d78d61243e360a009c1df00ca001c6ae805f1b8a0d4496b400380ca03d400184bd00ea37dc6f7928f03be0b640094075897a0a6403a8de9251e485c96d4075897a03d40ef82d902b1000e07a80651be237fc6f592db03be0b643968a7300060482036d597247900c601a806d1bca00c46c9807509ce001c6e880650db211b433e8de71bc2008c14c84bd247a029c6ee40758062364c6f2806d006a1a8c352801d00ea137c21a8ddf08ba14a46f04075803a074c0038dd101ea019436e86a30db21a84352803702e614a40aa94e3045e378422e8ddf086a129424c802d09ae378c42982d327321cd2018c06d041a001c2358179000e1b6436e86a527d200c433e406d909e11b400e803515d6213c2368035000e1b7435186d90d4a35cc6e88ddf12a20fd421a94c31a8e12cc24c8da7045e0a4c15e895a80c7018c6d7403988ba137c21a8df4806b00d469986a30d421a94427844108da007401c84df0a8a10d46968d2900ee0dec00282870fa6119201cc46d1a361a8435285551a52058423681dd000e349c02781891a3e346407b8efd0eaa1e648b180071a4e1b6433e8d3500da181c33686211a4600e416b95a123260c14690899f1a4901b669a86a30d4201e201acd33000e349c36c86a10d4a19142948d2f00d612f4036855508b2139c26c84730cfa34d46968023251e48f43e68d2b05b2077c09780f71a3e08340f1875107560be402a80351a4501b635186a509ca137c00e8435002b005469a405f800e077c09b812105b236da02dc1d30409013e35086a50b8e43ca01fc00701ea03b46a24039800e0a441478d26806b18344aa403380c2001c35186a504b6169c96e843d095e0b12018c0070db2067a016cddf095e351a00fc0750322005600a8d791a5d005622d845f1a59004e3e6812e800f00543458013000e1a34294862a80270054009801f000e1a2c348836707a2562200ac01304ca0cdc00f83c505fa1a8400a83d107b60db41a8802d1bde367c6be81d100620254108814b050e461c41a87710f0e053c14f40318dba1b640b381631a6a49c44be402d802600541a8801f06da0f6c35186a1000a025409a825b124a362c6b6816702c634849388d5a802b004c6f38005026a1a8c350825b01dd004e351813504b61a840098de7036a369a009c135003e0c5cacb830f0d1a001c5c280e9002a072c0a986a304b61b7436c86a107a20f6c1bd81610a8a152400980551b6235f46cf8def020203e453a847504c20e6c267897d1a6a043c079813280270074351813504b61a3434586a10d4a249400986790c4e47142dc802d1a4211846d4401f803e04d425586a106ee1a8c12d8da7124a19940808027139e03e41cb8ddc803f1a2c34886a1003e0bb417594f8803f04d4a8c40138d461a8449340078d46) (ReplayFast.packedGroup 6 0x3e1928032800b003c00280010165003e3698005807e009c00280b300be013c035800f00961c2c189857f002a09e400780550d920434a08406b804e02cc02f804f050e0c9441690cd00f201ac00a89570afe06941c9930b263d01e6002827880d720c4002859116fa2c540058cd50902327a02fc0b304ce013e027805f001d0016002800b083100161ec803f00d6009c002807900f6194c32c8acf1856013414388390f7a50ec094857880f7194caa7407980d6005432c8653050e009c2f5832504ce32fc2c88b151941001603581270ca6001432c806b19410016121841900d60014143882f00f2105c32988db1eca04b44708a3e80f3194c8a3804c80d7106402f83d880c3116c22f8e8b051e3a9a023c0611d563a4c16b890b1d9616ec263948d0e3a03fc00880eb117623a4023806b0906096c2d382b52a023b6425b849d02de073c2928e4c80c3242c00e848308be117400880610c86069a030c061251101de208801c80573e7c1664025804a00ac629801919fa08840378cfd178601e404a80151a1e002c03b8cd7025a215499d40798056314c037803f01661c2c01d8078805700ac037c1ad1f1900960128c5300de1bf4015cd0f007e00aa03ccd0f19fa01e41098cb513860c4c03d8015116a1c2c89d8cd702220e940c08b35003901ee10989c30afe51d40d181a5027202340ca402b805601ec059402b99fa302c03c802b02e207f4530402b981614fc66b816100fe33f403c913f02e2211442381f70f3a1fcc3d58bc3067e4f6c8ab8129262a00aa03fc323072e302c03dc05f1f1901e62d6858d2672032203bc02919ad01d6008825a80e7255c00a4003800614ca037c00328b101b6001948e80d3000c12340658006187a02dc00308010166001875c8097000c9974045800650aa020c00307fd00de0019292806b000c36f403380061a7a018c34711f900b62be8014805751d400a402580060c8200fc1a5002900660018890802b004400f854b0032005461f801500322a9c00a80191442009400e807d00562f4400f8b7b06ea012c7398c40803300b4012801d003e14f400c802b0022016c661803517620c7409684112a6100660088019005a1964528402d800600b400f870721ae326c00f8011194e00945cd801d0a9628dc0188ac68057007c8f98015004a2dec00e8aa700322884015802d8a7a007a015c1c5006200da00ac015005a236c00ac0150033152c00f4015807e25bc00c802b008a01640058033008200545fb404180ca007c2a3801d0082016400580310cb2555c64d40658006007c381865921ae2b1a031c31d072e1e7a02cc02b169a010400f85470a7a00740398b40808b150c00f402b803e00ac3828fc0805717ac00a8019003e011429e802a808b17ac00c8045001600ca022c01500690066008801f0032016402284e12955011600f801900b200446754041803e0194aab8a3680670c741cb80330082290c02287a90f6e211419f910f07920f2c85582d70b26051408a810f1eed01161cb879d2a3a4f6c0228129025607dc03183c9057e27e499f8a3700cb195452a406383fe07e418e87b90f6a1eec3d590cd100e0cfc88794b7240e0b940994045a7b604aca8e8049048621bc1cb86b1063a05c437c83cb0b2a08ac3dc87ab067e05b427883f10be2175c528941314a501061cb891d227a04b43db879d0022033c6614033872e261c0218a4f160a04b43cd879d05ee43343db94b721560f241e582e503a6130407b80ca80572c7c5a089f9020e2d2a00ac03f002a01040088033003e2b8c3818b4d00161594661802b14a100ce019801e80832d2c0008ce2804b151c00f40158006007c00882b50e06435c00a401f808a0104007800306a600f40128653003e017e05d81c3064a121c26b819d076e0e2a012c003161a002c00189a300020104143882f0fce1e74405800500be33ac192804d015233144b9802480bf000440f4045808a016e160804f80065412022c04501323fca022c00300820114a8284d2808b000c15a9505003e33aa020c011016100fe00189a2807b000c586403b8006435a01cc415003900de0088c3e806b00445fb40338a8e0072018c24d047d00b60088bb0803f19545998001194d00563a583910cb62cca009c7b30ffa04bc0a180690675001e001855b0165000e019800708f2000a003c0032086000c0038013030a005484140138026005602780068027000c36e86a50111001e00184791bce001c3508037003a000c36e86a30db21a940098de108b6377c3e390db02fa15a41178d931ae612640168f8f25be214a009c0070d4200dc00186dd0db213443e3818b02fa04141178d931ae613ac7c784990e9e1cdc42990431a8d001e35186a10d4a139426f801d1bce10d46ef80550c95000e00f80130006001c36e86d90cfa131c27284e70029007e348838b0062000c00f856d02f500c6001801f0ada133400980070d4600c416885a709ba123a018c55d0025007e00f868d0d1600c431586a1006a34bc691803b1a6900d601a8473002500d600f868d0d1600c43158039000e1a8401a8dd71bb636dc01dc60d017100d600f803101ea00d46de8dbb1b8236fc14c81f0807300f4020803b1aca06cc6a540358026137422c86a302620ad49664033800e1b6433e4031800e1b6433e801309ca139c00184c70dba)))) (q (q (ReplayFast.packedGroup 6 0x92055c0ab0049016602c80248173098401240b786a20092052c0a5004902d61a5802481670d1c01240b1868a0092025c025009600ec012818d0b8e021c058401f83260d6c00f4083821203fc0e04065868e0192006c0050031001e04d803900ee020a000c00d0001000e00180068163000c44d40af80062442056c00311c902ae00186168153000c33240a78aa20002052c3710001028e35d800081431c0c000409f8006314204ec0031555026e00181c4812f000c6124085800630aa041c003184d02060018c4880ff000c511406d80062892035c00316fd01a60018c4a80c3000c557405f80062f4a02ec003164d01560018c5480a7000c62e404b8daa0002023c3b316d901160008053139100b60018375004900ae01f81d4804f152c0004025a8aa000200cc0011392162c569865900222bea00ac01115b1002e3298bee800700042a180012aae002c05980010022000c01683730112254c0158313002a09c47c28019004a0f4c8d8875a804b000418989530e0e0092005c001002200b41b9848d0002004438393e112a60c4c26480270106044403f800a804f254c336802701a50066000802d06de1df200ac001062600b4015800306de23d43f84003800200b41b98015011208440028011008a555c5658ac515a604b400c8ac90cb629c40238002808b19540008045002a00b41b98211025a00441b78a9d01aa2bda023c1e100a50116044865515b900de01c80dc805b4fd40004023aaae000200ac0370002004400280fd0a8e01ec02280230a4a147c2a181d50a9602248f9815f19263b6c0238ba9178a164400a802d086a2e7c03b8eca808f000400880fd0a8e01ec0449557086a020476540458002008c29480fd0a96151c8f9815f192600dc03d806f00f200445df863f00d200040028011178a02245d485250a3e150c0ea85472aae10d45cf806100ee017c2c88ec8806f0004aab804d0caa2a12011c0010a8e1ae402a802323e64fdc01b821704120f6c050805d01ce131c2648537008a026c008804b04b6163c5478033151900de02a8037021603fc005c0012aae004438383e70a8e150c0598bf3008e0abc0054037800247cc2a385430e0e017401b84f9018e08eca2484c92aae13aa01bc0370002151c2a187072aae420202ec0010a8e150c02e40378002151c2a1803700bb555c94040378002150c2a38679004601b405181d501fa022431480110626555c01b825b012e5234029806b01f2164413a809c80ab000407e854b0a8e1ae404f807b00aa085c96991f327ee028475780e7098a1324022862900360ce45b74055800203f4051854b2576151c04f807b0a86075435c80890e0e47cc9fb85230252029427c80a709060f440368679010a0ce476e8b7316ce1b8c0f08edb00aa01742e940a78002152c044801104e102960449386814700ac000409f8002152c963809f014600042a58089299a03f42a38707014a176c259954119e102960008089150e1c1c01c8077151a550454240a38002027c0dd8990813f000435c87070dae000407e8523013e039c050c0010a8e150caab91fc813f000407e852307a608241b7888f0a86075435c8083253a2a541ef8751098a14dc022804f0136164404ed03d151d021e2a3800080db2094000406b80d61e52022c0010506011434c944880d7021c035806d1cf5026e00086990ffe512204cc00119f6555c32a8cac80af04b40108056812f004421a409580f60a82049c31f028d023e136871a811b01dc2cb4089aaee0002030c0612af2014c00a40879fba39e40b38f92800300fc00080b281070824495407f813e1af201ac0350685003e363800e803b118c00e407d8886007203dc07d003901e631d801c80df190400e406d88b60072035c461003901862ab8494802b15c400a405f8aee005202ec5a1002901562d2801480a715fc00a404f89f60052025d1dd0125000e4c88002805f00bc66c40478e1606fa01ac5eb01c100ae2a3854b065d00363818565258d001e0088c26800b00fc05980c3000a003435f92b902a24e8c3c0400582a2001435f832a800b00fc37e804f0302135c00382b500a601b40258055210203ac084810500ba0014a6e8521003a1b842db817708ce00ac292805f049e00d41718f33008d017e0e881e480bb1bf401f908101fe0b4416682c50212014c0054055904a0002027c03f0166014c9f0404b8336129ca5040479f563e9c7d484b70b9100d67558ea708b63aa2015c01d008e0184485400d8dfa19a433e802b0a8e06b43bd806b0caa0032015c02b22a60e54836402b835a00fc06680db09d5002e163825f00ba00aa000c001000b0014329800c80070064001831301321c2c005803b07d2084c3ba81bf210203fc60a82c525de3e7a005c00b0aaa000e4a98003004f4774189870b09b2139c2508025a27600d412981bd0f620b32001d1dd06261c2c012895309ce136433680e904a6082491e855f08a21b0c36785370d320524001402589ce254c33691dd09b203a41898096801b00f40058025002a0034052806e801b009400a804f001a029403d4025804e012c01f805500be004403c802900f50016002802480f700147c64079800a0c8a037c005167901ae002896680bf001466e4055800a340a027c00513ad012e0028d14806718cc00e4027807e0014059805300dd) (q (ReplayFast.packedGroup 5 0x7c0128b210cba00ec5f2402580020094019812d006100ce05080a5003e27ec01d85f6806300cc000801f004a0294020839300620284000801f049200ec59b865516ad010600486af02261b9c1808845108e27ec3ce880f025a0cc419a8685052a517a019c003004a0024357801f000200cc1c980110152017c052807f025a5482019c011003e000405480250006017c052807f025a00c619a87a30fda4f5c03940038012007c000831d04da425c008805d00461974001402b863a0e5c04740158112007c00a402580460224598401f8112007c01186530e99007e050803b0156000400f812d014a19643298a3e803f000400f80870c6a173401c8238803f000400f8211000a006405e8087025a002435785cd006600e489887eb0fca203440890cd0bf6184c30a825100fa54c404986e6803f02f405286531539003e00483f10dfd000601f808900022a1c04381d5000a00640088a8d0072060c0224001810e00ac000802711b6004402580ad003e003c01286791175009605c82f104b1003e02088db00222efc0138001003e02b40168031000a2f1430c80b50716003c0c984ed06aa013a00fc0890022236c0568041177e00b40188005178a2ea431480b5003e0e2a000c02700ce01ec016804111b600445df804b11c600fc28e845503aa02b40008047004a197c4c188bb104616bc03a40478082236c5df804b1cde0c9402d40418056004404380790082181c46d8005178a1abc0048061014a2db402383970099018646d8005178a02b402cc39900890136a5b871b108e1a1432640418022236c035403780de00da009c24d224a0e5c00482c9049a04743cd8063299613043d381d305b603dc00986530cc500760448adc803702245a340098cc2002405580a50036084400e839301620ed41db85f900e22bc200ec6610156006c00e80bb1156004457b80a3064a0dac020830d071607a426b85a88083106457b401d816602d43038752803702ac052801101421984043801b00f6297c32c803b147d006e32f80ab0146021c03c8607014a0cbc020801d00350106050865f016a3b043718edb0a36016433e40098cc201843308009004e01b2004c009010e181c0b0809102c202bc016808700f6002403c8607003b148476d86e31d8202c402092bc8013021c004807b02c2004403c801d017e3b4c04580a8803b0224008809b010e1984308809f00f601e401c804d049a451c14e400980220284044809b010e01e4370865f004e002403f824d007219f48a382fd0f0a1f3c14d8611003902fe76982f1202902f619b80aa8177197c032c0a10cf900960328024806300c401240af815e) (ReplayFast.packedGroup 4 0x2bd403d805703fa00fc67c400b8112002a019c08904e100c60448042805f0224421402b81424202012c0892a91007e0448cda802f022466a40158112334a007c08919bd0036044802e800f028401d8087007e001c04b865500d1001e003800d0ca60212006c007000a022404d8039008a022404d86550306014a004c0290089000e00f80030022001e04380a10112026c002804500aa00fc01d8081000e060a001c011007e003c0528001001a007c00186af001200ac04480a1008a2fb460085910dca21143f3803b17ca021c04640038112007c017800f014a00040018005008a3034105831d02520224359802f09de34342ea868927d609e43fb80c4801f0224000800d003e00140088015007e005c0178cff03fa003c02b401781121abc0048017008607f402c40178042200c04c85b30089005600880050006007c531803f010e022452b8a47008a00a42c880351655003e043807a801b000c00f8001002a0034008800f153602941088011013a01140108803007e16cc576400f8022228404e8009056a52dc89288450f3a4f6c024812b008a005c277800e8007022400f80010006003405580a5000a00445ad8a63005e015407c812d06020cd43d0879d0f0e1edc9dd8cff014e01e404a400380060284008803b10f1000e00880a10006))) (q (ReplayFast.packedGroup 3 0xcc1218007008a4f840048005000203a40418193001601dc8688b750902297a005ccb7195a01440f040098002001c01c8419008a165c3f5880d0fde1e94005803f0cb2194c004400b80de0934ad84009800a00645788009159d001e0028007001a194c0074007800e005c0118024800f001c025800b02c2004c037807b0cb6194c00d808b1cda00fc0fe80308017002c009c6530039002e00380010026002c052802e8007000c01080150ca6007a010c0050006009c01a802114ce196c01f89fd14b2011432c8029147900860228001025a00d40038003006e008400c8803007e16cc5774035804e0004003800314ba) (q (ReplayFast.packedGroup 1 0xfc01393e1000600b4002866b0cda000459c8780800b0194186879116720de45c28623016e16f2000c02d0002034401582c329ed0006001866d0cd6) (ReplayFast.packedGroup 0 0x21c008803d0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35573 : (runProg 6 (evenMask 217) (s35573,get4 s35573 0) p35573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7498,(R u1 Z4 1)⟩,⟨(R Z779 u14 14),(R Z4784 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6650,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z163,(R Z4035 u117 117),(R Z7740 u28 28),Z163⟩,⟨(R Z967 u84 84),(R (R Z5075 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5687,Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6805,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4330,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,(R Z5186 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z5843 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),Z6911,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z584,Z4583,Z584,Z584⟩,⟨(R u93 Z1484 93),(R Z5347 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2386 126),Z6246,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R Z7156 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,Z7580,(R u65 Z23 65)⟩,⟨Z811,Z4830,Z811,Z811⟩,⟨Z1743,Z5598,Z1743,Z1743⟩,⟨Z2658,(R Z6729 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4165 u84 84),(R Z7780 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),(R Z5115 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u54 Z1943 54),(R Z5713 u117 117),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6826,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z5216,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5974,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3326,Z6985,Z3326,Z3326⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4651,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1579 u29 29),(R (R Z5369 u90 90) u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2438 107),Z6346,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,Z7226,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7617,(R u1 Z39 1)⟩,⟨Z859,Z4857,Z859,Z859⟩,⟨Z1765,Z5627,Z1765,Z1765⟩,⟨Z2682,Z6753,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z305 7),(R Z4237 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),(R Z5136 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),Z5752,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z6854 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z493,(R Z4498 u117 117),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5269,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6046,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3386,(R Z7036 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4687,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1598,(R (R Z5404 u90 90) u117 117),Z1598,Z1598⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6442 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3633,(R Z7276 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R Z7690 u28 28),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),Z4892,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,Z5655,Z1834,Z1834⟩,⟨Z2836,(R Z6783 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R Z4290 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5156 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2071 104),Z5788,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z4540 u117 117),Z546,Z546⟩,⟨Z1388,(R Z5309 u117 117),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z6126,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4751 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z5452,Z1652,Z1652⟩,⟨(R u121 Z2541 121),(R Z6542 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7409 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,Z7514,(R u1 Z11 1)⟩,⟨(R u78 Z787 78),(R Z4791 u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1712,(R Z5495 u117 117),Z1712,Z1712⟩,⟨Z2619,Z6713,Z2619,Z2619⟩⟩,⟨⟨Z180,Z4046,(R Z7747 u28 28),Z180⟩,⟨Z973,(R (R Z5080 u84 84) u90 90),Z973,Z973⟩,⟨Z1899,(R Z5694 u117 117),Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6809,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4356 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u56 56),(R Z5193 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5856,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6940,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4623,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5352 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6270,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3517,(R Z7172 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4839,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,Z5603,Z1752,Z1752⟩,⟨(R Z2662 u116 116),Z6737,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4172 u84 84),Z7800,(R Z268 u14 14)⟩,⟨(R Z1048 u29 29),(R Z5120 u84 84),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u104 Z1954 104),(R Z5728 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3019 57),Z6832,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,Z4470,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5243 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3351,(R Z6994 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z641 93),(R Z4659 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1583 93),(R Z5376 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2446 107),Z6370,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3574,Z7242,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7632 u116 116),(R u1 Z43 1)⟩,⟨Z875,Z4863,Z875,Z875⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R u54 Z2722 54),Z6758,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4248,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5141 u84 84),Z1114,Z1114⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5768,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4514,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6066,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3415,(R Z7051 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4695 u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5410 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2499 108),Z6462,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3647,Z7282,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R Z7696 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R Z4899 u117 117),Z919,Z919⟩,⟨(R u104 Z1845 104),Z5661,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2856 120),Z6787,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4296 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5170 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5823,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6889,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z557,Z4551,Z557,Z557⟩,⟨Z1392,(R Z5319 u90 90),Z1392,Z1392⟩,⟨Z2325,(R Z6162 u116 116),Z2325,Z2325⟩,⟨Z3447,(R Z7105 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4758 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u94 94),Z5462,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2556 u117 117),Z6570,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,(R Z7421 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,Z7543,(R u1 Z15 1)⟩,⟨(R u78 Z795 78),(R (R Z4795 u90 90) u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨Z2632,Z6718,Z2632,Z2632⟩⟩,⟨⟨(R Z191 u84 84),(R Z4130 u84 84),(R Z7753 u28 28),(R Z191 u84 84)⟩,⟨Z980,(R (R (R Z5084 u84 84) u90 90) u117 117),Z980,Z980⟩,⟨(R Z1920 u117 117),Z5700,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),Z6815,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4366,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5200 u90 90),Z1222,Z1222⟩,⟨(R u108 Z2166 108),(R Z5864 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3318,Z6960,Z3318,Z3318⟩⟩,⟨⟨Z593,Z4631,Z593,Z593⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5358 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2404,Z6306,Z2404,Z2404⟩,⟨Z3531,(R Z7200 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R (R Z7595 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4845 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5609,Z1757,Z1757⟩,⟨Z2668,Z6741,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z287 78),(R Z4184 u84 84),(R Z7817 u116 116),(R u78 Z287 78)⟩,⟨(R u93 Z1060 93),(R Z5125 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 Z1965 104),Z5737,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3031 57),(R Z6841 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4483,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5258,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),Z6006,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z682 78),Z4668,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1588,(R Z5391 u90 90),Z1588,Z1588⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6394 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7254 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R Z7649 u28 28),(R u65 Z63 65)⟩,⟨Z884,Z4877,Z884,Z884⟩,⟨(R u107 Z1799 107),(R Z5639 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2745 u61 61),Z6767,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4267 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5146 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),Z5773,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6866,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4524,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨(R u108 Z2285 108),Z6090,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3425,Z7074,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z4704,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5435,Z1637,Z1637⟩,⟨(R u57 Z2515 57),(R Z6494 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,Z7337,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,Z7712,(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5062 u84 84),Z938,Z938⟩,⟨(R u108 Z1853 108),Z5667,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2860 120),Z6793,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z5831,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3258 u125 125),Z6893,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z575,Z4564,Z575,Z575⟩,⟨Z1430,(R (R Z5323 u90 90) u117 117),Z1430,Z1430⟩,⟨(R Z2344 u125 125),Z6186,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,(R Z7131 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4764 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),Z5471,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u54 Z2567 54),Z6602,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3733,(R (R Z7451 u28 28) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7566 u116 116),(R u65 Z19 65)⟩,⟨(R u78 Z799 78),Z4806,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1732,Z5592,Z1732,Z1732⟩,⟨Z2652,Z6723,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4144 u84 84),(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,(R Z5094 u84 84),Z989,Z989⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5206 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z625 u29 29),Z4643,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1563,(R Z5363 u90 90),Z1563,Z1563⟩,⟨(R Z2427 u43 43),Z6322,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3550,(R Z7213 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7605,Z35⟩,⟨(R u65 Z851 65),Z4852,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5613 u117 117),Z1761,Z1761⟩,⟨Z2675,Z6748,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z291 78),Z4208,(R Z7830 u116 116),(R u78 Z291 78)⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5745,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4491,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6030,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z689 78),(R Z4677 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1592 93),(R Z5397 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u104 Z2482 104),(R Z6410 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3616,Z7266,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R Z7671 u116 116),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4884,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6779,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4274 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z5151 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5778,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3200 126),(R Z6872 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨Z1379,Z5301,Z1379,Z1379⟩,⟨Z2310,Z6110,Z2310,Z2310⟩,⟨Z3433,Z7082,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R Z4719 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,Z5446,Z1642,Z1642⟩,⟨(R u57 Z2522 57),Z6522,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3665,Z7398,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z158,Z4026,(R Z7734 u28 28),Z158⟩,⟨Z958,(R (R Z5069 u84 84) u117 117),Z958,Z958⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5680,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6798,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4320,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3263 u125 125),(R Z6899 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 Z579 108),Z4571,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1443 u90 90),(R Z5342 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2377 126),Z6206,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,Z7142,Z3498,Z3498⟩⟩,⟨⟨Z768,Z4776,Z768,Z768⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2579 54),Z6626,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3741,(R Z7466 u116 116),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7499 u116 116),(R u1 Z5 1)⟩,⟨(R Z780 u14 14),(R Z4786 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),(R Z6666 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z164,(R Z4036 u117 117),(R Z7741 u28 28),Z164⟩,⟨(R Z968 u84 84),(R (R Z5076 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z5689 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6806,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4338,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R (R Z5188 u84 84) u117 117),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5848 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6926,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4584,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u93 Z1485 93),(R (R Z5348 u90 90) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2388 126),Z6250,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,Z7157,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,Z7581,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4832,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5600,Z1744,Z1744⟩,⟨Z2659,Z6731,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4167 u84 84),Z7781,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R Z5116 u84 84),Z1030,Z1030⟩,⟨(R (R Z1946 u40 40) u46 46),Z5715,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4456 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R Z5218 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5978,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z632 78),Z4654,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1580 93),(R Z5371 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2439 107),Z6350,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3569,Z7231,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7621 u116 116),(R u1 Z40 1)⟩,⟨Z864,Z4860,Z864,Z864⟩,⟨Z1768,(R Z5628 u117 117),Z1768,Z1768⟩,⟨Z2686,(R Z6754 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5137 u84 84),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5762,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6855,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z496,Z4506,Z496,Z496⟩,⟨(R Z1366 u28 28),Z5270,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6054,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3388,Z7042,Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4688,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1604,(R Z5406 u90 90),Z1604,Z1604⟩,⟨(R u108 Z2493 108),Z6446,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3642,Z7277,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R Z7691 u28 28),Z88⟩,⟨(R (R Z916 u84 84) u90 90),Z4893,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5657,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2848 u56 56),Z6784,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4292 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5166 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5817,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3231,Z6886,Z3231,Z3231⟩⟩,⟨⟨Z547,Z4546,Z547,Z547⟩,⟨Z1389,(R Z5314 u90 90),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z7098,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4752 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),Z5454,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6546 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,Z7412,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z7520 u116 116),(R u1 Z12 1)⟩,⟨Z790,(R Z4792 u90 90),Z790,Z790⟩,⟨Z1713,Z5497,Z1713,Z1713⟩,⟨Z2620,Z6714,Z2620,Z2620⟩⟩,⟨⟨(R Z188 u84 84),(R Z4124 u84 84),(R Z7748 u28 28),(R Z188 u84 84)⟩,⟨Z974,(R (R Z5081 u84 84) u90 90),Z974,Z974⟩,⟨Z1902,Z5696,Z1902,Z1902⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4362,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1210,(R Z5195 u90 90),Z1210,Z1210⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5858 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6944 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4626,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5353 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6294,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3519,Z7191,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z4841,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R Z5604 u117 117),Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z6738 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4176 u84 84) u117 117),(R Z7801 u116 116),(R Z269 u14 14)⟩,⟨(R Z1049 u29 29),(R Z5121 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z6837 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,Z4474,Z450,Z450⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5245,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5994,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3352,(R Z6998 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z644 93),(R Z4660 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1584,(R Z5377 u90 90),Z1584,Z1584⟩,⟨Z2451,Z6374,Z2451,Z2451⟩,⟨Z3575,(R Z7246 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7636,(R u1 Z44 1)⟩,⟨Z877,(R Z4864 u117 117),Z877,Z877⟩,⟨(R Z1789 u43 43),(R Z5634 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u54 Z2725 54),Z6761,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z317 7),Z4252,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5142 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6861 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4515,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1372,Z5285,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6070,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3417,(R Z7058 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z4696 u117 117),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6466,Z2507,Z2507⟩,⟨Z3649,(R Z7290 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,Z7705,(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,(R Z4900 u117 117),Z922,Z922⟩,⟨Z1848,Z5664,Z1848,Z1848⟩,⟨(R u120 Z2857 120),Z6790,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,(R (R Z4298 u90 90) u117 117),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5171 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2078 104),(R Z5824 u117 117),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6890,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4558,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1393,(R Z5320 u90 90),Z1393,Z1393⟩,⟨Z2332,Z6174,Z2332,Z2332⟩,⟨Z3449,(R Z7126 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4760 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨Z2560,Z6574,Z2560,Z2560⟩,⟨Z3712,(R Z7442 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,Z7546,(R u1 Z16 1)⟩,⟨(R u78 Z796 78),(R Z4797 u90 90),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1724,(R Z5505 u117 117),Z1724,Z1724⟩,⟨Z2634,Z6719,Z2634,Z2634⟩⟩,⟨⟨(R Z192 u84 84),(R Z4131 u84 84),(R Z7756 u28 28),(R Z192 u84 84)⟩,⟨Z982,(R (R Z5086 u84 84) u90 90),Z982,Z982⟩,⟨(R Z1921 u117 117),Z5701,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6816 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R Z5201 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2173 108),Z5868,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3319,(R Z6961 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4635 u117 117),Z599,Z599⟩,⟨Z1553,(R (R Z5359 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2409,(R Z6310 u28 28),Z2409,Z2409⟩,⟨Z3545,Z7207,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4848,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨Z2669,Z6742,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z288 78),(R Z4187 u84 84),Z7820,(R u78 Z288 78)⟩,⟨(R Z1072 u117 117),(R Z5127 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1975 u118 118),(R Z5739 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),(R Z6842 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4484,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5260,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2232 107),Z6018,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3359,(R Z7014 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z683 78),Z4674,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1589,(R Z5392 u90 90),Z1589,Z1589⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6398,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R (R Z7255 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3955,(R (R Z7650 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z887,Z4878,Z887,Z887⟩,⟨(R u107 Z1805 107),Z5641,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6769 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4268 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5147 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5774,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3107 108),(R Z6867 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z525,Z4526,Z525,Z525⟩,⟨Z1376,(R Z5294 u117 117),Z1376,Z1376⟩,⟨(R u108 Z2288 108),(R Z6094 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3427,Z7075,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4707,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5437,Z1638,Z1638⟩,⟨(R u57 Z2516 57),Z6498,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3658,(R Z7359 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R Z7716 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5668 u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2877 u117 117),Z6794,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4308 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5176 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3259 u125 125),Z6894,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u108 Z576 108),Z4566,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1439,(R Z5326 u90 90),Z1439,Z1439⟩,⟨(R Z2345 u125 125),(R Z6194 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R Z4767 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5472,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2572 54),Z6606,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3735,(R Z7452 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u78 Z800 78),Z4807,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1734,(R Z5594 u117 117),Z1734,Z1734⟩,⟨Z2655,Z6724,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4148 u84 84),Z7769,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z992 u28 28),(R Z5096 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u54 Z1930 54),Z5709,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2962 121),Z6821,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4447,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5207 u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5962,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3323,Z6975,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z626 78),Z4644,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1571,(R Z5365 u90 90),Z1571,Z1571⟩,⟨(R u107 Z2428 107),Z6326,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7610 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4853,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5615,Z1762,Z1762⟩,⟨Z2676,Z6749,Z2676,Z2676⟩⟩,⟨⟨(R u78 Z293 78),Z4232,Z7831,(R u78 Z293 78)⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5746,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6848,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4492,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1362 u28 28),(R Z5264 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6034,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),(R Z4678 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1594 93),(R Z5398 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6418,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3618,(R Z7270 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u90 90),Z7672,(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4885 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R Z5648 u117 117),Z1821,Z1821⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6780,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4282 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5152 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5779 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3202 126),(R Z6881 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4532,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨Z2313,Z6114,Z2313,Z2313⟩,⟨Z3434,Z7086,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),Z4730,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5448,Z1649,Z1649⟩,⟨(R u57 Z2524 57),(R Z6526 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3666,Z7400,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z159,Z4030,(R Z7735 u28 28),Z159⟩,⟨Z961,(R Z5071 u84 84),Z961,Z961⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6799,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5182 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3291 126),Z6900,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z580,(R Z4575 u117 117),Z580,Z580⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5344 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6222,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨Z776,Z4778,Z776,Z776⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),Z6630,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3754,(R Z7472 u116 116),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7500,(R u1 Z6 1)⟩,⟨Z783,(R Z4788 u90 90),Z783,Z783⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6702 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z165,Z4042,(R Z7745 u28 28),Z165⟩,⟨Z969,(R (R Z5077 u84 84) u90 90),Z969,Z969⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4350,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1205 u56 56),(R (R Z5189 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z5849 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z6935,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z586,Z4586,Z586,Z586⟩,⟨(R u93 Z1487 93),(R Z5350 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6254 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3509,(R Z7161 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7586 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4834 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5601,Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6734,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4168 u84 84),(R Z7796 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5117 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 Z1951 104),Z5725,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6830,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5236,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5982,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3333,(R Z6990 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4655,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1581 93),(R Z5372 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2440 107),Z6354,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7630 u116 116),(R u1 Z41 1)⟩,⟨Z866,Z4861,Z866,Z866⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨(R Z2689 u56 56),Z6756,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4240 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5764 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3059 121),Z6856,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,Z4508,Z499,Z499⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6058,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3390,(R Z7043 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4691,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1606,(R Z5407 u90 90),Z1606,Z1606⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6450,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R Z7694 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4894 u117 117),Z917,Z917⟩,⟨(R (R Z1843 u40 40) u44 44),Z5658,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2849 u56 56),Z6785,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5167 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5819 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6887,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4547,Z548,Z548⟩,⟨Z1390,(R Z5316 u90 90),Z1390,Z1390⟩,⟨Z2322,Z6138,Z2322,Z2322⟩,⟨Z3445,Z7100,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R Z4756 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),Z5458,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6558 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,(R Z7413 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7524 u28 28),(R u1 Z13 1)⟩,⟨Z791,(R Z4793 u90 90),Z791,Z791⟩,⟨Z1717,Z5498,Z1717,Z1717⟩,⟨Z2623,Z6716,Z2623,Z2623⟩⟩,⟨⟨Z189,(R (R Z4126 u84 84) u90 90),(R Z7751 u28 28),Z189⟩,⟨Z976,(R (R Z5082 u84 84) u90 90),Z976,Z976⟩,⟨Z1908,Z5697,Z1908,Z1908⟩,⟨(R u121 Z2951 121),Z6811,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z4363,Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5196 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5859 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6946,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4627,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5355 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3521,(R Z7192 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),Z4842,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z6739,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,(R Z4182 u84 84),Z7802,Z270⟩,⟨(R u93 Z1051 93),(R Z5122 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 Z1961 104),Z5732,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,Z4476,Z456,Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5252,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2226 107),Z5998,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,(R (R Z6999 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z679 78),Z4666,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1585,(R (R Z5378 u90 90) u117 117),Z1585,Z1585⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3606,(R Z7249 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R Z7643 u28 28),(R u1 Z45 1)⟩,⟨Z879,Z4867,Z879,Z879⟩,⟨(R Z1790 u43 43),Z5636,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z6762 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z4254 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5143 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),(R Z5770 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6862,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4522,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1373,Z5286,Z1373,Z1373⟩,⟨(R u108 Z2281 108),Z6074,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3422,Z7071,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4702,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5414 u90 90) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6486 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7292 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,Z7706,(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5058 u84 84),Z926,Z926⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5665,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u120 Z2858 120),(R Z6791 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4300 u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5172 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨Z3246,(R Z6891 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4559,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1426,(R Z5321 u90 90),Z1426,Z1426⟩,⟨Z2336,Z6178,Z2336,Z2336⟩,⟨Z3469,(R Z7128 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4762 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2561 54),Z6590,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3713,(R Z7447 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R Z7550 u116 116),(R u1 Z17 1)⟩,⟨(R u78 Z797 78),(R Z4798 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1726,Z5508,Z1726,Z1726⟩,⟨Z2635,Z6720,Z2635,Z2635⟩⟩,⟨⟨Z194,(R Z4138 u84 84),(R (R Z7757 u28 28) u116 116),Z194⟩,⟨Z983,(R (R Z5087 u84 84) u90 90),Z983,Z983⟩,⟨(R Z1922 u117 117),(R Z5703 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4431,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R Z5202 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2175 108),(R Z5871 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3320,Z6964,Z3320,Z3320⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4636 u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1558,(R Z5361 u90 90),Z1558,Z1558⟩,⟨Z2411,Z6314,Z2411,Z2411⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7598,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4849,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,Z5611,Z1759,Z1759⟩,⟨Z2670,Z6745,Z2670,Z2670⟩⟩,⟨⟨Z289,(R Z4189 u90 90),(R Z7821 u116 116),Z289⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z6845 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4486,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5261,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z6022 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z685 78),Z4675,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1590 93),(R (R Z5393 u90 90) u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6402,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3614,(R Z7263 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u84 84),Z7660,(R u65 Z65 65)⟩,⟨Z897,(R Z4879 u117 117),Z897,Z897⟩,⟨(R u107 Z1808 107),Z5642,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6772,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4271 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5149 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2058 104),(R Z5775 u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u108 Z3116 108),Z6868,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u107 Z526 107),Z4529,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨(R u108 Z2294 108),Z6098,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3428,Z7079,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4715 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,(R Z5439 u117 117),Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z6502,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,(R (R Z7360 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z4022,Z7717,Z141⟩,⟨Z942,(R Z5066 u84 84),Z942,Z942⟩,⟨(R u104 Z1857 104),Z5670,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6795,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4310 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5178 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z5834 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3260 u125 125),Z6895,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z577,Z4567,Z577,Z577⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2346 u125 125),Z6198,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,(R (R Z7135 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z754,(R Z4768 u90 90),Z754,Z754⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2573 54),Z6618,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3737,(R Z7459 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7571,(R u65 Z21 65)⟩,⟨Z801,(R Z4809 u117 117),Z801,Z801⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨Z2656,Z6725,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4150 u84 84),(R Z7774 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z994 u28 28),(R (R Z5098 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4450,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5211,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5966,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3324,Z6976,Z3324,Z3324⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4646,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R Z1577 u29 29),(R Z5366 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2429,Z6338,Z2429,Z2429⟩,⟨Z3564,Z7220,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7615,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4854,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5616,Z1763,Z1763⟩,⟨Z2680,Z6751,Z2680,Z2680⟩⟩,⟨⟨Z296,Z4235,(R Z7832 u116 116),Z296⟩,⟨Z1088,(R Z5133 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5748 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6849,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4494,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),Z5266,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6038,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3384,(R Z7025 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z693 78),(R Z4679 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u93 Z1595 93),(R (R Z5399 u90 90) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u104 Z2488 104),Z6422,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3619,Z7272,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u90 90),(R Z7676 u116 116),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z4889,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z5649 u117 117),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6781,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4283 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5784 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3205 126),(R Z6883 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4535,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1384,(R Z5303 u117 117),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),Z6118,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,(R Z7093 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),Z4731,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,Z5449,Z1650,Z1650⟩,⟨(R u57 Z2525 57),(R Z6534 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3668,Z7403,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z161,Z4031,(R Z7738 u28 28),Z161⟩,⟨(R Z964 u84 84),(R Z5072 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z5683 u117 117),Z1873,Z1873⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6803,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4324,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5183 u84 84) u117 117),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5841,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6907 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4576 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1445 u84 84),(R Z5345 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2382 126),(R Z6226 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,(R Z7150 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z777,Z4779,Z777,Z777⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6642,Z2596,Z2596⟩,⟨Z3756,Z7490,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7512 u28 28),(R u1 Z7 1)⟩,⟨(R u78 Z785 78),(R Z4789 u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1706,Z5492,Z1706,Z1706⟩,⟨Z2613,(R Z6710 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z166,Z4043,(R (R Z7746 u28 28) u116 116),Z166⟩,⟨Z971,(R (R Z5078 u84 84) u90 90),Z971,Z971⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4352,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R Z5192 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R u126 Z3303 126),Z6939,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4621,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u93 Z1490 93),(R Z5351 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2391 126),Z6262,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3512,(R Z7170 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7588 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z821 1),Z4838,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1750,Z5602,Z1750,Z1750⟩,⟨(R Z2661 u116 116),Z6735,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,(R Z4170 u84 84),Z7797,Z247⟩,⟨Z1046,(R Z5119 u84 84),Z1046,Z1046⟩,⟨(R u104 Z1952 104),Z5726,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨Z436,Z4466,Z436,Z436⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5986,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z637 93),(R Z4658 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1582 93),(R Z5375 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2444 107),(R Z6362 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3572,Z7241,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7631,(R u1 Z42 1)⟩,⟨Z869,Z4862,Z869,Z869⟩,⟨(R Z1787 u43 43),Z5631,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2692 u56 56),Z6757,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4247,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5140 u84 84),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5766,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6857,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,Z4510,Z514,Z514⟩,⟨Z1369,(R Z5273 u117 117),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3413,Z7045,Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4694 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1614,(R (R Z5408 u90 90) u117 117),Z1614,Z1614⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6454 u28 28),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3645,(R Z7281 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z918,Z4897,Z918,Z918⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5659 u117 117),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2850 u56 56),Z6786,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4295 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5822,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6888,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4548,Z551,Z551⟩,⟨Z1391,(R Z5317 u90 90),Z1391,Z1391⟩,⟨Z2323,Z6142,Z2323,Z2323⟩,⟨Z3446,Z7104,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R Z4757 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u94 94),(R Z5460 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,Z7416,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R (R Z7529 u28 28) u116 116),(R u1 Z14 1)⟩,⟨Z794,(R Z4794 u90 90),Z794,Z794⟩,⟨Z1720,(R Z5499 u117 117),Z1720,Z1720⟩,⟨Z2629,Z6717,Z2629,Z2629⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4128 u84 84) u90 90),(R (R Z7752 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z977,(R (R Z5083 u84 84) u90 90),Z977,Z977⟩,⟨Z1919,(R Z5698 u117 117),Z1919,Z1919⟩,⟨(R u121 Z2952 121),Z6812,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4364,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5197 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5862,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3317,(R Z6957 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z592 108),Z4628,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5357 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2403,Z6302,Z2403,Z2403⟩,⟨Z3524,Z7195,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4843,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5607,Z1756,Z1756⟩,⟨Z2665,Z6740,Z2665,Z2665⟩⟩,⟨⟨(R Z272 u14 14),(R Z4183 u84 84),(R Z7815 u116 116),(R Z272 u14 14)⟩,⟨(R u93 Z1054 93),(R (R Z5123 u84 84) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 Z1963 104),(R Z5734 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3029 57),(R Z6840 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,Z4482,Z460,Z460⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5254 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z6002,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z680 78),Z4667,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1586,(R Z5381 u90 90),Z1586,Z1586⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6390,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3610,(R Z7250 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,(R Z7645 u28 28),(R u65 Z62 65)⟩,⟨Z882,Z4876,Z882,Z882⟩,⟨(R Z1791 u43 43),Z5638,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2738,Z6766,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),(R Z4266 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5144 u84 84) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6863,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4523,Z522,Z522⟩,⟨Z1374,(R Z5288 u117 117),Z1374,Z1374⟩,⟨(R u108 Z2282 108),Z6078,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4703,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5433,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6490,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7322 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R Z7710 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R Z5060 u84 84),Z928,Z928⟩,⟨(R u104 Z1851 104),Z5666,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2859 120),Z6792,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5173 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5827,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨Z574,Z4562,Z574,Z574⟩,⟨Z1427,(R Z5322 u90 90),Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z6182,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,(R Z7130 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4763 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5469 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2566 54),(R Z6594 u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3715,(R Z7450 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,Z7551,(R u1 Z18 1)⟩,⟨(R u78 Z798 78),Z4802,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1729,Z5590,Z1729,Z1729⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4142 u84 84),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R Z5090 u84 84),Z986,Z986⟩,⟨(R Z1923 u117 117),(R Z5704 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6818,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4439,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),(R (R Z5204 u90 90) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2177 108),Z5954,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,(R Z6969 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z621 u14 14),Z4642,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1560,(R Z5362 u90 90),Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z6318,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7603 u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4851,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨Z2674,(R Z6746 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z290 78),(R Z4191 u90 90),Z7822,(R u78 Z290 78)⟩,⟨Z1077,(R Z5130 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4490,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z6026,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3373,(R Z7020 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z687 78),Z4676,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1591 93),(R Z5396 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6406,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3615,Z7265,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u84 84),Z7667,(R u65 Z66 65)⟩,⟨Z909,Z4883,Z909,Z909⟩,⟨Z1814,(R Z5643 u117 117),Z1814,Z1814⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6773,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4272 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5150 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5777,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R Z3119 u116 116),Z6871,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u107 Z529 107),Z4530,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1378,(R Z5299 u117 117),Z1378,Z1378⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3430,(R Z7080 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4716 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5443,Z1640,Z1640⟩,⟨(R u57 Z2521 57),Z6506,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,Z7377,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z155,Z4023,(R Z7733 u28 28),Z155⟩,⟨Z943,(R Z5067 u84 84),Z943,Z943⟩,⟨(R u108 Z1859 108),Z5671,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2913 120),(R Z6796 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3261 u125 125),Z6898,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z578,Z4570,Z578,Z578⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5341 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6202,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3495,(R Z7136 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z758,Z4773,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6622 u116 116),Z2576,Z2576⟩,⟨Z3739,Z7461,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨Z809,Z4827,Z809,Z809⟩,⟨Z1741,Z5597,Z1741,Z1741⟩,⟨Z2657,Z6728,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4162 u84 84),Z7776,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z995 u28 28),(R Z5100 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u54 Z1934 54),Z5711,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6823,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4452,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5214,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5970,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z629 78),Z4650,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1578,(R Z5367 u90 90),Z1578,Z1578⟩,⟨(R u107 Z2433 107),(R Z6342 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7616 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4855 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,Z5626,Z1764,Z1764⟩,⟨Z2681,Z6752,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z304 7),Z4236,(R Z7852 u116 116),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),(R (R Z5134 u84 84) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1996 7),(R Z5749 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6853,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4496,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1364 u28 28),Z5267,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6042,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),(R Z4680 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1597,(R Z5403 u90 90),Z1597,Z1597⟩,⟨(R u104 Z2489 104),Z6426,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R Z7688 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4890 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,Z5652,Z1828,Z1828⟩,⟨Z2825,Z6782,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5785 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6884,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z540,(R Z4539 u117 117),Z540,Z540⟩,⟨Z1386,(R Z5308 u117 117),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6122,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),Z4732,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z5450 u117 117),Z1651,Z1651⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7404,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z162,(R Z4034 u117 117),(R (R Z7739 u28 28) u116 116),Z162⟩,⟨(R Z966 u84 84),(R (R Z5073 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,Z5685,Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R Z6804 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4328,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1187,(R Z5185 u84 84),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5842,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3293 126),Z6910,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4582,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5346 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6242,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3503,Z7155,Z3503,Z3503⟩⟩,⟨⟨Z778,(R Z4780 u117 117),Z778,Z778⟩,⟨(R u65 Z1700 65),Z5487,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6646 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35573 ok35573)
