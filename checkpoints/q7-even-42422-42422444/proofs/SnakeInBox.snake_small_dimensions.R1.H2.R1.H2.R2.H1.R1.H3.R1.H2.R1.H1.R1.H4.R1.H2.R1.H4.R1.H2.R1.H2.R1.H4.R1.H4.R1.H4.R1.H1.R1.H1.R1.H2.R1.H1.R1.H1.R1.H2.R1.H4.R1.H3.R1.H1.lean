import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s41673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 1080980466318344216) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 8855401027962940342330) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248821471) (lf 8781505937789120135176) (lf 17248821471) (lf 17248821471))) (node (node (lf 79174032212100) (lf 3457381) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 1116978477548437532) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 13422592072) (lf 6375989319) (lf 6375989319)) (node (lf 129757540335786) (lf 101164465651724) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 1035944469373550632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748167) (lf 126458199326806) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 828759098526138390) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 104576584825608357357895706) (lf 7010393326728413020168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 7969849220534656024624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 819224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 13422362688) (lf 1663051) (lf 1663051)) (node (lf 1603345245797105732) (lf 8781623031379431981064) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 954848889621086236) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 981896875664425036) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 6124994653782087483412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 6863008545114027376684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 136354475212896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 7969885235038023893014) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618171440365453450) (lf 327704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 12214337590) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 8191020976244990836744) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 1071961177267748926) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 774704902110019612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551710789) (lf 1117010363385823296) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 7231799293808627335180) (lf 16577781959) (lf 16577781959))) (node (node (lf 139275) (lf 3416479) (lf 139275) (lf 139275)) (node (lf 132503030833297) (lf 126454307012636) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 136353133035596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 7969759133148945661972) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108525670533) (lf 981896878281670732) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155454634) (lf 94564711399468) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287332425) (lf 882782501033508876) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 990878240020267148) (lf 900822184887795736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 918844288368394372) (lf 963870382527004726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832804045) (lf 6494001586253917896712) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1071978769453793374) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3539291) (lf 188423) (lf 188423)) (node (lf 11068316686594672508940) (lf 7379535384781250838556) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 8265060189303468556360) (lf 121509793800333) (lf 121509793800333)) (node (lf 16644964582) (lf 6494019602851450667020) (lf 16644964582) (lf 16644964582))) (node (node (lf 1433739) (lf 1138712) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 123151745286184) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1080980466318475348) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 882786896194338836) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 1008926172627337306) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732412989545260630046) (lf 112161729380396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709622509769) (lf 855780694075883568) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7969849215037097885734) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 1008916274136809496) (lf 14966579351) (lf 14966579351)) (node (lf 127008023060679) (lf 918836583665762362) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025162911) (lf 7969786148149640167432) (lf 123710025162911) (lf 123710025162911)) (lf 3309873)))) (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 117654455762968) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 123157785346106) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859683) (lf 7969876220142187741192) (lf 1859683) (lf 1859683))) (node (node (lf 109960827576452) (lf 3408231) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 8486403079600620503068) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7896161338824648720460) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7453367388276404027404) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456905) (lf 11543085067) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1008926169741606952) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 9150593986731289870426) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 855785094336987158) (lf 16712130775) (lf 16712130775))) (node (node (lf 87421711769747) (lf 837755296490422296) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 11543543852) (lf 13356277955) (lf 13356277955)) (node (lf 121510733373595) (lf 630578719991365640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 7969885249331675054128) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 16107044888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 112156897542208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 65428391780423) (lf 6272559594774731063308) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8486511192379956658252) (lf 6107603027) (lf 6107603027)) (node (lf 1648378493358686254) (lf 7010438369321756573716) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161240211) (lf 117656804573248) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 837764092986343468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 16107044964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 828753601236353050) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478164998020038606868) (lf 963864884028997656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 7822338321638029361206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321741) (lf 828744803935240200) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 1071964475802632260) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 8043555121041219354652) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 14630469696) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526567) (lf 8191029985643268849676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 1080961229026328720) (lf 963864884028997672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133264076821) (lf 8486466160781729382484) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303419363505) (lf 7305703368091958116372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 11543248940) (lf 4362575931) (lf 4362575931)) (node (lf 48933972287513) (lf 76974068989964) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018097) (lf 7969903251635556663322) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375596059) (lf 109955995140120) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 981884781036519478) (lf 1630279) (lf 1630279)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 7969885257028256448574) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410572) (lf 837755299309240348) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062962225558880396) (lf 7896161336625625464904) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960227) (lf 7305676342096147333132) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695879) (lf 963856091224653852) (lf 1695879) (lf 1695879)) (node (lf 12416606357) (lf 918844280247222312) (lf 12416606357) (lf 12416606357)) (node (lf 972894631594852500) (lf 9150621005030519259220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023603) (lf 8191246162823429537812) (lf 2023603) (lf 2023603))) (node (node (lf 963870385950048390) (lf 14630871130) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015844192430) (lf 954857685714108460) (lf 105015844192430) (lf 105015844192430)) (node (lf 136904298930389) (lf 108864000188486) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 7969885243834116915238) (lf 3211529) (lf 3211529))) (node (node (lf 10604478608) (lf 13422362648) (lf 10604478608) (lf 10604478608)) (node (lf 8486430125394151096454) (lf 1116994970222854202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926708973726) (lf 891813890416492552) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522871)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 1417349) (lf 14362001432) (lf 1417349) (lf 1417349)) (node (lf 14564270279) (lf 131953878499386) (lf 14564270279) (lf 14564270279)) (node (lf 1892579) (lf 891787498379329544) (lf 1892579) (lf 1892579))) (node (node (lf 352267) (lf 3260783) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8265060165114212745244) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 8486457149184428113996) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 909804095912099852) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 1117015860944044072) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 126458467762266) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 1071957876451164182) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 963856087935844376) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 136350985551916) (lf 13624729795) (lf 13624729795)) (node (lf 120410684874907) (lf 6272559592575707807752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 999895880608383024) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 837755296490520604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 1008922871206674496) (lf 13758980291) (lf 13758980291)) (node (lf 13208400242012121219110) (lf 7231790286609372577804) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 981870487385358364) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1080976068271964236) (lf 14698586323) (lf 14698586323)) (node (lf 16040911055) (lf 7305604288900155785236) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 1138752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576050203) (lf 837764095402262572) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 7010528444612839030810) (lf 1007675) (lf 1007675))) (node (node (lf 10537361549) (lf 1116987273641295896) (lf 10537361549) (lf 10537361549)) (node (lf 117111478853827) (lf 918834386253217846) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241755165) (lf 675614716265152520) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 999907981276201030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 8855211860285916020764) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 131948912345152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 117656804573195) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 11543085096) (lf 3959873587) (lf 3959873587)) (node (lf 102762974708232082422267924) (lf 981901273710936148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007735) (lf 855785094202769428) (lf 1007735) (lf 1007735))) (node (node (lf 47832447000599) (lf 14227767307) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 109962706092076) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769369) (lf 81371712847892) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 855785095410728998) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 126450682822680) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12913153249393756520526) (lf 765686708812726280) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195179) (lf 891820483728162884) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 22541129293829) (lf 22541129293829)) (node (lf 15906218155) (lf 900805692213428252) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 15906463915) (lf 8191120057635816423436) (lf 15906463915) (lf 15906463915))) (node (node (lf 7600842271574581133446) (lf 1105960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 13422362664) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 136353669906516) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255098540210) (lf 999880487445594132) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48929945346069) (lf 819211) (lf 48929945346069) (lf 48929945346069)) (node (lf 860289795624386718) (lf 8265105209906579554348) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454570708) (lf 108859906195526) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326217) (lf 828759099868315690) (lf 3326217) (lf 3326217))) (node (node (lf 15033680016) (lf 112156897542168) (lf 15033680016) (lf 15033680016)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297)) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 1080987063388209176) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 1008916274136809536) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859747) (lf 909801896888844296) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 3408241) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 9150503880653881835548) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 8265105227498765598796) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 999876089399083020) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 15435874344) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 15033204832) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161204) (lf 7453367393773962166294) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073868947) (lf 109955994943512) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 918834384642506806) (lf 15235375299) (lf 15235375299)) (node (lf 990912328639266970) (lf 7231790284410349322248) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 909831590682116158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 981870486713860124) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8043708269824413548682) (lf 1117009263874179136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15504007335) (lf 7969660049559096819724) (lf 15504007335) (lf 15504007335))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 1008892085149630492) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134467) (lf 9150621000632472748108) (lf 14430134467) (lf 14430134467)) (node (lf 62129856716849) (lf 7231871355800711905300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312403) (lf 13422878792) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 918828887084367916) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 666609718919331852) (lf 53332287348761) (lf 53332287348761)) (node (lf 893021) (lf 8191120065332397817882) (lf 893021) (lf 893021))) (node (node (lf 121506572230797) (lf 963870381587218456) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 8043735279319965663286) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 7010456377123196321800) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 118759604551760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 819740898383806492) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 16107044928) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175128777) (lf 828753600296828940) (lf 16175128777) (lf 16175128777))) (node (node (lf 1302673) (lf 123154362794008) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 954865381221548072) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 8486511196778003169364) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007715) (lf 855765298430066708) (lf 1007715) (lf 1007715))) (node (node (lf 84023517438318590189256710) (lf 1117010364392734806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244527) (lf 8265060173910305767468) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297449857048) (lf 792724802137096230) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326211) (lf 101166210482214) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 918844280247222296) (lf 10671579287) (lf 10671579287)) (node (lf 118210990497987) (lf 126456051843126) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025195735) (lf 7231916385199915925512) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391789) (lf 972886377069412422) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906218125) (lf 981870486714056732) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 119860189937736) (lf 7449747535) (lf 7449747535)) (node (lf 15235375275) (lf 7969786150348663422988) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 112156897542184) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 123159664394326) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 1261056275853262856) (lf 15436177510) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 9150566939844758159404) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 891813893100847152) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 963886874261880856) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852103) (lf 7896161328929044070458) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401323098192) (lf 7453340364479616499720) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 1859747) (lf 1117009263874179096) (lf 1859747) (lf 1859747)) (node (lf 48933166948361) (lf 9150548933142830039098) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305049) (lf 7305793433487435923464) (lf 15101305049) (lf 15101305049))) (node (node (lf 900799099506311300) (lf 3506533) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 10469507100) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 126457259802696) (lf 7449731143) (lf 7449731143)) (node (lf 130857051963562) (lf 1071957875780075532) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187981) (lf 1080958476085460999) (lf 1187981) (lf 1187981)) (node (lf 101717107957927) (lf 1117009263874179112) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7305703369191469744150) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 16644104312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 123156845821996) (lf 5033746499) (lf 5033746499)) (node (lf 104576584816600607743361050) (lf 7231754255613330292744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 882802289357127728) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 1080990361923141656) (lf 100617059360931) (lf 100617059360931)) (node (lf 99739700883462732043010058) (lf 954875276826345536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603345246266892356) (lf 5534689831825006821388) (lf 1603345246266892356) (lf 1603345246266892356))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 9150566957436944203852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503521126143398363182) (lf 6272568606372032331796) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 819749694476828716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1080990361923141732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 909809593470238742) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618172539877081226) (lf 94562295316504) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 7527172402059630149686) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241869901) (lf 6124994647185017716744) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 891820490707484740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702001000833034) (lf 7379472334386467536924) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 14362001472) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 7453160222693544607756) (lf 16577781927) (lf 16577781927))) (node (node (lf 253969) (lf 3441021) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 131951865233436) (lf 97318457409680) (lf 97318457409680)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 828759098391920660) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474325) (lf 1008918476045942860) (lf 14295474325) (lf 14295474325)) (node (lf 104466155454618) (lf 1035922479140831276) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769429) (lf 891789700288266252) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 101165405175834) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 954865381221548056) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 8855401025763917086774) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832803997) (lf 828753600028393480) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3162463) (lf 319495) (lf 319495)) (node (lf 11068532865974057410602) (lf 7527109337371195686940) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 130305886822541) (lf 8486421118188385828936) (lf 130305886822541) (lf 130305886822541)) (node (lf 16108011720) (lf 828755799320117260) (lf 16108011720) (lf 16108011720))) (node (node (lf 1695883) (lf 774704900767711243) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 6711410728) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1117009263874310228) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395718072385586) (lf 7453376399873705295892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782210711) (lf 14630469639) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911309487) (lf 7896161321232462676012) (lf 105015911309487) (lf 105015911309487)) (node (lf 136904298930391) (lf 96765278289968) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 882796791798988838) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 109957874253848) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044291) (lf 954865381221597242) (lf 127008023044291) (lf 127008023044291)) (node (lf 122610245099727) (lf 8191147077034557440008) (lf 122610245099727) (lf 122610245099727)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1035945568885194776) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 12483067962) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913040483) (lf 8191237149027105013768) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 109961632350236) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8043735291414593568844) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 8191237151226128269324) (lf 7584194605) (lf 7584194605))) (node (node (lf 1450129) (lf 11543863340) (lf 1450129) (lf 1450129)) (node (lf 135802505339063) (lf 14630469672) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 123159932829786) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 85766202163224) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 126455380754476) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 7969624018563054534664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 8191246178216592326704) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 16643981336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1117004865827602496) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029808136231) (lf 6493920523659648335884) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 8043744272225569259548) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 16175194343) (lf 7305586274501646270484) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 131948912050187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 7379535393577343860780) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 16643981412) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 7969741122048971030554) (lf 16711884985) (lf 16711884985))) (node (node (lf 10478164998020038606860) (lf 1008900880973791256) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321693) (lf 7010438362724686807048) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 909835988728627270) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 8264916049926136627228) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 1035951066443415616) (lf 51132458639373) (lf 51132458639373)) (node (lf 127008828350631) (lf 6272586616372495335436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 131953275027600) (lf 1008900880973791272) (lf 131953275027600) (lf 131953275027600)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177905) (lf 792714903646765076) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238247673875) (lf 116557293060180) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094124077) (lf 7822320301741961707564) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865689) (lf 972854493581082636) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 828755801064947750) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 116553870213144) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 119858981978166) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034767) (lf 7969741112153366380552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 972881979022901310) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 8855274910680699322396) (lf 11879686315) (lf 11879686315)) (node (lf 1062970472097464460) (lf 8265096218100487585864) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960203) (lf 7453250294686092181516) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433759) (lf 10469212171) (lf 1433759) (lf 1433759)) (node (lf 1466517) (lf 954873077803057192) (lf 1466517) (lf 1466517)) (node (lf 990909030104334484) (lf 126458065109076) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859795) (lf 8781541973183208931348) (lf 1859795) (lf 1859795))) (node (node (lf 963870386419851398) (lf 123154631262304) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015844192414) (lf 8855392013067104190508) (lf 105015844192414) (lf 105015844192414)) (node (lf 136903762026697) (lf 130854232744046) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 7969903258232626429990) (lf 3227913) (lf 3227913))) (node (node (lf 123155906789520) (lf 954875276826345496) (lf 123155906789520) (lf 123155906789520)) (node (lf 8486466154191170060422) (lf 12482773050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008928926708908190) (lf 909828288926007304) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 11544051844) (lf 14630469656) (lf 11544051844) (lf 11544051844)) (node (lf 119310502125705) (lf 136351925076026) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007363) (lf 7969885227341442498568) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 918820092602056732) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 8855392030659290234956) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974509) (lf 7969903243938975268876) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 15033172008) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 131956025983066) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 855766397941694486) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073885339) (lf 10469212184) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 837769590544482358) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253867210) (lf 6493920521460625080328) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326229) (lf 8191327243009885143088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698520779) (lf 116554944118848) (lf 14698520779) (lf 14698520779)) (node (lf 13208400238163494748198) (lf 7305577262904345001996) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 8855419025868775440412) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1117004865827799116) (lf 14295916739) (lf 14295916739)) (node (lf 16040911023) (lf 7453178241490100633620) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 918844280247222283) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 9150422824656682041388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106603545) (lf 747672313188892680) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007725) (lf 7231889373497756303386) (lf 1007725) (lf 1007725))) (node (node (lf 14832345243) (lf 11543085080) (lf 14832345243) (lf 14832345243)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305051) (lf 7969669054559328321544) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 1071965575314260038) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 9150359765465805717532) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 819264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805189808295) (lf 7453178237092054122508) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 2684551179) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 900819985864507432) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 8855419056655101018196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 891813891221798932) (lf 974947) (lf 974947))) (node (node (lf 30238650327059) (lf 14228217940) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 66526426767385) (lf 81372115501076) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075))) (node (node (lf 1302679) (lf 131948912050200) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 1080963973644058678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 105784551419033653416149022) (lf 7969759126551875895304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125901) (lf 918820090991345692) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 116561655005256) (lf 5436465227) (lf 5436465227)) (node (lf 16040878283) (lf 828759097855049740) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187857) (lf 327691) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 954875276826345512) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 119861129461846) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 1071938082557263892) (lf 991349) (lf 991349))) (node (node (lf 48929945346057) (lf 1138788) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702576) (lf 8855401020266358947884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117012018962530504) (lf 122054045843536) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178765) (lf 101166478917674) (lf 3178765) (lf 3178765))) (node (node (lf 15033663632) (lf 1080976068271767576) (lf 15033663632) (lf 15033663632)) (node (lf 44535120453701) (lf 8486421110491804434490) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 1071957875511640072) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1117015860944044056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 109957874253888) (lf 13490495625) (lf 13490495625)) (node (lf 59930162520133) (lf 7969903241739952013320) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1663115) (lf 3441009) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 112160655638556) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 9150548943038434689100) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 1071933684510752780) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 12214255627) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1117024657037197352) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 8855473106447699329120) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583256) (lf 882787995705966614) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6862900449933387776138) (lf 117653515862040) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 954863182198341686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 104465953325118) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3260753) (lf 1089541) (lf 1089541)) (node (lf 162730942472200) (lf 1008892084880736284) (lf 162730942472200) (lf 162730942472200)) (node (lf 1679437) (lf 14227767360) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 8191020978444014092300) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 9150593952646429409308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 126457528238156) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171728) (lf 7305658332095684329492) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117108525670547) (lf 13422362635) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 954857684640202796) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 675616918174089228) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 8781415875692177211418) (lf 892989) (lf 892989))) (node (node (lf 10537312397) (lf 1116992771199516696) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289221) (lf 9150539923744552026166) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305045) (lf 7305604282303086018568) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 130854232637520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 7379517370382741323804) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 16643981376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16711999689) (lf 7453232280287582666764) (lf 16711999689) (lf 16711999689))) (node (node (lf 1433745) (lf 136348502523928) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 12482723880) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 9150593983432754987092) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007699) (lf 7969849205141493235732) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546404981246148614) (lf 14362402902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35738356244511) (lf 918828888695078956) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509781) (lf 101166210834470) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 954873077803057176) (lf 12819095707) (lf 12819095707)) (node (lf 127007083520195) (lf 131953610063926) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025195727) (lf 7305703361494888349704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 999907975236288582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 1008892084880932892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8486511190180933402696) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248842) (lf 8191147079233580695564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473609) (lf 900814488306286603) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1117004865827602472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 14362116182) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 7231871356900223533078) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853246472) (lf 1117024658043895920) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223011888) (lf 119858310889516) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 101166881570864) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 1008922871206674456) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 8855392020763685584954) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025212121) (lf 855758701360300040) (lf 123710025212121) (lf 123710025212121)) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 14227767320) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 117660227125306) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248821465) (lf 7453367386077380771848) (lf 17248821465) (lf 17248821465))) (node (node (lf 900799099506311300) (lf 3539301) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 7527172387765978988572) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 131954818023496) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 7453340366678639755276) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 1080958476085461003) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 14227767336) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 136353804124246) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 16643981323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570617411) (lf 1080958476085919788) (lf 5570617411) (lf 5570617411)) (node (lf 122610379350219) (lf 7305541231908302716936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 7969876242132420296752) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1117019159478976536) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 963882476215304256) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8855392004271011168284) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 119860458373196) (lf 1728595) (lf 1728595)) (node (lf 1648379043718479918) (lf 6493929535256949604372) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14161207443) (lf 12482723851) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 15435874404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018073) (lf 972859988790345750) (lf 17249018073) (lf 17249018073))) (node (node (lf 1286173) (lf 918828887084204056) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 7822320307239519846454) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241869853) (lf 6272568599774962565128) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 909834889216999492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 7527046286976412385308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140421) (lf 1008926169741606976) (lf 51132727140421) (lf 51132727140421)) (node (lf 15503777959) (lf 675616915288408076) (lf 15503777959) (lf 15503777959))) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (node (lf 131953275027628) (lf 136349911810076) (lf 131953275027628) (lf 131953275027628)) (node (lf 46734814781461) (lf 8265105231896812109908) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952559) (lf 7010555462912068419604) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295408773) (lf 13690830855) (lf 14295408773) (lf 14295408773)) (node (lf 104466155389082) (lf 1080958476085624876) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287332377) (lf 909804098395127820) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941725) (lf 7453340374375221149722) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 963872580610506776) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 9150548930943806783542) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832738461) (lf 7010510420318724866056) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 882809985938522174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 7822257242551085383708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 8855355999663247949896) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16644882632) (lf 7010528436916257636364) (lf 16644882632) (lf 16644882632))) (node (node (lf 1302663) (lf 954848891969896476) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 136347495432232) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217476) (lf 14227898452) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023651) (lf 891794095449096212) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 14630838362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 8043735273822407524396) (lf 105015911309471) (lf 105015911309471)) (node (lf 136903762043081) (lf 972874284790382640) (lf 136903762043081) (lf 136903762043081)) (node (lf 3383707) (lf 7969876236634862157862) (lf 3383707) (lf 3383707))) (node (node (lf 15100797085) (lf 1035937872303685656) (lf 15100797085) (lf 15100797085)) (node (lf 127008023109831) (lf 963872580610555962) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926708973774) (lf 855785093397463048) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408183)))) (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 1080981565829988376) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 126456320278586) (lf 13490512069) (lf 13490512069)) (node (lf 6913024067) (lf 8781532959386884407304) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3162479) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 7822338307344378200092) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8265096220299510841420) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 7453376395475658784780) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 837769595577647158) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 123152013983784) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 14630551642) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 101165136740374) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194837147) (lf 900805692213133336) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 9150666019036560490540) (lf 14161584323) (lf 14161584323)) (node (lf 122610245066907) (lf 5534689829625983565832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7969903263730184568880) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 774704900767809564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 13690830912) (lf 13893214411) (lf 13893214411)) (node (lf 65427854647335) (lf 828743704692031500) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622121) (lf 117658213859356) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 123158993305676) (lf 6107619411) (lf 6107619411)) (node (lf 16175194319) (lf 675621313334919188) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1105984) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 7527109346167288709164) (lf 16644513974) (lf 16644513974)) (node (lf 53332287348821) (lf 131956831289446) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 6494019610548032061466) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663780156267462668) (lf 94564711235608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115943860034904068) (lf 8043699250522946633782) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6241820749) (lf 7231799291609604079624) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 108863999836230) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (node (lf 12550774955) (lf 774704904525938716) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 1117015860944044096) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805726941383) (lf 828747003226963980) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 9059893259) (lf 385055) (lf 385055)) (node (lf 131953275011216) (lf 94564711235624) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726248130400632900) (lf 117661971955796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 7969786154746709934100) (lf 17248952497) (lf 17248952497))) (node (node (lf 30238650343447) (lf 1035944471588290644) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 8265042159511796252716) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769417) (lf 999876090942701580) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952545) (lf 828759099599880230) (lf 17248952545) (lf 17248952545))) (node (node (lf 6375596055) (lf 123151745286168) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 1008906378800791606) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690034719) (lf 7231889363602151653384) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522857) (lf 8191327250706466537534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 954873078876897352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960171) (lf 765688907835981836) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695903) (lf 102258474024971) (lf 1695903) (lf 1695903)) (node (lf 1515669) (lf 963880277192015912) (lf 1515669) (lf 1515669)) (node (lf 990910679573102740) (lf 9150666041026793046100) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859763) (lf 909808493958610964) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 15033171979) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015844126878) (lf 9150539918246993887276) (lf 105015844126878) (lf 105015844126878)) (node (lf 136904298930377) (lf 107760394567748) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 972868784883367974) (lf 3260681) (lf 3260681))) (node (node (lf 15033680028) (lf 963882476215304216) (lf 15033680028) (lf 15033680028)) (node (lf 8486466157489772093574) (lf 109963645616186) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1008928926440472734) (lf 101164197216264) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 123152013983768) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 954873077803057216) (lf 13490512009) (lf 13490512009)) (node (lf 15504007331) (lf 8191246156226359771144) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3309935) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8486421093999130017820) (lf 11879702695) (lf 11879702695)) (node (lf 62127843418185) (lf 9150539935839179931724) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941709) (lf 8191264172823892541452) (lf 1941709) (lf 1941709))) (node (node (lf 3422740499) (lf 1080963975187660854) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 131948912345128) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 136354072559706) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7969849206241004863510) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 94560953106456) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 102266795671606) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253867162) (lf 828743704423596040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 882809992917844030) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 162730942472230) (lf 954848888546983964) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698537163) (lf 1035944469373550656) (lf 14698537163) (lf 14698537163)) (node (lf 16040911075) (lf 7453151215494289850380) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 13691027532) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317645164718) (lf 828753600833699860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10182981044251920580612) (lf 918844284475113544) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 102266124582956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348809) (lf 972852294557827080) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 765696604417376282) (lf 1007709) (lf 1007709))) (node (node (lf 86322065875085) (lf 900819985864507416) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 112162400469046) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 8191029983444245594120) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 111063023091786) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 94568469331996) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114897932) (lf 15435874368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870067985174806694) (lf 693631313797922828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 116557292929048) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 12214255656) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400518164) (lf 119860995244116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 101165002522644) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 981902375571374166) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 792716006044074006) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195139) (lf 891813892429758502) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 136347495432216) (lf 1564831) (lf 1564831)) (node (lf 98531217821735768159698950) (lf 12214632502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12913153249393488019486) (lf 828759097586614280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 972885277557784644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879686285) (lf 954848888547180572) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 8265105225299742343240) (lf 5436465223) (lf 5436465223)) (node (lf 16040878251) (lf 7453277316283856453644) (lf 16040878251) (lf 16040878251))) (node (node (lf 1140957193) (lf 1138728) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 981896874993221672) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1008923970986836054) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 8191327227616722354196) (lf 958565) (lf 958565))) (node (node (lf 48929945329673) (lf 1080990363466727526) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028284) (lf 9150548925446248644652) (lf 175926223028284) (lf 175926223028284)) (node (lf 1117015867454570696) (lf 5460866824533992112136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195149) (lf 855785096081817648) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1117004865827602456) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8855355991966666555450) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944728738600517712) (lf 7231979435594699227144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 15033171992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 1080973869248479296) (lf 14564270217) (lf 14564270217)) (node (lf 13134604257418382426180) (lf 972852292208951304) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 7896161312436369653788) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 117661435084876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 8781623033578455236620) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 12214951990) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 16107044904) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 126458870415456) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307144792) (lf 7969876227838769135638) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 8043492070650799079562) (lf 131948911853592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 1035927976698970166) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 666607517010395144) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 972881985465417790) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 10469310492) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1008923970718318656) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 8781316788803793485836) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582794) (lf 3375485) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491159056) (lf 123155772080156) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 9150666036628746534988) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792662171696) (lf 747678907372978196) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408787) (lf 13422911560) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 981879282807078956) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106505241) (lf 765688910721662988) (lf 48934106505241) (lf 48934106505241)) (node (lf 761917) (lf 7969786158045244817434) (lf 761917) (lf 761917))) (node (node (lf 14832345237) (lf 12214255640) (lf 14832345237) (lf 14832345237)) (node (lf 954875284611965122) (lf 116560447045686) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15101305037) (lf 7453178234893030866952) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 999917876880851032) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 100066027552796) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 7822338331533634011208) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081609) (lf 7969741114352389636108) (lf 16712081609) (lf 16712081609))) (node (node (lf 1695889) (lf 1105944) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 109955995140136) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 123159530176596) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 7305793440084505690132) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 14362001419) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356211743) (lf 8855355984270085161004) (lf 35738356211743) (lf 35738356211743)) (node (lf 119311441764553) (lf 101166881873968) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 963880277192015896) (lf 14966579355) (lf 14966579355)) (node (lf 118211393167559) (lf 136351656640566) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025195679) (lf 7453277314084833198088) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 8191327255104513048646) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 85768618377244) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 130857723248810) (lf 882806691430170636) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957257) (lf 963864887317676076) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 13690830888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 8855473100950141190230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 7969741119849947774998) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8486511174787770613804) (lf 1597507) (lf 1597507)) (node (lf 104576584825608357357961290) (lf 6493884492663606050824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 116554944118808) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 9150539925943575281722) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321437) (lf 7969849198544423469064) (lf 15101321437) (lf 15101321437)) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1008923970718318616) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 119859250413626) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153045214564942040) (lf 882780299124572168) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 109960357789828) (lf 3359079) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 7822320292945868685340) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 136352864600136) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 7969849200743446724620) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187977) (lf 11543085063) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 14362001448) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 1008926170010091610) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 8191147084731138834454) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 1116987273641754668) (lf 6644359235) (lf 6644359235)) (node (lf 122610379350171) (lf 7453115184498247565320) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 891809488611885104) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 15435874328) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500821782538) (lf 1008918473160097856) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 56631493189671) (lf 6124985642184786214924) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112709673787525) (lf 3473779) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 9150539909450900865052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 1008918473428697164) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143398363182) (lf 828744804740546580) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013756563) (lf 109955995140107) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1117024657037197412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018041) (lf 8191327228716233981974) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 109963377180726) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321749) (lf 6493929528659879837704) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 107764488208452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 119853479051328) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407143526599) (lf 7969669056758351577100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3506557) (lf 253963) (lf 253963)) (node (lf 1080961229026328720) (lf 954857684640038952) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133264076869) (lf 963886875201421396) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194289) (lf 7231916391796985692180) (lf 16175194289) (lf 16175194289))) (node (node (lf 954848892909928580) (lf 13690830859) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816283967642) (lf 1116987273641459756) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426865737) (lf 909804098797781004) (lf 66526426865737) (lf 66526426865737)) (node (lf 17181802716) (lf 7453367395972985421850) (lf 17181802716) (lf 17181802716))) (node (node (lf 4228112411) (lf 12482723864) (lf 4228112411) (lf 4228112411)) (node (lf 954875284611965060) (lf 117659958689846) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 7969876249829001691198) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856059404) (lf 7896044218846057807900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990904631520952460) (lf 112163608428616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16644964552) (lf 7231889365801174908940) (lf 16644964552) (lf 16644964552))) (node (node (lf 1433735) (lf 954848892238331932) (lf 1433735) (lf 1433735)) (node (lf 1515699) (lf 524328) (lf 1515699) (lf 1515699)) (node (lf 990910679573217428) (lf 8855473099850629562452) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023635) (lf 7969885233938512265236) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 14630469643) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 860289795624386718) (lf 8265096202707324796972) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622493385) (lf 104465953628222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 891803991053746214) (lf 3178761) (lf 3178761))) (node (node (lf 15100780689) (lf 1080973869248479256) (lf 15100780689) (lf 15100780689)) (node (lf 7896134315035445444742) (lf 102261292793914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8265145767599913156766) (lf 882806691161735176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 1417379) (lf 1117010363385823256) (lf 1417379) (lf 1417379)) (node (lf 110514274869385) (lf 9150666026733141884986) (lf 110514274869385) (lf 110514274869385)) (node (lf 6913024035) (lf 7453376393276635529224) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8043699236229295472668) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 954875277900152908) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 8191246158425383026700) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 918834388602028086) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1035951066443415592) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 9150621008329054142554) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 972878684648833046) (lf 16577781943) (lf 16577781943))) (node (node (lf 102814874558611) (lf 954848888546885656) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 131952938975276) (lf 15235326147) (lf 15235326147)) (node (lf 122610245001371) (lf 6124985639985762959368) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 972874282441506864) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 819740897712603164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 963886874261880896) (lf 120410282221763) (lf 120410282221763)) (node (lf 13208400242012121219142) (lf 7010429357724455305228) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688745) (lf 8265123215508996046876) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 1035940071327170636) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 6272586620770541846548) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 524299) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 136354877866086) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007707) (lf 828755800259641370) (lf 1007707) (lf 1007707))) (node (node (lf 10537361557) (lf 1080958476085461016) (lf 10537361557) (lf 10537361557)) (node (lf 112713432342723) (lf 8265060179407863906358) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241820701) (lf 7305586267904576503816) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 972886383511928902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 8486276978811053899804) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947140) (lf 15033172032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805726941351) (lf 7010456379322219577356) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 9060024331) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1116987273641295912) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8265123246295321624660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837104) (lf 8191147083631627206676) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47830836387863) (lf 1080980467862077524) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 8855337969871575646252) (lf 4362575917) (lf 4362575917)) (node (lf 53332287234073) (lf 792714906532446228) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303889133792) (lf 7969786164642314584102) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6375858207) (lf 6711410712) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 8855446061760190873654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690001951) (lf 7305676339897124077576) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 8781623061066245931070) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 102265050841116) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097415308) (lf 8486457146985404858440) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906660555) (lf 7969759128750899150860) (lf 15906660555) (lf 15906660555))) (node (node (lf 1695919) (lf 123154362794024) (lf 1695919) (lf 1695919)) (node (lf 12349489300) (lf 109957874253864) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 972858889278717972) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 131950455947364) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 116559775957036) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008925627905638600) (lf 972885279906660420) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293449) (lf 8191327237512327004198) (lf 3293449) (lf 3293449))) (node (node (lf 123155906789520) (lf 1008918473160097816) (lf 123155906789520) (lf 123155906789520)) (node (lf 8486466157489704943750) (lf 7822338323837052616762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1004422578034032798) (lf 972878683709308936) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1035951066443415576) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 963880277192015936) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 8781541966586139164680) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8855355975473992138780) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 116561923440716) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941677) (lf 8781559983183671934988) (lf 1941677) (lf 1941677))) (node (node (lf 5570224147) (lf 12214255623) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 819240) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 1035951066443448416) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583256) (lf 7305793441184017317910) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073901723) (lf 4295295000) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 900819985864589366) (lf 14161633475) (lf 14161633475)) (node (lf 999920078253801626) (lf 7010429355525432049672) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 891817192172601406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 162730472685576) (lf 963856087935942684) (lf 162730472685576) (lf 162730472685576)) (node (lf 14698504387) (lf 1080980466318344256) (lf 14698504387) (lf 14698504387)) (node (lf 15504007367) (lf 666609716033650700) (lf 15504007367) (lf 15504007367))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416572945) (lf 119857237147676) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698602707) (lf 8855473095452583051340) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7010510426915794632724) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187332) (lf 954873077803057163) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178115550791936065562) (lf 900814488306450476) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769431) (lf 666609718516678668) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007677) (lf 7969759136447480545306) (lf 1007677) (lf 1007677))) (node (node (lf 121506572230805) (lf 954863182198259736) (lf 121506572230805) (lf 121506572230805)) (node (lf 112713432342661) (lf 7896161326730020814902) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 6272586614173472079880) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 1071967774337515594) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 6863008536317934354460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 1117024657037197376) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081639) (lf 8191048000041778364428) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187975) (lf 117656804573208) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 900822184887795752) (lf 1532083) (lf 1532083)) (node (lf 119311307530437) (lf 1008922871475208276) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 972878684514615316) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 1080981567373705302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 8043699245025388494892) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048137830297584074776) (lf 82471627128854) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 1826975) (lf 524312) (lf 1826975) (lf 1826975)) (node (lf 113812943986883) (lf 8855473083357955145782) (lf 113812943986883) (lf 113812943986883)) (node (lf 12913148743045081579550) (lf 7010555456314998652936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326251) (lf 8781623064364780814404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 963856087936139292) (lf 15906250925) (lf 15906250925)) (node (lf 6376005711) (lf 117661166649416) (lf 6376005711) (lf 6376005711)) (node (lf 16040681643) (lf 792710505600253964) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 819749699241558060) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 1008918473160097832) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 958549) (lf 6494001593950499291158) (lf 958549) (lf 958549))) (node (node (lf 1261056275853262868) (lf 15435874315) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1441187619047702576) (lf 117659287601196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1117015867454554312) (lf 5534653800828964536328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 882806693846089776) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 13690830872) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 112162668904506) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457348696) (lf 7305766411889671651336) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 131948912345112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 1117002666804314176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1603345246266892386) (lf 8191327221019652587528) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 8265096193911231774748) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 8265123241897275113548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 918836587893719098) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 16643981352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 131956428636256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018103) (lf 891795194960723990) (lf 17249018103) (lf 17249018103))) (node (node (lf 8043618172539944263818) (lf 136347495235608) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 42336097181763) (lf 1080963973643763766) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510321755) (lf 7969660047360073564168) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 999903583229689918) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 6862963500321660567580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1080981565829988416) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 828744804203675660) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 10469802012) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 131955086458956) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792527724592) (lf 7969741118750436147220) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10537312389) (lf 981896874993221643) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 1008900880973955116) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 792710508485935116) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020074998952721350716) (lf 855785094605422618) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14832345229) (lf 102258876825624) (lf 14832345229) (lf 14832345229)) (node (lf 7822338331541218279556) (lf 8265105215404137693238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304989) (lf 7969687068957837836296) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1071975470918910040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 33538393350157) (lf 837755296893321244) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871693) (lf 7896125307828606435400) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355549855944) (lf 8191102043237306908684) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1302667) (lf 196619) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 112155286831144) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 1035944469373681748) (lf 121510599237781) (lf 121510599237781)) (node (lf 811059) (lf 7453367392674450538516) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 14362435670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 9150503889449974857772) (lf 34638576148527) (lf 34638576148527)) (node (lf 136903762043093) (lf 101166881923120) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 981894675969933336) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 900822184887844922) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025162959) (lf 792708306576998408) (lf 123710025162959) (lf 123710025162959)) (lf 3211569))) (node (node (node (lf 79791760605869320014209030) (lf 3424613) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 1035913683047809052) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1035937872303915080) (lf 7449731147) (lf 7449731147)) (node (lf 130857723052202) (lf 909828289194442764) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 116554944118824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110882003) (lf 9150621006130030886998) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 7969759134248457289750) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 16107044875) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8855446056262632734764) (lf 4765294659) (lf 4765294659)) (node (lf 104576584825608357357961242) (lf 828739306377019400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383))) (node (node (lf 1400995) (lf 1035944469373550616) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 116560715481146) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321433) (lf 8191210127429340741640) (lf 15101321433) (lf 15101321433)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p41673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c86d8158a2ab01ac14a80f0a2a7100424e514b838e023c8a551518be2128a8a7c10b01e1453617a87c2a297044c17a90f6a293037416551478be207c28a2c03d01494506239805f070645028a1c05f22830fec1e847838f06034a89fc835093d44f608180f08f071e0c3b5807c8f131e24069513b8ed620e289cc2b3056a2b9a89bc77f01a542de85b821ca1c3050c27548a59182229437150c386ae271a3e1c05f21c221ac3e1821b002a001c86150e180be1dbc3ce90e0a1b3436410f47f591261fd289ac2590585431e00d80d3218e1d523eac86b0fa944ce03481e10a12059a406c8a9101944c6363900ea25f0cc41b0481b8ff2206a896c6c705951d6e3ad80d28f031e0406950c98662034c8648182a2571e340985129a2160dea893c1050585449602f80f5014201ec891c76b0eed44860898156847f0cc411f511f8b3e12b42e4857ea23b172468c50a980d642a288dc1db22330a5c1b65117846a1f2c4595115869e444e158837a8fdb23043f6511185420db2853c0670096429a887c83f0ff21df23bdc7d510d61dea886c10504ea0b0a876c095020a09d4876501f809a407a885c8af0ffd442638c91078e7e22b446088be8f97227c3e5471b8de612a42a585a10e351d863b08848a1530a548545105a0c217da42dc8c110b51fee15c83728fd71fac46587fa915f22c445747878f0e034a421c8c110851d961b987650fd5440e0ed8370a15f040c857478d8f1a22ec3b45101892217aa85cc06903be42e287fc021214d43f608381e88fa3034c86387d08f9f22e43e74087809a021a87dc1f70c5608823dfc8a90f7d1dae454876aa1df018c11990eea1f31ae435240818202020287bc06101a6436c0af50f591961faa879c0ed06e11f7e3e887df057543c60258082a1df00fc03c477591761dd2876c053016d4396048806303ee439412087bd21d722ec3e850d9a1b21efa86ac06321c91eee06980a30eb71dfc45c87728eaf206c069875b0f111d4e3dd87c30ea61d5c3b3881921a943a63c180d2a1ab435403e481591522052873c7c310d62062872c1f70439438e0dd81e8a1c301e400281568fbf22ec3ef50df8096020286ec2a100d60c1c85450d7a1ae034a3ccc8a90f31436e3cc90d991521e0a86bc785208a055a3f0c7570fc1435600483d0a15f02540dd90ae8f2b22e43ca50d380f242c606990b10ecd1eae44987aaa18343043dd50d1838a055a867c2a10649433645c87ba8f4f22ec3d3481191722042865c0d321931e9c863c8bb0f01067e04b819ea18b036416147c1823205923cdc79b11261f02861c15700f21e54860c8b90ecd42fe0ea836ca17b22ec3c650bb8eae1f0a85cc30902c942de3e180d30eae1e1a85ac0210066084a0d1c097034542ce0fb821a834704840d150b191721dfa857c051016d42b60268080a15701ac15090a983fa08a244ec06b054207f4115475f8ebe2272853c1070101429604b81a286d712342f7436986d603ac1b450a381da0db2850c3b50fd3170427247638ec61fa284fc55f0e59427610382090de11c6e26788490e361d863b088b4a13716ac2fb47fb8ff60dd284cc0ab08dd425e37d8716a12b05fc0d4506da0da1faa3aec8af0eba1ffc1b9509385aa0bba83ec1e320fa0db2848c70b06561cb2847d03700711d963b287faa11b17dc37b84a710e62114267508b85722e12844c1ff00a6084a843c4af0abe420a842c4af0b86420e0a184e6a1030dd417e907f8ff61f8e46587e2a0fb03bc2f6507b83c60dba83cc5b70e8d41de0a882fca0eb1ecc422c8b11089216642c88cb0f5d1e863b087a0a0e7015c1094841908241c64658858a0df2164836c8cb115541ae08582c2a0d31b043a35067853a095a832c73f11861d7443f861ea0c71a542db843308c9418645788b110e5417e37b852f094e133282ec20120b707fc1a350598a321444095505780ce0424040408780ce107404350558b7a07b2805c3912015414e31b86f0a0a31d2c3a68666a09f036406e85eaa09b12340f085190bcd412e06e80ed03d5412603683e90e1a0f9a041c067020e020a000c009000a000423a83f909ea0f3c0ac9047902e4116449879aa0870fa4820c6370c821bc281fc1d70bd540f607180e9007140ee37a862320731cfc43f88b1118540de10082030de11486386852100da121c1f4503580da121c1f350338e121792818c107205f074c0f4502d892203c2815c11f098140a62de846aa04f1b943758522a04b075c2f3502388e61282810c10703a607aa80fc107203b019c040501b820e019c20c808290c722e443150198232051a80bc5bd08dd07ce06b80e503dd07b60f980d903d9405633386630e0e1bc2809c06702120212808c06708360212807c10b0595403614c86b4a017026c24384388a4f149c37385208bd3075c0f445e58bd203b42f250098e7e0dcc45f88c10ff9401e34e90058b8a1d1a801c57d0e7e216446588bca003081412b4fff8de61c6430f8ffd915a21f6460887c9ff7098c7fcc73f0fb6227c4624ff78d3a3fd62de87469fe7167c2bf4ff18de61bf429f871a9fdf04a40ce4fed8de6153438e4feb8de61bfc38d4fe9896612d401c4fe78d160ad435f43338e620b441ab834906653f96102829b04613f8e2cf872f0b9212b42be4fe1856a1a2c1314fdf842e08d238bc6f30e2d) (q (ReplayFast.packedGroup 6 0x48d61ca83930de148ce40d83cea193024414490c88fa3024414483310fa148c68758244a45f16f423250c1a1820872916c29720d548ae860821aa453104c0425227899627aa912c48d07dd488e23c84751f6e3eac31e9221881a0fa290fc4791d2d487603481df01e1486e01e8401089201ec90cd1230145485e3668746a42b07840b252138d9a1c9433352118d2a1a02907d07f06e548362cf88a2a2eb01a48ba520b8fa61e64890520981d607a2903c28b21d1481634c8746a40717043a3520186620a243d287cf23fe005412251ff8662071c0c151fd85e20dba8fdc36d06de47e616e8346a05b078c81651f78d6a47d63088680a3e7157425790a0a3e30dfc1e751ef8d5a03c28f6c4ef02cd47ae02d83bea3d345141e151e78b5a1cfa8f2c4912371478e18d83150de140b6152902ca3c31a4c34051df891a0f9a8eec7a5030946fe8df8130a3b71adc33151d98892028a8ebc25b22d14756395832ca3a718f41f751d181b603641b651cf84f21d1a8e6c389077d472e01b83c0a38b21dc3c48767103647128e4c40500fd471e81b8212a38b01f48e1c009079d47060ac91bf8f2a1e2a8dec4f902bd44fe43b913ea377132c09951b9854a1ad28dbc787236b21ac35251b38a1205aa8d8c38907dd46be16b8346a35b1f3c12051ab8a2a232a8d4c4ef0c4a0fba8d3c32f030546963b5807ca347123c8d0c38907d1449607d84052249467e026901ca33b0dfc1e8519b900a1cfa3efc27f0fbe09028ccc6871119465e152836ca32b0e2420683c2a3271a543a35191a07218728c7c12305dd45b63bb878f026145ae1c483c2a2d302843bd8240a2bb1cfc8a9c80506e9452e2de81eea28b0e3c1c686f0a287014c13c8463017544de0e48876a24b1ae423c849ea1f70a941b750e780964072872c41522e1437e1938166a1b310441f643278e220c8218fc31f0dd20c9a85bd0e707a1410e046916a9fe7018c85b4fe180c64362465c06d2085232607f91688eaf11ec3ab475380ca1d4a290c5210a4508fe048823e918f03f48a948c581264572460c28d229522fe03290fa91770234892478580ce1e1245cc06d22d922c623a9142915302348a2489f850e439203ec05f00f901e602f807880f7017c03d407f80be01fa2c0c72f0b0115f6397857c8c431bd43104183811e060a10dc0630435029604680a4848302441204185811e06120c3c08f030d0f4603283d0814302340504425812610921e7c065079d0f5603283d487a701941e9422180c6088210ec0630439087e031821e82bf01840af415980c205620adc06102b50576030815c82af01840ab44238126108a213c093084d028e04680a289a31bdc26844d58dee1352269c6f709a5133e37b84ce848b02441224429812610a238cc6f30e31160e39785828aff1cbc2bf48978e5e3fca19bc731066d0cd639883348e3b1bcc38e44cd8dee1332121c091048522561a78fe08c471bd4311461d8dea187230fc6f50c3d224e03490de909b22c442647e791621f9a43fc8b110fd223646088be9057230441547d991821f623d8c8c10f61214e45488528f1f22a43c74877917244da3a8c8b90ea1208645c888c900f22e44104805900e20123f9c8070fe51f7640387dc8f9b201c3e647b9900e1ee23d1c8070f4521d643b8874909321dc424483190ee20c240fc877103d1ede43b87b69117227c445482f913e20ba40ec89f1039220644f88808eb3232c3ac48879196221a3fcc7f9112d21b63fc886c90af1fe442b483f8ff220fa407c7f9101d21ae435889490d3224c4344855912621523aac8bb0ea9202e45d880a8e7f232439f48c3918e1cfa45fc8bf0e7d22f645e873e914f231439f48a391861cfa371c8a70dc51d6645186e280371d6400d47558eaa006a3a8c751003542ce03190b2a1a3044c03090d0a23f1cbc88f50878b86421a84fc709213d419e04c9066a023016c8084439813610e205fc095017d02ee04a80ba845301ac114423180d608c2116c06b045908ae035822a845f01ac11742578132095a800c09920010fa603683e882cb01a40b2416b80d205aa0b6c06902d902e604a80b8816f025405b40bd812a02f20b4c06902d1059e0348166810b019c0424fef812e3fba0cec0970339066e04b819a8343025c0d043eb80da0faa1f6c06d07d90f9e03683e6a06b0e4481a5013809a404a80dc04f20353f960358fe4a31b074c3e0c0690f81462e30b80388fb7227c3ed50ef81f643ba8c4c06903a60592040c04900d20202890c1c700c60bd489051878c0618143a3518583ae17fc0f551838bfe07b21f7c06d07dd46060eb85eea2ff17ac2f6917d896e16628bdc69704f51fde43587f6904f1fe441347a591721e928bcc035078945de0fe82a322cb01ac8b2517583a603c28b9c1fd04251f463e88244a2e3019c02680848f0b196404240d38f0a034a8b7c04900ce0202856c0d901ca42b282bc04d20ad45b620a8084a2d71d6c05250ff80d243fc0b34089809e0222896c29922591e464498790a2d30fec8b3c6b9093d459631f822aa2c7024487b516190221d9a3abc05f01261d5c8a048a19142201c402837aa2bf13bc2f7515d870610a286cd0d901a542ce14390b2a2b7204c411c8bb1045456604c829301e1455e03b8a128eff017c069877f11721d9c03e8007216d0b0616080f0a1b7) (ReplayFast.packedGroup 6 0x21ac3c35367803e084a9b2c0e301be026c04b934b0bda165a9b1c09b012a11aa884c6f322114d8600f802f04254d7e25484cea6bb026c04b85b526b141de3829076a6b7129c29984cea6b312c42cc53578c6a1bc2498c69b04f52476498891ca6ab09ec9a9c0e101aa0b2a8fbd1f70cfd0bf637f82fca6a31fb43f2493186ae24c29a7c68911850bf617e87170ec71d8c45b534d83ee1d429a5c09b012e45f2891c03d00f6448c454508186921bfc168835721014d26384872ca68f00b406f8164a54b4a944515345a5aa13329a1c6f30e2e22b49a0c87d111a1b6430f533f85360814115533d852a4cc299dc05501752bfe57f8af307462baa99cc48d11954cde105820d0de14cd642d88710bed4cce048827f0f0d4cc60fe822aa65f17fc2f6522187124882996c62b07a54cae08990daa6530a340e790e8a64f14541c983eea64b05cc0ae53238be61752973c10504da02ea954c1db067a066a93ec10b244f0754078521f8b7a11643a351d7821645a60eb80f0a107123c1f64efb85263bea77fc25904253bee1358ec783fe095a760c1d524f93ae601a93071fd2051a751c68725ed391e3118ffd0e3137761a783749ba70f6401c4dd180d24c8a6e6c4b7255136962df855b095e420a6c8c05b23d135f621f843d1c61006e00d832c9af30d3c15a90089aef1af43bdc75f1165006e1b482d725ce1c241b481d503e21d2c0f485bf0e8e0cbc2b18347012e06bc0d88193031e46241b780e701de09f41508297054a006c29286eb097200ea337ce3902e6388a01dc6830d2a10e200dc70903e2158c3a5918903d216fc3a387150be2069427786070a221bc42738637072a0fa41f88415081a40dc01c803b0cde1a5400d92731aee35f43bd810f02de1e36098878d00f51dee6bc8e470ef63bfa6bcc1751af23bea6becd911afa388c3bd8ea29b2338e43bd8ec09afb05cc75c8d798aae215c3b84d77a4e635dc7528ecb1d8e3b340b9921b1c5535de6bb807b0ed21db485e88550262155c0878f049aef05bc0ba8f048037006c6d38d7d1bbe364c6f08ddd1bb205c421f9226803736446e98da51b12361c90f8d7b1aee35e46c18093087a0e042128061021e07dc413801a9b4b1dec6e68da51ba21124265817113d51dee07b825b01421dec1214d919aea36446c780f703ee475a6e9cd8b1b96374c07b804304b645a275cc0fb02e601e403d823308063ae277dc03f01f605d403d90ef08063bea991c06d0a4d0c060818e3685f30be436b8300a64300f498fc43f0145487e239921e8faf1fe43eb531d81b607c20c1c1c50226060a93ec29706cd003623f828b01f210fc05187730f9e201c2128427001a006493e818104894c6e14b836ea63321d4461531781fa11cc86d51bb808e46ea98ac099053a03c2989d00b26231a5433e530d8806132c986807aa61f043c0898e24a61b1e34099530b824e429286dc06121b54c2602d8038a60f184c982c70f0de10af635c82bca6071434980c1d9024205b297fc50525fb12341f652db890e4b6a97dc33d20cd1ed62d88353013e11543da81aca5f3156c2b083be859b041405d42c5859a036c1624a6594ca0d445f1508d8e7a14b484652f78c16187a97ac4a70a5a133a443c88710f54bce2dd8746a5e316ec27252ef896e1652976c11b03354bae1da84eca5d312c485052e783aa4b9614e836ea5c712c427252e18ad24b3a96fc6930e8d4b7624886b4a5b70e441f443c78e921d1a1dec3bd004a0f1a96cc8a70ebe1afa96bc05508b60e2c1df52d59092230a969c74b0e8d4b462cf85f6a59f16d425884e6a59b10cc92952cb908621f430e86dd09994b262d683a708a54b1e1ce9062a58b12c427552c38b6e02d4960c19303814afe3888528a57b1c4419144e9895e13a295dc4af09cd4ae616b92b7849a0d1a95ad2a7099d4ace3a68746a56316dc2198592a55f16e495452ad8f6e230a955c39d09c94aa60c98594a54f212445a8716a54b211426752a3853a0db2950c80b106d114624b868908a14a7e1ce861ca53b050427552878b564a1a94dc543099a0e7423752998962164a160c2bf05814a062d09280a217442c1ba529783ce07940785295856a0992419c8330fba099a949c24d0cf9441e8838716a52309341a0528f905e217a946c24d25170b5c1a052898126023424b8450a50f023c046928586a206aa941d11f10ba22bc38b52818952160a881c29d067a440a3dac82f0f6949fe0318819102a42ec8748011043949f6049847f10ed44f604a913ca4f716dc2cc52798712102c1f3527780aa02e293ac775102549ce07e80f501f639da938c3d122c201f2937c48d03a2144492e858d03ce179a936c7950ee549ae308867aa4d303dc22180452085499e02083f707a2458403d52659d2e18ac7465263809202e22f1c5e3096e164a930c1d90242066a92fc69d08d949762c68feea4b7049c16b819aa4b307640b2525783960bd40ab525587820f1420b85b509cd494e25b85b30bb2164a928c11b03a206bc0cd524f84260b64177524d871214648ef5169850e07dc8b4524b81f2011422480a4a493066c0cf81290b25491e026841d010949160e981f0a48707540f8524183c617b28c5c6192315193601a811d023e0fbc323c6470c9a1bc291fc5790bdd48f636182c8a47702540e052398b861d1a91bc3050622))) (q (ReplayFast.packedGroup 6 0x1b40338eac822b189c08a806d00ce366c756cde91bce0fcc6f64eab80d2019c6d683f31b61366e08a862705da019ca008d9c91b74acc9f546279b36100431388db05da509246dcd9b0802236a6cdc627022a01b47d182ed1db9354e459871c9aa3174c436879e91b7045403694208c4f0fec1fb81151dc20fec1fb811505da3e9a08ac3f1005600741e08ed305da3aac6cd862700d2045427c8eac822b3aac3138d9b09023b4c46d852b00d601a4758872b1d5a3af46a98d51039a3aec71b846108b6118c77683831d923b2c0498281046603ec02e807921d201d440a811507aa005410c90f69d93485ca174ebb887600f407a8ebb1d9601ac75e80e701ae0174a1782c30d8e0964779828f20853aee07a803d00d63af402e801d00520a0477f90429d63019c6ce4eab9b360fec769806711b6189c0348d8d09f20fc4015801d07861cac29593eb0ab6235c4ac817b0f4622dc38e4d9b9da6236c31380e501ae01b4a208ee5228e01b40338d9b1d761cac0348eab039a11dc07e83f100ba00ac00e8eb128861e2441f83c10876128435b86669d6315e403680671b363aec39580691d56073423b80fd07e2171c02e8eb10f1221b42e984ef0ae615d42dd84d70c0a164c90f93d69d63035c036801d011a024c0478e331dc63ac40d8845b01713aee035806d1d760a041478ec91dd61b1ca17544381d201b404680931c664efc771544185da3b4a7b3c7610e393b4e46d806d00ce3d9c2708d951da60fec76a543f8f3e21b42ea543b8dde1ba429454398dfa1c5a46dd43305da236aa1bc4f912b501e607d8233050221dc86d8767000a01e246dc06d11b650dc77384051dc950de1fe83fb1ddd236e036806711b6366aa19c06d28663ba677483fd07f63ee2774cfaf080a3eb2313d4372872189c774943aa87b07dc7f9543b87fa0fec1768fb8a873189c774943700da50e420282ed1f5950e603682ed1f5d435614390d49f0f3e1c2028f88a86f3ba431382ed286550d62de83bea86701b40338de91bde0fe46f654318d361d1a4abc95712520ad447e4ee99dd2189c03393f105da37c2a17c0e701ae0b2a9f8c5ff27d54f4e34986669c331a6c3334d899c32110c6c44fdb83264f4a7b4c5a126bd3ba69f5806d1dd210041fb85ff1fb53d9e1f893fa9dd3189c1f8806d0056007477488ef27fe3e9a774c2ed0c4d23be27083c291b301b40358f6927e23d9a313cee911de01b40338d9b0c4e2362774c8ef00da019c6cd8ee5080a01b477485ff1dcd4f5ea0083f1005600741e048efa7ae189ca1788d991b201dc477542fa7ae0ff41fd8ef10bfe3bbaa16d2cf0bdd50ae3128664a7af019c6d093eb00ce4f5a0fcc1fb03f21d629ebc5ff11b7367c1fc8d9c8c5b205c40a904521d2003c0ac46278be24faa0a5c6eb0dca149208ac28100ba1e043c393d70eaa42ec3168627022a045c10d8759029622ac38b88daa853182c30e5427851a4532a12c06d1dc9508e2e092baa8433eb4a0fc3f71f4d50760b788dca83709d410954198d2a0f02a0bc8cf10ed5056219867aa827163c2f554118d3a02d4237540f86de37f2870c5c321c150361c18422a6570714995540b8b6a1d1aa04c02b003a1a641e048cd919a436aa03d3ff1bd150162d385f6a4e300640039270a8071a3c3114f1788023c5aa00c06d28020fec2008edca80301b40338d9b07e63662863c3a51bcd052e0a6814b218d4ffe1fd84011f454ff63b38811079d49d693a80a2a7f700ac00e83c2a6331a1c98c4fdd80da019c70f83fb1fb94fe625384cca7ef1c2c19593dca7eb0ae41bd4975922a085c4ba526786fe499a9f9c9290572255a9f8c06d00d6019c1fc84051b91364e6d381711b254fbe035806900ce4fbc6d181751d414fbe035806702e605c46c753ed90160ea29f5c0e501ae07c29f4c2210f36057a9f3c16f1e194f967d8862b1f814f8e13582c2a7c316e43a353df8d3a0f029eec06b00d20b5419253db84663de29ecc76d102e0fec1e7800900f54f5e1408ff28ea71d4c10e53d5a0fe0dd29e9c2dd06854f460ec850d02cd4f3e1bf83f5079d4f36147821ca797170c27253c9893a46968d28838a75701249d553c7891e0fa29e2c6110d054f0e3229330a78303b406e81f0a77f116c9dec38b08714eee2c690a4a773427411441878af6061a9dbc1cf05220d829dac061039a1e1a9d9c4b907330e6437853b18b1e402a9d7c28704414eb60e5815e8bc716dc21585e2a757040404253a9a2161c729d3c06b045600bc07853a5915a21f430e485990b206aa9d1c4af27431c44378539d8d1a4e729cfc4b3078142862b590a0a73b0e8c30e539b83aa4c529ccc3a52595131636e84c50c394e4e1a99392a72f10cc23653959062220a9c9c691013e229c4178454a7231c4428f538f8d3a02d413d5179804245e29c6c68f069e0ac4134538b80aa02fa8fac09b013247d29c4d37f0cc54e1e6e18f5307ee3d5244dc87f11354306860807ca70b3c047a682f51ee94e0e2d7812f26b54e0624a86baa6ff15949a44e458136025c2dc85969c834dfc722843d1c814dfe21f84431e354df637782eea6334c642fb537b8ac64d229bcc09b012a1a542355377909213329bac5c508d54dce34086830d261ad29b8c095013245ea9b7c56709c94db604a80970b86050c0e0536b8b76156c95d53698d4e) (q (ReplayFast.packedGroup 6 0x39406b872b0aee12bc27589558b8607aa494c5a109521332474c6870d7523669f583f100ba118475886050e561d1ca04866691af1cac333475d8eba1c72313c5790bcd13762c7819c81d30bc4881405d822a50749f581f300ba0fd41fc80671c0e04540b884f5025a0fc446b936b27f5017626e81f3022a0fc40338e1d07e611d470488d927d63ac4474862701d2043c033805d02ae435c3cb808d0126000c85e8d8b1c36116c4aa462780ce039c07f8de11b363b22074c3f100ce07cc70e83f31c124fac7588115025a03a407281cd0c4e3f72474c06700d6372c07380e505e20bd4a0748d980d6019c6e580e705020a3c6f091311c41137603381f309ba38241f98e1c89bb039406b84dd03e11eee37386ef0651189e9fd92cf257617ba26ec3f11d6207cc0338115025a387423a806b1b96039c07280d700ba00ac00e81e9034a13743a08d9b27f650246f092bb07820a0407f90070876118c4ab8d8b029e023402187ba89bb07cc03387470c023744a1b8e1e88c3045403384dd08c2189c0b781711bdd189e23081f300d2019c6d483fd1e1d118608a84dd00ce07cc03484611b520fec9f34461822a13740f980e501ae019c0b7862708c213e46f888cd8bfe07c2230c06709ba04540b78ded00ce137408a816f08c235fc04688cd00d6370c295812d03e60fc407280d700ba00ac00e847501f24fec1e0843b27d607a42ff936b0ad206946f8892912b2028c0e6871d0ee622dc43b880505020a341bc446187e2039406b8460919b019c26e811502de0fc407280d70086011c6bf8de708c311848a187470c0a07c226ec1f3022a01a4033801d005213746d4810f1bda11d446c81cd09f223346ea88e90086506c6bf48e980ce13741f8811500d236a46f681f307e6379c46c84f911d21e5c85e93fb00ce01a46d4810f025a039406b84c3026606940f5936b11ad233603380691b5201ac6e1828101fe233246cc4dd00ce2364a1948e989ba019c0f99433022a01a46d4810f1b0a23669f88df088c300ac00e846111d113760f983fb022a0fc4036806b003a00a446c943328423d648778f7b27f61374109827724261d1a46cc8d9022a07cc1fd80691e1a043c3b490bd007e0fc470c4d85839a13e40ac48d983e60feca0f41f380da07cc46c8d8527fe3eb26c2c11500d201b446c8f0b021e07cc0b7803f07e236143c58e189b0b23640f9806900da3c2c1f88d851f5a03f49f585ff1f62073423b86050c0638547bc8dbb0e8d3856036806b1eaa01741198281282d37263a386cd059536160f9806d1dd223660f9806d1b0a38547c38e151b92045446c81f292ab035c015801d01720efc0d289549c2f4b3c1df48d99c2e043c0b7803f07e223648778769217a38669fd84c30269385e03680691e42101478f4e1587e2236c6e44e0f839a055a46dc72b005600749fd84dd0782199c34c88da9b9307cc08a941d1b91376e15a8dcf869e0dea6e4c06d00d23c5c78f4d859b0a039c6cd4dbb81ce035c015801d28124f7c1644d859b76039c80786cd1b924fac3018d849b930fc4036802b003a0f046e4840508063f426e4cfd308023f626ddcec901ca035c2e2914a92ab130c09948e989ba0efa468c5b708d507ce0368067022a37a470c81f28eab02440fb875483e74fac033806d00d236bc08781f31c26239407385bf0c0a17fc7088e1511d223444aa8d851bb52556033806d00d236bc0e6847700d6372407380e5050203fc87b82f105ea0dbc6fb48e980da019c0f98e1300d236bc2ff8e15039a384423b8605021e23942df806b1b92039c06b855b11d236ec04789551b0a376c07f88c121ee37dc178801a9b0b366c3a3495580ce01b40358dc901ce0a041478ddb2262385a474c06700da38440d2806b1b920fc4073805d036236143a3808d008603e49fd8e0323b2366c3b98ddb050221da472c0e501ae07a246ac711065107ce1f881f3098601b403384cb27f6380a0f9c06700da01a46d781710a5604b407280271d76373c6c281f31b7606740dc88d52576235a0f9c06700da01a46d78171025a3aec6e78d850a56043c07480d7003a07140ac87970f4e3b4c05c80b70d3a239447481f312922554276817f277e383c0c387471c2a180481241f38d3a01b403485270e8e18040f948e980da019c2308e1107fe380a472c8e928462392769c06700da01a46d781710a5604b446a88d70b864aea6e7c06700da01a46d7810f1b9e36ec0e291c11da5373e021806700da01a46d7810f00d6372407380e5004e067485281a502661e2c3c787950eee495c0ac8df701860cf40508dcf04b2096c8358dda9d7714ac0368069259e252429385d927d5386608a806700da01a46d783f109de384470c8e1309e60ffc70a8ebb1c053b4e02181a702653aee09680e901ca50b49fd4eb1805600742dd94349c33019c0368e1127d604540348daf021e37a41f888dd02a2053c30186050bfe385439587471c3211dc035806d00ce372407380d71d763ac4140828f1bb648f470b4eb19da601ac03680671b92039c02e802901a643a43d587f50f7e3ac46e78257065e19c43368e0f1c2e061c9db8dbb067a37da769c06d00ce02440498dcf0ce2383a75dc0e701ae01b4033801d01f203fc6c28ddb01761a641644eb183ee0a1c1f8942b04413ab62e084af09d5366e365900e8c4f) (ReplayFast.packedGroup 6 0x179aa90c2e305ca00e291dc09724754c5e0499316aa3f03bc06e82c6aa3b070408181f0977f1bf437f8bbeaa370d0433a86f0aa3340f406f85eaaa2f12bc2af84e4aa2b123c1f3551382fa160aa88c7fd06f53c7e01c82e31e3d543e02880b69a131c3c30a86f09577543c68485a51575543e2cf85ab1569541637586e72a0954362e080b12a170eec2375509aa12167c2d48ca4aa1332b42d18d0aaa0f167c51c4a7994f2167c53d5505844a1952883c6f3220d540e3768340aa030e7427554ff9ffa1c5aa7ec5b509621394967838b29f701641e054f9813e06aaa7bc6fb197553d638686f0a9e70b741b18340994f329c2d485ab1525329e65385b1157153c63878f1ea9df53bc65685b1157953be2d485ab153553b62da84b129d7016c02b84eaa9d333542d18c96951b168c54654e78d3e0aa436754e58d1e22329bbd377110542662e29098a9c716842d68ca0a9c308a432a54df8d1a0e9c9a254dd8a820e9426654db8b4216b465254d980b60f0aa6bc3a7259553562d085ad0b4e327aa69c103016d53462de8606a96352c4441462f8b5a229a29dc3cb0a761c5c459888b0c5d533e30586fb1ffd533634f83c90c5d532e16e94c98e1e0c92a63c805222953162c886f0a987042c90482c2a68b1bdc9a247a390961e8c0bd54c182a2212c3d18176a97f1c341f0851ea72b114c9ca861ca97b1bec38c54bb80a602faa19c5b928650e661cb839898ff195c32e8c7ea97314c42a18cf4a96b03bc06e94b4a96f027c22954b5858652b2133cff904cd52ce02980b8954f2a9c2d88c948f73308c2d88a7486ef1ee44028351068e0d040be835503560ddc04e82a904f552c642484d4a95f1bf462154ad89161b3aa55c4bf03321652a54c68d11b14b5696a84d4a94f0b7498354a585ba0d941a054a38682076c0ce54a1854a1b3aa4fc0b304f54fee9fd8526a93b1c1c32a549b8e1a1952a4cc0ed06dd41862fb90610e2d41be8378582a53b17041dd929ca92f0d5ca2d549580ba24e2a49c29d2923076c1b6548f8d0e51f2a46c6e10b05522e25c8038a25344a438b529b8b8a22b4421929aa913134ca43c849110552160219042a9071bac372851ea9030764090819ca8ff21d42fc547d911a51ee456871ca8f3212426954778c161a1c8c854758e12159428f49dd8a8a2772a39c03905ca51c625d86f0908312a49408841099951be25d8161257d51b696588aca8d703fc89f471b825e1c6aa34d0712501519e07581f0a8cb418438e54638caa196c1f354618ada181aa2fc05b08dd51761db846ea8b7442c7f5545983a203c2a2bc8ad0e2d515683a81a893bb150429689dca8a714dc4fc545183a207ba9e4c0fd27914e4e2d89392a89f15449d4525580b64952864c1c721911f460e387d0826b011c09a53d981fa4f62a26c10722e10af607f82bca653018c99447b58d221ed2991c477264544be144912e8c9b123c32648c988f223223abc0fd0ead3c861a68f20a897042c922475580c61d520c3c1c9030d4e5e2db9396a65b120c99651d981f2476293ec29724f94cbe0eb932ea5131a24944521b81f2486a11fc289047d512623d88c4917f0a2c45f48bb807a22ea9b7c5bb26dd50d62dc9434a88f016c8714f1788e63c5a771c1dd1dc513760ee84dca8231714a085131853244c29bcc5bd26f151160e98166a7a304849e8544383c643ea97ac5a725e937362dc8dcca4b3048492c4109821222e2454c0f51151484e0ee92129be318e46f8537b8e964dea92ec1dd24b9400614d9000927f167c2d4893ea88318ac3a954378dba160aa1ac1930b2d50ce0c985950dde0d1aa16c49128570a7c0785425891a141493c5421892e17d2a0ec72f12cd506e3b08ff0a82f159c3035413915e1c62a07c1fd0451502616e8320a80315a439653fba72246329f8c55d09c94f9e2b384b125e14f7e34792f6a7af0a5411753d390fa1f2209ac4cb02694f360fe822ca7771b84266403b807619f29dbc6bf0ef61c729d9c0fb0ea54ebe3b3807aa4e30b5c1a14753a4e21d4a976c49103c617aa959c1f7275d29965328349069a29d2950c349069a29da931c5bb09cd280650f89f3074e280291ec7110e1e0faa90fc3a7074a2ba290bcc83074632ea65ccce9074e32e21b5c51106d5484e09493baa3830404931514b80964062871c26b212b07fc1094fdd945601dc58f4fb1896216527c3c1dd25d93c9607c847920853c862d290949e3f1bc48a28f1b8c2a00e278bc381087a108a77fc34706e13bce31e93c69dd704a42c890a49dd3074c08190e29dc71224a094edd824242e2769c6950c2e10c433d4ec985861a6c1654ebb821607a40f882c305963ac62df8eab8e9a50c2710c2d52765386608c830502c938560ef836e9be31b94375909d1b770a541154db180aa02da6cdc3ff0892011407c847506fe366c9e78813102a202c41c83a90a8a12726cdc3ff0892011407c85330a720ea4950849c99b714cc29c853f19b5255e8b8808301ba00941f348db8d1a187246cc6fb0c164e9438c44618d1a3ffa0f9c62b2799017603481f300ba118446c83fd07f63c9246cc06900ce36cc1fc8db088c3017423081f307e2236c0348eab07ee0fec78d41158b8213aa02ec11508c2017446c89570c0618143a3846100ba1cac1f893d292b306c405c49578e560fc42ba812d07e2)))) (q (q (ReplayFast.packedGroup 6 0x5a862d188a2ad3f012c042569d90fa188ab4dc2b920115a6602c83bea217442c38c50758b4a12a409784cf20ea3c82787c29923ad3b5e76b8def02de3c3ab4bc67d20021952b4ac095013611b2b49c09701361662b48c5252c7e148ab47c16106495a36b0a9622ad171b9c374812a8203040405d464f8c9e1bc2b44c1e306d93b6ea9085c31db600e2b43c0db28cd5a160e890a4ad070b84852563dac7a316ab40c039031e5492aadc7112ab559fe0d79542acfb0b54983567b8d5e597436752ef8bb24bba5bacb75170159e61e58d04acef1cbc3988c06aceb4f0421c56738d5619f2a38c70d28e159c60ea91d103e159be04b8099068d59b606a80df03e154fea9f8cdd0b5a32b2b27c09b2c9d59ae2f58ee32cd3078c1a15667831e04e40e05665ac2a4e82b31c5a70bf1598608581f0acbf04e40c881c0abe70644af953a1896e4e82b29c0ef2ca5597614982990cf9596e0278082acb307640b35657856208ea862c0eb218959561a48b34aca7037416151d9808a4762b28c2d705dd3e3603b8e089ed7076c8524e1b9ed6386c1198f8cac9f0e2c01c564d821e0562b25c39708715926192832103be059aacac34f2b2954e61a79538ac8f37bc7be82331eb5574606c95d0ac8b130408f82eeac870a841155641aa661662b1fc48d07d106260c481d3025558f6609835717b951f6379947cac770b549d05639885e119286fd0df063d58de2e2843108c958d65b0911515f93b6e09d818f2a5527e64fc8edaac670d2c1a78beaac631c3cb0a86f0ac5f00fc03d562d8d2209a2b15c3892c3d58a656a8adb06ae2b9aacac2b104c1564eac99594ac4f0c94b12c1250de1141e27f8507206d588e3889470ac4304e401c561f85b20b6c01c561585be5852afac06b01ce57d2b0ec3050de1586e28785030de1586625b95fcac2f2e0c5bd85c916ed58561708038ac270a8c115407980c601e2aafc5a92abd58460eb951cac1f06442cc553f8b4e16a464b553d86ae0d24a2d55378e2212ec17086f0a5db170c7f480390276139a78acf152a7e54f246ad2ed0bd617940f088d4983f1bbc1904c199832307c61c854118993066a9b85470a86306278acc8719e2150469049f99e2a05bc6fe49dd93ba27e2b06ca130b922842b05c1bf0e8d582605a9374ac0f2ef45ff833318754afe0b192beac0b0d2419b56038b7e4b4ab00c11d023e1bc2affc1d70bd9497e2e2925eabfb16e42c955fbab1e0f1c2dc8438abf32f6c1ab8c10abef048c29247d183ee1f42afac06901ca0db418f55f3897e1652af8c6fd0df63402af7ca130a9231e2a74d4db29d100ae00e802b00ce01b41e2841eabdb2dbc2a589b2abd357a42a395eb8a9627a2af4cc730aa628125b1cb630a62152c4d44b6396c614fc4d3452fabd257ac4f4852f142157ae2a4853318ed57a66398ccd0a7a2812af3c525242a147aaf2c6ff17b5578e0c98598abc3429c20f55df81b603641b755dd87120faa5d6c5a10b5a2eb2aedc1511e1d523e37a948e9b9b17646e655d9ab0609a2aebc74d0b7e1d1a8a9d153110957564118836aba7196c68855d181ba17baae7c5c309cd33d650a853f19e9572e29b95caab9b150c2a889fcab97154450455c98a6e331aae3c70d0de23c6e3098f1aab8b342401c55c383260d0aae0c53f143956fe2a58a1cab7b0ecc27555bb80b60f04adcc0370425354e6a9861ea50714dc94155b78aba4aeaadac05b238d56ce34c846eab631f643fe55af8972184ca7a55ad89724c1aad5d10f093956a6a4389289aa722046a955a78a9614c450355a5865a0bbaad1c34f23363772632c3a7074a3192ad0c3a518cd567e4248928ab3b0e9c1d28c60ab3722143e68fdeab170cacac5559980ee08eaacbc0d310d2174aacacd0b0b423372ac9c5a70b3e3352439c87f10e556462af92baab1f1714ac253358b924cd2ac6c3a5192d4cd62cf8539266a3f8aac5c14305dd562602b9172ab0f05bc78255858d320f1aac1c7dd1109560616b9543aa8649c2abfc541074a24a2450c8a10d7d55f69e9823aaaf70ad47f39567aace0dcaabcc89b0d7d55de10b8630aaeb0d3c80453598b86064c9ac5573832654aaab8d23507dd55be1d38929290e188aaa5c12d0a56133a634c495089d21060be884093f327e4634853913b531d6aa58c750a662782ab6c0dd0bd9559e3af8800a5071bf4941426385621cfc80487dd06aa559c13153b785724edaab5c12502d155a61aa9567847a4a2aab2c2b9166d558e25c83d9073555861a794c70e7d557e24985f8aabb0acc35e555b89721bc2aacc4972aaf0acc9db555588421192aa9c421250155460be9270aa9f42f4409554d8656424aaa5c52f0a92281a4fcc5350a9e27e2aa4d5412a8f01540e05545860e0d02aa1c1d525cb0d1c9728342a9ab0ad435e4ae1856a0acc570505f8dfa4a9c82f47518ea220241d54c8ba9aa322a44bc4a9112d55060e081030175333e0118037077d322e66785a90b3e322a667cc8d0b46333aa9fc5430a8e152c4f0553d99ba1534639553b99ba15445025537aa6e30c2a9cc2b106e554de2a68c14aa6b10ac2325533891217b2420c5a1108154c6a908340aa5f1bfc37d8bd8aa5b15d4272552baa3a07541a1552985260414163552790b6160aa92c343068a0264a904b75936214e45ba5523812e02641a245e781ba) (q (ReplayFast.packedGroup 6 0x1a344d257f58a96154466b57f398aa30341ab8bd8afe32f54629835718155fbe28585010de15fb65a48b2706ae2cd2bf5c5110a2e4272861c9bd2186275abf4cfeb17a95f9e3058632ade30a0c89f49a7934e5bc2bf2c51d0de15f8eb0a92bcafc3058cbefc7110a455f762e28464afb735f47704eedafb63bb42218e36afb7112421e8e34a34b03f48d29700afb3016c1e2512381ea448abebd7d3093d5f5621e97012fa720dcbe8c82308495f3e17888beae0310f4b8057cd81fa1014251913b00f55f2e887849eaf93436c23497c7802e0f3abe2c34703b60d02be1c6ed0cea3bfabe0c5eb26ca03c2bdfc12703355ef61158328af772ef45ff835718755ee66028bc706ae310a530cc2106a20d245304a438e622fb22c2c34f06a2290a22bc4570b0a5cdabdbc5af0b623242a7ac4af29e95ed63ed8264af67026c04c91e0af63125c2fc57af894e14c4267566f895204bc26752f39fd641b419949618e9a4bca4a1c0992cde1bb415e9372928325844a1859f128125862d185a912c124762b39262921b247448657ad8b661d1abd5c69723e94f1604d8099278935e63458d789263025404c8930af5305bc76857a781be03540f885bf24755e8e07080df2f4547e604c809723f15e962f685b30b315e8e8d7836ca6e7038c070809b01324dca8d7c099012e46ba975c56b25d55e8625286dd253e5d52bcfc69b078d5c9601a84bd24f65c942c9579d986216ac53a4c45956e16ac6854a7994f216ac2d28c44af3700e40cc9524885710ac2ed8592af33594402b9774af2f1a1c35e55838d1e09a4ac1861caf2b0a9433e5793891646e27fecffd0c415e462ec8606af1f043c0e68158af1b163c812578b8d0e391a8b0d1612da55e264088808af0f03e4b69843f24e95e160e5964caf07182c8c8578181fa5a92bbfc1ff2dc55df637f910a99b333642a889fe942f150c2a58a169413152c50456cf808e5b3ab06d60d14395dee3878328aef3526c1f08666aeef1a5c308867caeeb093412a8212aaef1c0cabb551b867e4974a8d577385725dc61ab976f8e620d24804576dabee579abb5c50520695da6190832503be589c9d18166aecf49ec7c38592a5974b2ca2b43138de2195484e8312aecb09241a351cb8046472a189c2a1062608a2bb1c34f06e55d8608381eaaebf10047c2568dad1a00e2787c4911e1d55e6abc8622aebb10cca1a566983ba59a2badc4b72c955ae610b96b89b5f017c03080651b5d5d662589708820301240805757a6d616ec2ad967380b21392a62d4c5068d1f8637f87188edf1a5c126834506821bb409384dd0d010af630896728577002407e807d0ee220fc3b787e1002611e435c82bd22ce1e0c15d835d088e1114ad157558b8613aa9f8c4af27e133fe355926a99d333fc512853319d15d4e217839a983f1b9c60f544189065102ba8c0f500f95d3e38182172d5d5d3619983570ec95d2e2e084ecae931bdc2d7888cae8f0094042477b8ef61afaba2c2331df95d0e01883c0ae8300f4050573f82260562b9ec1130309094635982510cf94cde99b8256ae7712242c793bcae73076c19e9248ae6f12249de5735840a4592b99c57903395cc61c783c0ae5f4cdc833572d8e2a199ab95c6390de15ca627a8554ae4f00f403d571f80425c7aa0cc0350042506219ac2d106695c960ee819aae4707840b557218122023c725571f806a0f02b8ec80f0ef95c6e34b9602ae33081414d8228ae2f5b6c117812501d60592b8ac1d32a3959660909658ae27041c0f85711890e0e441f7570f802600647f9570d85324524806570b890a1aa2b84c43324f55c1e08c8168ae0b0a8c117570383be05aa968c5c925a11d863b09438ae0311cc24f56ff85ae1bc2b7ec5bb0e9a505ab7dc5af025e1352b7cc68726871bd49a186d30da24192b7bc14321255bd62dc83c68f471e8c26a56f3891210e25b3c143259d269e5b389ab0a86269ab78cb6d170215144d84b678aa2152c5b356ef8ba606143d38864ab170b54ac556ed8b8211baa56d4ad0d5a19eab75c4370b255ba625d8524adcf0d3444656e585a216ac1a681ab06ae1ebc87a8334adc7016cb2756e180d254940908038a7670a049d956df83a2066a8b3c0ff22cd5b760da819c8f07017c3c156dba13a08b2b6cc64524415b5e0e684f32c994f3e24093ceadab11d427a93ceada711ec1c183ce841b095c106867aada3048426e530d807e4c328dec1cd23795b3e1bf83f509960ea27d8c5b51f6103ee07d807cad9b1db403d56cb8c224a4ab64d0bb04415b1e0c996c58dde0d0ab61cf0909f23e5ab60c5a911195afe7d0862b1f2d55ce2dc9572ad7b108433d54218b525082b5dc17f223d5ae616882faa07340e446d56b78b4e150c830477b8ef61c62b5ac68f1aa55ace6e1862b1bd15ac620b84eaad5f0b441ab82faad5b0b7494856ab8e1e4f72b54d293049a540a949c697252551862de9460a7b311d49ec42bd850a0af2897c1c7225d597e2dc965eace71a4cb39525f816a497aaf1c5b92bc54e5e34a9396a51316a494452ef8b664bbaaf9c5b92be54b8e2da92e2ad4f0464a224eb9806e3ae298cc2e30681488e37a9318a1af018486b462d88e6488a234c0610c59119e234874508cd42de31590b703e55a96200804100f54cae047932aad47013484754e58dea53929a0c6f52681) (ReplayFast.packedGroup 6 0x38c4b528edd0ece1dc4431883f0ba6231c2bc843b20153b760e681c9039e388c7128edd1c5d43660e18166a163017c03685f30a5611dcba381c321d221dc3b588352d4a231c86c866f0876026c1c88487201615e4acb84ef07de42c40b58637004212fcb1850b180be17ccba381c32b2e13cc104c1671c45081ec2e97eb1c76081c10497ef1c7217cc71e82051c520a2c04884792e8e00dcc3183e92db20fc420a8e311aea017cbe99313096e427428e8e230cde073485896a4afa711e471a8eed21b20e04be95863890e1a0ac2ec03707de5c441f5985d1c69617e0fe8e26b0bb123471d8471082210542068e391aea38c46be85f307025f4c463550585be5414684582f88f20a4487457cf9c5e073c71d810b2f9d4ca60318e29012238bc3b3876b10ee4ca471d8e2d2f9f38bc0e58e23038e389409081c3300e0c140b381f106821764852512f890618ac1e840fb846603ea86cd7471c6a3bb4239849ca15b070c1b747f58fea073c717829703863aea3fac4830516024485690d90c561fd286cc0910516120c85680652e8e1e1c85d878910360fec0e1912f07a6388c277933d1c4e5f3c0b550ad80ca5d1c3c390bb0f12206c1fd81c30c4a22c489783d30032388c277816b05e20884c1748c1851609023fad33d1c4d11a623483ce838742b40e183f11c6e5d1c4608e330fea389c0768405080238e4718922124f25094312863d09de143471d8e3d1c46618c86c828f308a4cac71781db1c49070e71b81c308ee6172c2cd805261f5a947185131882645c246bc83f0939070e71b974711ae1fd471381c3203e074c0e881d51aea388c712930f1c5e023c14682f50efe435c11990d91c5644c471e574781fa607246bc625118238cc46b8d75082a230471980ed01b25d1c1f448d78c4a23047198e370fea389c03181c301da61a4c2f83e925b60e2471a8e31012635f4c2c913f0d6e235c71658698fea389c14681d51c5d617e31288c11c6603b4c2f985930c348847185859b0b238dc3fa8e2700c6070c02096a530c21d9c10b879510ee023c0078e2502ae0764711585f9182104471948c19182617ac33c07b00120f42c32c3f323e1404e8098d74918338dc23a87f51c4e407c0e881d703aa35d47128e3b1c5e03f427c88c0b0c71204719848508fa38f471a83911de55d361a4974cb0c361643fa8e2700c6070c869808f1c4a07640ed914d1c5d1fd6c30901f0fe9616e322822a8feb616c71e8e230fea35d28b2c1fd22c9616e0fe985ab0c303ac716830d281d617e0e98e22b0bb075c71d585b81d64592856d0ad1ae9436686c985983a619ba86cd83700be074c0e881d703aa388c7128e3b1c5e1fd4713985930b60a4404781c301da1e2446087f909de13e43538e330c4a43623fac0610fea616e07e8e36a25f13e41e947f583aa38bc14881d71c7612140e88e25011e070c07580d30f121fd43fc98590d4e1894117933f05e244bc714585981d61adc8078e2b0d7238dac2bc0131c520f54312933eb0ab189499e585385e208a2c28c48f07dd613e41f879eb09b08a40198168b097042c8ba584988e60e042125323a64638dac23c6251c6e0a6c7148091052a38ac1518e3d00c209f407f84790d724da2448ce3d0d7211e407f862504fa03bc27783e11122388c03081cb308a389c14d8e2930124ccac22c1cb00c20bd49f490e921ee1efc00a8220a7d3003c00893e8b0870a84c0f8e2691230f8c448546b8d7251aac20ce23038a389438680ef01ce038429283e3206e00e409388cab07f048cb125151a2a217b2c1ec1651c4560ee27784f902d960e628c8e3ab06f11e471b57a583c619dcbd285eeb06b389c86e8e2cb0670fec71b428981220a24874583188ea11cc23c8e331c6a38f431e9710b05f38b41868e26a6134514984582d83c2059ac15c0db01ba1ad2b9ac27d04fe0a041428e291c4e5cd471e416d82da388ac14c1d51d75609e07e807cb0170fec1fc83f31aea38e480d8e30911f607c71381fd01fe208441a888f102a21ac241806507f6128cc058625267e4cc471482a1266638bc0e58e23045a603e1868e2cb0170fec24188b122820f4cc058e350b9e603c71d47d7851609043eb86a2a7c70a4c9f15825860e38b2c11c40f011150f6048943cb04338dcc0fd441303b407c6ba581b8c56120c40a87bf07a200640f9544181fe0a3c11983fb2881606623a8e36b02f03fc71b58158502018c9b44edd9dba38b2860c00300224302c09c40f01094536711866f2299604621d98111c5e071c0e58e251c465b440f38ee2b023030c06681c323ca0db435b8677065e127c7149231106d603e23a9811111e208440a883507a2459c1be837f0876603c7185811850a1ae423a86a2b01f5cdc2c59254b01b601c716580b80260a1435c80ff08ea01948db580990d61a9abe1c2a52f85601e0e19189024205ac71281c71c5e42deaef801a80e3120c31581f701220a3c03190b707a208cc4098819102a38ac85d88bf05e201c4c0390e880e301c43aa810d2311601e92c8e250386071c0b58e2f0216006a448c29108f20f9c1f484ef0a3214343128e3b1c72073c353932310d222429abc62b06fe120c1ea463b8c764d5ac02c40d1de5600ec018e0907f63f52c01c3f307ee3872c00d0932fff015c0a357fd935a5fee34889f0aff31a3c3468b60afef))) (q (ReplayFast.packedGroup 6 0x1e74822865321761db4713807b000e0882325c035018a0f9c3238e3b0a0a38e40c380d102b61e74822866f217610143b687591fe6389a323d747006a03141f4862507ce12ec27781871c46034408681cd08ee43dc04793e91c4a389c093864a818b061c32390450eda407c6ba80c51c4e194c7158e3711721d66c0b96a52db238c2329c0330ca60a543ac40c5a03e35d432390450eda1e7485d83f101a23fcc82c8e2b018a194a82cc18708221034337930f1c6d1ef63de807c9fe708cc07d87bd800e086a323c3f1030e388c82c8e2f1fe6030c06781cd038a194c71d8e251c56407c09381291aea1ef4713823302b6191c71b415b830e388c08684ef0a0a19bc0ad46478ca638ac068803503860fbc3128647043e38f43e286b9107e45423dec2a10f793fce0c38e23021a3fca82cc1871c4604340e58ff382ae289680f8d75117310443374653830e388c03080d1021a00d445c8295052e0a4c7138e2f1c52072c048865305ee43a23cdc79b256522e6013802d0386453a3dec02d004e070c07881871c4600cc0e681c51c76389493781270c9608aa3acd8371c7a194411546538f321efc0af91a925650bce87b81f385e208b20c3c0d1021a00d40908123024a389404782f30ca607cc71e8299054a0a7c1518e2b1c5e38a471398170662018cc3687591c66289471d90e31c6a061c23e90ca8eb30bcc0f98e3d0546389c14c8e2b01a2018cc0b865302423894047875930321e023acc2f303e638f41528121053e38947178e2906620a8c3ac477fa4621ef20f9c65305e60484712808f024a048c06881f31c560a543bf8ff31172410471948b99c4e018c24188b89fe70bcc0f98e2b052a389c03186530242389404780d10efe416445cc2f70f011dfe0908e2505e607cc71582971c5e0a4c7148331052a1d6671381f701a248c20f9c1f31c4e38b4091812500660c34b95822c83e70bcc06d802103e608ccc108d75117238ca0f9d81705e61d6471d848503e61dfc6ba48c5882a0fa23bfd8211c66036c87241f38ca6018c0908e25011e034487488150f0e42ec0e1877f1c6618ac0f98fe100320bc41ea84ef02d51dfe32981211c4a023c06882f301de049409180350efe1f461f888ca8eff1dfc3c18625008261823acd837302e607432980630242389404780d121d20bcc077803503861d64719862b30363f841fe82f1236638e23acc51907de0f9c31283f10efd194e17980ef01b604847128125024600d4013802d0392071c71d8e2f205a407c93e82a11c7a35d47158e270ca638cca208e368ca7146482083ee8c7721a42eb4427865e061a179c02d004e070c21380f105e638bc71683092bbd109e17b82f31c5e109c7168309300d109e23880dd0ca6389c03181211c4a023c06887870f1221ac413863b1c7a109c2438e330c56608471586a30d6e0b2a213c1211c4a023c06884710ca6389c0318789104e18ec71a8e3d08e2023c06880630f12209c87488150f0e21ac213857b1c7612347198e370c560e0c35183d1092a1092213c471006a0084214842707060e0421d8e331c6210341e0463b88e2123c248848b1c6638ec3ac8e3485e7194c71380630242389404780d1038e0bcc17b863b08e2123c248848b0f1238cc71d8e35104e1d662bd88c48c770bcc09281230c760bcc17b81211c4a194c7138125024600d47f98759244a38d23acc03505e61d645128e3305ee0484712808f01a2071c3298e2700c6048c0928ff30f12209c1c18063038610a42bc93230de219d43e853238a3617ba3acc2f305ee0484712808f01a2071c3298e2700c600d409181251fe61e2441387590f56043471d93231c6a15ec0c383311c5219d43788429070638cc28e9850a6473894912c0630cee1f463e88e289fe73fcc71d848108fa38cc71a90e3b0a219ccbf24ff3944a60647194a258a3261423acc2f305ee048471281c70ca6389c031808f024a048c06880d3070e38ec71b847508e638cc71a85190c8e5c421c3c4771c6d0bce17982f7ae8e38da179ce3d024238940e386531c4e018c04780d11a6e34e4c3690590f0e034c87490bb10d2205487184ef244a38cc3159357265a0f5471883f100320e1c1c28ff304420bdc179965b1c5a1d646ba88ab07fa01dc38b8e390e562892912c4ef024238940e385190a1a38ec9918e38a1c70484712808f01a2071c3298e2700c641643c488270f0e21ac01a90e31c7648943158e332e220fac71a840d1c6e15ec78b8e30a44b0344b8550e3a0b200d49128e332e46194c713862b00c60484712808f01a2071c3c390bb00420bc49598e293042438c715505982460484242848308fe38ec7198e3520b25c42c36c1c330da1c34387816ab0db049409198258c221bc2329d80f30d9192e32586530de15cae0e1816b0e1a5caa068d8251c7a034431f80d104fa61be019822ab04b034413e803304520a44717982501a161b601982288c9f061c71a46498c92193abd2d7a5097e17ba068ce27051a38bc1408e2b005a0344013927c81a3389c1468e2f04fa42fc1478e3d091638d42478e330706124471d82871c520a3471780d1021a0cbc19e8e250af6061c3d68827085161ae0e1866f1c5a0c2485b816ab0d3073cc0383091c5d61761f885f308ee5d1c41f886d093a10ec80585791dba174a989d2db1aea17cc23b9747081a) (q (ReplayFast.packedGroup 6 0x4cb435b980910311aa60418e3305e66084713464f87aa0bcc71380831c66061c71180d105ee193c71e862b308a38bc14b8e2b308638da327c3d505e6389c0c38e2301a20434152829f1c5e38a40e582f522c50f560418e33030e388c27a8e3909de0bcc71381f31c76009c016901f0bfe13ec6ba8e3d07aa38dca208e2b2782475a1eac0ef265d0bce1ea82f3030e388c1508e2f0396611a179c1f31c760f5414d8e290122034414a8e2b302e061c7118061054238bc0e58789104e193c077810d0066070c8af82f28c9f031471280831c6615e42c794491c690f560628e25025200d40108027005a00cc114822b0c7258c218cc4892f1908c62f8849c83e700cc0f98e270c9e0a84c2981f31c4e193c15081871c4607340418e3309f203147128129024e03440868033237a1e7c40d82f721ee024404980131c5238d41ea8625046219e418c86f08c9f38bc0418e33021a061c711864f237a1e7c40d879903e6389c0e684f900c2034417b90f70512615a327c1f31c4e0bc40c38e23039a00cc1169847045107ce0c38e230c9e0bd40f98e2e8c9f020c719864f1c7a18ac0c38e23039a13e4068810d05ee4fa487b41f383e638ac0418e330c9e38f431586a9038647f2354c0831c66061c711810d05260a5c7148e2f05ea1e6c8de464f83e638ac0c38e23039a020c71984f9018a3894068810d03860a6417b865321ee0bc417a8e2f02160d9c0c781e883e76074c0b81871c4607340418e3309f2034411981f30c5638f432786538122024c71486771c69193e0c38e2301a2073471680831c6613e408690db21ee19bc0fcc2f123a907ce93f970f07a9031606281f91c7a009c01681c305320bdc8a781f91c7a061c71181c5011e020c719806101a211c424584910f1238d471d8e37103607ca062c1f91c7a061c71181c5011e020c719806101a238acc0b87c70f12206c062848b092238d471d8e3703e70e0c27c980b079d031671581871c4607cc713865305ea38bc17880c502fa00d40108027005a070c35481871c46070c0be968b03f238f471580c50ca60bc40f98e2705ea38bc3e88e3b302e0714068808f00c21f1c3c087a7021a070c1b88677065e193a3e8c02d004e00d401080332f860dc4a9094732f4a0d1a3e3c1871c4607cc713865305ea38bc1788e2b018a07e471e817d010638cc01a8021004e00b40e1847b1c6a19dc354c3712a423bfa329c0831c666064715981703f238f40c38e23038a023c0418e3301a2043487b84ef09f213d471d8e3909f7124499740c5b02e07e471e81f31c4e061c71180831c660a9414f8e2f1c520bd4c0c80c483f307cc71380831c66194c0fc81f31c4e061c71182971c5e0bd417b84fa83f30bdc0fc4653b04238aa0fcc1871c4607cc71384fb05ea38bc0fc90ac89f7020c7198483030e388c0e280d1011e01843c4881b0f0e42ec0f98e270c56043486b8fe10442608400c8e2b07a20fc403b901283f3020c719848303e6389c315818702fa388c0e2808f00c203440868d371a720bc4170812b094a0bdc3c3878921ae43dc7f090bb103613ecc108221003207e41e887c72b3107ce019865303e6605c6dd8e2a83e705f432986a900661f4414d82a11c5238bc0f980c48fa3194cc3746a9810638cc0c38027005a00cc0e184710906120471e8e3b054608c407882e1025612fc25d95d08ca70bdc0c38e230c4a18fc71e8061010638cc24181c501a2023c0adc78710d61aa2062c0831c66061c711808f038a043406890f709ea38e427c8e3b00c21e043d391ff034a460a041c0831aea056c31280c505e2061c71180d1006a009c01690591c4e0bd47178653018607340e2814d1c76389424681270252440c93e8e291c5607dc119821d219a1d9c3e8807e8ca7061c71180c520b2389c17a8e2f010635d4329815b0c4a0bc406881c306de0a5c14e8e2b1c52605c119943ca0b319140ad4083882a00840414a259c6e11dc71d465382b638dc325c4790c8f18f471e415b9c6e00d40ad83e907e20fbc0c38e23004e00b4ba3864b1c7614143298d750cde191c06781cb038a38bc712927d1c56103471896a50ee220fc462849f08764ec477648c58d6e1ae48f28e3c91730104ba391a5093e38d421d93b08c8f00d40ad83ef0c9638ec28281870ca635d4337974709de388c08681590c8e411423c876d30b238f2329c03502b62312325d747006a056c1f481871c46073423b8647082a35d2323c03502b60fa41f883ef09de061c71180d1021a191c0ac90db208a000cb664647806a056c1f481871171087e19e8e2882b7031417881871c4603440868035006603bc06e8471091a121c1188e3b1c6a38dc71381cd01265d1c17a8e2f1c5a056c86d8a2500360faa0adce372e8e061c711806108e2123471d81cd01a2121c71a809310ee1d9c062803509de054427983eb1c72102c2098e312d4a35d2062c1871c4603440868035018a11c424684871c7638d471b81cd01265d1c87b84ef09e638e40ad841107d5056e062848d1c76061c7118471039a38dcba3810d01a2121c71a809321ee13cc71c84ef00c21e1c85d80dd004218941ef80851aea38b4322872b1c4e15d42b992b3043e180c25a8e29046613aca238e2a818b38dc01a80c507d218941f3818701a25d1c3238e3b0a0a38e480f8d750c96056c33784051c56) (ReplayFast.packedGroup 6 0x11d4c0b83fb0ea61894a208e3d0792020c01381f702da38bc152818703e6388c90e80970136389471a81c9070638ec899864f0fa620941228181085107ce01381c3038a07347128e3b23ca1b1436087470366161c0ce418781a2389c0fb809108ea407c6ba83fb00e20a04119981700be009c0e1887721d247143b387bf09de01fc10d8151041105b60688e2703ee024423a901f1aea0fec03882810466605c02f80270386061c87491c50f7e13bc0b6821a830f11d480f8d7507f601c40688e27050208cc01381c30396388c0c3821b0f8a43343b380fb0012059c2779232830f072c14440d180e2407c6ba80d104fa0a8c71e8e3708f21ae43218e33111e061c31286a6830f407c6ba8071302e034413e82a31c7a0a6c7148e370c8638cc0c38479012238b40f9872b0cc9190e0c38e3701a20a8c71e80ef00e2605c80f8d752db2191471892db1a6e38d20c3c0d104fa0a6c71481fd1c6e0244070806b004e38b43668e33030e1a8c32182068d9b407c6ba86450f7a1aa471d41879c62407c6ba8e2d01a20a8c71e83f11c6e11e4077805f07920dfc20f8187279a0c3471187c7102a0f3c27784f9265e38ea0c3d01f1aea017c01381c30c4a18e44588187102a1f1c71146a590421a92351c06b004e38b40fe93cd061e081e173930881a338dc038901f1aea034471984752662189431f8e3d050a1ae444786a681a3191410386450386123c9d340719c5601c40688e270c8a4cf2068ce371c5601c403681c30d46034423c84731c7a38d414c809b01e1034671580d1225a38f20adce2f05ea60f2068ce2b0fa2034471482871c6e5d1c80f8d7500be1b34048815a8d9b034471481f71c5a38ac3e880cf2f9e0a5c89682cb058638f435b82590fad1a8e0688e2903ee0a1c80f8d751c5a38dcba38e2b00e21f4402f80ef08e212342478e3b1c7a1a8cc3481cd1c451a8e04887890f0e1fe43ea86a311821adc12c82c681a34f8c715407192aa38cc3e8901f1aea38dcba383fb08ea01c471a9141102a20e40688e290d9a1adc24f94471af90a26178980d1c45034611e80711c6a38cc71b895503860a247138df101a21a0a144c23d0fa2407c6ba9141102643ac0fb82870eae44b47168e3d2f9e230414b913480e338cc71b8475203e35d41fd974712aa1f4402f80270386026c8aa8e2700e21b3471482cb225a38b414b8e3d1c5e5f3c14488150f7e0f4c45f84ef02db0bc417a816c8d9b070ca17915880e325540e1809b22aa389c0388e328bf700a400e821280e31b1c71e8e370d961b343a3901f1aea4f8c71487f51c7638b423a83fb2e8e1f440e184571c620dfc93380710cde17ec0f849559c661f4480f8d7501de11c46dd9653225a0b2c71e8e370d6e3724713933d0cb2255471a84891c761fd49f18e2892ab407c6ba83fb2e8e070c8a088151072128cb80849f0be238c421d89550779372612c847104d638a40fb87d69b77594c13b80ef1b9134e61fd98268fa338dc9f19747225a38f4c2a8e270c5638cc31287d125b638d480f8d751a6e38c491080ef1d9219fa69bc47f08020e048ed97d48fa30fc4c2a8e27225a38f414781c300da10442068e371c621f448ac8d371c5238ec04887bc9a6f070c0369159203e35d40208e372e8e6154713862508f234dc04d971101e2146414b866f265201ea69bce370386451cbe947d1891a121c71d8e3501261ef62068e31082238e41f8901f1aea3b74858479ba13a08aa3acd8391c451d5601390d88c9711d41f9919c810738cc713828100ca5d1c23880dd004e070cc0f8e3d0916124471a8e3b01260e0cc0580830f0e21dc87490bb0ece20541e7983b09e20bc471c87bd248e35d2041c02703860734711901f010635d4b698819103642ec3b8864b0f79081e103985a8d53070c24686a9052a042c9d346a98d521234715875507de13bc28c97eb1c4619bc3ac87670f2a1e6a3e3d74705420a6c1518e2f1c5238f40e58091305d1e6e116822b05e20a840ae81cb1c5d1d563548e39080a5d1c01b837d07120e447188e3508e6584c71e86b92fa91aa620892fe8ca714acc35464f84660a04c0b802703861dac3df807f1fe619bc325c2f102c90f561c4981709461ae4c028e3c85ef08cc140981700be1894860864b10ed0aee7188041080a08cc46291a51c6a054e3b8883f0ece1e54202852b04660a04c0b81c3090e4b6cb88922109de38c4c2e8e3b0a32388c1798e2f118a054c15d91fd26490aee06781c5117238920a9c0410ece43343b4840504660a04c0b805f1a6e34e414e82a51c5238f404890b308f221dc15d81530ea90bce71181cb229907ce71c83fd21ba4f34717830d1c4619bc27a81cb2f91061e0b381650a06143cb0e40d1854618fc9d340c587126012041c027038647b2013c0831c66606471b879b0d5238f432981f31c760bdc1ea82f31c4e020c71981871c4601840688027005a407c787980b1aea38ac8e280c51032206c85d87711fe6053403f40c5810638cc1798e27301600b401386a91c7a07cc71d8f0f1c561e6c80f8d75276618940c38e2301a201841ea864f05ee194c8e281c3092203c40628e25006a5b4c1e78e350032163cc0884388f371aa471e82f31c4e07cc71d8027005a407c7878d75046638aa354c64f0d5238ac71b83d505e6389c06880831c6618ac085980b0596))))) (q (q (q (ReplayFast.packedGroup 6 0x38f4a2182f106da42cc10f408380e201f47118301039a38ec0e28e25000a000c06e80d701aa407c6ba802724de020c0688e3111721ae432388c481a3016c1c4803903ea40dc10e85170c4a46c2041c07100fa388c18081cd1c76407c6ba8401080a020c718407f80e201f47118301039a38ec079901f1aea5a9403f8e31301610147198083a84a38e203cc0151c56001403e8e2300e203cc06e901f1aea017c43b90e921a601e43b387bf000e13bc03f821d07e20f2c31283ed1c6501d603e8e2300e203cc80f8d750122023c0638e291c4a03a43e14015821601c2002c071203e35d411980d0800701c40688003203e35d4002823330be020a002c07101e6407c6ba805f00fa388c71781cb02ae43a43df879910ee1d9c06e80051c62056c71382f5284e3f847f981551c6e189403a80151a724eb471984ef2361056e001807101b6503a0abc0031c5e01f4711807101b6035c0138091012600447148e3503fe5b8c7188083000a1d9c8668155281e389a0aac2f50435020e03880db203e35d411982291c4d0016038901f1aea082418040039c5e000c7138005010638c401380911c5208140498e3500e2035cb7141538bfe0c62041c071010603460858e2a810700140478e25012638d40488e2900e20c04068881100e2036c99f93c30105034680f8d75080201c406e8835267e38b431f86390e1e0c0c71e86f122ce164421d964a800b01f471181cb00e203cc06d901f1aea017c87488151c6e001471893c32662020e71986250c95001603880d701aa009c7168303061e07f4984400385e201f47118e2f039601c407980dd203e35d402f8003284e08cc7158e37010621dc87490d70ece1efc00280152d4a01ec1108e3107f618949108e32810701c471b807d1c4603cc80f8d750122003c7148157288e4114718876d2d49000e178807d1c4638bc0e5807101e6037480f8d750cde0c040858e2b0466020c0688e3124f238cc1fd81870006004491580fa81a3010410484010f061d9c00890cd0435020e03e82150e220b54194407d80e2042c3aa807d1c66143471c901f1aea020c2028e3681071d5403e8e330a3238ec2868e39203e35d471580831c4e08cc03880f30c9e20e471b84770be6127425183d51afa1ae47188e351c7a082431e815280fb1d54277807d0ece20440688e2b0106389c140901f1aea08cc86680271c6e11d41e7801904360bc48c440d1a03e60cc6ba407d804e070c0b2901f1aea38ac0418e2704661d54277807101e6035c06a802705e21c440688e3b0a26142471c83fd00fa01040f99037261238c2068c281203e35d4119807109020c04c058d391fe6002491987c48107009c0e1980f02c901c60418e3302b601c42468edd1c7501c60ad901f1aea070c15d8e23039a38ec03888cd0cdd01c60418e33203e35d403880d11c4e08cc0ad82bb1c46072c71781c300da4c54714818105361d9c86690b302aa266a15dc1810ea90a6e0c08e37010638cc80f8d7500e203447138233302e082403f8e3107e20a261c483e6830338dc0418e3300da407c6ba807101a2389c119981703860a2471793151c52060431290d5219a1d9c14d850d1c72194c8e4429ba03e35d403880d11c4e08cc71b81c3010638cc03682891c5e4c5471481810c4a43548668767041238c41f0815b1c4607140e68e251c76025c288850501e2016cc204181851238bc0ad8e37010638cc80f8d7500e203447138233302e060471181cd1c76141471c866f080a01fc91082ba83030a2471784ef1c6e06040418e3301a2389c0389817203e35d428685191c7238ec32984050be64c4c3278e35107212741ea8d7c8513056c0418e330396073c3ac415b9c6e06040418e3300da01c40688e270502407c6ba8233302e009c0e1829b1c520a247188041080208243c18767012600448668e350436121c178931502b50a2614d8e29013238dc0c080831c6601b403880d11c4e0a0480f8d750466605c02f81c307120a2487480931c6a121c98a80f11c5e0a7c17b8625112243041f8903485ef020c71980931c6a121c9104289853638a404c8e37010638cc036807103860a2417b83e9262a03c41f38e2f053e224217bc2891c6e06040418e3300e203447139817091e121c71e8e350d72024c17b83eb0c4a605217bc4ef00e203447138281302e407c6ba805f0302020c71984871c6a024c3c4886d091a38ec2ea85f127810a6e71b8181010638cc03880d11c4e0a0480f8d750466605c02f8091287a4ccc874862510d61dac1048e3107120a249e390f91c790a2680f8d7500e2034471382331c6e1dac1048e31010638cc1f8840b0c9d08260208401304d07ce01381c302ca0c1471641819c6e0e1c71d807101a2389c1409817203e35d4119818103e60bcc71780831c6601b423c84731c7a38d404d902c83e728940418e33284a14147188e37203e35d402080cf010638cc03880d11c4e08cc2398401304e38d43b382f72e2106060418e33004e070c0b3851914490536178802703860534c1e416d804e070c277814f0411020e71b83c900e203447138281203e35d411998170386510404183fb08ea38f43a9862502da38a404c829f01e201a47118181119e061e02f887721d21e0c8e287670f7e001c03f8151043506060e581f31c5d05b60688e27203e35d403882330502) (q (ReplayFast.packedGroup 6 0x149283fd0df02c93fe61a9809f0b623fe413450598b72064caa04c6d8dea1bdc6364cc5999a152c5084c758d0219ec635c29f0d6927ee4ee8c7518d627ec29e8cc491df0164477452189624d749b5855b0bb24bbc9299757023637441c58521231a49849fd82dd29e24b6a809c5250232579a7fac323064a0a843cd4ff3ae324a2c1a382a103b60dba7f0c7250e8d3c660bf83349c33182c3e241e1895e4aec2728059078200d41c783890a3e14940f081651c324e8a76ed07f05f53b5e34a9004914b1cc416888a49d4f11d424f4e3d808a0ea4b8e80a29c77055c37597089c73018402f81789c6f321c63e853718ed31c68c591e089a7134c1d395a098cb319463883a3192538d616a86f08d9323148f246c38d921b0c3a34e33896210ccbb384ea9c6318fcb824dd3afbe4e440b08dd2947f38c45208349147d38c61a7834b14bd38be1a9834d166501b6036962a9c4b1bdc96a419b833606840ee85929c0b381c21f8e0495f3390478c4aef9c4a2bbc57c4e2d81f200f493a91409c5748d41f34aff81b64822577caff1c4a0e845774e29827e04e478d4e2780b247a2712d21f15fd388e21988c120c62344376805523d1384e39896e69be3402c20f4dc986ae308209bc4cb026d36ee088930c9a7334e423a93fc9afb015c02981c0847f07dc905823e9aeb228c69bc6d90c3933de08f948a99b70b54b3e95c499b31d2484f4a25869a4ab47904a1b8236067250bc11b141f07440ce4a038206266e02880b892cb0b6c0b44955a46a0faa416c82d10fe4e72467c4930e3a51fc45a48cd85622c72462c74d25bd230634a9414917f53fc31148b9806e095c14f8ed2916318640ab48919baa3dec2008f76911f576430f481f8b8256123fcc6990e9a3fd23fac3572ef91f5e38c82b9222d1f4635596ca8f8f1abc8f747c5874e236a3e1c3bb02291ef636c8ffe8f5b184401280230caa08a4b8c80ef00751e0e3a1846e8d7b0b5495e821102c200e2204c6bd0812342a0bbc71d02ee1e8445a47598d1e187c3abd4c71109102637c86fd19e61bfc5e586fb1a22343416a8a132b5a1b4c38a8b0b0f061844bbc86550cb20f2463c855300ee10241d287590ead10263108883103e10223c1c6fb1a22284c31c8d0d0dfe2f2c37d8d11044a0b544b486fd19e6259436993a32c46335401c854b04225ad45bd4759895e33523abc39d074a33542ad92f08d7b1bec68886bd0d56344a35ec69f16161bfc5e582d50dfa33cc37d8d110c224e8c66a8a130a961c74459875f0eae1af415c8c488eaf1a1c6864755aace1af2366c5af0d991d4e15a97628d9b04bc95246a799b61a9c2a5855119891b0650b8cd88d53026c24491688d4f336c67b8cdb0a8a332a351cf0d1daa05bc6f6466f8b92340a329cd190d0e347a327c1d12ec117562ea8a1b140614b4507464785ba5a0a321ced70c863a9c0ba8da88c8705cc0b88d948bab1754ad389fa8bab150ca294587a09617b228bc6e70dde0c8a214d6130cf90f56075822a870f600c2008e128603185caad42f78d265cc433d426786a61a4404f85b104cd0bce1da974a85771e3c099429b8a6207ca10ec5c32a5907ce25383a70b5a13320e1d2af03e6578a0c3c70d19f257043878bd11fd634640c38cdd03861c3467c95c10df222b410e8d1f0d0e0a6c723421d8e1a33e466e84a7043a346414dc39d074e418c656421d90863374266953f0d3210cc67f418783861c3467c814316ce061c456887d052a1a3410e8cac852b1b9c0a19755043f0e7431141f3acd254ca0e1c70d19f257040e188ad108607cc38386e905de1c3c196421d8dce5d54386870704370ed42ba41f9869e53920f9cd0b025a050cac9935f19b9070e3868cf9030f3fc450e41818d2e0934340416da72e0ecc0adc0390c3209540abc4332421055601c8fe907665d520a6c0d721325b8c23540e98e861d0423240d18d3a5822041c6ed0dca0c8203fc477039e21da03ec2a5244d01e608d96dc80eb012c914407188ee03e421f857b030a1eb43d588270ef2108c00480a2804f0a5416140158d6a122c3404011885a001e34a926a800b09ac162400380e2042c715973500fa01c4079901f1aea000cc0c8e3300220014180983108ee11e40038e3b1c7a389c28282f3288638ba002c0151c56407c6ba82331c4e0014001401580066064719807101ba60dc71e863d0d8e4032008c0710216000c17880051c4e38dc23b8e3b303238cc067807d1c4601c4079901f1aea38ac11998310f8614143374007b03238cc80f8d7508ee11e471d8e3d0ca21aa2002c1fd00e2036c11598371c6e38f423a86511c65000e0019835000a01c406b901f1aea009c00a830100221d9c1048e31000e1f143df90bb103601d404880931c525dfc71a4075a03e35d4038807d1c460c041048e310cde03cc02f90e9276a05b471d94251c660fec8e18d38800f0014038807d203e35d400a830100221d9c1048e3100b6001c716866f03f2086a003d01f1aea0824718807101ae035401381f5000e00e469c83891c650046001901f1aea01f47118015000a01c4079805f219a004443b814d038a42cc7128e29067a4742008c091011e00447148e2501d2086a00ac0151c560014001807d1c4601c406d901f1aea070c03a8079038a07347128e3b060201fc3b38771219a20fc0418e332882) (ReplayFast.packedGroup 6 0x2b9292bc043034e4c7a923c4790d72128a164c10b059147fe2d9874b2f2146fe0eb8606a3671d2c2b18606a35b503463a513789b640aa87ec18109164a4a877c4372a4142ae3988c12a1531a5c30c824b0cf93deebd48de49ee709348bd4f0d813250b2657c08f226d2f162798fd29777076c19d97be976f318c64883a5195d2a9e1fd93b2950f4e5453749bb8b9231da4dcc5b10b5a2a1a4dbcaa70b5e16b454c46a38c2e10dc34141a1886a06821cfc39f0d4626ec29889b88d4714cc2a58bc4873f26dc5db853f17750a8e23c946a847f33c42a28d20834316cc2ed8596804f0bbc16d909323120e7cb288ed51e1a009c04a810321523dec84982ef00a646cca5986ed04020964137827903423dcc7a1916f1bda1a8c855823f1eb208a4151867ca15709fc7cd90ab1eb207dc87791ad0ecd42a6013839f21d9009e76a8e8100863c34087839f2ca2009c12c82ef05b65b7c7a181a721523dec07b91fea1530e7cb28802705de0b6cb6f8f4321260964786826b215246fc7b98f59248e08fc7cd40279daa3a040218f0d021e0e7cb2890fd1ef6042c0138f59237e491c7cd92570f2e42f409881a71e860744a6951bfa0ae1a8a87eced51d02010c786839f2ca24d340ff90011d8e419c7ac80eb1f360bd4a6a8f43034e43f408791bf21a153561cf94d3a4b60bba9a6ce811daa0e7cb288f73269a069c7a196df024e0bba87ed0fd0d454d3612d80f71daa010c786810f23ff02843bb878f0262407c35151b3873e014ca695121aca2424c1b4439fa03e0e7a0d0d7bf034203942db93132c3d3b061d791b28f23411c7e9439fa9aa3b546f6803f21260694b288f0d0d46043c1cf81311e861e2c3c887950f4a1db48ff8f59224243bc7cd8ec11ef547fe85597191f3647fc7b9439f9daa00fc0d2810f02621e443b6878f0eee1e2c02f82ef0dd21bbc849965103623a0404680f524de0284051825929ae53747bd8fa71df642a41cf8f73269a3d62a6ec20100b6084aa6bc10f01ee010c098878b0f1e1e543bb80a104b63dcc800972f1eb2495c7cd54d585de424ca68c2db2311531e16d850d28894bae048827f21d1456e975915b2da5223e1a7868f0562223aa58c5ad074e52c43e24db188d636c423254ada95a32cc3488b86a95b1a3c3468b5ea9431a2445e549f8c164e72a45c433000d51fe71586549dbb3b741ba50758a8a41d2a36c6f50d0e384aa31c357241e5d3a9a8d3c326a25d3aa30c1dd033d28963988a24a1831a1c86047eb86ae1fac9e15453892e1afaa24d615007218649d15315803e5d0a7b3cf6726294ff607c93fca88f122c21c54418bc25f82754cd9702e63aa2a1ec36d052e5282a17c6890d0e32d2a15c2470cfd509e37686eb2837058409554158fc22e82a06c6b324d5433e0709615219d465602d9194a80f023c2bd847d2b2d4e569ca8a82a19f1c4486797e2a7fb10fc9fe5405895e4bc29fec47320854fc62d5915ca7d30d5c8ae53cf9a622c7c15c8c5aa7870d5c19a53ad955216ac66e539586ae29729c8c6ed1fe94da67cd8f750d723e8253dd79d0b5e169c53d535f99de169c68f4c6198c2323462e854f13d531869af8c610a8a27629afc5410a9227ba9adc9f10d0e27ca9abc6790de14cce2208447089a3a420cdc19b0b31068609381a0a65b1bfc5e352058b824812382c70517b94ca637e8cf2a64b1a2ca6a50d58d1a4352991c5a12cdd4c562d394dca62710bcb92530f8df65f9a8b3c47922cd4bfe34994aca50b16ac94252eb88f6503296ac43d309143762dd90dca59711d4c3252ad8be21022952c69d20f14a661369528a11309bc844527f8b8256f2215c5b3085549d62e092eaa45f1a6491742518c2a0942937c0f52e4d499e01e9750a48f0a5c85f523382e25b5a918c4f1279d48ae3a59460a45316d494c4a038376280a50bc1af142d33fe3498cfea44f0234b9041d9895e5d5a0d1c1d903453ae60188eb89c431c44710522580ce5a8a90fc4892cd5482e1709626a4131a4cafd48d5892223528fec34f2af547be3489558a3db0d3ca7c453b8dfa14ea8e4c68d2729471638394628c5b11c431651c38d1a55ba8dec68b2aad46ce2db9638a3631a4cb3d44518b521142684c5b72a690b7e16f8d08a3530e241c984ea9aa33544b2651a58be63e6a8cec67b0d02123ca155183820649da4acc10312b1423e02b908e9fa70714b9f4fd184b65d02180c069013207fc08c80570072419c0ef83390f820c040b34e1183b64c52701c1cf26d10e1e1c3980307fa0fe41fa8e06870f0e1c701840307fe3842701cfd1080a380a1c3c3871fa545a6a038faca2c71d34a68515f854208ba85dc60b0a6242ea8aac5a9074e150c96551518aa2519484d514fa8da1c728a6c5a92f6107862af81e1213d1d4634d92388c671c141e5860b042e18ca307c60b0c1e1d428a3c7032d7144d634e833f293e5482899c4111de544168829438a22f170c9f850bba1764fe287cc6fd2d6d43de2b592e88eaf1d5c9ef50e58a8a5012871c2d120ed43762b484e6a1b315a40b38119024a498a6bbcd770e3143562d694d68d9b1bdc3664f8d874a3e32869c69d0e8d43363059576a1970d44b4d50c186a2228a85dd4870c393f662d7812f28365eba1c3c3871fb142ce25894ed238d42c643e88430c3e1ce49ad50ad9a2605fc561509d8e1a))) (q (ReplayFast.packedGroup 6 0x161e3978c7923ca16d42588d7103c61a8c63e9097190a24f45218c67092e161ca7e92cf09ca4d642cc812d00b20e74545817d033234dc3da8f048b0f1cbc63c8a430abe17b421a93590b0d4ad6248917ea3cb35c40f186a30e5e31e4521897b0b6e10cc34a9081067a16648bf86e70922388a840c6950866055c33f861123c935c63518c7d212e32143978c791486350463384971ae642042da8fb1245252ac0cb94fd1aaf157c63b903502ce35c427c8d56a1031a8c521872f18f235044bd4f0583022d426a0d2b12eba1bac840497b990231cc63e8c8518ce0ef44bd46a3a12e1cbc63c893d148616cc6a0852f096215a497084e500b2056c1c593590b322eec19e91450d461c1c8f2452f8e5e31e46a085d9212e14bc7824d6f990231cc63383bd074e35ba782cc730e5e31e42ec8c770e961b644be8c6703e632026a0c72f18f216cc84b874b1a8215a43034d41a12e31cc521872f18f21d2c7828a8b0b664b4c4be869718ce32041de8b51074e027ca5d8d40a12f321c84b9385256a425c643872f18f2176463b853f13d14e1663e92c58aa227a295ad0970a561cbc63c92b518e612c491492b129f94ad684b95eb190d43be00e94ed0962064c0a190ef2e1241628c5c70d0ae93efe2dc8fbea2ab416c6435097990e3214640905b8e6a1cdcb7c4fbf803a064c7df92af027e416a4bdc49712f542062db843302ae5ce42cb503984aa400e00e8f232dd600e27dfc2d703265d746be92b72a813c16a1a93e10ce250ca0adc01d07825c240cc815a9d4b0e2c1e04ea18e661b649d290969c0b34dc3784dd1a6ba34de00e918a8eab0ae43aa41f38f8a521c0f94983874e30524bec69520f125ee1d38d6c92eb1a4c367496f8d32405a4adc72f2005252e0e881af03d10c1e18397188fd30ecc3f449498a3a1c3c1f74939803a04fcb10492d8232059a478d83f02cd239630886970d064004a4e48dd9c0a360a3dfc37f075117ee36886db256909e6343974884433ebc7ad862b1f7d07ee346891081cf5a7445640e58d2e19f202ec12f1d4100ae43f87b2805314cc9fc401d8056007439589830056007439580292ace0d54295805d125a1c7445b880506f224e449688f1057200a432c897c81af0ae4bcb406b8b662312014c02911c901a62da92c4805300a42fd80e501ae3ac40f840678e861b3a014c02b003a1cac330401d81ca035c00e802927d607a4109971b129600a401588f105da019c4a48d9f11ba039406b81e904f206c46c58043034a24b4073801d1d7601a415b82b101421ddc3df806b1b960ae49f582131d6225bc156832d0cc225ec17886252ace08841aa81fb27521cec6a94279805600a400e82ed01ce03949f580d703d2084c75885bf038209e484496030cc247ecab3494991ba252c01588f105da039c0728ebb00d201ac4a4823302de3afa034c06900ce37844a6d5871d99252e46e802b01ce039403482ed1d76252c4a6894f82ea05cc752494d80d2019c6c9494b91ba00a401588f1292a0bb49f7801d27d6039406b81e90b7e24b415c82131d62252c4bd865b065625d24a5c92d11e20ae446e853f0a964fccadb894e929301ac03497451e09248e23a83ce923315e421c4915828654b2489c6970e8d244639796a0921f1a1c69b873e91fb13e478248f78d1a45523b0c5310ec216bcab746438d1a182c81c44d186924f0a015c02b11b90e7e16b95c280574e144c1802b073e0bc407280d703d2190c0d7892d01ce0dbc938892302a2256a015c0e501ae07a40f885bf27ee00aca4a439f81ca035c0f481f10b7e4fdca4a839f005715846e886010e8e1a54015439f81ca035c0f48643035e06ec09681f127ee4e14496806b00d20e7c18f93dd05aa5aac1aa86f92bea13442a5853f1291134638b88ad116e210c40283751bba1cec39e84d12f5e4adc47e44d1929a533c4a5439faaae244c488839f0e2e129c45688b710862014bd784d10b5a0e744878b1b0ff223dc6ed89148c87039406b81f1292a01a403386432ca2424c2b08919125a4e1407280e706ce260c03389231ef60544bdc4923a102248a9fbd49501ca035c034806703e207a42b381430c854df60a1937d2ea94e169fb949501ce197406b82cb125a0394035806906de25f448c88f105724e12acbd775251555ee3a686cea82f16eca0b55778b76181a709c5a51c25183e46086eb25611836306860eaadf14c49fc556780d601a419682d52ef543be0c9905b256e43bcaf1505b8dde416c791554780b2551aaacc24d256e0d1437682dd03c643ec94954778dea51da99bc4b11fdd0cfe378833f266d555e37e86ff122554d61a5834d14a554ce02d924e86e303bc1b8552d8b8613b29c0c68927011d8e1ab96b90ec652f2a94c43f1151516604b945888d3121cbad903480275f240098468a9ff163ca7f4e53811a024c729458b8b161224b2554ff8c8e53e61a090a4a9e32e3c1588c58a9bb120c1e954d78e2214940a586ef0d4d535615882b91719338e37a86f719c54cb637e932ca21f11cc21f849d221e0292a69c7150ba951ae15c82b5145950b62b3940d8b7613b29d9cfe909d54e566818c4305722c1a353d55b2d19175635385d49f1713d42798f8aa69b13c4785531f8de23c8e25f84bd007139061cb967c95f3390457c8e4308923c8a58dc69d202d2b9658d8acf056a) (q (ReplayFast.packedGroup 6 0x186c45242fd85fa2f7c9e18ba714c21bcc0158bed19022a2c610945b27e631f471b93f1095e1a343f58c6702fa05fcb848c78a8b7308454583750fd61ffca4b88af18ee3fc44f453c3974e516c17e8a6117da31cc5458c211e2a14c463b949727861fbc457954aa92f05f40bf92ef18f1516e17e8ba714c22f7c9f9d45b18414b161a594e4a4c710dc33d42fd97be2e9c17e94969b4b050c9f9926285fb2fb461082fd18fa4b14a9e42fd97da27a417e853f1b490bf616882fd02a236966d28c76a92f2e9c3338bed18420d24aab8f15292d555e2df88c4aaa31d3c8025459a8b202d47d24a438b8a290aaa5c7190dfe2e9a6e4c6b10d6603c25efd531172e54c46e48bdeaa632fb41ab8ba69ae335c493555258dea4642a90d23511955476acd93deaa37123471555138b864b7a59bc537166d216642c8582aa070d54a2754d79fd2139aa4ec12b0f8600e2a4ac4eb290f12d4259947f842251ee10780388c6b18fc31a97689f6b074c0b54fa781ba03b40f44fa58b864b3c27384b528ed36262bd915a8887110c6c4843f087a39f26c4cfa5089239fa46ec8dd1b1210f42248d8688873a047da84431f4d51deb4281c0a8b3170c96784e709da12d4259968528b151ce27594732a5948ee2e180b50382063c91d8211041e0552a39c4af0ae94e7e0a1952d24c6016c9cf53d582865942871c35727aa438aa2cd5470781515e0ea951ca893077c2944b2bacb25c521e3c3c717be0d3c5955443a4b25c529f9c14327e550d64788328a7ef1bac377947ea7e71bbcad253efa16a06729d9d3df0562566a00ec01d27653c3600e8f0ca7d70074a2c53dd803a535a98fc01d263d3c8e00e8f228d4f007435353a5803a5122847c01d211d433e00e90cea33b00748ce4e11803a384289ac01d226931c600e8c708d53007435446bd803a1af267bc01d19ed3c6e00e8f1aa7370074ae34e29803a38a26e9c01d1ba5336e00e8cda8f8f00743e35309803a4c22103c01d040d4e2e00e96e280fb007403e4155803a05529c2c01d2c614d6600e979aa5db0074be052e1803a51ca955c01d2a613c3e00e8f0ea52f0074b404edb803a3b6a93ec01d2c9d492600e9664a3db007497651e5803a587a8ebc01d2c29456600e9520a2ab0074a924f1f803a3c7a89ec01d2735441600e91589d73007475c50bb803a475a84bc01d24f90b0600e82c0a0f3007489e5061803a4a5a816c01d205903c600e80f08073007401c4fe9803a3fa282dc2b920730d441bd4f05874e2762750d6590645388e69b92929ae70cb4b284b378b9244122c2c58514e20d4c59b4d71a06a19526b7c5af0b5a2a126abc3092e05352e924859691ef1a6483c48db8b5a0e9c47b86d30daa4ddc46d4d49a1aa515a6a1c39d282114be2a5852e9a77108467f4a43816a497c0e084212a2525ee67f86648f6b1844b4b476fa122552caa6458d8dfe44222c3c0b5038114be86a947a878f0d2c1a48b3682db1bec884415b869251da015c72f18f224f4521816d096200ac83183b30776056a015ca430b0e4a2c00e816d0e5e31e40158437148614bc0cc893d04aa53b401c402b94861cbc63c852f0326161c0b692290ede2d4401585c7151605f463385b50d2630842588c810e6a1b4436c8961078e31f464391ed0f66418443f852b2556236a2c3c72f18f200ac0b685b50d26308439b835512c20f1c63e8c87289e27a2297ca4324e21cbc63c816d1f62290c01586930a5e0d1c37682dd288619f2297cfb103c616d42588599086a094c19c86790a5e4e841b7452f918a49020b6c02b0e5e31e40b6843319fe320c2db8c810d26418c1ce852f078e321c78a8ea08a5f1cbc63c802b02da418c1ce843319fe320c2db8c7319021a4c39a8733259a31dc85d8d7089a70074b848199256210cc349833d18e219fc81680a711a106b61269503030105b66398c8118ce1cd436d86d902da2a2c3e288831092134c09789e882db00ac349872f18f25bd4aeb8f150aee35ba05fc2e304aa0d02015c72f18f214bc2588587127a290c64080bf08664ac4b84935902fa06643b78a8b02da027401591e51a6e01443e1416d803a05b41dd9396817f321463381ad18fa125c2c687b518ce1cbc63c852f0b6a12c42c38a430ede2a2c5a8809f1a9202fc9c5805109d51ed63978c790b0e0e7c521458d835a319c6428c7d092e1cbc63c852f0b6a12c452194ab0b263ec46b994fd032e355c33341ad803a319c3978c790a5e16d42588587127a290c2c685dd0bb231dc3da876f15162d4404f81ad0ad24b8486c94fd09ca16648e5938b00b206646a58d3b007213d41c48d42835b319c521872f18f2161c297858d0f6a2a2c3b78b51013e3204aa8802b990a1cbc63c852f0b6a12c439a87330db21cdc8aa852b259e1394096839d035a00ac30e47b583264d643da8671068916363978c790a5e16d42c3893d148652ac94594ed207114be29785870e5e31e4521897b1e0a388c2c692709c47290c3978c790a5e25ec6428c811e0a416c2c38433212e1dbc8f286e52e121a54945951b1c454796b84843324222304129833f09221c1c35a5097ad8e578a82dcc871e2a416a782c6950e5e31e421985b7127a290ca5592b10dd6484412a900320c601544684d71a5a6321a3dac60127c1161e3978c79148635c48f284b10b0e1a8e840833d2e11) (ReplayFast.packedGroup 6 0x323429b8c88af835c4420f542d85c6092450dc3472f8a286a4e6d42d1323083c48e498f931e14c44c849cb9396150c4e657bf8a9630ea755c5b31d555ede15c9128af630ae45ed57319bb62b42b77c5c52dc702d4108966728220344107927cadc30d449d4553384663dd2a4bd41124fa03429acc1432a664df29a8c12f0b5e17ecba44cc989322d62596c349069e2cb25f0cb3906962f8252bc3510692295a547ccc9151d4c4e1f5839309c91f0e37787c2a61b46bca4b523b828648ea871c34921c50bf638a82fc9f7f0d249a84e459c8a3efa877d36d21dd236e2a188daa4af03e492b524781fe491a8ffc56323fd1d8e37d87628e0b1bf43824fd181ea3f423dec6d10f794b069b69730a5571a1ca1452a18b724b0289bc38d226d0b2614b82c8a53716dc9894e53811e394a671c6f319c549fe259927e9c67169c94d4d758dea35d20a6c0ab02990dde2d5837683c31c240f042a3850a0a8a716c1c92ddd34e61fd8d38826f011c09b47bd8e661ef26ddc43f1c5933a60ba8dba97f316dc719428d851a6112038c1c900e12f96a9193589417282c6744be382ea4c325c9d5232dc12cbea9192aa94cf4a845338be4937f26fc59d834b17c526fe1a78349165d26264df83510692262252ccb93069a29624dfc98b069a26fa5f2d2a117c929ce5fc8a7306a62ce25fcc34f06a229124e2d6e315060d4c5a449c3938614c42a589c49387270c29f8bf894c7298c5f0834d14e55ebe1a48bfea7ef1b9c9fb4a6386a20d2453157a98d3625827ebcabf06a2314a7eacfd51f0a1ae47eb57a5a28a5e7602c83c493d70e941d189eaaf3724749b75791976a16c452e578d950616c4616577f843e4df29cdc2ed00394d2e9a584b72735540617695010c455db653785a5180d5da667285a71a31330e036939a988b31142cf85a515792a7654e85a5198541b68368336ae3b16948844ab18b3e16ac55855cb8dde49fc3e143e3806a0f8cb8e47c385b257ac3e191e4923b0ee41d895eb1fd22472598c4e509da12ccaf54a43873a290a534d5cb14d20d4c59855cb86960d345264be7ab9629a41a88be6ab970d241a68a7c99eb572c67a57398b865ce2ba9c61307b60ebc25e975295eb158457a575783264b926d2c5671b490b3613a82ccadaf32fc2d68ceeabef57dc3784ca1adae16c465054bf997e16c45614af5896e1764a5f4761873a1d8251cc17d035528ce57a8a39146533262cf8a909473168c51c4af58b62169457a4a9599925edc54a4a97952e5d5abb3c6fd0dfe2f02bb1cf0902e63792babcc930b622a92ba8c55d09d15d1e0ed90faae8b0ee402b84ecae874a2cbe2836eae831c54196573fa4e24a2cb73c18b04a603c2b5bc1972d6e165c3779668ad6f065c2cc5681acd24b92a71d4e3191e168c6685673ad6e5a02a5cd6e72ce5335ea5c8cd6ae73050cadb573599ca152c51056cd99d6152c5135673ace62a82664d7b7154529fe66496cd14f9293eb9a8a4f069e29fab9ac35106a62d0a50ad7f514295cbe2e1972eae63050c9be82ef07720ec48f2572f8e1a0f842ae84af202656dab95cbb50b5a2ef2b93cc2d06ae2fdab92ccb50b5a3392b90cc4f0b4e30eab8ec4b92bcd5c56377976cae1f2f442a18bbcacab24e48f282eeac6758ccb2a8b48ae0b078c0ef852696435c141a7834916415c165c9834b16455c06b758aa90b5a2a6ab75c5af0b62325a3dcc7b90b5e16b453956e78b5e16b454956e386a25b8a6b9c11b1ae55b8e1a78a549c07121470156df85de42d4bff56a1874e30b2b4dd6a10b5e5a6ab37d66f259d5b7654585b118cd5b662d58a8aa4071a7490150ada15a3042b6bcab10b462a4ab66c353168132862d28ca0952f16bc2d68a9697732ee42d18ba8ad8f16bc2d38abcad8316cc0cd56b99e46065493d56b786920d3c59856b58aa6151c4fe56ab823260b2323d6590c8e0ca2b52d601028d5a8e056846aad432bcc2d88a34ad3716b4519569781d60364163568d8a8614c464c4429a67e10a2b45ca3d06a22b9ab41c73117fd465e0ed9196abb352cc13d4d098b923472663cd090bd92826aec8a09198d33261a783511499282e5058cc90a7e27fa505c54b0a62282a54ac5ad15295a065a0834b17cd285650a854313f9587634696c096531a3c4514a3f947e58741a68353165159ee01b8025042559ce2d88c8e841b083433f566f896216d40cd811b0b3159ae55f8b89013e32d2ab6c0d92ad9299e1a88a66accb12c4378404b809613aaae4cfe92709335eae48cd6ac9f42d4260563986c60d94078563186420c941b1921c9d73009475c562bab426002b13d65924e1588eac482eeabd70514af556218bda07742cc561f8b6e23442c980a71e453a8616e8ea1068558761a88a3ea8ab0d44a2a5615ace6139a662ccc52c1314c429f8a04ab83570467c85511421570629b95c0abf7167c59b52c58e624b129eec16127b957d61d784649ff31a447fc55eb827a00e2366c4a70d99576629f853113f9571e2d785a11561571616e83432cb20ca2ae1c13b007156f6141807eab4f3c8c66d55a182320c92acdd20b2c9156661a89748ab0f12e49cd4d6f8236051a4dccd6f13723172ab7c4370301559e05783c0aa9721f4751549785ae084495b818f1c45516e1d38622a80b0bf464353f3842200e29e1c55b280938de2dd88c48c37)))) (q (q (ReplayFast.packedGroup 6 0x605a55cc2b31aed017610b815100b92ac65588ab8949351dc5249548869b62dc540834d17d162ee1268a1aacf359e46434a258b4a2892b44c2a52d11627e2dd989f2aed0e6e1cd8038b1731bac30b83c109d562de1a8834914d962d633e867f0c2e10e267bd6010071286601c8cf70232148a4f7c9ef143162ce0b78002b16301440a3529f8c124a7ac57c7c70cf90e6e791839ab1435fe4c5048b99a6e22e401c5689a9225a242ca58a3b1465ecac56c039086e31c2931d80f013234dc9318038b1571a3c52258a9a99e2a52bdfd7bf13ad627eae89854b0234d74c4f55c78da641929d6c609302118c6305863099a7124463a4ccbad8e4eb25b2d5c70b5e332a559ccd30b5e16845594a47948e16bc2d28b64b1471bacb4957c1af821192c2ec4d131460cca524c05530ed291e52385a1149126b64d6985c968b2d14345868f18a12d165a286871681629e5f5834d15056296346868f16b1628e11e817d1c7559bea7e966eb14332d43488b8898731cbc68a4b6d98720d3c5b6587b825e2a4a59cc68d0d1e2ce2c36d86d30f62d1ac4fcd372cc961eec36987ab13b1a64b76c3b52dd9626e5f582d1174152261d394890f895a060c996811c89625e38c88ad312e4422c4cd25925ca077c1a15897a9ca1a1c5c75895a99e293aa6fc5ad29bd624e05a83af163562460ba8dd6ae2b1c342ae83e12e2a60c2665c5a1156d2be676f88dd02de2be264dcc9b0b5a332ac47c4e1310d623696d91a30cf5622e54385a518925db41ab8bcab0b302cc01c4b87b0b22e343438b869667526459958898d222a4a782c9db1e0a278ac43d805301961568df81e89f8705149ad46698c3219a21fbcfc3310e0fda555c5a10b5e2aaa7e1cfc31bea0ff47e349adb0aa1a1c4d6588788060fd46fb5885afe20e94bdd4a518d0e1a3c52846699a6e19a404c980eb1073c8c2ca5877b0ee51dac40c1711e1161de05d80d9214961961d786952c6d52661a5834f17d14d160c985b9097a10dc2cc4e2581de5262693c2d7035e0d0a599cb3306922d1a659ccb330ee349a262c8a71c4a4d1444084c4917322e4c304be19812313c1ab8bd08cd334dc33a866901c26192596cb2d17c161fe3058620b0fb2a54a6789b6b0f70d4452958798e5e2f2a5b4cb690d1a1a3c5a9439b886e0e6a1ebc39107ae31d2c3bc6870d1a32f25b4cb690d22323ac3ac58d17a95b0601a96c0b0231a5490898110cf561ce3a1872caec75d8c7ce58718d2a405abfdc68f2ff561be37a86f713f961b61a9834f150132ce344868719654d6e7f4979a943f4d6c344868d143d327e2d58c9ea3171c1c8c55835b06a37f2832c6f520c908361f493c725b603bc10643f79bfa0fdc7e4586b87de107a88ed11d1a195b0621b96c0a893123cc3141e38dd21bbc0f19448b0d334546608d2b238633c29b9d3730d4d619630b980f207a1ad2c30c43124215906b208594847f08fc515585f8e62302a5c2cb850d161a243438b5a970b617c5c286911961617e346868f16b96176c2a89aeb0b31a2c3478d26b0af348468a85c91a096156345868f143d614e2e48c9cb08f148c2088528b08b54bc38c5843a46a1492c20c503064960fe10782112ca93dee7bd8f08b07b0f9433255b985b60592a9ac05b2b7138bea9a8e2f14d960ee1759234b0731a749b1575f8e1a3c6c32a4ddfaebe377c20184051f05377e6ef83ff1bb15d7ebaf8de0a1c312bc870562d86a6027cb16583790864c8ac1acfcb08023f1a829c70d20a6404ac19c38920915f6e3088eecab0f26f410b8a269ddb51c4ac380389dbf3bb4bed8edeb0631844a7a582d806a0f0ac13c5e513763c9e70f8f2702de3bd2902d20507811ed635587b49433279c4ec849713c127ce02d809b071647924f7c9f3143212544f74d718d261aac6b85821a12a0af28bdd17b02065762b13d6271b85607e2f78606b03b016c1e057e58c56318a8f2d1e52fc927ce249849913e535be6b78346b02b1794c0a581b9eb605cc77c5819857a1992c0bd095301d589e7aa83fb1eb1005600a867c9aaf355cb13581593763ef2c08c29f04ad4036c07900d002a185c81e580f8cfa19fc04d8d36b01b01641e1494db01a08cc4a6580d9d7e05bc77e49df93c6276c4ec91c313bd5d7ebaf8f8eb017015c8e3580788023d62adcd5b90785601601a8025028d600e3208e2aafeb46bc16b931eafd718f41c357e7a46a40f471549bb98f226ec63e541f807e00f400153ff891a0a228b4d16927fe507c6f6466f89f23eca30ac66f1a3d184e37686130c2a5f96af582ee8cdf19bc68953ffa7fe0fcc6f350f381de43ca1b8c1e306e24902bf1c0950136119abf0c2ef00ae4062b7ec12f2bc3182ca584cd399a616945524aaf8b52168c2d88aaeab8f2aa42d28cd499a3291c2d88b5286d716ec27692f10e9a5bf4af091bf06d52c2654185af18752a86ae38cd10b4a2a82548c5a50b462a4251dca3b0b4a2c22beac2dd2536475abe9d3071e364e1210dd2cf043601a2618cc27074e30c24e5c9cb0aa2152c6184bb9977a16bc52e4bad975a2ee252cc35114b9295e52b8a589aeb1c6445688af10fa35d2be7c7bd22114d5604c809526a95f262a19662af87129c7194a439ed224a40968a428a4347cc29093c293070e8c4c14d0784de119a646c3570ff525069ae89409573341c2d28ab89913) (q (ReplayFast.packedGroup 6 0x534cb6393f931a929ee52b86951d82418c1db85b708660e74663952f0e3222b43f6887d1b62577c5918a7b30ba2714c3b96c70fbe1a3c59a80bf17c929ee52b8cc714f62e7446c8a4f0fbd2e763478b48964754bc38c88ad10fa2c8a4bdca5708661c544bd4b2396462c9ca978719116e201488a8ad496472e749ef8b22998f4ba42b38cc68d870934c3096a925220d1436191348bc710cc2db93650d2a12dc2f1917d2562077423580ad25da1f1ca154c05af72301478c8aac8a77182c29d56b9849a5d0ab51c74d12f94eb612a8b2ea537184434a85b7275a565c219929b000e055c12580392d725a8c6e45901825e284ac7dc6d30da21bfc5938bd114ba63ec34785ab20c963d63998c4531991cce3998739312d629e34798cca75b16dc9b284d283371704258843317f2066c1ce8033275a1872c3fc68f221160861da836aab2f02cc1db9396aa0f1a7c00350818d3e5b2a269c433030206b437584d2998f10cc34a84b123e60ed4914970903ba331a6a0c24d251a42046a04fdf8c12418c1ce8620947728ec2d5950694af3f7c1088a57176a2a6c61683512efa0d541ab959717ed5e461ce987e9fbf295c7ef8a732ff25e42b80c24d2d961accba14a59854a603a52bc7151fbe1a34a678a592e021a5cc1098f714ae18443a7940b31fe46468c898a694af1c547ef868d299e5c04c1098f714ae1c64456887d0c460e8c32c98f4b1ef31541a88ac0b1eb50143e89216b19f313c1a88abcb0431a34bc8d4ef31995c067ef868d2dd753bca73c9c5319951ae1a9906490d721acb8554159a3a236c6754fdfadd63f7c5ba94150422083c3de8715185a2ed454d98eb0dfe0d44884970126b6199a7efd6eb282a1a5c4b08eab0e9a2ed457e8ca5192e1bfc38c88ad1166210c3e5888b2f1a319c32c8cbb28d6539c7ef578d874a633ab75c7bd282a29ccb758b85319a2ed454d978d0dfe169438c8ca5115a21f4311839d09624dbcb9656eba82a29cc3de97f9176a2a6c2c696eb0b4a533c6528cbb29da6082bc6cbb515365c045b086ff06a64422a35cbb51976433457e5415a8d60844c7a8b75041e29649ad972c94b31a34b8098cd297e0e9c311888111661c64a0a86ff14b152fe5548351187551aec7a868d138a63342d894bf2f225e3437f946b31ed63d63a6869331ea50c475589610b3a1a34c668a5708c2640438c4a578dfe54bc3e88a56b20322b4304887d31fe188c1d38a64b1eb1a4c4b09701138a63d21b5c56706d563fe16b824d256e63a4be28035033963f6b28979905ae286ac7dca5d06a62c9a9d1c3a72d394a7e9e1929f27451b06360936ab1b31bcc3fe87ff31b22232c7cc09f271963de346877b088a5e2ac7ac68d319963ce3089384b1e316c4c6658ef8d1a0e9c3ef519186a20d245374d758af2402a3efc6f31aea1b4c3689190843308643ef58ed8d2603ac14e98aea0db05fc836505f874a417a782c7dd04d127f64f889fd0742278a4f5c9eb1e09334666885ad0b5e2912547caaf151d5ae601096b88bf71cd42fd4aa784662a9a548c59f1521618630b98608fd312cc3f4549da4fe527231ac70f0c69243e442890eac3f0354b0f46cd8a661b3242cc5a510b1501e0e494069c070a44701414d8b8a0532b5cc0df2d7160a614b982882b71cc40ad5003aff6400a472c8e524d5134e26986a38d463502553c475154d3d9e2a18f66a26b025c89a58eb8d1a1a1c65f58e9830243f421c58e78dfe2ef2b34d6690bd963363de98ccb1cb0e9c1d18c72affb0f842b0909c86d74b8c1b557fb812e026c2cb57f796d2152cb5ed7fd2ff65fda82fc54720bd4e069ae84b12709443e07c910e98d34e04634869f2d794e463978b7aa14703bc8514fbd8dd64e427dcc5c300420504a3b4faf8bca3ef47d78fb91bde0fec4dd42238446005296cc5a925b1638e12a8edab1c3105c30358df842e33aa6a5c73115b531d621988c10b6e060463a849101da352ac6ed7b917be0f2cbf958db9f2e3e6c1fd8de4b1b31b44a0958d788662304c158db0a96f16c4a5b55bf8a8656fac6acbc7188654f460258d397fe30ec6758b050ec62ef2165c29705955eb63a697acaa8b4cfcaa258d1987644545b758cf8a8e24a23ced1b50f395f3ebe78731319b571c88457cf972a1bfcbe747b58d261ed26a8c1cd1aa161de675987719c9632e51e85a5161561de9ef8b6ea9ab42d4588d8c128ee014cc3b4ae5a9aa2b924cfcb11133e1514581416d82da51f20a5c63702951b0616a93a30c3257aa0b6c16d0d812dd606a80e105964dc24d4c9a916e963268b7905704f5631e8a297d88bcf03642f346498c92584ac5ed2db278e19fa9f8c35127e15356a6a8c5729aa62f2c62c42d01e1630eb8898c295731a2c55c58c3b0a219fa9f7c2d7068e5f149f758c19afa5502c5fc20f04220b9c98f4d23a6da050ca4a83b9076251ea166c053059933f62a191ee8fd70d243f54bc399fa085c5e149f5995632542a289f4996f32dc3468d22b17b0acc5a34ca38d360afc3674a9999462ad42d18a98994716c42d28ca2b16f0b9cb23487ba85262dc43d4bf5847a4bca5e4c68d19252f06375867a96e30d5c8654643874e190a59bc68d0d0e2fd2558c211041e47924d5cab1179a2f2459b8bc0935326ac2a88537135126ae4d5853f16e162de3f19146b02f05fc7df4be9a16a) (ReplayFast.packedGroup 6 0x5a3aaa3c5c30282551cbaa558d82820ee4baa5563acb25902a9dc69501ba10b46d85397876e02c49cb548d8e16521637586ef2b3551e62199028a8db12a4a6f545f8dea16b4321545da53a3b6aa15c1612749506e3f491ed077605042765377892a55e2262c4c50db21b6c9bb861ca82b182c37a861d2f06220c36d9478a63333041d38cf0a61f6394ac64c9f8b6a327a269c699315e1f1c26948c1a56223040ab97092ada07747864aafacf234ba547caaf151d327e2589640991334842d48cc095235a346444a8f951e2a4464f52b59706169c5b75269a9920464b2451e585ba5f4a3daccff206a1ed28dccdc9262146dec078681091601f28a3d7890f7d32de1078cb723c9341ec3084311a0d44d625d941aa19b026404a827aa0db092498c4fb9815e3ee2189c70f05aa6004bf0811f29920c8c31f86450c720c4a720c6971c8249aa7f6d613267a1b3a7efce4119fd2c6e05983b716351af638882d5041e424cc0297e10d7a3c6644e83249d4b5ddc34086b12c95384e34d98b925be1b14854867b1d4a0072669c0ef054a0f9c32a4cb78b8261841d9843104de11b2215c5bd2d2610ac0784be98dde1a9a5f2c687196d29760cd8a5d0e2a0344218809b17c929760cd8a5d0d2a40145ec86c517d1301634a83b32c6d2fe602783c294bb066c38a8a5d16ea03442188be5865a60fa52ec695033629745ecc5c50162517a52ec715033629749bc81e703ca1a545f48dc90cc12ee62e280b128b902ae34a90290cf648440558f0c9647063c1a34ab999a619ea52ec69503361c54aa84a57886200e2241c7330dd6120a4bec5b92be6400a4bdc431075e185cab14921ab7e54ea48bc4110ca9229621697dc87b7496429143d787b60f5a44bcfe91c090f7e333866107be107a3faced32622095401c47338866578a269c67b04a66312241c5c508662304bae81932d6e4ad222ed3ad252d0d76a0a8cba86b31a3c832419b8e2a295c1ae819b05ae5c0459187150c2229ec0ab419b86b21c5452b848308ba1d3c95298fb0335120e8c883590dea59dc24184d30dfe1c6445688b70fda20143998687114a2232399cc11215a1342269d19106b22f6c52e8bcb0d0e1694c66448386b22e8437f87f488bb0d74308835914ae23040ab92cd0d3e08f49968719115a22cc3f6875f08ba120cc2e8adb01ae3042241c7ed232231645418beb313651b419b8b0902fa5d6222ecbdb1742035c56a419b86b21c64459875f115a1fb443e8a5706ba18440ab823d11821a7c8c887330336581c22e848330ba29bc2d797ce890731645738ab9169111765ed8ba1264a2c9a1aec3590e2a295c34a952f09a61d3c22e82d70e8e25f41ae89c531e9117626983592a5e1c6445587e3115a295c8c8848308ba59dc62287f522121a1c44b445d8e2a0d64269874f14ae16dc952845c89a71c541ac952f14ae134c16b891717ca295c38a83592a5e134c59189178b7a1c64456887d0d2a3504c6b89c50e661824963861c89a7295c2de83592a5e1c6445b880511561f8c456887d2322117424184d32cee1fd444b868722122296c65988b0ff5225e58e8d2d2e9e30423facc5915063124343971c89a71a547ef8c74890721f437a8bdb17b229745ca8687285251b4709839d17722fe45e5445da3220d64a978719115a21f452b917d0e6611742419677312e1fd4bb644838d2a635c3048ffe88bb2f649ef8b2686bb4a3412696b91c4a46e433f829708ba3dca1acca570d2a10ec269848304b21fe41ae91f50d5633fc3e882bd1da6108411e865905fa464444b88a50a9a1c7445683590fda210c42d92f3180e5e347f18bff180a1f0e3e19830914b46445f0977d17a1225e8c88a831892313c5f5989b20da3fb21aed52f0e3222b443e835d0e764bdcc7b435d8e2a54bc38c88ab0fc622cc44588ad14ae120c3fc84d312f6229444b8f19116e201445587e3122e0d74bf9837486bb22dc402837507e222dc40288b510ea22cc44588ad0fda1ec452b843b150e0d741ab928715b6301c490837b2bf6433460282a323e65f24bdd4917a26a347244bc8b7100a22b442d88430f6209645e88bcb122e29741ba837b2bf60d541418bc7251a47cc5ca97bb2e1e05fc1ad8897250224a494285cb24d12296622885b2a5e295c34a86f518aa2b9c5d08a831892313c3058217219a1a7c45282d7251a093495b83550cfe05f417d8421291922965d0885b2a5e2facb5d88a5188612a48f998d2a26b2f84589914718110d6662288b7100a22d443a88ad0f622f445e58ad5122e29745ca854d1e4205fc84d93a906f606ac2e585cd06b20adca42506b865a2ac278cc2d717cb62ecad2448397ca1964269871509062c8c51f44839e3254bc38c88b7100a22cc44588ad10fa134c35b8c4520d645f489a8b8b15a2241c4848217219a4c3cbbe837b09060d7414882b7236d45f662a93df16913c663fc8a5697cb134c52b897b19fe0af42108be51e32271411e98fb188a1c6445688b70fda210c42d880520d60ccc89a8b8316a22dec5688b351fc65e3416b8b773062634289ac68f268141aec3c94e5164d3c664e28a7918922d24c7d872f30fd2f9630886ab0d2a1d345ced1b120d61b3a591d3ef14f70cb4bcc497b8e2a1992269ca570b6e10ccc518cff2a5e1c64456884312f65a8c6639063073a29ec26985e331a6))) (q (ReplayFast.packedGroup 6 0x197432c909500a6015c026805b2f320b5c3238d7d24e21d0c2ce85c306aa075467192e5182e0c2433b8c1b136252b461c899f2b46316a4d8d8a1299e0d72323c05d2aae5e6432c933f212a07fc97d81b30c8d267e4d88af916bd191e0c5865d00a6015c026805b004a267c4ea97550dce191c19649d58cba19644ea49f5a23a33ea4eac571278261aa4cfd5b7065a1c4416b832d27820ca421c96790c12306c60e89a70d1e187c44288051242267c4fa91151dbe23740ba89d4983b61a4c508d529837338c645903b31422c5c5c4956118a5305e91686ce80bb0174aab81ff212a015c02992a12d0e095a02ec05d2aae2dc4332967b2cea33fa5b8c69317b242524bac5bf0c0d0f1e6be909480bb42540298057004a0084aa683c712ea036c06c80dd1d8e5e6432b92a100ba0fa40b2904f0e56149a4bac057004a1d240ff809927c62dc412b86af12e92dc6aa687492ca21a4c32b805d0d9e1cac35693c70f8e5c14b9f40ab8156120a399c5b70d2a31d4c6b462fa56e1bb40c040ab8b7210cc399975d2d6e1bac055444b8dee18ba134c6f50d2221f43ec888d2806112c1344b4f86d23dea179c56705e52bb637a82b51e0a243a574c3e10e1a404a56bc5130a3640da569c9f92baa3c5a103d3152e3e472c1034a858c2219f4bcc8efa94c3014c8e78212943f18f4841442981ee4baa111d33f044610a24fcc473087a231a4f3c3f31d4d12063ca881109f21204be38d84935f473cc6049a393be3e4a4ccc999135e268a4efcf8b1e0e13c478149c1a78260aca3386b4935f0ae415889ae937726ec15c82b3167526ee5b582b1186d26e629c853319b926d64a5954293330acc15889d2931b0d24a2f439f883e181c246957083130bb4196858503121c9c39595cf122a12cc02d8ed707810626196805d0e0e0b9c6c8832d0e561c9c02e82e705da16140c48d57289a1c1c1cf95731dae26341c393c11c5526362f289fb13763c9c4ef439fac0616fc383839f1c4a0754bab981e873f0e7c945927104e2063cb3d84c130490626383944d06d206244fd898d17be279cb9181691f9a57cc4dd498d86d260d486197f12f763e34b144189931a05a40b5956b031126362df944d13f109de13b82c48b0b0cb4395858492ab16ac911458583da0cb439382ed0b0a4b3cc4f4585865a1c9c02e82e70cae1c1c4c68d572e0259eca6c944d15d226d45c2802b18da16144cc89b912aa22343fe911527ea2d3a4c6c32d0e4e0174173944d0cae0bb438389c1216a59ec0b494d9131a16f44fcc9f913cf0da45ef89e513d12706196805d05ce513432b82ed0e0e084477391e9131a55acc12498d86d226344dacfa71c560e1a4c6c3bd005629845ef8c6d12aa26644dc89e513ce287c4da898d16e22702538d7230c0d27e61c3951b0c0d278e2d98a172a852726077914892ab00ac4e48c1b183a30545388c1707ef1a1c366405d80ba0fdc17697a687ef0174166c0df01aa07a202ec32d0cc61d2402e951300ba198c19682cd078e15ba166c663065a0174ac783bd05ce513456b82cd0cc60cb402e8d572b1e0bb4173944d078e27ecab9982713bd0f1e3499602859b0cb43958663065a0174ac783bd05ce513456b836917be198c196805d2b1e0ef417682e7289a4f343918955078e27ec5428fc71bfa3d847e482331f020b343638e871f963f3c22497e4878f0da45ef87490b7e3ac48df83c702d627e202ec32d0e560b9c196866300ba207c57682ed15a60176173832d00ba016c39191e880bb07b4173944d065a2b5c7d38aff05ce0fdcba190890cc61fe46ab82ed289a4f34196872315d601744c689c906a2278a575c7f9073201ac21c43f7865a1cac173832d0cc60fdc575881f15db5c7c8e5872326112bae1de87f903d90fde17683f715a750340f643f783da0bb4a2686630ff20fdc7da8bdf14c20da44fc43f787ee3e9c1f649f993c6279656989f893c700ac4f189db13ca517c4ec4ad39d5205d40b88daa93332bac4cc8ad315da2bbc0a885331e39505ea0b81c0a4b7598489bc0eb201d3b9e3a58ff698bf0084c164ba3873210e214bc341052e5d0a574c5bd23252b7606c925a87ef0da41fb4ad7870e1c8c4aa43f787ee2a1c86197f32f765ee41e5812f0a923b9a542cad71331017657c8ba315d22a1462e8c6300ba317a56bcad315ba2b5c8718aec8a2f03c48ba81d50a2d44663a181c103a25c4a664ccc9092612545bf4cc999922d72845c6e729092c5626c9137083d2b36b5884e6933b3d542408f5c80970214808804a932f4a8c88c827a87af0f5c158908a87af2b3415a8b1487370f5c1cd4995933a265415a8996ac871c2c1ea4fbd8dca3ef2ad2c4890bd554ee99f96430681433e0b09135219e08aaa0bc1d12cc144d638895a48bdf16f42b39417237e54ec2f742e185c244d2a00c70b28015a3e60293a4a0771cbc6864cb9a4fa11aa4dbc9b7207641943058cb8ad1b0e74a924fed83fa3fb2ab7c6172ade62ea934c70f24d159e616a963b2c36145420f4c71884231c2b0ec6f52c3950063a59400a91b1cc459a4225844a52321eac2d52cf2424c10783d4898b1bd4262567985aa42d4b24d649113a4cc419180eb02cd0f561ea96432b435684b2443d586460c841ea892cac6f563c1de56078c22372407898630ca9478e28191e2ab7f24b459555a585c2) (q (ReplayFast.packedGroup 6 0x3e3620080871b853e2e1f88f592c4e3d541f9965b1ea53e2684a8f4a9edf03147aa4f6d89ba3ca279ed1231e57096c793c6771e953c4605280a304b606949548f4a9e0b142477c4ecd9b863d64b13840124423d4a743c6f50d0e22f2665c47501fa127441c88150ed6619a2d3d53f1996169c24195928b4f5da4ac98e872a7e3b342198f0519fe3c44b9085a730ba1fbc78ec87f27bd3c16788935f1d0e54fc766873d2e420ad43b2c3570eca6172743cf051d0d169e68e85a719d53c1678295930b3a332ca9f93651d521a5411295509e0b3c14ac94f119812169c5ff4f059e0a332c2ce93652a7e3b3412c848308663aa467f8665272e22e2782d53f0d32332c3a490049e070bb47ba42258e160cac16a909300ae089470284b72c913bfe38a86609deb0acca8e4edfaf323bfa45cc8b903fe22c2766cecd2a7d387e0c9824d1c3d3b36ac98ccb256a084405a965f041e332ca4b92b49d7f3c8cb078038844b0cac16a97d32b4e4d2c1124ea9832212fcb844ea788660342743cbbd0b4e2f42736cd430c3939a679193849cbb1c2c195938907a904ae7d38aff27d645d40954e35880a4f22193d1d7064d35e63458d792ad23fea70fd5592865386e2e18143292935866b0976e9b7f0664c564d8bad724a44152930c95d7017415e49e3895e50acbef466f9f8219bc78849b1ac7a2974bf8416da3ea372207dcf9f1f2e13c47ce40f78e9a181c07d816d01ee195c8488c210b7e2a2c2d989b115e22e9c63c8c83302e2fb24d8c5b30b7e0b5c4f1954305de52040e881891fde1c2429140f782da03ec07b8c8682db1b1c0b6429f8e062f720b6c74d0c0e1d142df865d01ee16ccabb91631a56196432e829f22f609340b6868d198105b61a6816c853f61b44d840fb8e9a55dc8b183f1289a0fc41de8e3501f503de3a686070e8a1b1c07b85bf22c616ccabb8aeb053e45ec9f791630e9a181c2df86c70e8a55dc07b8aeb053e45ec2ce8a3f2fee6334b9a429f85aa03dc3a6957701320a7c0ff8d8b1d8e084433a86a71989362e3a686070e2a16cc355824d00ce1992575c5bf03365cd2188c2d72e850a5e16b829681ef1b1c3a691630e2a55dc07b83f1289a03ee1f883bd2fd6199207bc74d0c0e458c2d9957701ee2bf458b8b0523862c2a07bd177203e39a43a686070b7e458c8bb8b3d0e2a16cc35b85f12c8e62dc17680fb01ee49cc57582331cf23e4c23b84a3107220dc3b5877524de25347d3831106592bae8b1874d0c0e16fc59e85f10d6e16cc07b92732c8e0bb438a8f6f1cba11dc2518839106e1dac3ba926f129a3e9c70d832c81ef37846c58e1f1b9603dc1408063011a11dc2518835195e21dc6df81cd290236ca188d48106222bac79e4e1ba9020c447958aeb95d6495c70d4e699eda3e3c1198e1c81f7000c77a8eef1b3e3b3423b80f9283e128c41c876b01f63afc57f91649c6b0e1c50f8ef326921c2401a84b90a46074c91b81649c2713c47094e2d93ee28a424b8a1c9c270fd4918881710aa155a707c58f2de537c637586ed0255135e26b83c29a1f16ac2fc4cf78122481a645c5790bc931d62bd8e2c98db2344814904e98a31a2caae4c47a10e562c0c493d498670cac0c44c1d85ba5514ae24b418656184438790932152390402b8cf695c70fec5bc43d787ae314457182b31681306eb9b8606982f35ec73483fb1cd92e060878e0e96f3507c03d423f924208fa5b8c167249205925afc9df1f112d5e3789037024e4e2a59ec10329652ad6032809308f643a253ed145211d1e0e3a0878294933e047b082331bf9273e2e192cf2b9e54b425a8a48936f1b1483449a9a3f247923dac2bd0f6a093402e47b593523f7c32c87b50c221c3c71a47b58e1e1844bd986ab096212bc3da861121523ee4ae449a98e2a297430886592f660cb40a185c326b20844709451d80b64252033c74d25be1d344d4806700ba1d1432c90952cf642d402d804d139e37c420f89b7290214743678efb31fa42e4938451d853e19d435698511d8e4c9c28e96fe936f425402b804d00b60174a5d89b6939f425402b804d00b601743a2874d1352019ca5d8561139e1b3c14f86771d8e63f46ab89b6939f425402b804d00b659eca5d8efb31fa355cb298439136f32d457c8a2093530174033823d212a016c02b8659136e0dacba8865d151e273c4d4868f319a2c7c61c868f0dea3fec1588c5a93532a3c37a93912ff226a445188c3115e21d45bb943917024b445bc49b780ba019c32c865d139e26dc53e97f7295929f6c3e98cd02d926de02e80670cb219744e789b10e3a22b442189b7315263324dbcb692d7a1a3c3468a4526462d5a4d8d4ad02db30e44db406780ba08f434c909500420edc029901708ce627423786770e8616742db865d0cb21b3c6718efb00ce05b44d849d58e5e3fea0b6c72f055243140ce927106aa273c0b68b910d1e3fea0b6c72f02da1a3c4d3875d1691273e39d989530d926c6154802113621ef4862819d24e20d544e7873b3129273e0b6868f134e1d7459e49b19872343c5bc8ab5133f182c347946a8c8f4a04672406794fe43140ce927106aa34ac50a871d275222b453e89cf188e60dc619405d96e207fc84a805700a6555c02e85b9254235f412b818d26390176349909500ae00840ff805d04ae3bec588829f00cd0176aab869300ba) (ReplayFast.packedGroup 6 0x1bb43748ecd11e23be4c0d81c5054613ec7af427f81b2036c06e90791cb23d6422480d521763d340838dc300260414766825f1152448c3b9827f100e17fc2f383190af210a213fcf5b04fe606a12fc1050dda1ba437780db04b2096c19d40139eb213bc0098f5307a6041c6e197810ece20443ca880725963d5428c8ef904be3f4c7a88f292f0a3ad450b85790b1e10a678b8f5687a7041c0098f531eb2370c19f8f5507a614247ad8d9b1f910f4e27780131ea63d646e1833f1eaa4b2c409877500820dfc69c81050dd21bbc06e80d901b6149483c8e590892147219fc5050a32606a009cf59002611e423a8f6f1ebd0cee19f8f4a8027004c08280d901b60b5c16a836684bf13bc0828ecd01ba036406d90791cb249bc3b3879504be3be47e98f290676524212fc105062a048c90a401389de041437686e90dde3b3406e80db01aa3d440818e59020e42ec6e18f4d0506004c7ad825f038e072c7948ef90a323d5413f926f0ece2044b698b571ead09fe0ba92591d6a0b74928425f9b86017c04681051d9a03cc43b876724de05d41758eb480273d4406a80dd01b642ec7a68283020639640838dc300be023427781051d9a03cc28285091eaa3be40e580130f1205bc40d8eb52da6080408e938b1ead090e80d8f5a820b3f240838dc304be3d6c0828f5901b209fc7a98243303605d46cd8eb51eaa1464496424384fe3d4c12180d501ba041406d90bb1e9a041c6e1825f1eb63b347ac926f22461d9c3b8825b100e20fc7a591251ebe19dc96a8f5684ff090c06a80dd020a036c85d8f4d020e370c766827f07a6448a211c4731ead09fe06a8105020e370c12f8f5b01b2606c0ba8eb5125a046428d851314f9090e06a80dd020a036c85d8f4d020e370c7668f59087610fc2248f571ea60e2cb9b82431ebe11e414286b904fe49bc352876684ff041c6e1825f1eb60354c0d81751d6a016421481191a6d090e21d81051eb210fc7ab84491ea60e2c7078f292e6e162c22b80d501ba036c85d8f4d020e370c12f8ecd0cee19cc7a5827f04b6108c12187d30ed649bcc0d92550853036406a805902322dc2211c32f06625a247a8425f810e040c72c84291eaa041476680dd01b203546e185ff0846097c7a984d71eae4cbc2f584ef0af2456a12fc0d501ba036c85d8f4d1eb211d401e852b0b8e3b340798d5b06fe097c933851d0eee1df440a880d107e4b2c32583ab22ce127c3808631110e3a8a28ec0d501ba036c85d8f4d1eb203cc45482b313ce20e440a932f0a0f13bc965425f807a1da43b88775101620fc45480a30756127c24e825f12a9135e1c584170bfe016ca6c88ef09ae0f049978ee30a12141ca4e4423820639647ac843b087e11242118f568a1713bcb694429820a0374282841130064bf2082cf5901ba3d7408285f31eb60abc7aa84110636287c1f693f720810c6e208850b0a025482157c0d901b603747ac8f5d20f239642f98f5b06363d5c157843b0892108e7a9838b082e60721e9c25904b614747a542af86363d5c06c80db01ba3d6483c8e59020e370c0858f4d08ee0abc12d8f4b0cee3d7c14286b9119246d441e42af81b2036c06e8f5920f239640838dc3007a017c0858f4d0be63d6c23b8ecd01e622a43bb877d102a1dac41f9267093e1adc15790430b9e4b2c1e98f530c4a105c331431b9eb2042c7a680d901b6037483c8e59020e370c23b8ecd070610fc18d95290eee1dcc40a88072da61724211431b9eb210fc76680f3084a2094403876b106a499c159849e820b3d647ae84771d9a04147aa81031cb2041c0858dc31e9a00f41208f57087e3b1c88782ab279109060838dc302163d3418d8f5908ee3b340798241093a20dc3ba8f2b115109060858f4d011a01947ac84771d9a03cc06e80d901aa10ec22486770ce63d4c7a5838b277a09fc12090eb0faa1e049da81c91df2016c794812116e1090612d827f0716019412081f500324e2c25f8f11085207240e68f2902423be2788c815079e13bc27c92552d4e3be218dcf5f1f9a02340328f5908ee3b3407980dd01b20aa41429247106e20d43ba887700fe32bc08381cd1ea23ca46e18ec71df200f47ab81211e2210ec22481652cb23d4c18d975b206e4e2a082cf5d1f1a04147ab8fcd050a09fc7938f5e820b3d6423b8105106e208c7e682851ebe3d6406292d51ea504167668f5901e6127421f843d1cb23d4c0828f4d050a3f027c6cfc910db3d647ae84771d9a03cc06e808d1f1a3be403081cd10ee1e2441a886d093a10ec224843f1ea63d5c80585790ba613bc2798f93a4f23d6a7c6c08d1eb23d7423b80f301ba036c06a81073096370c7a6805f1d8e3d5c1c88f93195e01fc7948f8d1ea13f060628f5e9f1b04846e1803d1e9a3b347ac80f301aa3f0493787690ee21dd441f8f8d1e213f0609092592cb21c4428685151eb6423c0ba8eb49f273b347ac80f3106a12747c6d24708923d7c0628f529d8f370c01e805f1e9a02347ac84771d9a03cc06d843f221e127412c825b106a3d2c657807f1d8e3ca419e8f509d9b3d647668f5b080a041c6e14ecd9f1603747c6863d010e3b327c6cf8b01ba3e4c7c68f53244249e4312850d1df23f047e6c10b1e993f067e08fc9820639627e0cf591ebe1ae41428f5d08f203cc046980927693e367c68f589f273d647c594251ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7040f4429383a6059c01a8021289643641e1412383a6059c010812281430034b538eb500fe3d4c0ba84171eb500360e9807f1ea6004c00681650f82008475a80a10a1a3d6c0ba98131b85028672c81d3001a1f0475a804324b23ca40d3827f02ca00b4105802109de03e40098f5500ca02847ab978707e20214b1340a183a61f0475a804324b23ca40d38165021a00d4010803305463d440e390c91e960a4c8aa80a08547074c0b2802d1c4a425a14cc299091645d2006ce5900fe3d4c13f800d0546069475a804309de004c8088dc302ea3d6c2868f552c4e5e1c7ab809b071660a402d83268547074c00981e8801b13bc0e9827f00fe3d4c72c801320220aac15180970132026c7948f4b1eae00340d281e8801b370c01e80f9264200343bb8f5f102a03147aa96272da50aae1c6838f2c750a8e02c9829064d09fe03f8f531cb2004c8088dc3007a09fc0d282a31eb6606c20281751d6a5a9c8c682ab09de38841c48f572f0e3d52155c27f002601fc7a990111b860a8c7ad81751d6a606cb53918d0e2213bc02c8119080a069472c803d055610347aa97871eae026c19382c70dd612bcc1f97d9212a11648db42c78136423a155c14330190a8e009807f1ea640441518ef903a60aac1f896270712531c28683eb02d60abe845904085570aac13f807f1ea60abc7ab809b0716016cc1f924e855f09fc0d28e59002601fc7a990111b8600f47a680f9087e11cc99081250eee1adc35c88151ebe105c06286631eaa18948a042ab85463be413f81a51cb2004c03f8f532022370c01e96a702320164277850f0a1a140c81b8f552c4e49f4bc38f56854709fc0d2801300fe3d4c8088dc302de3ad42708e591b8600f420b91951eaa589c15184750d6e0ef421d81248547105c6e18e591eaa23bc331838b0c4a36ec7ab427f802601fc7a990111b8609fc20b82a284ff004c03f8f532022370c13f82a3a05e606a13fc01300fe3d4c8088dc3311e3ad40b7902f1df1049607c97cb014501fe009807f07e210048b88dc280ff3964224839d04be049403f982904fd01fe1058dc3089203e403f825924961df441f88c7093e17c435b925a80ff60a47a8820b1b86017c22480f9011a004ca6181a523b21dcc3be8807107e127c35b82c72d2e09f4149887700fe072c0e38f5d25aa3be47948f57024253fc92c427f9ea2025c04c809b2a463ca47a584670662247a092c25f1b8639647a682a3101a097c6e18f4d1cb20a8c40a805f089201141ce808d04fe026400f802d01363d2c7ab8467024a096c1c089350556443c1d48f550a8a10447ad42a388921ddc41288391152459c12d8f5f1e9619dcc248f5684ff3d346e1805f089201140468815024a3ad402b827f05563d54151918d2d4e1c4419f85150a1a40dcc1d8a188547017c77c981b08220abc1518f5f2266287c1ca82eb2fdd0abe0e6814f1eba141463b42ab9d6a0dfc23a83d10f7e4b2c1d58701098613bc30581472d4e42c40d78ef911123ca40e282a30c6109fe75a805f006a043408c811b1df2606c79481c505463d7c8998f5506fe11d41e887bf25960eac380860d0c6242c44444125825a05d40b78f5b1df209fc7aa8411298e1434a228035024a41041f5427f83a64b2c277909302d5097e02681228483511477c420b88f211dc7af8f0f1eb9048e009901c820f112471e4105a2de3962066c01322e1028604682570cee09647af80a105221d6a052d1d91eb1004e0098f5d020a037406c80db20f2042c72c8f4d04fe3ad409187a9014a096412d825f1e963ca40e4820b04ae069c08891a6814b048c3bb80d901b6037483c8e59020e370c01e80cd1eb203cc9259529014a3d4c7ab843b2779048e13f8eb501b2036c06e90791cb2041c6e180131eba041476688150ed649bc0b781751df23d6c0919445298e13bc7aa82af2da6090213fc2eb020903362bc80cd04fe3ca40818e59034e3ad402b81050af2033413f8f29020639640d38eb500263ec40d286ed0dd25a9213fc105019a069456e40cd9eb2004c7ae8477020a3b3407981031cb20234083810b1b863d3402f803d019a17cc1578f5b1eaa09fca638ef905565cf4794825f062a02847a895bd0ee50aae01e805f011a1ea43d5876b0ef2034c93382ab01410c560858f4d020e370c0828ecd1776097c0d788bb02de3ad213fc013055e3d547ae8f590be63d6c08281c9039a073c7948ef91ea20c5498140cd8216041c0818e5900263d7413f80cd10da3b1c7aa824184823d5a13fc0f31eb23b340098f5d08ee040c72c81071b86042c7a6833b04023d4c08285d309de09fc77c812328890cee01e886710ca21a43b587751076499c05082b3094509fe0098f5d01ba13bc27c84f31f263d52100c4492b56476208ec41921e1004e00981050dda1ba406e80d9020e370c08e88f1265e606a08ec27f1ea6035406e80db21763d3406c90791cb2041c6e181050dd21bbc7668f59067610ec21f8f570716383c79482011176069c75a811d211d080608280db01aa096412d8f4b0402016c8ac825686773b3408280db2246096412d8f4b04020b5c12b427f81ba036c06c90791cb2041c6e181050dd21bbc7668f59089209fc794833b2436448c0d3825930163ad219dc27f1e52036406d80dd20f239647ac8449011a041c6e1805f01aa42ec7a68013020a) (q (ReplayFast.packedGroup 6 0x3f4c794858f1eae456c03f843b0545144e24695fe8a1f04747a9840d010913ee27783d28003004c00092451df100067ac81ef1eb604747a9808509f600046e144fb83de3d6c27981491eb217cc2e3811d1ea60214006840f0a4e281a000c3f1001a00042068f54800303f40e6800109024eba26bd0ed1e99047600984fb09ae3d740f78f5b1eb2047477c84f3010a00345e2845f208a3d543b69781082a370a08ec01303a6224c08e44d7a14e135a281d26d1fa5135e00981d71eb204766e1811d03d5117e3c892ca88b3004c21d8449133639620f7cf59010a07bc18ac4171ea507be0f782c7a14e370a0f7c1ed023b00340d281bb03dd0216025800d002602147a9811d2d3e370c2b784ef1eb25e043b388110f2a4b2c7aa850d1df23f4c27d41efa436396208ecf5b009627ec08e80851ea6003400984ef1eb2144c6e197810ece20443ca92cb1eaa146477c81d71fa607bc13fc1af1e510476009850f1eba3d6c08e85f31eb104760068f5b010a3d4c20189e0810b0474025808513f63d6a08ec04b0ade02160258085023a0ef46e18f59001a0b1c7aa84ef27b2411407e83fb08ea0c5402c804b09ae051c40d81bb0ee249bc72c408589de0b1c7aa800d00263d6c0428dc307fa09fc21d8459208a3d6423a80fd09ae205440d88390ee2127493785f31cb23d740dd845e89af10ec1638f5500b2012c00680132da60f3c7ab800925ae01ec72c876909ae1dd479480a31fa6069426fd0191df109fe1638f5500960034b4c838b1eae09fc151408580b2004c0424459801a4f647ac43158096317a163c059009645aa149c05922d5012e0068f59058e3d6c149831500962782214c4ef09e60f9c2468f5c809711647aa84290712136c7ac851b1b860b1c7ad829300963be418a800d002617cc7ae848d03ae58fc1f3904909de137c7948fd3208a1db49378e59037607aa26fc059012e06bc08d8f1f1f0d10a628d8dc31eb20b1c7ad829308b23d540258ef9062a130c0068f5325c65e043b387950852137c277850288530034bc08771107e1db442a855513f213bc214451b8526144e009969e862b004c1ff84051ea6370c02c808480970a4c1638f5b1eb2004c18a83ff080a3d4c6e184db09c6012a18ac2c71eb63d6414984591eaa144c7ae85f30629144e92692e32099143eb4f8dc28a1300349ec90450a073f4c50b8f2889f73ca426bc1af28a111661638f5b1eb2004c22c85f31eba075c0f84459858e3d6c7ac83f905260c5600689e085270b1c7ad8f5909860fc414983151ea64b8c27d8f5507a6116426b8e5889f7003420a8dc32f021dc441f84df13f23d5cb88900b0c7a10ec7af8479118d135e163831525c63d4c14983f11eb63d64261800d09ae3d5420a8dc32f021db442a855509bf17cc7ae848d2049135e18a8f5307e20b1c7ad8f59098600341e492cb083e205c42a85550be63d740eb81bb2ec10c5614983f1058e3d6c7ac84c3076a0ec420d840d1b863d5415180a187a60034937876d10aa1d9c3ca827f0aaa3d5c2f98f5d2d4e383c0508ef885270fc41638f5b1eb2130c006801309de47cc1498f5509ae050409d911720220ec46e193d9208a21542aa85f31eba280c0eb81af1cb23ca413f8fd31eae3be404d83151ba22dc226bc2c705263d548f984ef07e23d6c7ac84c3001a004c4cd8e5908b23d4c20d8dc327b221542aa85f31eba117e0eb81ea88b34b2c0228449228d0a4e8f983f11eb2130c0068013082a10346e18f5325c6445c02097812016266c3b48f570886202c14943d389e213d47ae96ab1df10c5621c96f301da4e943e08526858f3d64261801309c23d4c1e982c708760c5422bd0e71b850c5618a800d00825e043b4880b0f7e10447aa4429a06a3d5a1e9cf5909c23d4c1e8c315067f00344f4431580260fcc2008f5500ea370a163c2c709c23d4c7ac800d002615744f684491cb2050c4cd42c789c23d4c7ac84c3001a13bc16383f108223d541bf833f072a370c02083152f010e5600990e6867f13847a9844905450b1e2708f531eb2130c0068013058e3d5403a90351b863d5c200804106775e0421e838106290b1e2708f5309be3d641f982c6862b4fb43b442c7801a004c4ec857513de112472c80512f3e02ea030c00d0bca0182151ca031cb10a4e1c083a884ff0ff403f40a19fa63ca203fd16124dd0186b068f5c801b3d64009806100fe07a4006916f03a63be40068dc3303605bc3028eb514063fdc857407f83da0186006801303763ad40308dc302de3be40e981f1001a06ec75a80611b8605d47ad81bf002618143a3807f22863d4a03fc00d03623ca40dd8eb500c2370c0ba8f5b0bfe3d7430285f100fe3d5c2bd8ad280ff00340df8747037606c422f89ae80c345bc006c07f1ea6003477c827f1b86606c0b78eb509c201841c4840b3019018603f8f53001a09fc6e1981b1df205bc75a84e100c2074479481d71eba39647aa962709f202847ab838b082e603213fc07f1ea6048e0099010814310fc6c44061801a01fc7a9801300c2606c038d0111b85018603f8f5304fe003477c80611cb203e4009901b1b8605bc75a98291ea207a4b30894b034a06f42ff86051e521d1c7ae811308ee01c48648f570ce23d2a006c27f00fe3d4c00981d3001a5a9cb2c8eb50246370c0ba80a11eb60a4c2b985750b76) (ReplayFast.packedGroup 6 0x4c22d927701360e2cc1f933a838f105c27780011d6a00340e381bb2ed614347ae8ef9039a5934822876d24de406c6e141c79eb20cfc7aa83f90486589a0ddc3f10026071c0dd827e838f0fc40098f5d052602240e3429387e20e2c24390350526402c2bc85891eb213bc0008eb5001a004c23b82a31df2354424d820b1cb206c493b42a387e2000428680852576013c1df429387e240d427784870026116c7ac8e5901f211dc1058ef901120212105c08d00023ad40068013021e073486d827d27d5071e6e181bb07e240d427780011d6a00fc0068f29038e10ec22d8f59010a396407c8ef9034e140c05141c78716402c7d891ea83770fc4bb581bb1eb501160008eb5034e04443b387690f4a1dd40c280011d6a069c00981c9038e3d747a88489227a425c02241ef88923d4c07c80011d6a3ca40d3811100860034009849320221e346e14183821e13e4a1f8d84823f48c4aa791ba807b465401e4059887610fc1df80551cb100261c4840d07ce12347ae80ed2bba3d646e18f5b080a31dc27980091df100f601e8f530be23d6400980592262370a02cc00d00b23d5c08ec41120690166bc0913b13f100f60008eb5007a3be40878f531eb23d6c006805900ff370cbc08769217a04d202ccf531eb23d6c1ff80011d6a132c006841513b500f60e990ff03a63d4c7ac85f1001a370cbc08771107e27e47ab97110013190431b88f08003000401e80091ea6016477c81191eb2116403f914b1b86082cc588e5880b33d641ca8dc3023e046c79480591eaa00247a9800d023a5e0423c87671ebe1e5432684ef1fa5047e0048f53007a0004009811f1eba18047ac8459214e370c10581ef1cb1047e08f8f2903063d6c0068013178a41143b6845700123d4c00697811eb107bea878ff71335047e0048183007a285c97197fe80b300247a981831eb600f400085f1001a0fd402c84c30b76139408f81ef1df213d4b94884f10221e5424096d31fa63d747b68f5683df000402c800900ff4f0cb534059807a016472c805109be004c0c18f5b00123d4c1fa83c909ea01fc63b90e7083d01fe0c18f5b09ea052402c8e59079200247a98001001a149c2ec85e100f23ca422f8f5880b33d640c18f5b00123d4c1fa803d000217c4009847508b203e408e849d1b8620e444988152daa3be2004cf5900123d540c18f5b007a003400983f900b220e43b581ef1eae01fc72c926f08ad01fe22d899a80b300247aa807f0526060c7ad83f908ea016400085f1072a370c07e849d08760f12149c03d300907be0c18f5b07f2205427d96d280ff3d540c18f5b07f211d401e80010be2004c03f838b0fd23d5c93b8e5901f210fc105849d1b8620e414988150a1501fe2618f5503063d6c1fc803d000217c4006801303de0a4c6e1807f10721dac429926f0ab2396438a899b076a02863fc866680ff03f40c18f5b07f211d400085f100fe127472c843b01410a4e7aa81831eb60fe41e9841b18ed07be26d84c31eaa060c7ad83f908ea00042f8800d09de15544278853102220e4b698f5727f6176424496f3277e10ec72c80f90939002600482931b8500267ac80091cb207bc02c820b087610fc7ab927d081a472a105c00d03063d6c202926f0ee220fc07a80010be2127423c84731ebe3d5c04d8f3d04163d32004c1831eb600f400680131336116c21d8f591eae11cc1498dc301fa101403f8839106e1dac411807b00121092149c0590026604a0f7c38903063d6c0068013021a046408d8ef91e5207140f78e59081a10a40ac879f107e01fc13fc0891b8501fe01e8f590026266c0c18f5b000217c407e840500fd07be1c4840d02323be408d8f29038a04340c18f5b001a10a40ac90450eda43c46e1926f037710147ac4183830606ec0f78f5309c20a4a0f7cf5907a206ee2088183802600048738dc30be200347aa81831eb2589c23a80fd023a3d4c27081bb0876332c24e862510721dac9378e5908c616f49698664837704747a980fd007a00042f8800d002649dcb4c8e59071649bc7ab8771087e235a0c1cf551eb2004c8738dc308ea0c5408ec03d000217c400684592f0244ec463403d807a06ec72c4113b046370a03fc43b08b6108c24e40459e963f447a6403da14e370c01e80451ea601640d28001001a06bc0f28f2900fe3be48c696a725de3d641558085009610ec21f92f91eae026cb9b89e32f3902167ac8dc3080a589c2868f5a80ff044c0e28dc301ea017c046800d1eb201fc3ca807502b211d423984ef1eaa3d5c206903480ff3d646e1803d01ea00343b987672642028c9378f5708760fc4202962707163d6c97c903480eb071400687950f4a21dc868818304fa0d7c178832f06ce3d42022c04501ea0b1a022c1a5000217c400980451eb601fc03a969f1eb23d541f88475040101fe0d2800d010a370a022c1a50026011477c807f001a021690d8f5880ff224c6e1404580fe13bc27a84f31eaa3d740d78f29022607142468045034a021405187730f4a0614052c579230102162248f5880ff069403f8779014901fe00690451fa609fa025d26f01ea4862000c04b023a3d4c02c80011eba075c03f811920324634b5381af037a1c4416a8ad7228a4e2c81e917e80ff3be47ac81ef1eb600047ae811d1ea602141f8800d0a1e3d5427a841b1b8614249ec8579208a))) (q (ReplayFast.packedGroup 6 0x6940128dc3237633a421c878b018615e48ee4047808a3964029804f1ea6011c0008eb500323ca408880451cb23d6c0068013017206948dd878b037e1a5c0d2858b09123ca404d80010026244c35481d70c02091c7a592011ea240b433e980f316a5904a138368809f01141218e58808f0004b2840198002013c7ae858f03ba00640d29651033d00667ac8f5b008a39640278f5d0912163c9df8f5307fe000475a84cb008e0774009809b01e200340388ef9021e46ec3c587930f9e204440796d51eaa402c21d83a9003202140d89460810b09f41978253048a3d2a038c04f1eba07742c784890136004c09081a3242a0b74b1c90de809f011472c81b1009e011472c84211eb2005c0248f5b0be6171c0008eb52382116c7a9974b09962a7c8b1903114ea2a9451a8ef9057202147a681091ea9013e0228e5908423d6400b80491eb617cc23b809b00023ad40068013034a470421d845b1ea6011c26583ff009e127441c88150f322034429923124660ea41d685591eaa3be41be819b090e49844a491d72c61013e7ac80451cb2069407f84d6802f370c07e8016808b000475a804500973ca40d3800a808b108402580451eba163c0388f5509123d6400581a52da240fc0278ef880e3108402580451eba075c0098dc31eb6026c00080711e52163c00581a51fde0674093812a80e30e4407a80011d6a069c674807103763d4a025c04b0112121c04e8f5b00023ad47ac800b034a069c79481d120623be40518f5d2762163cc3885ea814703e423b84f3041502260099822810b48cc823923080973d547ad80011d6a00347ac800b034a069c79490311df2013c7718f5d0be6012a027c0011d6a00342f8804b1eba163c30084dd0bfa00d48c996f2809711d40e68182808b370c07a80179eb63d5c04d80011d6a370c01f805f001a004c7ac84050be611dc03d97cd0ece1db44088795104221549198ef9008a005c7a984cb246215547aa84ef2e22189431e81d31ebe03c413e970a808b218c40884770be63d5c0008eb5001a121c2458f551ebe13c4a6e8629124615542ab86a10e3217441c284c9195e41ba00bcf5b1eb217cc6e1840508ee00340008eb5007e01ec3b8883f093a10ec3b3879524663be404d805f00264ef42bc92cf03a603c413e8caf1e52048400b8ccf2715005e6e18f5b1eb210140008eb5001a00fc03d876710c617cc23b840d1eaa13c42e8400b80163d340838dc3002e016c0008eb5009e0444794810f1df2003402288bb04b2096c7c44045810a5962005c10700023ad4027810f1df2005c022808904b2002c1f89627010a0e24a8f83e68017041c04482591b86005c02d80011d6a013c0888f29012e043c77c800b021a01147ac80f900860034009804b24de10ec21f876b1eae0e2c93e8e0f03fe3d747a5847705320b247af8f51039e33da044cdc300023ad4027810f1df2043400688bb010a5112027c0171eb2000475a8043001a013c7ad80890146041c6e1912b24dd044e1c58e172015041e091801681470fe40dd8f548113013c7ad80171eb203e40008eb5008600340098f57087e028c3bb878f0266041c6e1811307e20222089c017001a000475a80431eb23d6c7ab843f020e370c07c80a30efa20fc2398013093a14b4bc398231ea9041e202804a809f3d6407c80011d6a010c006804f1b86041c7ab916d2641041e0278dc3002e3d6407c80011d6a010c04e800d038e0a8c7aa912b15c5013e80d80179eb2000475a8043001a3d4c8ec8777102a1e3c00b83ff009d005e7ac8f5323b21ddc3c78815001a000475a8043002e013e7ad813100023ad408781111df23ca49e896590a0e3d5200bd1d90eee1e3c07c84cb2376005c08340459eb203e40008eb5008600340f78f5b008a3d4c1ff84cb23b2041c3bb8017057501160f78f5b0d6e3d6407c80011d6a010c00980450712044c7ab843f08e6028c092877d07e2101441f8dc30942013c3c285f32c7e3d72089c045071207bc7ad86b71eb2000475a8043001a06ec0898f5d0be611dc09297cd0876370c805804f081e385a089c04503760e24009811300e3026c0008eb500860034937804b0876402c70782aa808b07bc7ad86b71eb203e40008eb5008602740068f5507f211d4092843b087e3d5c04d838b00e2383cb9b8f290af2407c6e1804515c501c67ac8f5508ea3d6c35b800d00263d742f997cd00e107be35b8f5900023ad402181ef05260c547aa82c720363d4a163c475058d0c5607c80011d6a010c00684130a0a14347ae8ef904fe043c3cb8775217a476405181331ea610ec261804f23990a4e0f786b71eb203e40008eb5008602741498f55082640d47ab843f08e6028c3b9877d100e20fc250901b0be2104c81a8f571eb200347a984671e2e15e42f28f5d0b9227b2149c6b71eb2000475a804308ea0a4c7a982c788920fcc092429383de004c20c808883df1adc7ac80f900023ad4021800d1b86486c7a9829324de012c3b38771087610fc41f8f570136071c1518f5508ea128c2f881ef1eba0c64b9b82ab9e5215e402241ef81f211d4251800d09023be4a22812103dd0a8e205903485273d640068dc324363d4c35b80f907e2589c0dd8389284a3d5c3168f5d264210fc3bb877d0f3220fc25085f104fe577432b857484ff000475a800d09de1434bc78ef88487) (q (ReplayFast.packedGroup 6 0x9ac363933d226a603a024d6b31be5011e9e68000807f1a34832403da4b25c8cab58594802f474419440138df60a7a006c02d00664f72005cb0531be2ef2004c5452185001e06f81dd1be200e2000c03d000e00042068f52800300247ad800707e2000475a825f1b8600fc00b8f57001a132c19d8f588013001c208803c800f097c6e180071ea6601c19f400784be00f400384ef001200f41c4800709de0f9ca8a95dd0096002ca6382af1f69002e01e848d1eba097c6e18f5901fa3d7c23886250002017c00b8f570126003477c81cd0026002c7a686b9050a380c86b8f5105e25944879401384be370c07e8f5f002e3d5c0498f4b051621ac9da400b807a12347ae8ef9039a097c6e180fd1ebe03b4077805f002e3d5c04980011d6a003400587670ed61e543d2982f17023d44178910306ce109c794400b807a12347ae8ef9039a097c6e180fd0c4a000475a803f00be005c7ab8093001a004cb17800b1ea20a4470186b7092a547c94c82591e4a3962005c0ed01de48b4764826d132e532c712400780023ad412f8dc300be00f400b8f57001a004c0628f5f08fe3d6407e8047000e50942868f5d1df209fc08781cd0f2e1e6498b8cf70eea09f41428f4b1e9a0b0c12c826d2a523962003c00b1eb2097c6e1800d1eb610140038f5d0be62782003cf5904be370c7ad8405000e011c005803d0712005c7ab8001001a004c0eb851113b207acae78058800f011c005825f1b863d6407e80171eae00f40628f5f08fe0e240008eb5007e003421d80491eb6101403d8771107e12742f98f5d000e58fa024c25f1b863d6407e80171eae11fc0008eb500be00f4049800d002650942868f5d1df209fc08781cd0f324c5cc178cf704fa0a147a88f4b1e9a44f416180d12095011e0058f59007a0e2412f8dc307ce31dc24684051eb615bc00b922900c1002e01e80c50712011c00595dd00220f9a005c01700023ad4929936b0092396400581a5034e317c5078f28809300049b5803d00aa45aa023c5f104be370c7ac80fd002e3d5c01e80c51ebe11fc0008eb5007e0034024848d1eba011c35b97cd1eb601940279023309e09fa032cf59002e3d5c01e80c5008e10fc72c805505ed011e7ac803d000200340238c77009e1254506404f801a27b2024c03d071200041f38047a6d64652022c111034e31d201ecf8b008e06940058e591eb200f402280fd0091011600b8f57008a3d54b69881b0ee2011c0d2800b1cb200f40008eb5001a58bc024c0811b85011e009902f00790116277803d0002463ca22403d9eaa004c77c8045007a13e427a8f5d1eb646140d2916f0016396201ec0171eae3d5401e80472da60fc40668044808f005c7ab838308f65f4440940459b8600f4b1380011d6a00fc00b8f571eaa0e0c23d800d1eb203f403d8767100e109201ecef91eb210ec00b8f57002610fc21e8e591ea601548c1933b12b20694794804501fe00f2022c1c500023ad40878f55002e3d5c02287970f321e9c55a818504fa15ec7ae81d720f212447af828505163d341368f4a808b07140008eb5021e005c7ab8f5508f60194049800d2c9a361427a8f5d1eb6075c80d8dc32c4e00fc03d80750ecd00f613a8f4c803358842f24017802e3d640248045001a00647a980471b865e043b8883f0ece20443b580fd00be012401e8e59002e192c0278ef9288a59640e980211e52023c03881c91eba1224997407188ea00647a9809b002643a413e80f109163d7c67b86a1050a3d2c4f38f4d08764b9a027c475002e0124025800d00323d4c0238dc32f021d9c3ca876b01fa017c0098d851eba17fc18c86a91e5209f404781c521d1012e0008eb5021a043c120404980323d4c00680490ece5e040238dc2809313bc00c8f53002e20443ca92cb1eaa141413f8f5c808f041401ec0191ea6000475a803d09de011c0248f551eb2002c07c8449259611d41f981a5034e205479488390462193a024c047002644c400b4047807a13bc04e808d002e000475a800d0026370c07a800b034e3ca402384870722141428693eb1eba3be413e810f039a436c24291331ebd011e6e184ef00323d4c00b80011d6a00347aa938716f21d9c408879523e2033c4ce964d1e0900f60008eb50096005cb2c8ef902a63d740008eb5021e00647a9800d1eb200f4022c11d1ea900f61f984751b0a13e43cf881b23e1006600b80011d6a00341218e59038e0a8c7aa8f59001603e40d38f292036370cb138b790ece596477c848102a63d7200bc001008a396400b8049009e00647a9845b081e044a00cc03d034a005c00c8f29008e3d740008eb50222011472c8f5b001a46ec038878a807b013c0228e59002e01240238f5d1eb6000475a800d002602e422d974b1eb23d4c1ff85f3099601fc2aa84ef09e600f48108ef880ff000475a884f00e31e549198070809f011472c80170092011c7ae8f5b00023ad40098f5509e2013c05c843b08b63d647a992cb2f125b3a027c0471eba3d6c7aa80011d6a00647948111008a396400681a5023e090c7a94017808e3d7421080171eb1011e0228e590026011c02780b50bd101c60408ef8809f000475a80451cb2011c22d8f531eb200647948111249e000475a8f5b001a012403f40478912000475a80191e5204440228e591eb60034009804f1ea6011c05e80bb0202) (ReplayFast.packedGroup 6 0xb34489874f08fe0f04012838b0d8a0bda1e0c4af2eaa170c16694eb078111fe2e1959126d6244c34b8007065a0b3423f80b5282e4464b4381d11ee60dbc985937513625014c1892db31b5078690182cd03c1128668d8217179d0b36b9c82cd041e5ce4257979b03d9126e01b86970c32092c0cc4481aace5d5223dc09b14ad066633e94470d01001e34b8711095e0b54108963b3062186430b849b26d6120423d816105c2001c771849d0652066433f97752545066615291010332524224ed33f0c9219fa24dc4af2c76185c30c82d53062084409e95eb207a035406f80e12f464e9c176907f25791206257963b0c2e0b54c1882110d2e1c44240802d02c251bc4f1855d07d262f40769775267e4a8c1944481895e0b5410886970e22381404c80d526e244b4c07447f8bc61d3a23dce053022546223ac617027a57ac0de9811207a037c4b085ea88d3105c0b08711081a5ba2231d61b2579117e305835887c71c341f1445b8e0a341222cce4909ea3a3a22bc4bb2bed115625b84692de6149a224c6110c7a402c33d443f8c2211a433b865488536064333442786fa4db44c8442595562a72211c4231b263782211c94f1299106e2dd85bd2fb1106626581370ab2103e42b87928817182c0df43f99aba40221facaf1190a0accab24075851e01d21eac11b035e5ffa1e9c2d521263ae455843d18abe15ac61943bf8e620d249f443ad86a2466c81c4395895e404a1c8cae115950e3e1a493f4870b0b5c02d914500a90df69b68e1a86cf1c2417491450656389ca7d881f055e414c331435f87e2224461985631bbd0cfe32293cc8677063cc308d370d2a2cbcba3867c863b1bd48cc43198b76247459843158d1a4e8a189c2b903d50b2634383a326ed006621980192561012e195804a858f1d2c2b485bb0e5a0b0e0f08c32855f1b9c2578c330e5900f62b4874b0b7626848488afd0b620abc578939f146628bc8ff8a37007a30cc29e95da855f2bf42d882af147a0aee2b4874b0b764db40a192c116ce24541739745139a573c60d9541139e425485a86eb31c2062ca7c86c90d050abe2b4874b0e0e196c396939f186647fc51942abab221d0c84f42a38ad22d9a14fc21f12290a662a3914e85270cacb2142918b8612c4957819309065564aa4428b85aa0d04938965103fe4cfc0cc80572b4d0036010800c850b170ca0d427f814e350213ec0e131d909b62e18d22838f0d3c0e3425f8d2252da12dc4bd2d81093e2a7955e848b029c351424385e22972008c6b1002109064a085a684630264c71421b8dea190a105c54b26a1080625c984283df1bd448741eb8d12514a0e4c3510351071e3459294838b16a49a741bf8b5a52220dec6110cd106ee2a287c5074e56a2095c2d506420c8c0fe812b1725069e24b92d8833b0b5c3a496b90d5e328a0cbd841238d06163a5832b280259440c1c3131cb9054e344875f105e22049ce83a30c1231a2040c84310b60202061c3b523e6030c8578782826753c458e413193322652095c2d72a760c5c18e95ad1d41049e9d5965b08dd04969e6809c82473b543958eee82431cac6ea411f8e16047616a8d90822703e41004111813e16c4344849507464e4c22a86d9105904362b58109865a4b02083c3b50b82159c2ae856b028645cc85a821b022a2cac3dd8f6b28ad041609787a281eb594c97f40e9aa663792053c0a711ee10cc07440cd849e53ca053c05b014e23dc066874d0d3203d447b874d0b6e033421996b70d32120c6d880dd22fe0664ab684b701b61b143a4803707120ebc1c78665019e26a4a7040f58b6e10ccb5b84831b6203748bf81992ada4d948ac8039275a120c2db8db12bbe080c9d040a78b6e23dc3a693650d3210cc053860f2d6e0954b0f87c6814f1a642db8433314638ec45892110cfe36fc0cb86eb0f8e164c0538c6c819f1c343848664819b4a943a680f50b6e4d9406780cd020e02d4059810524ba00640cc95850d320b5ca3d934b1d821992083c0cd01ea16dc34c80ef020e1d349b280cf0166041405a925d2b0a0664a3d83111d8259f4332410781ea09bc0674105a4f61bbcbb28f2281eb03d4952874d03d903d6066842f0b1e026c961905d127103362db97fb019a16dc2c984bd2ff6033c05994ab28f5033e34c88d0819b16dca55842f28fd03166e496ca8187159c97485ee817b27341078fc2817716447f740b9acc603fc1bd40a38a964c8a04ec21700010226b2990c5220902161aa928d2fe101fe343868b17121a243438cb50d0e339403f80890e721c74456884310b602043438ea71a1902062548a4280ff1a1c03f808501121c74456884301022afc9918d0c81131a1cb9a40858d0e339203fc687010201fc67240818d0e288203fc7390a9601fc38e88ad1086133c36a808080ff1a1c03f40818a961c5c45688430d0e1ce4831839d09aa01fe0978abe80eb44bc31596c9103101c669b98ec80cb1d249a44061a7c60a5a02fc0af04f501662de92d280ab4814a6c404f9be608cc7bf404b8e163374027804b00aa0f52025c2d50422424c025966d041e1a9c3318e2903d9013e32d804e80ab5134108820f21260b5418981392cda38a4ad38cdb2caa1a9c1c989dd0ade3eba027c04b0422083c16a964316ea4dcc35e86172ca9012e84986572f3e590c0258931037a1af2025c69b0422)))) (q (q (ReplayFast.packedGroup 6 0x148410e4245848a63dc62a829b116e20141ba835525190a6e5138ff10e3a340400396cc848b5bbc6928a2719761a342978ceb05ee0df468095f1073a14fc45f421d814e0b5434a84330e661bac3728619048a127460e808281cf1c540cd8a5d020e039c14d839107824db417e821d2e3e472c1649405090216a42a688ce8903041c38a839101ce066c52e83c126da0bf410e829b0d1a0e745df8e4687230a6c34680b10336039c0838a5d09022cfc5928b4d0dfe0e8c38c88d911662df43af87b516fe332435f82b90721120614d80b10336039c083871526da12041d9932c89032d442a68719116a21d4aaf429b816229745b0819b01ce041c52e871507824db417e821d2e3e472c164829b28090b269c581ad849a1a5c0d6862f2e8e19fa14dc19b14ba039c9b682fd0b861c541e08107053615d4b0a429b83361c5408380e714ba0f049b682fd043a0b242a691cb2e3e1a5c93e8d370cf61a0434f823d090214ec616829b17e64bcc5d9429b81ce066c2e189130e2a0a6a240cc2517e24bcc5d542fd8dd612d425884b3093663a47dc80388593039c52e871507822efc38c88b3111632645d782c90c662bda164c19b01ce297438a85c3122632a414dc7b50e9d039e52e80e7195a29740738cdd020e56742d380b10d1a52a414c8b4d2e5a31ec3e882fc81cf039c46d810714ba319c07385431ece0e9438e86dd1ff9039e14d810714ba066c05880e718ba2ea416484d70ec62bca164c54d14ba2ea47f588b7100a22ac3f188b30ebe22b43f686ff16a632441648c930d0e126423f86bb21022fba164c7d1057a2fd45f740e781ce041c058972d05fa2d2c26a87d118dd039e346854d0746039c38e429b8b4e041c52e80b10e2a306414d82c918462cec5cd8c150d1a260c34b86ff0926236438b8c35115a22cc4158153089e34ec61b42c994ba236c616429b820e1c5460c85a714ba309c6188cdd0d1a453a083c2c90902041c52e8c2d053630ea10cd28304323f8a083c107059229740cd8715184a042461e88db185d1206240819a8593066c16484818e2a042223fc34906665abc646889e85371bf414d8531254d0b26083847f0b4e297405886f3265a1c64456884309022a445b082c90e6251f45da8c97193a4fe4253861a85932974164819a89af2d4c0c38bee8903066c34687df22120e9c26e447f94ba066c0588349265a1c64456847f062a120223fc34905922d8210cc17d084218ba083c107043211fc26b8bd111b62ef226bc68d033602c437f8719115a135c1a493a3090312045b744d783361bfc2d3868d0162135c88484dd96de061cb4144d78b4e63ba26ac68d299d12060c38bfe88ff5ce40cd4219820e1a340cd80b104320bdc88b972f073a23645a14219820e1204627410794ba30b40cd9739020e29740cd80b10b4e11fca978b61176a325c65d8543297a22b445588b5116e1f8c43a880505921fb4398834906ae5abcba78333063a02e410c837288ff2974058847f16c1134e16b8ff288ff196452e98eb08fe1c5432c874f0b4e1a5c0cd8a5d030e4f84b3b858d176911fe52e819b06920b265fb818785ae362a083ca5d195902c638a82c9020e297423f85c10d1e09640a1936d030e0b54456887d0c46187c058839d0c121a54a9595510316426426942c9820e297423f847d0d1e096416a8a3d299e2b043878a83138a633462296650c121d62083c68f04b25bac23f868f020e0e7407381878e3a14ac84295c0820f11fc0a181070b861a3c12c891521c201a429598c12a121c749a1817d115a0d3c42d8c49223e310a083c10708fe170c3478259195a34743da81871a3e050c58982b3059231f4b9c8cf9318242cc37e817d2a12342c38c978b0ef612b4456843d2a4d041e34794ce8163170c0a18295216642d4a3b862301620e7448a810728e513261969358821b050c08689ce87770a9401d43b3ae724d64870832d2b760ecc1dd90b52749128e25893450326070caa3915885230a44034447f8946096423f834f2c6627146218c3b189e43e42e385c91c8a3122251c25908fe271438a84a308fe0d3c4e584c90e9e0b543478d530c124e846248c3b23863b5c61644c988fe132438e88ad10fa0d3c9ef865918a9132638a8f150e3a11fc1a78c21115a169c34793991875128e52e847f069e313c616848191b630ea23fc5a7314d11ee2e286952fba11bc058847a88fb069412c83530d1e066cc6685ab0b4a169ca67967b08fa1c6437c90b3081111f62d585a70d1e22b445b887d100a187c304847f222a29e423e8c4a88ff169c51d8b0f08fb53b49c0447588ea1a3423e847f06a663c223fc475157a1a342d494e688fb11d452a868d0b62539a23acb89162e314c55f82b1222a56c4b16424f9d863c040b78dd481c7093c439949e81c3026404d80e101c647da235c5bb118a11ac04d855b07821fa43e182cd0cbd11ae1e0869d03b24dac2358095015a11f42ef85e101e246b437686e50c3211d223ed3c30ab60bdc9b582cd095e3ba47d3847e88d70f0434e85bb08d50f061e082cd000e12bc8c6848109c211f484e838b2f52197a240c2f7278607b223ec38929f5011623e804488ff149cc19852287834dac1c5c1ed05ef12bc0a182f70b86070405a82cd26d6421c003832d2886584424091a928760bba17bc1430b865644257975526d6) (q (ReplayFast.packedGroup 6 0x19dc0f187090e161c1c4bb971108b33f9420c810083c707140c681e32546114c9858eeb26ad114e0e280c5011e0234727892f124a0d5c48d832b1c99078e33b80c5011642a40f185c51da6074449c81c083c709cc0e2818d018a0234b25900b277a2e8c0f181a308fa257420c8d4d1c923a3c745845909ee25b4049893f093221bc2fa892f128e24944b38349088e256a0f1c273038a0634062808f011a395c72881e3083325744b685c912cd078e047808d210e078c95f94751c9e0c0ec428bde84e7075c0c681c5018a56948198e53214a4c2c90980330de217ac115c08d012603bc248848d0c2208ac4bb41c5818a0714047808d01220364076818b1c9644f493841c5818a023c0468091038a093472541c5838a09cc19e9661271d09ce836818f038a1a545ec9496838b06340e287490ea209ca115d2650456396a0c6ce1f031a031434e843326e906362dc979f018a25b40c6897f128e023c04684971ca9063692883030b1e022c046809301220314735824b0b72244c34b8191031a5e7c0d280032cc25c4c73a8e911b0e1064744805b037a00e49318ab9071218947468aa70c7e396a20cc0c1001e024c0468be31d261ca473f43038606586421b85b9018a1a5c0c8808b09aa092c9f943038d2e16e4062808b08a655b418186eb0c2e57f433c84d48607114cab685b90d2e06440c68419018a022c24e95fd086e558c26a824b0072015c21b808b018a16e434b84d50cee037406d89132f3e0234001941722325f6418197110e4a107c33143038e0e471437893b9060635fc7408e7d1c7e3a0c739816f0d72280226ac27b08a2505a24ec0c5031a1a5c2dc8093011a12f42c88e950cf62574adf8093011a390c27c84f31d1a44cc7494453831a07c2228c2ed307d10660459087083206340f884b1210e1144afe84190322036c2299755041e4e2a229c4b12bfa10dc34b85b92f3e050480181bd04960054383908e88a310640c6956d03e110667d881d7193d031605a80c50e921a6c3a896f504e7169c0478093011a259c4a389512502217c417827308a60e9c4b842738d1a25c2062c0b5018a07164bf808f012625b44b38947038a4a24843882928d22542062c0c512da25fc05a8273092e251a139c08f01223cd413993e10e4e3d0a112c5b92a9a04e411240c588321d043a480c508a206340c880a9015e06f433d868104963c344be449992ce124e87a9071011e024c0488583124a24bc3709604890306f40c0445188321d244b680b5011e024c0468947038a421c4bf896712a211449479280838b023c049808d12fe259c4ae8451251e447a062c4191dc602bc062859112fa1c7c81b40c592da10643a480b501260234a0e80c5124a25fc497894712e20d2422886f5038911f60d1900b0e1250ec2948ba301da3baa062c0a9015e022c0c5818f018a388cbc9928c883306e44894089ae360222080ce5f1d3e18ac7474089ac06106434a847d2c061a142df874b011a024404485690ac651342408c332ca20bbc37782d905b62c4453085ff2bfa40d43388c16811311f4b018685034a023c048939f09020ef40448101036212743388f371e66100c6db4089ac0611f4342939f09020ef42df81a5011a000c0f3944d09ba0224249849911e5106623e85bf0e96196c2b684d50832552426b81b10b7e5524049808d0122000c0f3901109be39ac6c3933f011205d472d8e750466234a26bc56d0e96135a26fc093011a3a4c26bd73b0c0d106632d84d5057615b41f8847d2a9a580c2df85f1034a023404884d70382000c92c841909be19c473744df811a024426f86711ccd137e26589508833024c0468e891d26390c0b8841889bb0304007808d012235ec7378be31ccd135e2b681a50182003c0478091020206c424e86711d5e3cdc7998be31b6d1276060800f011e024c24e44d58d2a580a24ecf491b7a3acc5f18f4689330234462813113760f5c03b83a51b05124e049808d012239d43388e6089030234048802b124e23ec578893712660d3c15897b5089511f6b0186952c06280c0d7808f011a024472586711ca50e460e395b11bb5071641881c4870b0874332838506d65bdc0f64385a1265bdc10e8d2f09c60ec41da88c5070a25e4558438588ea32ea016c02d006a2ac485a429ba87a3fb4190421dac861d24848870b19b20b54849805705921bac7de91c7043a5f842e2979e843b1c2c3a4909105921824849812d19b214ac10e829a85930b5423191e31e3108763a490910cba021c66c811f1f7a14348b440cd85aa0874697832b2a9a1c2c0968057019a1d2432e8293025642441c2808719b2227429583252c361434bf086092b1e45a414dc65d18fe31bca588c62819b0874697954d00ae1c2c19591f905aa0334107953b064a0c840ef811900724c241cc92351cba1d0414d874b24be0a4c25c95e307220d1cc6481b504f627241644391abc6497c13793c1203e0b268b484430bd651d4631429b843a34bc06682450e160b54107954d065654ecb154245800e0a4a066c21d1a5e553402b82130406033484a8e5d0e82005210ecc55043a0a6c45b8805115a1f6412282d516322e2ca9c8355068208f45c5805d112a34b214dc7190e3a57c429590852d9908766928245149e31543798b1915822e2c158847d0d1e1ef4c668ff90b4a16bc65d8d1119d6) (ReplayFast.packedGroup 6 0x3e047800f011222b449787190da602344b8888f11e5023e484800f011222b404787190dfa1c744ae80070191023e0078089115a0302045c54b138d02260658093011e02243ec87b1125e0234048808b020224bc47f928711c5022e0078715011643bc1d980c68197024c04487d9125e023404885bb118a032c0e38908819724bc0468091120a565458e4093811e022410780cb2ca20b5c946887d012625c4007808b0422083c7f486f10c2225dc37d860901c5024e185809281970b5c04581432ade57aa047c089019624943f6800f12e21a5c43e892f0116023c0488349066e1b7c16786d70422038c373862108c20e744a3811505da32da071c211001e022c107862108c23fa444b839d128e04f408a40cb8fb224bc0468091019623e4aca88ec81971f64497808d01220d24065890881275d04007408992a20224071885b011e024c940894712ce1a5c0078715011610cc1078211254a3c8cb8492b103ba04ac3a785e32ada23042f687c70456422433f412b8c024ac2080c34f0197032c13040e392e21f64497808d12124e34479408992e220ac0448950819325442a588de818f003c047896712da4a0c4ae40c18fc2246a044c093011a1a34964400f925e003c0448908801f23cc0078351011e023404882b10182099439c81ab0f6e200c88a40c18fb6200488a400f801e23aa044c089001e023c049808d12ce23ac497835101822544254885881832614060896d0e96003c475892f06a202244b3808f012602342dd81e112ba12b442c40c1801e23ac0608351125d03062d58089130a023c049808d12ce24bc94387af10b241c424c84a5095212b42c082d712a225742e38709000e157cc4c852281132614007808b011223ac492892f06a2031c4b6928701821edc48d88030e160cac1ba835505165022063c9850e9616cc48940c191e624bc178800f11d60d440448925130a4a1c3db880327ea06744bf4089801e23ac4c28089018216d44b6874b12250306044898512da25448ff895d01821fbc422938311bd03064c2874b125e003c04784d112363aac19581832a9902264978349130a023c04680910b564a1cb7287b30f5e1edc42290f510060cdc370808912a2246c3b788f30e924fd44bf4089930a003c045891b06560f4c122400f930a02240074079a7822e8a007c0c90182023404882d7001e1c2caa6832b027e04ac1b280c7068e01e473140c78e160cacaa6813f02560cf4063400f81820b5c08082ef0e460304071818f03160b5cc4c80c9001e022c049808d02be06c4b30968727825c4c188825500ba4c2423d8ba31c8639d46c3816f0261057e08080e3011a06c4001410181820b5cb3f40e3ab020302064c0c101160894062c2d72d010306064832b019203040478093011a39fc0628f408193249400780c1125e0da40478093011a02441a4890912360d5c19a8f451d0a1fc40dc87db038e25fc3a492de818f023c046832b21123932060c00f018202340489633125e242406387fd0fb2071c02e897e818f444c47940c181823b8c0478091125e2494063836912360d5c79840c7811e02441958f2e818b06d4aa640c1818a0304007808d012224240d880e31cca032406340e3925e0234048911b1cc2032e15888f281930cac73140c7925e24941ab891a818b03040d8800f0cee19c433c80c5018e023474f8e9912fe1ae41628e7a818f400404687490cae46c4063897704ae197408080370419031633c800f018a1d248d88257006e03d490440c581c6032c338800f01820b14007896d018a02340af85f3019239e20afc08d1cee25fc49782b51211038e0d880c0819703044b68671036219dc0468e9b0be63a74062c1b31fc1030606086770189032635c897e818f1d2436791b1224d031606086790ce2003c06380c5173a25fa063c74912fe0316484892f011a02441c840c1811e024479c80c11e6a0314048808f1e76003c06382c51e6a3cb435c8905119a24aa063c6932dea563ca5a98b48183023c0488f3901823cd4062c96d0be61c9479b40c1a44e19acb05400f81c603140f18e53011a024c0488e6b038a003c74291d11c21003e04981e3011a03140608e9706da06340e28e530346390c1398e951a8a351c00780cb018e032420c84ef125e24944a3950909320d5c1a4815f29421e72060c0e3031a071406281e31ca6068c1398093011a465c74281b70e12030429484bb2d0903062778093011a394c0d18e43012239ac0608c6b03665e7a060c0c10196024c04686250ca20a3472d41b7818a023404981e3038a394c071818d0346390c1398e9512ba13e42798e8d1d2618f4729808d012602447358c6b21065e7c20981b72c1a62cc6c3436d818a024c04681e32b1e07144bf82731d2a351c0c68419210e24bc492896712e2169c1a484931d0d038e0c681c5018a078c139869701a2023404980911cd6394c07690a502524c2c0d18e431d2a038c24786751d1a1bc427c870912b9038e72981a30126023474a926b0cf610644b88977204e15944b689471276038c46f41e384e607140c680c5011a078c07780ed0916121c1b6849d08a64c2c775842d0cf21bc423e870b0e0e11644bb41e383c6127604680c5012209cc73892271a7a07140c6841912da24bc492896708fa0d242cf84932b1e25c4743897e83c709cc0c680c5011a))) (q (ReplayFast.packedGroup 6 0x71c0e290a305aa077618d83e6838f07140ea81b3038a0c2491e82d5038e07740f0d3390a4507760d9832b0cce071c34981b3065619940e284b71de6077482881ed03e2426422441ddb0521b3a0e3c3e723be03740f8905112ea07a20e2d23d05aa07141f383eb01da191431b9434838b06cc195983d03730fa40dbc2d52082191428a977a836748f416a81b70366199491e82d50e92195c84883eb0a1a14047fa41b78cc648f416a81b3a08218dc322920b183e53240ef851502cd06c6349842d212e1b3a0d1d65105ae015c1ea9095068d063625c83d928e9060e62996a118750486712924082230da4aef806081af1d2c2b482af25e1027606d80dd20c101be9018aa080b3016468a811118f2312432d80591a2a01bc0888c790cba02745bd8d0d048a060c66a406f96162f2c06b8d1100de085c173804681af016468a81110cb631e2037d3cd16162f2c6888c4900b234540888c7900de301c1ab83492e9e1f9c3ff87fb0cba344a037c06f16f62c2c5e58d11042e011c5098c4900b234540888c7912d26264686818319aa0f441668cf302a23bf429c8d0b06322734213942c80df016468a811118f2197404e405980b201bc5bd80b11a1901be0379329022231e416680d680df01640888c7912d23434058810716f61c6416a88ad10fa048468986871d463ffc68886090e1e1bc4107806f02f308447f4412180b234340588b7b022231e44b480d7042204840888c79194a196434694cf1a2104861078697196e17041da939a81af3434037ccd50306312202ccb0b0242344c62482b9255a1c6445987cb047601bc3af8715022231e44b48d0d0d0e0164bc58fff01ae33541ce86090d3e159c2dd92f116620f7c25981ff0075048668692ad0e2a044463c8c4900b21c6466a88ad304221f4652868d022231e497b818c82232c2c0888d1503461c7445b88051892048488a8b7a824304441f88c4902422f2c16a8b0b1a2a068c38e88b50f4222cc3e58a1300ee06c455b96e102f20d540a48237042a5dec33241b1822234540908bcb1a1a0fc4624805919aa001c994821112d2050c1be85c3073a083cbc594d71a2623142ba41219a1a044468a81a30e3a22b443e82f10dfe090c0cd8ca50d1a352466a832d2efd04461f88d0d1892060c66a812118660f44843811103d904865858a1300ee343462481b11a26060c66a82b903460fc4a268def024215a492d41b18cae2c2c8ab81b107e2198a0d8cd0d161634440d183f103622f2c10b8c49008e51340c1818919aa1c2439584af2db6372a0d8c74903622dec68683f1048a0cac08f9091010e431c66a41b19a1a2c2c68893df110a1f3411d82b1189104860908de0834714ac1f88a132bde154c2a7853d19aa34546858cf302234dec069d3c326d61d2c1b340598222034c02c4183822201640c180d39a2a034c652868d074e0a64a678c79031b196468841839616016426181a318f20e940c68183156e31e450980770e565134b1b8de68347197402c418d80b22c2c1d28183031a211c44086210c16195c688418d8a560e94b7d8a1283071d2432b90911a222f2c30582170c4222143e69157046d034e21d811100b21adc4b18183156e2c2c06987f91a15034e00783510a861c749d488b5116e21d4402909b0172598c1bd8477039e0ab489f80d320be18ea0c1c00f00b21a640c180b116f6342c05a8a5d0a861c7471986d52f8633cc25288b510ea171421d81110d6e130c4b196e32c76284c60386170bf243941a48089275244a407f8477039e0fc4b7841838b8a231402c411180b2130c2d3859d118901662618d1300b2345458581110e7a169c956871902bf22dc0a6c80527e904466898b0b0572016468a8687029a32940888ab706a2636481c414d9a262c2c15c80591a2a1a1c46d83a708121f7c46c8d7706920d3c688869f180e5b2c5bd41119a262c2c15c80591a2a1a1c509854b0e3a453c45b839d100a50446e78b7a80b3044468986871616053439b86d90d2a01640af8ab7013a4fd45bd87fd10fa39b20afc1a503d9053608884c312d21a540a68ab70b8a580c2d3815f06920d3c6038b7b049a02d4c3084d482bf344c585815385720c74a88414d9a262c2c15c868706a25d243fe903882233294a6d814d156e0d440888c7902a6086cae94153956e1b6436d9901037d04460a68ab706a232941d394db1a261a1c26186f507e2125408883bd16f61a5c0a98d6d089505360a6809d16f505366898b0b057232941d386872af2125cb8d8d0a813b312412c82c51a260274345834f16160ac4509837b0ffa05340f6834f16160ac404e8d0b06f6200c43a87fd10fa1a2c0af8cd50b4e1bdc2a2888d229a359465287291dad057e0a183d10b8613b41ce86231a1905366af8d5d111a07b49ac85a6813b2c2c158809d16160ac41958bcb029a344477a8d0c829b284c3458b0b0cb631e403b8d0d04761f2443e944d0c460e741af409d94261d2c585937b013a3444383865b0e5a31e403b944d02410276312964319e6284c5858bcb02a20274780816b01d66132095c30529a104066af83f881c7085c4de40cb84e24252064cd17161a085c5e640c78b8a008c01080531afa016c0a6818b12de07c2060c7fd1bb5024e37b91e681230d3c22f408f8b4235e2046c3a72d3a22641894089816a1a742e294d908dd) (q (ReplayFast.packedGroup 6 0x3404591f30059022e006808926d64f0c0ec84af0e3a14ac0458059005a5ff41d88161036e051c2d285a302862a6a0dbc34b06a626a40a18a6e828f0034044800731424f0c1ce81d9095e1c6436886d32a4a25ccc79408ba4a62bd4a7e4089801a001c0cb800d000e1c742a889b301622882006c1c7005a051c0e2805901121c740ee854b0b42003425c8a2913ae5cd4a53808b069206e2006c71d03ba152c470871d07c206dc295800d28fd07764a983e1036e1c7429582d5001a084478d820f1dd906e634387190da2571a0dbc71d0e2a06dc38c86d30e3a06e40e381c500b2168461d8b6f2e6a1d6458241c58e3a2bd4af441b98372071438e81b9069e5efa0e3c7190df65b3438e407586c21fdc03a41c58e321b44369871d06b25cd20dcd5ed0e3906de4d380b12b9a065a044c7190df61bf40448d0103671964016408981121c6438e86930366258437d96cc83671a4c044871d0cb233fc8fa95e9095e076471098f28363196406640898e3a57040a380070e3a1c6437d81970a9a022432c8b8b016234920cbcd19030b02c45c1414792421c72099c901016225aa045c08b17fd003e0078e028233003c86b4113801e44fa07ac00f0f1101e600790e880eb003c3c34055826644e45a482b915a1012e23c811280633aac02c402d80960cac33280550e22012c195802d0cce46bc16a95af0c2260c43e882bd19fe1aaca38963b04aa00e4018805300f215dc07a80750caa06dcad98743036101d616a80553062012c195802d0cce18443e88cff2c7601e42bb93a12b5e0c34322807481eb1c4422a830d087d01e682887f901ea5d6a03ac52708aa1fe490f405580960cac01686670d260b5402a870f0c221f4415e8fdf19fe01d4378830724e204a42c884c112c22bac0f6405580960cac332402d80960cac3328055009600b4195870f0cce01d63088d7080ab00b4025832b05aa1c44332866708521844355809903fe1a9c32a821120ce06da016c04b065600b48008428805b012c8bb830f06560b5434b86650cce10a43228639278a49ac7208efb005a62fc03a95d700aa01e203ac1ed20a21b3a025c04b00ae424a025c04b0cca009403a81fd127a046416a870f0c721bc498f8fe92c8a01d48b9807522ee390208cc025127a01d416a811903fa424c09f804b0d4e18e433241198e2201d402590930232001c33282110c725a9208cd0932b1201d616a81190e220c8419280750096424c18084288233424c02582d524d2199203ac04b05aa0bbc02b8665041e1c3ca64832102325e8c0ef80391e3656bc478404b804a0b54385807505de04b402b8c81041e0614192832102325e8c01c93090732065c9bd80070d4e56bc02581470c12198c92f80650a5652c4633419785aa1c2c17795a1030b01d410782d505de1c2c0cb91af2a76195c31c86f102f206cc0c2960304e20f541a341b38e1606cc3968075032e46bc10782d52a7618e4378817905de015c353856e836701d40cb91af041e0b54385953b0c721bc40bc802505de015c3538c77263e4144392804b302a14b463e419780ea45dc0cb87410e924d545a08662832f0b54385819701be03ac06c80ed266218e428b86f0832f1c2c16a819722220c8a0cbc70b0e5a01d416a82ef062e24b423186390cc61a6c7f640758e1601d416287490cae1cb416286cb218a0b5499e829b064a06ccb284075804a4d8438582f100ea0cbcb2890b52cf6015c8479095042645cc37581f50002065c33183f50c4a3dc495982870efd06ce02b811d1259065e38582d50e92195c39682c92b3501d60128af1036601d41588c2080eb065c38582d500ea0c9415090be80eb0094b3d90b5032e474485193610e160b5418b81df243a000495182a51ee23dfc0fb81b900ea46ac71540759efe0bc47bc950500ea4c241bf8f768373198c1f4821d0c563de20d9c02516a1065e38582d52c460c8208fc6870dea0ae41d64089990202c45a8405586fa0222012c02500aa461c08f805506561d14462866680ab065c012c055004a51341c34197823e0cac02a85750aee43840f6411f80aa0094a269168823b1c4416a9173032d015608f8025005b00b4195866705da016c38782d5228a36441038055023a17043fc86c52a0a084c0d994d6805b016c38782d5228a364431a802d2a0a047401c41b3800e15d208fc11f0cc5015602d8054823f19941958749023e427cb21411d80b600bc98a82130b8260e2012c11d038a00941c4923d05aa071c0d997a3261106ce012838905aa48f40d981c5023a078c0ee81b883c7071c1c4923d05aa016cbf341c7871206cc91e82d5038e0a2407790a330b60ca20eec0ef21460f94bde41c78042317c0038212823b00941c4923d05aa0474b1281c70a2a58ea08ec025023a18dcaee411d804a0e2491e811d0dd6001cada41c5804a080c0e241c7851203b40b341c580460e2416a81c507d20f9cc1883c2838b00bc06e80ed090e467434a91ca8367071430c81b304aa51220e2d1af071248f4018802128320714c4695372b920a2400891cc838b506401083890c225dd4c5e41b380460e241f483e705be12bc1e14031a35e0b54984402583660e4c012803500620b5491a97d30e1619920d9c1c705aa06cc06e81dc836706cc0e297a30656078cb1c84870cce60f467f83ea83d3314c6ee8b8883c7) (ReplayFast.packedGroup 6 0x749159275028607b200ec01724ea050c2b590f70b8247cc2f295d10e96615200bccc723e6030c00b801d020e045405b401d8186045400e8cc700b20ed42e091f3157628acc2b8d211a0a14e468282050d0a1a7471781550dea34aa102d5552669030e34a85c1076a5a542b387e9022a005c83580c2822b005c6d2801723e6007466385e5022a0da41024115822a615a102c32d13623e7a08ac10713e9007608a8143076a1a542e09695002e13ac93f86eb096a081400e845d20ba5d1c3fa42058d2a2ee208ac69502290556397888d10e2348484d8ac4822b170466383b52d2a0554a4a811527dd055616b8cc71436045684496ec816f02144d540919a32426c55f4017802e1a74b76916f076a47cc2e080912f82159ca0881ec8123005c34e96ed016617041da9695292a0244a4384e4812304f416a84d92fa5005e1da90630d2a5bb48b78017016e0ed42e0869508ca10c48f9927521421bac58a8091262102de00b83b50b821a5423296ed016e04540288155027a603a0aac4310b820ed434a9695022a0144c7985c1136e198205bc017076a170434a846508625bb48b791f30dd64c441b080170dd64c442e082f3232626dc3a74017876a170434a969506ce13ac25a8017177207fc0aa40178b820ed4275869508ca5a54b76843106be47cc00b80530039005e373802304aa081405b80d906ae005a1b3c3b50b821a542329695086207fcaf5436181222c521afc6ef23ae014408a4357925a059c25a84ea86a71bac5f4434bb1ce1c6219bc5b700b10cd602a8372864b0ac415c8b5c838b1c5418280e7038a199a18dd30f00550c5e3438bc8861f1bfc5d0430da9d6471a182c30518a60c341878307028651642958bd52a7a302a187c187060d0c36183871509920c12183c08517a90c1638a802b2d6a5fa445987cb065a2f546298a21010a2c5ca2680772cae37bc5c4857705ef3ac433341f585ee15d20cac5dd032a07d2180d16900550b8e1ce83a306d600aa0c4c02d03110b2616e963906825b9c1a142c39a86188a157c70f31e6580409481c08547125401542a1874a00aa14dc59d21a62a3a14cc20f0d4d034e016818907a2034a061c0c305e50a3623b81128007152c09796fb089a000a145d8ab15250a1e23a8a7284e7083c0bc86f084e34a3412695df02225762132c61900660954171905d02ae528a130c19b18a50216178819b18a60984178819b1fae1bfc042910a84c30bc40cd8b890fc222dc4029115162d095ec3d8c8e837311cc21e83812fad069ebd695d727dd067632d802c815f0ffc0154091891e474a046c5b90d3a02d421783af08d900ee515802b005a513403b963d06d23792015c0af151630840dc80910cae3214640808d0e9600ec57887470b3a00ac08f40af811a00ecb0181b8811b00b461080910372195c0578c810dea07b45788ba718fa02440dc8707190a0ae4343819d2ee22fb416b8c47042231cc8f4808d2822319a057c1ed0372169c0578c472a6106765788c81190a0ae437a81ed037200ac5a882c5069e069c62385a71af102be0dc9087188e050ca2689e918663ed45a74091990600b4048862503722e9c5788217015e06741b48256833b06743314257805a4f3402389e9289a0bb48ea8dc51d6e05d47b040af805a0d549468bde812302bc6408c21005602445a840af8c4a00b45788ba7042e00b42ce803b0372011c619874725a61ca42d38c7d210a5b6201dc1b90e8a00ec642958504ae02bc633425784ae320c130803b190a06e40e38c81005609c40488b9684c300ec642869b16a102be57882610076321434d8745037256143a085ad0b620994057821704e200041618b4a84e32bc464093b3184102be12b80af037231bc6238a8884cb00ec64281b9038e02bc5d28c4714b509860dc803b190a02bc0e384d284af06e401d8657190900ee05791db04c2095c01d42618372476c057802d05ae30cc3959899029600ea12bd1af05ae59443098e2900ae032c6b7403b83721c1c05782d70de200b47f98af10d6e1d1434b8695058a0fd401d8c330e5656bc4f4989908aa095c93882610cda4a2a130c4b7235e0b5c341949b04a609541f28eed27d603647f7944d027e108a12bc02d216d00ee01682d71fe65944bcc960106224a2cb3d805701de1acc669934b007502be578825703721d14bcf8c85015e0ae461040af84ae00b45ef81b90e8a5e7c6428c810dea1a743428c2118ce2fb41a4976f015e168c2d696dd00b20a8c63942578d260fd416281a7837200b45ef83691eea3c0c395944d1d8a27a4c488f80815f00ac63381a718f902a605480af2d5a0b74b1c92b721fa063c69b41b9990e5cb46438693005a06e2122c28301fe044a11dd2cd0bc506e664081b901cd08de49480588457026404d9210844b16fc489421d8c56000210dc72f0b4a2232106d4650bed01be0378ca083ef4f048ba41f5aff6620a0f1c00d30890776397920c838f197401641c58d2600b40dcd5d7033506de0c990590b7235f20a3c7b9152e1f5cb4d408b86aa08543dd4089801a22b4379888d0e5e0162006c71d001a331400687190df61bf4680861112be1be436982d5160e1bc467d94af290e1d645bb400d8e321bec0068089011625e40ec936b095e1be416a813d1c09022e006808926d6076400384af0116242c09e8cda8117))))) (q (q (q (ReplayFast.packedGroup 6 0x4bdc0458c3b03f22a5408a865904062a5a045c19b001a22b443e861f0da6182431192f70f7a0b7405586f3074a0e9c446802b152a5b7c6ab870f0cb20474378808b028d082e0cd87bd001a22b40558b6319a2082c86a89a5148a3f645aa420b96d251f2025c7f90096066c00688ad1086090c0cd800d116e201405589b314aa082c61d89bb2071082e00688ad1086082c9c1868716e5090e4d08a2d158e4e0c564404b8ff217c4055868f319a066c00688ad10fa012c55992c72805012e39a80ab0d1e066c00688ad04065d24025854b131d080e00688b7100a22b43ec8c3b0ea60d54945823d1129012e39a80ab022a0fc40cd868f001a22cc3af88ad0fb221f4ba48055161228f48de97972806012c9c641dd83ba24445ac41b78af21684044416d82fa063c19e8c712501047605584c303360034456887d2682188c2ce85a72d3623140b640abac662714101800d115a21f416a82430e76047485a967b299e187c06686090e1e1bc412e84c1015606da12ec203001a22b443e873b022a533c06683e10c460e74459875f04861c5432c825d009a0a1c058874f1dae2e3c167805503d62d82167ccdd062a2d62143c561083d097608a82030e76533c066865907c259ec85a91af001a22dc40288b30ebe45ccbaf845d0d3e0d5402a9797163a3164a9c8b8e823b0bb409f820305aa0454121873b042607f484a94cf20ba03340da9269023a196416280551efa3dc4739825d2bd9080e38a819b065a0a1c16b80c52ca25e64b3d80570426080cba18b2f01de0eea143ca5d04862c8459689bf013a14bc4d042438e7a1cec08a80170486039c058800d115a21f442d82872e72050c14a85c321665e8402c98c102fa585c2bf4243859e045439d856704ea090c38c92e3115a0e74b4e42cf822a1bf44e29739295e0d3c5bb4275822a159c9b3831884871cec0118719115a21f414f909527de28fa0b6c4c3170a060c19282cf0eba131cc6c409d85e21bfc12181c501ce066c2df88c50e3222b445b887d100a02740868b850c4605b413a83a7165a060c167c32506e509d64df89bb06e630ea0b6c2f12f760e9cb93409d8dfe0bc40cd80e70b7e231438c88ad10fa07141218b7507260274bdd83b52e4d027638a86ff04860bc4073819b0b7e231438c88ad10fa22ac3f18b75059e0da417d98eb0c4609d41768661013a05b407442cf8dbe0b4459b861e813b02748cf416d8d2e44dc542809d02d909d61ce87150dfe0bc40e280e7033616fc462871911561f8c34b8b75041e08441b4832d307e0bbc01a8617059e0e6c17d947704ea45bc07443c38c1218445f2861e876b1a34a2d439997fe14bc4e343938ace09221c8c2f1018a0e44178839307325c921d0cb610b5a2dba1ccc6ff30ba504c3f7439397fe16b45fb8a5d18150e4637f8719116e20141788a5d018a1cf41c885ad15fa32345fb4391960a32345ff43878a8617da1c0c3a100550dfe17881251a5d0de600b866686db0d3c1318b870ff252b21b3d20f20ed0d8609793830a665302161c15700b109fe0c7824d0902060433f805f0c225c32124c1432b9e521c4e741b98dea43020d4cd2b016a171462d81b90ff234c49e786870352304c108966705ae0b0c442880506f20d541a08249292d06a669581b90ff2316c1a481a8837306e40facea700b106e634e955103ea316c0dc83492dde304a0fac0b52476005c0a181f51f4906e635b8d210b3e28ac2e28c5b163e10ec4c08cf1047e02043fe887106f60dd405c90e52cc60ab41aa85cd0b961b0c089963d004b0fc401241a998b62c7c6988687058605360a6888481f32b1407c92a504fe06a43a7823b1a0a304c62d8a2b21c62f740168017018715c406141a984fe304c855843318b60d4434e92532f5a341469893cf0d0e1d945ee802d002e28ac3668cf081f3316c5628b1f00b230e42d280f90b7a231408f8d3081f32b1402c8c5b1a4203e4609817f0fd62f74016801719e241d451540f9958a01642d28c39163e0d440a98d310d3a0b5c126928d31764adc3e8837706aa05f46978861109621e41ba911f0c1618843fe8d05073a1ec475681a9250a33c42659663250255fc07c81b886bf136cc06435785ae59441ea954285e716942d08a8c84f30e1c20f802a840b0ef402d8c5f0b7a1a7465c415586ca02ea08ac02d0389030e06180b7020f17c40f640c383da2bfc7d381d7230241e434a9478816f005c05b80c3020e271c6049163022a00344e188ad116e210c4029191040a05545358a5f27ea28c2102cc3b15b24fd45fd4155a70604bc2d78c010bf6523a08ac34d21562ff46018a6d07ee303a083c0c3002e1cc40aa834d145634848b181071876045462b4107869a041c9e7837a820f28ac3fe8843020e34120aac0b7001a22b445b880502aa26244d08a1d0e62005c8b182051876262c13c89d2840b4fd45144155816e003445b8805115a005c0aa9163040a299c179939506f50bce61d8c3f14ee1a1c1054205a2c600344568843040a30ec9c18a82840b14fc37e8349040a3f6458297b719dd081651e97b71585055600688ad1086337467c93831579045662083f71501041e67893831589030e05b819d052502de0cd80b7018648ac0f640c386d228ac19689b11f3a3b447da9880816f0da4b8381ed245628ac19689b1003b429cbb14017802e) (q (ReplayFast.packedGroup 6 0x1bc410780a30162108425280b70d0e0554b048b6523225be20aaca67084a022205bc059001a22b442d8ab3215a160a058c69d242209bc81440ad8b7a10c4afa40ab94ba0b5438786110de2009434e87152aa202ac946818102aa4ada055c0250d3a1c54aa8811514ba0b54070870f0c22083c05185e5002e169c02c872f0baa15c405b9191291e185410640a3ab2e4c7a00cc5b72faa3c8cb8492b111820064930907d0dca03bc3cd83288117092c45840818b3e150c04040758b82542a025c0210d3a10cc7918195205202b4215402582be003445b8805004a012c055805506f5012e04580b1030a0164051807500960454754939726f222e20c2c0a302be0094055820b036d028e04580b10be20094051415f804a022c05885f114ba028a045c025009602ac38a86f3022a5234045815f0be2039c00688ad116a22dcb0e8875100a2d245b080170b4e0c7444681850d0a5544528415f969200940558b8f17062b440518a5d02be0032045c04b166900960258025011617c40588b35004a022c2f880b114aa009404585f108ea04540cd800d116e201445a887501621adc0558b49030b16ac1f885f10e2a241cb1a8ad106f60dd400b82ad056e0d6c5b789a72cc60a341c34025aaae02c4025948d004a061443e80ab03720504bfc8294837302c437981b88283170c859814329a90096aab80b10096242c59a955701622d2405581412aae02c40cb843b0d26012c01280591d5204545dc88b8804b241c00688b7100a22d443a86b70b3e26cc2a885f9289e0dec2fb835b0b9600920dcd8a1074222320c2c8ad001a0506aab80e68147022c0518141001a22dc40288ad030a30ec18a8c2c830b061465f831519dd06160c28ddb16c1061602580ab062a5a0c5b7805504d105060258133822a04769b6839281471c540e28da50156028c456871d0e3257b436986d1023a0d62051c0a30e2a0cb405586f3058a047444680551abd04760258369023a58a404e972a823b0b1438a832d00aa3dd2084c4111f2d028e34786872aae2e3a045c18500eb066c055811500ea005c2b3808b2ff20034456887d0de6188c1ce92e304360162045c11500ea005c045868d0515022e37980ab0336003445788ad10fa01d408a80170c46022c54d407583360034456887d00ea042408e8a410146500c96387b8823b042452a819b001a22dc4029115147904260cd800d116e2014456804b0212047488a81331a9607e2099c5af160904760cd8075023a16bc5b7411d8096523400688ad01561bcc4468b6f31424b345bb876120c5042661d85af1692028e00688ad00964b145f5407580ea012cb3b819b001a22b40558b6529ca295203ac059022a066c00688ad10fa02ac03a81b70cb245f203ac0590b4a012cb3b811503360034456885b115e02ac0fc81b901122cd4c508b8f16de05fc2de874d09524a042bf84210b8e6384917404b8096039c05880750b4e028c0848a4b0b62082c5ac41098096039c0588075014604cc2d38739001a22bc05586f30212016410581dc82130b7408440a38b4e0b742d4859f0b5601649ae80a302130a44251813b02821c44c0840a38416291203ac04b01ce003445b8805116a21d405880ab01461a343438109023a01d45288b45135a240c1bd8551213617e4a278477039e0096012824480eb02ac02580e70162028c08e807500b21a340538b6080eb003445b8805116a21d43d082f1065e2d2403a89b2823b012c0cb41098096065c02580b11366028c08480590096039c00688b7100a22d443a87a105e202c419780ab169201d62a885f9289e0dec07f8283041a38e40e785cb00e9042602580e70156120c7ed98a51672540cb5e40a381566332025c11d0e72012c2df88c501463734084800d115a21f4101821f0d2a47e484c88a50591080e02580a31b9a16fc462811d02120b7439c800d115a21f494f80590b42168c1014109838a5ce452e8bad0dfe042208ec04b0146373402c872f01560474343831d291e1f7c88488ad073a1bfc00693c3137a152c5de411d809616fc46280a31b9a1c548d783b3023a5794084411d8146012c2df88c50e2a46bc1d98dcd00b21cbc055800d036e22b40fc8b8e8147012c2df88c5015646bc08e800d115a068402c872f01460c74a728b8e814702ac02580a3235e16fc462811d034201640db8115001a22dc40285a10b46080c34a9865177211741aa833484072d4c1018c92836f2d140db8c3a8343064c7ed81a106c6418208ec04b014616fc462932d018a042652e8b850156016439794e92211028e0258715014604240e240a38416012c2df88c5170a012c08a8567001a22b443e829e8097066c16e804b0e22028c9e19145235e1b02051c11d00b21cbc0cd800d115a210c05586f301460bcc446868d051607265b497f726465af20a3cb850111028e08e80590e5e066c00688ad108602ac37981470b4a1fe410d831d29ca26b40518b6a828f04743fc8059033602ac5288089036e291c1018ab2823b012c0cd82dd27424bbc304817d028e4b340cd800d115a1ec443e861f0e721a345b48b392d7a0a2c09781c88097012c0a3811c8417005c08a4147896216ec0cd830d0e1e0034456887d022a0334bc8936e823b012c13a81ff27dd022e1ce83a3122200ac9f380588097066c00688ad10fa012c3de820b0d1e) (ReplayFast.packedGroup 6 0x129400688b510ea22b442d80190e2a045410794870146169c66b805913ea15f42108cff2aa20242099c611026608ac0bd820f02ed0616308822b01b603ac12391b882f71844a7a93a100b2006481d801919ca2e242d081150cb2314cb9a8d29069e01fca3e41338c2253d40128019026605ec08a86590166339465a8b8919fa34a20bdc611274205ea099c611274204cc0bdd7ab093605de10886a682671c3c30894f52742006408a865929c62e1404498c707c204cc53f9673235e41841f080dd233e0a1a099c6110d66089ca4d41138066008401a90ce81cf006467240738a861c7445a88750f4222b442185ab00324544991812f2df64e0c687817b02ee133c23b8073039a12ac1d585d710c62022059c0191a31027600c91151711009658b8019804a006404e80b30dd612cc2588697022502ce04e8715016607140738da5033502ce059868d013a1c5400688ad10fa0b5430f92f70c1204cc98283850cc104ce04e80b30d1a0034456887d0172187c30492f705aa54042ce86f1319a1c3cc7b40b98b865404b7b40b381721a1c00c813303360034456887d0c3e182404e80250d2e02cc25984b10227066424d809902f102ce012869701721a1c00c813303360034456887d0c460e740898a63319a167435b809d09ca1d1c38a80b30e9d04ee98398f2826702742e1802501721adc38a81330e9e244a099c09d02260064099406980d20162089c019013a1c5401283c10172327401286970d6e027400c86fd022616ec0708185038a066c0d685671c3e0bf4ae793cb2c2a126c09d927c830b1adc0128697013a03842dd824d00320b74a7994a5256e061470f80a905fa063c24d8f7329d6336c8064185813a4cdcbc5839d26de0452089c0250d2e1a1c35b809d0e2a039c16e874f256e502c91c829b02fa01640449283319d02e600c8c2d0172027400c8025197e2fdc34d89610032027438a80250782327465680e705ba1bf438c88ad10b622dc0c2805902262a6c1268376830b086401241138962070a05cc09d003202e42dd88c5197d02e600c809d0e2a00941e080e7001a22d443a80b90b8e045464e8cad0bca14dc84d85b51536050c13681912c2102e6107800d116e201445a88750692045457e8945193a32b41f882110a6e27dca27837b05060d6cafd82b700b225f454d94ef0bf20a348a840b38ace045204ec0b90166066c01280e71d62006465f80b3033600940c380b9003202cc0898b99013a2b7a089c687017202cc0cd8025003209645da86ff0e3222b445588b710fa1fb43f18805030e2fdc97b847e817302cc0cd8025030e02cc1cc80b90b5a63bc1a4830f0e320c5445640b9873202cc61d83490e621a340cd802501ce3ac4379834b115a22bc44681fb00b22ef41c88cee81670034456887d01720ed405980250d2e061405c800d115a216c00c98eb17ee044c16e92b702fa1ef4acc8a9b1c3e09fcaa98058830b1cc405c80b3001a22dc40288ad00321bccc758113069222342d696d7071e2bf2089c0b9003230b429789d68173006464b8019016602e408982dd004a0c5c00688ad10b621f434b92b71c3e05f413f94e900b21084a1b861e82ab0ae4582411382265ebc61d4113801a22b40598019062e21f497b800d115a02ccb4186f3115e07ec02c8019062e223461d802504222dd416a8317001a22b443e80250e2a083c31183c30d4e4c7c222870f19ce2c0450593b6817302cc00c8317001a22b443e88af004a1bcc3de861f25ee182405c8211041e044c0fd961d111a016466e85b1152a096c4738e688227299405cc0b300320c5c00688ad10fa187c30492f7004a084410780cd0e1e5fd4c7f40b3801a22b443e88af004a1bcc3de80b30172044c34692f702aa169ca5f88a282ab045400688af0de63aac02c891103622992089c0b90032325a05cc0b3004a0034456887d00320ed408a83f10d6e00346168945153602e46568eab0cb20164a7b871b13ed02e61a888b7100a22d443a85432136598c1ba837b08ee073c12240b3822a0fc4012820f04220034456887d0d6e22dc40288b510ea006405983b5185a251457e89f70a963ac42d38cad21ca17e42e3847712fa016432c85cd06ba4bdc39d80b906f60ab408940b3801a22b443e8025187602cc39d834925ee2ffc3e88cea8167003445687bd0032009464b961d1d623372046c08d04963aa401c40ab95ea016200cc0b30032045405580250ff2005c38a85711a0e19640aa869d02be09bc3c184670cee1b3a0afd8c33192107a0aac69d20ae09ac20f82bd318502ce08a80ab00325f8c012941114ba02cc05bc01712f6083c32c86bd0e221fe410882ed06a600e40b082e11dc6611a059c025022a297405580192fc6418ca0882d50d3a119423380b321da1d0c32c87110ff21a7414c86cf0dd6186469b961302c22354c234019822a02ac01287f9002e297438a839d003208ec02c80b1047e003445688431252254a058c3af076e11a4a3d4019822a0ebc1db802501561fe400b8a5d29a602c405385b70866022c9b28ebf25360062058c115015629741ce800d115a210c02c89290ff2005c66e88b510ea4b4466640ab8e2a19840128211004a045452e82d50d3a038438786110de2083c05180172fb602ac2de80ad205600e409492b70b0e009430881150d3a038400b82d50e1e))) (q (ReplayFast.packedGroup 6 0x946928bd518161d8c629400d801a22dc402802500320274629405d80961c54330806b00ce000c8d78693018a42d402e928b06223894aef82a504fa01c4c5a861900b611ea035c067030e000a033c04b0e2a019c349866080cf0454001801900960034456885b00d6019c38a805d0cc1019e16e834106aa019a035d1f905ba387c12680a9256e0164a7994a51ee605f40c7806b05821ab487e8e230cfe1bacac684210c8d01ae00a970d139206f45ec98b480cf003445b8805003207a2001c07f00e6022c00182110d260034459888b022a012c00c81ed1d565ea403391f9019a5ab412698ff31fa34dc37d830b06121bac30491793192020c504808b001a01cc0f680031d56019cbd482d5256e05f400c903b00b21d3403788ad10b6210c3798ce51ed224a4940806b08823f5c44640838ac2023429294cd3169019e00181ed1d560454039820f01160b5410886930096019c17680830ac24dcc7d386eb0c2e51040cf82e128f6026406a9371225a62d2041c08b000607b475580190e9a01bc5f3808900b2012c08a80730d265ea446282d5001a22b44218a09010602443728617318e180c0af40918d26022c0018073001a22b442181ed2f523aac02c80190e9a01bc5f380891412020cc6488c5041e06648f0803520164e2c301827881071a4c00c826b04de55ec33b80e71ed224a4999806b84ae27c2033c00303da3aac02c804b00e61a4c3a68fed2f52083c04582d50422003445688430032424c041812d26e66014bf08a09078a066418f8f6904de428c64784390885000e0018073028d000e3498073011600344568843022a0064b3d88c500d625842ce805900ce069c0cc8a690dd61b948e3805701122da4b5e81c93112000a041c0831f7a077ca1e407380fe1fe408a801708760fc4012801919ca2afc51080731a3102361ee8286810b0ac45cf4003a97600645ad8003149901fe77f804b803201fc182804b011a021432c8b8501220b5c16c985f04ea028c53494b930e9028e00c807f060a021404882db05ae1ba437780b307c21584af34091803201fc18280850cb2012c0468b850c221c5405180db0e1a0f8457a94f52076538c04898752ef21ac43599673235e418206dc01900fe0c14042804b0e2a028c6d280b3065a068a059c04b011a006403f8305010a19645c2985f023a2824059967328f902ce046801900fe0c14042811d011a0064b9240a380fe022a042c08d0096006403f83050c22021432c8b850166329c06d82d729ea028a06dc01930be29a4c3a40b3803201fc18280852e5e028e50a80250096023400c807f060a19640594091a2e638c43d64085811a012c03f8025003202140cb8cfb0a6e02ca042c01915d6021423a8bb0811b006403f808d2fe2006403f83050cb20234025871506d20b141eb832d1ee90236046807f0e2a29ec188408d8c2208ac06d80eb04a646e2025c04b2d961acc126807f0621012e046804b003201fc18286590936028c04880192ece09643128719116e201445587e3115a1fb400c8d291816314c23f8bd4815b1a5c30882472cba1acc15340a38c225c6411486b301c9024600c807f2fe2184438a97790d3e028a046c07f00320c1438a808b200e023432c874e811b061400897ab20c1022e00c830680975eac00c807f060a184404881850116055c2db97532b2e023401c804b2535024603f80192fe2024434f86ab0147009400c8d291816314ca1783490ea9024603f97ab0d2e184401280e50cf6091c21a80910df20064bf883050e2a196438c88b7100a028c9f090610e9d024630886970cf610d403f80e52e32091c1b480192fe25eac18280250caa245c32c83e1082a103497197670e3222dc402809120c2028e00c808504c22f9c3fd8bd28123006466b826b149101fe16a807f0266024405180ad003233d401280b38166006465a8b8923de34a20a3c01908ea32d2056c0a3003201fc0488b850266184438786f1001a22cc3e588ad004a1bcc16283d7015a42d4b3d8235042a051c8d7870f03421304ae2827506c60d9412a81e72c0d02b600c8115170a003445686f330be59cc44680ad023a5c92056c019015a5994a5c414794fe52ec056966529722234b358d3e815b006453f8ca1028d028e32c81148123045432c8115002e1a5403f81330c221c3c378800d11661d7c0128019014602b4048948b2c9d028e34a87152aa207b2048c69f17123144694407f8e2a02440bd87f906f20604048817b0266045400c87f90b7a5eac34b86110e1e1bc40568b1b01461304094819120764adc550807e83235eac30880b5055d028e04580a2830304cc308870f0de25eac00c819082f75eac09986110e1e1bc400c818102f60646a438a0883035eac308870f0de20064a43819129c505ee34b817b24d61ac4308870f0de20644752824701225eac83086110e1e1bc4bd59487022a19640bb801930be01fe5f3947d00fe34a20bdc6110e1e1bc434b8191022a1964bd59487318e084404887152c96037480e918707bd05de37890fd03020654b2540918266184438786f1094a003400c809102ee169c66b819102f506560c0824d29890646308870f0de212fcbd5820f0422569a0bdc8b510ea22b442d801900b227d42be842119fe346465a94211a5105debd586110e1e09ca048c1332f561a5c308870f0de2) (q (ReplayFast.packedGroup 6 0x23c03e80f101b207d434786f5013a0d3c13180c4803f00cc010808f00961d14349801f027e03dc0cb82c5009a322c1608de31d9e51140f4816f1e0d007e025874501ee012c04786930066007c03e80f101b207d434786f50766065c0728197069e06dc09980e7022a0e9c24b81d881cb1cbc39f880506f60272019c07d009646bc07280250066084a072c04b011e1d1407b872f0d26065c03e80f101b207d434786f5212a4a2c1aa95750139031e1a7809c806700cc01b861903c901f602580c701ca077403e821281cb023c76b874f00962baa063c08f1dae1a54063874e80fb023c34a80e50106009476b874f00fa03640fa8023006e417422e816d1e3a2172072c08f0d2a01f40c584af253a0394602968f006651720c5c08f1dae1d3c2e2818b004600cc30c89b70379062e00b808f0d2a01f42ba828481e3169c02580d5048203c2047c08f0d2a02440c585a30e5e031406c81f50dea012c0fd809c811f079c04895d70132036404e82b5069e009439781f50dea0de4047808283cf00942d195d70132036404e82b5069e1cbc0fa86f51af1079601c8255301e1a042458918831716fc02580f783260b5c1e3834681e3064c00c95470b86064c02f905d2b865502072d50d180a3b6c118833b20b90366025805c812b06ec0f440258326009203ec94301c100968d7823b0e8e009403e80950dde0d0c1a3829d20c1025611d860100b101f612b825d05c9009611d807d004a0974172826b09222f0203ec253068e0d143769794804b08ec01282e503ae45fa012c23b00be417403e80d91afa4a5c8ac80392bbe47ec01282430cf20afcb34407d81e21aa40ea96c500b1017e122825b04d5012e07b8eb100fa062c0c7928d0096017c1b18095201e3dca02fc697235e4c6c87d805e80fb49c403e82dd256d01f607b81e703ca46bc9728e250dda0ce403e80e483cb079407bd2b92dde03dc0c9824d0c221a5c87e868112320e5ca53818681ef08640fa80f701221a340ee808902be026417881eb2a9622620f5c24d03e21a5c35d81eb0d3e0aa402fc05f1c4503de76b80f70e9d0bc604c84970111036e06d80e7057201ca172c193047609ba07bc5c501ee1b0a170c4a9037d0b664f589fc859f006411b84e68593075c31342c18112172404540d58b3e168c06a42bf8e22003215bc3f107550abe1f883a8855b0fc424f407b87e201ea0abc3f102ad051e1f88146854f0fc41e7402b880e00aa14fc3f300550a6e1fd802a85330ff40154295880200aa148c403005501de03b802a851b1524015428b880a00aa143c53d005509fe1e5802a84fb14d401542758a8200aa139c5790bd5067e2bc819e84e315e485240598b2a0162137c59700b109ae2cc805884d3166c02c42618866016212ec43500b1096e21b805884af176c02c424b8b1e0162123c5d900b1064e0c98058848b12f402c4243897e016211dc5b900b108de2da8058846b16cc02c422b896e016210ec68f043908a61a98dd283ef5a1c0fb4227872e1152054c34928c5025604a80a8844b159c18c421f871a0d7a10ec34f15d907663439578837b08ac3fa417b805a0602093c12f03d1029e11380a7043e005c016818106d21a5401581bd0b3a049c2c2817b1bc906f610f821d044a08a4386821f043a4f0c25781d90ab64dac0de935d15ea494c21b86112c023c7cb374229844e087c00b8664844b148411240a7843e005c03f85a500b2029c333422780fe16c4048422580b2169403f421f80fe16bc041421d811216ac03f421981ee4a3210acd69043a35aa106c1f504171a340484203830e09c20f8c2e51645040e044809d27e201fa07bc0f703aa0afc75d40f781ee59c407b81d503e2040c7b940f78e9a1a6ca1885fd0c0603dc367400380060dfa0fdc00306d907d60018d2a8353000c0d440f9800603e201dc003007507a60018a2a83c7000c22d41dd800634ba0e7c0031c2507260018aae838b000c98c41c3800632220dec003153106e6001834c836f000c5b641b1800661b20d6c0031965069e0018c9a8347000c5c341a180062cca0cdc0032931066600190aa832f000c572419580064f3a0c2c00329590606001963c82f7000c7ee415f8006261a0abc0030aad051e00185588267000c62641158006315a075c0031929039e0018c2a81b7000c65e40d5800632aa066c00314a503160018b1e8167000c5c640a380062d1a04ec00318b502660018d308123000c660408d8006304a045c0031a0902260018d208107000c678408180062ff203fc003158901ce0018afa80e3000c567406f80062c0a035c00319d9019e0018bdc80bb000c5c8404b867a524a012d5f300b100662588058801b0b743784003804a000c006804b00323494a5e88ad00ce339402e808103e9017600c8cb500322884012806719ca150c2f885a700963494a5e88b510ea22b442186fb00ba302cc2f8003001a314c1a485f9220e4394108820f088e171c0374067803225cc0338743022a000c006801702860bf456640258032000c035805d181600940068d1918a622dc4028eb1071e34a2037c97d046d01ae02581e280cf0064001800d044a3464001800d0d2e4f8402c82252472169c803805d0032617c02586f31a4a302c65a8c5319ca52f41a48543115a22d4446884310ea24a422385f8801b017400c800d0096) (ReplayFast.packedGroup 6 0x4c01d803080a321fc02881b1014e07d437a8b2900b900c6001801700620a7c00981b1014e07d437a80070346014c440887d114e2264397809d0392026402e82612a0e4c92029c1a30c4607d2028c003002e001c397809b039100c601880130077000c00b817b06aa1a64001928b212a422403a40318132004c02e81a30362029c0fa809d1fce4d0444c40138026027401081b900be07d2009c0210006005c0bd40118006005c00f826d02810036b468068800700c404c8083000601fc04e86f70006029c018801306a2049c008800d00e20b140cb803b018a432c08082ed1a9d00ee1aa927102fa000c053808b019a07a2008c013033256643fe905b0189000e01d8003013a004c041809100220174063801f0332024c4028dda80230274010808d03320d24049880527ea0312001c003005a0204018869501c261945dc866100a2084c34a80310cc20384aa8801104a24182028c19128f500ee01880988007000c00f808c80070274033805100a60b441a4832f0b4e060401881e9065a00ec075807301b61684001403b83d2169c01885ad0b4601ac03782b9000700ec00183670156069a029c32f06d206040188013065a359c0ca976e80a30cbc1b481810062004c02881a9032e0b146b040518062169c028869d26aa0cb4c1f98930ccd01460188197010603142d080a92e9a077411e8611058500c60478021011a023c0288eb100a200c404781f50042066404e8083035208fc048834928d901460188ce30026020c03f8127144900c60fa8083012a1bdc04780310b4e00840cc869b0026014c0c0807d117a43d404e900905524334048833700ce0984268820f04220142029c095011e00c401680a3069202d4b3680e70162014a051c0950dee023c01885a70042066400988a711021a6c0488261014633fc1ce942903b902d601081b906925044073409583ea023c010819900260e9c04e83490896024c44087f32852077415e823d03660ccc033408f811e1fe42d3809d011e02d4009805d0106031437b82b1012a33fc15e8261047a275205bc7f90b4d02d60d8801f0341023e04781b1018a017403f8091013e02741588083002607d40e298f92b061f7436c8092811f007c0d08091010616b40fa81c50106004c04084c5118a08fa009c013041900ce34681f48027023c019832f002606040fa873b013a06a402fd15301f1004e009802c806707d4347805d00420232009c1f50d1e01740418033002607d4029c0210baa030c2e280b52cda6194068941108a21084130839d10820702019c7f900bd004e0298099006619640ee8013011e00840c08067018a008404682d1013a1cec10b8edc8067014c04c8033011f07d4347805c806707d432c8685004200cc9b180b1282202dc2324071801a01c202fc09900a71a1c0fa405182fa017c13582430071012ea5d808e806b342468040218432003602580d305ba4adc006811b00ae0142006c0211ee6093406994f32d5a0b7495b94a50d2e012c01a830b139247dc05d800d0c22198201ad09301a50086069804b004200d4849405185ba4adc12694f3294a1a5c0708d370902005405d813a806b0b7495b824d29e61a5c070811b2ade014401c8d3704ca0054387817680431a5c07080d300a600d416e92b70252008434b80e131e61982029c24d0096014c132986130b1014e16e96ad061605dc0298d3681a7034c94695df0096093434b80e101be5764029826530c2456401c8d73256d037e126829681a74a34aef82cb1ee5033e03f835101390336a2a9382816756e4c4c40a3866e0984232409b84c233fa038c0cf0cc2033c0d1800719c607d416b870d0c2251c4378822b0e5e026c11e80a70362065c05980d300e2033408f80a281a7029c0d88ffa81370b5c04d40b3963a02cc1318114819f025432c82bd005a29ea04ac05d03ea077406287570139001e04a838b000d0256003809508d5001e06f809501a6001c257832d019e19941868cff057a1aac30882370b8235d4bcc90012935037e06980950ccd03666f280770189034e06980072e29034e04a82cd03ea15740ee908501b21cdc06940d9812a07d40ee860b002e0b340c280df073a036206fc61d110a2014062805d222a027206cc0950aba421405381f503ba182c00b82cd030a12bc27282370e5e4192069c0a700ba267c03f409baf8a5ccc1a3409783ae09ca04ac709095e03640a28095059a471a04ac0970abe001c38480d9072a12bc04d8389012a468204dc0d92a2e1d0c176909e812f157c003870901b20e542578ae907c60f9404b95170e86427c17488ca812f157c003870901b20e541f284af15d204f40a284e31986025c04d80df268e148c8bf80d326f50366384855f055613a4a1182070abe13a438484af059a56d204ac0ed0f825a42003c711000e12bc04a8145238d02563888007095e00b4ada9750811f027c16281971a7e3fe2040c23b0b86020c25485bf0b8a0244040872f03ea020c11f94de8103007c046807d86920272019c1dd00660774040808d00fa06e40ee81990b3a117c03f809100ba170404181271e421ecc43f80f881031a340dc860b03321674832407d8372066411b8083066e0244a2f81dc8067182c11d85c50b7e170c048803318120254040403381220664041898d0139009628884ff04f1007e00f80250e5e)))) (q (q (ReplayFast.packedGroup 6 0x5a4013821100be270492d800100ba08ccb2384110091017e001865d0cb6021c20a901d3056088202ecf7d010e093a013c033121a58a4162967b2fda4894013824e8097000c019865b2fe60494b14403386aa5e6494540138006004c1aa8033009649c49459651235e046c0ff805726b600e406596033009012e00180330062196c9e6865d002658a4bf997f10002085c02597ed16422e845ed8053829a4f7a025c0030062004c019865b2fe658a49e68001042e2434bf8860b26f65ee43a5856d0e5a1ba47fb82ef025a02f4bdd84a7037e2ed2019c003002600c49bd874b001a5134bdc962921860a1c03b8def0ad25eecbf882a11bce54d47fb83bc804f0acc04240138062004c00ec3692bbe594416b89b48027000c018937b0e96004c82b801d006615a46f2804b05d6009c14a829b1f2a01468ca8f968097000c3908de51b2200fe7ca803b852a3e6a019c0030e5a1c1c6f28f9d05320a447cb95dd1f290076001803100264dec3a585f10ada196c396865d0dd244dc4e4935304ee0b14177816b017a580c3a3801d1f3a601411a841b07de48fc7ca8f97039e3e7a018c0030e9642442b6802c8027000c9bd80330026008617789650061004e00180330042083c9bd874b2e0e00742b4856d289a3fdc50182050076004a019c00300421d2c4d08ff70066429c01dc00305d603a400080470e0e196c16397a5067e0c02019c00300421d2c7fb82ef0dde1ba486e872d0ada0ef416c8f948043000c9bd90b502d2008401889a100063dd40988657279a0004074865d289900c680f8f7a804341cc0fe80210002429c0744021800659ec9bd90b502d2268400e85690ada23bc01087f900250086001937b0ada513458e8301143e4da200fd44d005a58a4c6e90c300ee37a200ccb070b922c4a009caef1f290036001800d0e560b5cb28872100260062006c2d7005a6264001801f05ae00340c487230402001c393944d1b2200843a282791de600c43758663045600cc1f29005123219ea019c003001a062416b8723289a001c6c8802104f200c400f82010cc63bcc3a28033044e49aa019d055004100c610081e08043000c8d782d7001a06243918201003e1c9c3a38663029651c4a3f86f1000e3644a2680252366000c00f800d0312001c16b8723040251346c882791de6198c0a586f105da1c9c0f6944d04ee001c76b82270d064224010803118c20a441458af902623e0a018c0551f0a0a547c7402191ba318402a8de0803f1a4c001800d0e46062400382d70402007c393944d04f2000c32b802d07d23bcc06e80610d9d007e16b8d90801b000cb288019003e1d2403280210022207c00695ba8043621ca9a90070779007e0019651043e0b5c8d78663202a1c1c3098d908033000c0168357188e035c0f6401389c23642008c5c30b7607b2006c00303121cb4383979f0cc5000e00c81ed003201fc06780a703ea0044048868d001a027437a800300260dac00f8199011a230c8ae87b70042017404f8267066206aa010c0032f52004e00c80110026012c02e401380320964009401f803201fc00880910006008402e809f0b76029c0fa809d073a087446280988033007c001800d0022006408e80888033027400f808d0692066400181f500220244346800701161bd42d4961d114e21c44408031030207a429c92d1003202e2018c01f033202740fa808d06920044048868d0b5202740fa86f522b900360068021007600fc029400d8006001c01d80510582004406a872f001a07d437a8185005a00c40f181b11146022c42684ad006613f2028c0510006008400c823700760044003802d2b760c34272918b0e25014e0cc803b02f600440fa86f50416040a028c003001a001c016817b06d207a40c48f9712ae036201dc6671c6e000a009c03b0023004c00881ec806709f404440138006005c05040118006005c003936d0286572c0c482ee801b004c0068003000e00cc028801126b101460098033000600349b6820f06fa05e402892c107720ec4c79832c80a30034001814326da083c0bc95cf000e15d417b800c807f000c0a1936d041e05e4ae780070ae900ce006801f011a07d40ee860b000600340a1936d003e0664003809d00ba07241a481a9139a070c01f80908027000c003803303ba004c04540338006003412c9359000e004600881888063000c9ac80070311004600f8003002e043485a870f0021004e001800d028607d4347801f033609640cc860b04fe005c08e90b500221b9cbaa839d03865492006c03100420234009809100fe00c402880032f52000c0fa86f5006200840dc80a7033200cc45e9071114e2204003815f0116040c04481812d76003497b81dc801b1c3c00c82d52cfa1bc416f86092bd60032028c0310026012e04e8021037206b40fa86f5014e066439f8805032a0dea018c0130062017401dc1f50dea01fc02580908063004c0c281b1014e07d4001809100fe017404f80510062077430591c92a4a1874210872f110608dc00c803a80a302440fa800305c607b201dc7b7147209aa018c09f19fe0af4210823d1066097a009c0a7002606c4018803b00ba000c00b81f5013a026415a91fd06e60a7c40281ee8077004c0d880a703ea014402e803b27be077201dc1f50d1e1bd4001800719fe1fe421082610582256c256808a8063) (q (ReplayFast.packedGroup 6 0x2c5c00183810b5a2b9c3468e191632195c3088b1d054623a42278fe700561a7c2108ad107924a4c4724041800616f43a59192807f000c0008007002e30ca01dc0030d1e1a1c568979f163900b61468dfc8043004400395dd2625004e7d380a480172c14001801d177a004c2778c3b06a200040c48a050cb60544005802d05f21f9c3ff87fb004100b600180010312196c0058c3b06aa5eec93884d31aae2bfc0e88ebb1dee0ae4010c65d19dd007e57f900e8027004c2d385a5002a3332009c01319c90076001832b0001004e5828c3b0026041c66e8ccd002a1cbc08f4013820e3374666800300260cac00a800318762ef4677865d0cae0034675981717fd005600185630e9608d412386068003000c00e8003000200b432d811326fe004cb36954d00ae1d040e382d51a6e1a9caad822303fe0c9c52c8014803b000416a804f212604e4016870b0cb65922004ce011bae1ae46fd4001803e018400e801f007608bc000802100061974004900f203e03a200ec03b003a2c6201dc0030cb6008600f940f000600fc010865700ba0024a268de5000200ec7ca804101d227247cd8289008d01060018657163a0024a268de51f360a2c14d8f9d1f2e287c93c89c926d100fe02e8009289a3794003803b1f2a3e6c14d805080770174004944d00763792010c05d001251346f2803f00120174a268de500423e5c02180072329008602e8009289a01346f2401d8012189400e944d00ba379402080210087577401f40418012007402e8625003e08bc00080412d7e001ca268de51f360a548ca8f9480830024a268de50c4a00848d1803e80430024a26805b1bc90076001801f0c4a08bc000800900260074277937f0aca19743a1802120f6075c96e8fa12d7e0a3c1ee84152442146413992ed1bca5d8c7ca8f9b1e1203ccbc0847926561d9c79f880704963c5c7cc4021800600742b28709003e06340108e152f460dbc1b49121204e076c82e805725c100860018625003a00842b2937f000e007c11780010012004c7d08f9d2d7e3e7c1ee8415244212146f28f951f3601042f98cdd01920e9c71a80e9042e44343c18bae8043000c9bf87410cba159438484ef003e08bc000806300125c3435a80ed1c4a0f742458f9b1f3a3e647cf8f752906147c34085f301fe0a0422b822b2f32501c1388f3e803b000c312801f0012010c010865d003a1ad47128491091e03ea00ec0210086004c024851300061894021802100925c4400f8009003a4c0470a8f3f1f323e7c2bd826904de1b9cc39401d80860084004801d1f3a3c242798f9e8093007c312822f0002002400996bf1c2a048402f40218006010c00f8625045e0004009852b0ad6169c032802100ce104410a841d082e012403585c7191649041b8847109125944096806d1f663ea47dd8fb7079a010407e8ad3087a3c5c4128807101a20d415782b7055a4234911406d80c60a3c3158f0b1f5a3e8c7d580fd00823c5c41288270ed603d40a7807a80d7007c312822f0002018c9f2866f090a0a3c3158f0b1f5a3e8c0e680fd00f21dac104823302223de2033c00100121044b5f40658086007c312800900ca01a435a80ed0922123c0b596c31f3d019603480030ad6007c312806a8087000c00f862500ca010c2b5806700d201ae35a80ed21e60b5c76f83d52ca101a632e800280cf000c32e862500121ad4238848b091e3e6c7cc8f970706105c1538f951026208c96a40438006007c00480130cba1ad467c8e250922019a010c01f045e000400497032e0e3e84010804280cb019400f8625045e000400480130242144cb5f4065802601942088cf900120074033cf9f234a3e72032c01f0c4a08bc00080092d7e01860ea836e80bf000411093e509e64d3202ec00d06d1016e7cb804d85363e6a023c29b1f2d010e0048a270c560422019c9d7057228a200fc0132d0d00260018009033a000c00482d506aa1c2c191832100064cfc01680130526001c9bf856502c2058c3a0874330024cf40fe93312cda5534077805720e624e4114827b1c4206d48bf4009800600ccb14801317c20024a26801f2fe6195c02397b904fa013486180771bde1c94027814326fa4d649b685c3041e2cac6ca82ef13e6016c03682592472298413b8da900ba37ac6d78d7f1bda072c141804327f9013e00981ec809b004c0198be10012011cbdc827d289a58a4861856f00ee37ba023c033001258a4013800300665fc400480072f760a840098be104ea51346f78de70e4a0ef40f690072a69007e0018009289a00ccbf89629002618943318749003e001cbdd90c3054201dc6f383bd0d3240140f6401f8c4a002401997f10026011c00f95dd07da4df48254047af722f8413e860b0b4e5eec15084a7099a211c4408620804f01dc86140098066004c5f080272f72001cbdd8009000600cc32d97f32c52011c10b890d279a159432e8013009a0b14b86822107b260fc0f6404d800600cc32d97f32c524f342b29647009a017a025d7b11741009e277803300262f8486185390096009c001812d0cb619749e680332c52011c0098be1218614e4bf9805700be013cb8696470ad65eec97a884b172a2e845ed8805071d013e0309647009e104431593db2d650186001865d0026496a013c0030066430c025865b2fe61974b148013279a0bbc37786e905b6) (ReplayFast.packedGroup 6 0xa846fa80191f8e0a2c013409380ba5134016c019005a288203fc029003a0034bf9805d289a01fc0508077013e029490b8df480ff007400697f300ba5134052807f1bea01dc513407f870202ba009c07f0125000e0018012811b000c04640278006009a065c003060502de00180b68193000c4dc40c780060c6a062c0030305030e0018cdc8183000c2d340bf80fe0e7a05ec003318d02ee03f89128173000cc3740b58006621a058c0032e5502be0018bb6815b000cbdd40ab80fe401a053c07f2009029600183bc8147000c61d403d800600f2050c00313fd027e0018cde813b000c673409b80062dba04cc00319d5025e0018c968123000c5de408f80063392044c0031999021e0018cee8107000c5ff407ba8064f4cb2b4049800630ec15c8048802f0b5c00b928d054a5ae203cc01d010d018e00e93cc805700740154061800630ec0aa8cee8017000c005405f8006018400e8a710b7e002a02cc003187614cc6214057842e2e82027c00319ba1bdc2d3801d00522f4432997728057001414b4011abf23162003c05b07b60162001c02b00fe014400c80110042001c00184e509da1bbc25990a701120e7c9e083ee809b37fc6d592331b2d00ee03b828d003237f201ad5df003500b603b802c802f0b5cb5c930d15fd004e86197bb0a8a2f82001c03100d20ee41d8839d001e103400189c103da59b400b801303aa117412440138022139c0348007059e4f0416481ed2cda47b400b84b5001e059cb3080132cc25c4c00884e7096a001c0b382cf27820b2401a8de31d9e3c1c7c8816f1c5900d68548054802700d404b8029002633e46818cfb18860c4c344889b2851004e04c820f00a9000e0188011059e005c003800f00c263840018012800304ac00040259aae000200dc01b0001008602f800080330134000400f80a200ac000809b00a25134027804d077a09e4322801900760084007807b1bb20a2c7c140219ec60a2c6e3400f80320144a26809b077a023c14080211c0e383407f86b900623664007805d1be9003e0008051289a026c1de80191c0e023c706847900c600ec026827900ae18940078e0b004a41040958dad039605c4041405d803a017201dc00100320134028944d01360ef413c8645009e023c7048f65007602441198f84807700040278051289a026c1de804d04f2191403d401980020134028944d01360ef413c8645009e01e400c803b052a378403dc2c5201e4d4c4e49097015900ee00c805101362bbca26803b00ee0b6200cc051013602bc00c84cb00f5026e032804103d9019600080651dad01e6577807905723194658838119c102665af89a313be23f204bd853195902561738000812708ec4894091877a2c745778fd4811f18f4044408d9376108a045c68b2b320302044c001009a09e2043c1df01660da2042d137263500de02d85250a4e025c115402fabbe490a005c00b1551008e01b802f00461172041c10f05ea0462040d727176901fe032800080fb00748c4403d80162a8a013c01d007a003402e807d1f8a009c703407d803a003403e4025891a1bbc0128e2a80fb0da41818fcb052237ea03dc31b19c901e661d82a1070230a2001c2bb000501d6773800280e746cc0014071af3e000a037d71b000501b6b01800280d7563c0014067a456000a032c727000501863a5800280bf1c8c001405b8e12000a02bc7070005014632d8002809f195c001404d8e56000a010c23300510066018901f1b3a000c0268ecb0042006432d801d041e00a411682331d79013600180190cba09dc92d9603003d008600180190cba0b1402a8eca8033000c09180191dca0a6402640198006013c000872b003200848ca40198006013c0288d9d00021c9c39586570c8a3af402b800700220b3c14493ff13923bc43038ecb0466006202bc04f07125362028c38920220374144800717f1013e00181231dc20a44026d44d1b3901260058aa4808f042c0fb4043803a134a01fc4cb026a103c0a3403da89a007402e800d134258a46fd8fcb02e605d4789918d1db100ee00180010e563872015c00703120002014c03d0056171457e80290d1a2c5a014c02b0b862c1437b859d15ce007456a83bf15b600a41a7818715a100a60148b13005626842e18b05047612a42a2872f0b8a2bf4a6f8b1680572c5c5738029003a2b5437a802b15fa00fc2d38043007a00ec1df96ef15b5010e001802900562bf401f85a70dea2b9c00e8ad515a21a3c1df8adb2b0a2c746ed87fd03f21cbc07b81ec807b00a40f6402b95ce00a458985a9003a2b5437a868d077e2b6c21d802b0d2e080a015c00315ce00a45898ad1069e00ac3a48b1d00aa0b1424b8ddb0ffa358cb0e402b95ce2b441a7802916261a3496f8b1d00aa125c450402980062b9c3a5804115fa2c5c015872f046a00a458283a7007a196c0348b19163a4aac442880512265cc201ec02b001a352a014c02900561cbc167803185da0002015c04115fa2c5c34686f511ea2b9c0008031008600f4582800700560624112915d06aa02fcb14403d8006010c0208031162e00a457e84c3074e00f432d945f1631010e001874b15ce5a2c1a785bf12262b4201ec9a1001a017414683bd2c523f1a015c003008200f2014c00300822bf429585630ada15a44d08b07160a16b41c08029108e220440e882f0ebe))) (q (q (ReplayFast.packedGroup 6 0x61c4e34007805200740ba80090a8a14cc0038bc719f201649d985bf01762dda004c6b700520074051806101221d5c054809b030e020a003c6b7005200742a28007189e013c3ab8c09030e2e0a003c0190052182c00e85bf00da001c0df8009185a2e8434e8ef516910026014875700ca01bc5b04007803a12942548247000d00160018029003a0014008803b010e2f6c51493b30a8a002200fc2e1197d004600d800c800b00340088005003701a462c4011801a003e0348a28800b000c00280290eae00ec004cb8f00de347a002c0290c161bd400e85f101821d5c01d808717b62e3c05598eb197e0efca5881bb182204b40134003800600ec696400398aa00a40018009000a1ff49fa40059a4a001404c90d500ca32ea004c00518aa00740074003805234940028c550132289c00e80030a66347468085bf0012003e1a783491716061c606400980e6091c39785a102a50016006809918aa349401498f7158216bc0348d2d0d0e4fd49a087fc800700340288a270a8a0262000c03b0036002400085f1003a003c01480050086000c6eb801f0065001600680510022289c008803f000a004401680290012007401989bd05ea3702008c0210052006c0048005000217c400e800f0a5615140f6801f0006004416b91af24e2063c0118201035e00e4108808c803f003c00d80050079006e00085f1003a00ba008c5f1019215140444009801a01a400085f124b5001600085f1003a4d1c023800d000217c400e800f00f2496493880031bae01a40068005134201e400085f1003a003c92c9271000601440109717007e274415c8a22800b003403c80010be20074007925924e2000c9a38545008e01a40308dd680030034007852b00a2009403480290002287400e802f13825a1c92d93c103da08bc002803707b200245f091af08ba349c10880550845002600680690002496c02889c1003a5a1c1178005005e010450e4005801a00040348029003a014492c807924e22f846e2800909410006012802b0036001400f801103a60002008c00d00960074007852b006a01a4014805b1b56369c0188095041e08446c68201017a36b426580ad009246bc94b4001801a009401580050036007c0258015003a00d402d84ef00a2496403e8001231a02cc25d86f10d2e01bc05d917b00222cf42fe86791b0236e46cb8dff008a37e2025c00d00d201340e9804a803f0034034801d00ce178403a801f009b01546d3404b803a007e85a816480370034034801f04ee01b2008c01d015a2a1c254812f003a5fccbf8840b010100160068051009a012c0068069055200a400e8005052e0044bf9801b2fe1012e006804d001e05c40a4806900520074295805100c600c46c7842305ea012a026c149006a0106007803d8a56010201ac01d006900ae006802500d213bc00e800f00a2055c428884f217a1e54015804305ae6264016803d144e00fe014801d01c6371404280331b8100f600680b900d200a427780511442072c513815902ba182c1698117042e1c0c69986e30f9600cc11c402d801a00a400e80512b0e368a015c00d0052016c00e805106d2430c0158dab2e2e561c6e2402b803a430c1b484ef001e05247e98db900564944026402b801a0074861836900b6003c29585e1048e484c0cf82710a4a069409c840d1b2e04dc6fa4025801a0074007802d004a0da401590c3007a2844b9180311b56365c08784f5007e37dc2068df4805700740128369001e14ac0158149008202b429997b8808300c44f2402b803a00941b4800f008214ccbdc802a808300740128369001e14ac02f80ad1b5500f600e802506d2003c8618dff142213cc015cfb51b550096006803b0042014416b804100ce02f401e800f0062015c0158025008600a400e8d93057201740358d8d1b5a132c043406b801a003c028817109e62f0c6c7405d801e36d40b88da080af01644eb4041801a003c29582d7004201442fe80bf008202f201ec029145228840198a2700371a1c00d403b80d20032016c0c319f214cc50e402784760b5c0c9952a803755f497b400f803200a4006801d00a24f34006800f00a231546e5800f003a015a007c00d00d200340288029001e37f4013801d22be372c00d821717b5006e0068051001e37f4013801d2bbe2f5c03c8a231b66054400d8d00804f003c6fe80290572378400e8084801f0d54014800f003a0b5c02198991b9636cc17a80270572378494682c4804f00745ed400f803a00340148d3500a20044bf897f30572378416293d71b96085c5ca8349017616740a9400d801a1adc0078662801b0174006944d003a009c051802d0052004401d89d2805b275c0518071001a513400e96292186032c1468077012602940358a87016a04bc00c8d9e804f003c013802d00f600f4035809c80f700740068027005a5fcc5138071812e00a2016c00d003a01fc01680290022025c514402d8052003400e802d054201ec0168699001a00740538097138e264c4de93b31f7e26cc0bf833700e1025e02e944d007500b602e800d289a0074bf8802c80f7430c03b828d00f65fb405b810501562a1a03fc0870d32029c005402780fe009c014800d003a02b404780910106025c063868d10f5009e006944d003a029401396292186032c03b828d012700647044027814a0174a2680290126) (ReplayFast.packedGroup 4 0x32fa008c00d005200449d98069171d0046006801d001301a45ed4001800a000c014801d00021adc343801900120ae400882c500261d5c59340138042002c37a8029003a4ecc0548a5500262cd42d783ad02e60b5cc4c8d54804300a400e89bd276626ca008c0030052001400482b90d0e1adc00586f5003a083c1168011137a264c10b80a90b5e0d444e3928d06aa02146ac9008802300a415c86870016182c37a801d002207b401096fd1c320e9c0f98aad1106567c00a402180ea002c0108a9b06c22ed2008c02905721a1c00586f5000205d42a28533002207b4010c075153632741a89039002a086c3fe40118016182c2d683a7037e50542548351319e00545564009801600a4305801d13ae2e845418ef5025e2d24004854500b2313c03a801505c230b2004c02913ae00745d08ef516922a0c00596fd185a001e03a81ec800b000c014801d0002001400480070022028c5d08703042e3bd45a480ab185a03142d695e11c3243540b788830fca21249dd82fe80231adc00c8029057200441628013069e014a009c029003a2c9c10b80a91e9e010c59a40118012182c00e80ab002602440588bb5074e056c0084013815600a415c80090c1602a4008c01d030e01bc009808317ee06ec60440098d6e00a400e89d7137a00cc9d980a91366)) (q (ReplayFast.packedGroup 2 0xae40548c0b00860b5c0c39899058a59fc2114005801a00a400e8bd5042e023c62980691a520ae40548c0b0086005c5c482c51ab2022a000c00d0002006c0068001001e00340008003000a0074004800d0022182c00380691585001e005812f06c200ec68180070a8a347c03a801f0029001e00594b1000e) (ReplayFast.packedGroup 0 0x407c0068051001a000c0008069000a2afc510801d17aa314c0148d290032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41673 : (runProg 6 (evenMask 217) (s41673,get4 s41673 0) p41673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h80 h82 h84 h90 h94 h96 h104 h114 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4865 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1831,Z5556,Z1831,Z1831⟩,⟨(R u80 Z2490 80),Z6855,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3780,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z4989 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6996 u28 28) u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),(R Z5152 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2217,(R (R Z5810 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u57 Z3032 57),(R Z7238 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,(R (R Z4729 u63 63) u127 127),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2319,Z6722,Z2319,Z2319⟩,⟨Z3384,Z7701,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R (R Z4893 u63 63) u76 76) u114 114) u127 127),Z943,Z943⟩,⟨Z1871,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1871,Z1871⟩,⟨(R (R Z2584 u18 18) u52 52),Z6880,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩⟩,⟨⟨Z268,Z3832,Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5015 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R Z5726 u114 114),Z2054,Z2054⟩,⟨Z2832,Z7040,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4417 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨Z2237,(R (R Z5852 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u116 Z3105 116),Z7274,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z650,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z650,Z650⟩,⟨Z1723,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2354 62),Z6745,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7740 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),(R Z4924 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1930,(R Z5623 u96 96),Z1930,Z1930⟩,⟨(R u116 Z2647 116),Z6909,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3875,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1224,(R (R Z5050 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2131,(R (R Z5752 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u116 Z2905 116),Z7114,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z484,Z4524,Z484,Z484⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5241 u96 96) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2253,Z6071,Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4814 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1761 u114 114),(R Z5475 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u126 Z2391 126),Z6807,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7767 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u18 18),Z4967,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1968,Z5656,Z1968,Z1968⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z6971,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R Z5120 u84 84) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R Z5776 u114 114),Z2177,Z2177⟩,⟨(R u57 Z2947 57),(R Z7147 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,Z4624,Z535,Z535⟩,⟨(R Z1579 u63 63),(R (R Z5267 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2273,Z6497,Z2273,Z2273⟩,⟨Z3337,Z7601,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),(R Z4842 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1799,(R Z5510 u96 96),Z1799,Z1799⟩,⟨Z2434,Z6835,Z2434,Z2434⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4870 u76 76) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),(R (R Z5571 u63 63) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2507,Z6859,Z2507,Z2507⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3786,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z4997,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5708,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z7010,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4251 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5165 u84 84),Z1373,Z1373⟩,⟨Z2222,Z5821,Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z7248 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z626,(R Z4737 u76 76),Z626,Z626⟩,⟨(R u65 Z1689 65),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2330,(R Z6726 u104 104),Z2330,Z2330⟩,⟨Z3390,Z7714,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u53 53),(R (R Z5602 u96 96) u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2630,Z6889,Z2630,Z2630⟩⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,⟨Z1182,(R (R Z5020 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7044,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4434 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5222 u96 96),Z1393,Z1393⟩,⟨Z2241,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2241,Z2241⟩,⟨Z3116,(R Z7322 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z675 u16 16),(R Z4775 u76 76),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u62 Z2362 62),(R Z6754 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,(R Z7747 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z4929,Z1054,Z1054⟩,⟨Z1937,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1937,Z1937⟩,⟨Z2652,Z6914,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1232 u96 96),(R Z5064 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2149,Z5756,Z2149,Z2149⟩,⟨Z2913,Z7121,Z2913,Z2913⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨(R u62 Z1504 62),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2257,(R Z6083 u104 104),Z2257,Z2257⟩,⟨(R u126 Z3301 126),Z7384,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4826 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5482 u114 114),Z1765,Z1765⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,⟨Z3509,Z7778,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u18 18),(R Z4973 u114 114),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z1973 u104 104),Z5663,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2746 117),Z6975,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4086,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1317 90),(R Z5127 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2186 u122 122),Z5781,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2957 121),Z7155,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4648 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5271 u114 114),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2280,(R Z6543 u28 28),Z2280,Z2280⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R (R Z4848 u63 63) u76 76) u127 127),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1814,(R Z5519 u96 96),Z1814,Z1814⟩,⟨(R Z2450 u127 127),(R Z6841 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u116 Z1852 116),(R (R Z5585 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6864 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3822,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5005,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5712,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),(R Z7022 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R Z5176 u84 84),Z1377,Z1377⟩,⟨Z2226,(R (R Z5831 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u121 Z3060 121),(R Z7256 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,(R Z4742 u76 76),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2339,Z6736,Z2339,Z2339⟩,⟨Z3417,(R Z7724 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z4907 u84 84),Z969,Z969⟩,⟨(R u117 Z1903 117),(R Z5610 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2635 u52 52),Z6893,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1193,(R Z5030 u114 114),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R Z5740 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2863 117),Z7061,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1461,(R Z5229 u114 114),Z1461,Z1461⟩,⟨Z2245,(R (R Z5872 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7334,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4782 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1740,(R Z5458 u114 114),Z1740,Z1740⟩,⟨(R u62 Z2368 62),(R Z6759 u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7751 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1062 117),Z4934,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,(R (R Z5640 u96 96) u114 114),Z1948,Z1948⟩,⟨Z2658,Z6924,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2160,(R Z5762 u114 114),Z2160,Z2160⟩,⟨(R u57 Z2938 57),(R Z7128 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z503,(R (R Z4587 u63 63) u127 127),Z503,Z503⟩,⟨(R u62 Z1516 62),(R (R Z5257 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2261,(R Z6149 u104 104),Z2261,Z2261⟩,⟨Z3317,(R Z7588 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4833 u76 76) u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1788,(R (R Z5493 u63 63) u127 127),Z1788,Z1788⟩,⟨(R Z2422 u63 63),(R Z6824 u104 104),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3519,(R Z7798 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z153,Z3759,Z153,Z153⟩,⟨(R u82 Z1109 82),(R Z4979 u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1977,Z5669,Z1977,Z1977⟩,⟨(R u117 Z2755 117),Z6979,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1341,Z1341⟩,⟨Z2194,(R (R Z5788 u63 63) u127 127),Z2194,Z2194⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7164 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z550,(R (R (R Z4691 u63 63) u114 114) u127 127),Z550,Z550⟩,⟨(R Z1605 u127 127),Z5278,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2291 u76 76),(R Z6635 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3359,(R Z7633 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R Z4853 u76 76) u114 114),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R Z4886 u76 76),Z932,Z932⟩,⟨Z1859,(R Z5591 u96 96),Z1859,Z1859⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6869 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5010,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5718,Z2047,Z2047⟩,⟨(R u126 Z2812 126),(R Z7028 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4366 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1385,Z1385⟩,⟨Z2233,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7266,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4756 u76 76) u84 84),Z644,Z644⟩,⟨(R u65 Z1704 65),(R Z5432 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2346 u125 125),Z6740,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,(R Z7735 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4913 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1919,(R Z5615 u96 96),Z1919,Z1919⟩,⟨(R u116 Z2643 116),Z6897,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨Z1200,(R Z5036 u114 114),Z1200,Z1200⟩,⟨(R u121 Z2123 121),Z5745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2888,Z7099,Z2888,Z2888⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4510 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1484,(R Z5236 u96 96),Z1484,Z1484⟩,⟨Z2249,Z6031,Z2249,Z2249⟩,⟨(R u62 Z3191 62),Z7340,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z687,(R Z4804 u76 76),Z687,Z687⟩,⟨Z1753,Z5465,Z1753,Z1753⟩,⟨(R u126 Z2384 126),Z6770,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R (R Z7759 u28 28) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z4953 u96 96),Z1076,Z1076⟩,⟨Z1956,(R (R (R Z5651 u63 63) u96 96) u127 127),Z1956,Z1956⟩,⟨(R u116 Z2698 116),(R Z6961 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4022 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5105 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2166,Z5769,Z2166,Z2166⟩,⟨(R u57 Z2942 57),(R Z7140 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z515,Z4614,Z515,Z515⟩,⟨Z1555,Z5261,Z1555,Z1555⟩,⟨Z2268,Z6407,Z2268,Z2268⟩,⟨Z3327,(R (R Z7592 u28 28) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),(R Z4838 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1793,(R (R Z5502 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2428,Z6831,Z2428,Z2428⟩,⟨Z3528,(R Z7823 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z162,Z3764,Z162,Z162⟩,⟨(R u82 Z1121 82),(R Z4983 u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1987 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2764 117),Z6988,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R (R Z5142 u84 84) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,(R (R Z5801 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4708 u63 63) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5290,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3376,(R Z7690 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),(R Z4859 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1823,Z5542,Z1823,Z1823⟩,⟨(R (R Z2480 u16 16) u64 64),Z6850,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4866 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1833,Z5557,Z1833,Z1833⟩,⟨(R u80 Z2493 80),Z6856,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R Z189 u76 76),Z3782,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7000 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4241,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1369,(R Z5155 u84 84),Z1369,Z1369⟩,⟨Z2219,(R (R Z5815 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u57 Z3033 57),Z7241,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R (R Z4730 u63 63) u127 127),Z620,Z620⟩,⟨(R u1 Z1672 1),(R (R Z5297 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2320,Z6723,Z2320,Z2320⟩,⟨Z3385,(R Z7707 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z4895 u76 76),Z954,Z954⟩,⟨Z1893,(R Z5598 u96 96),Z1893,Z1893⟩,⟨(R (R Z2586 u18 18) u52 52),Z6884,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩⟩,⟨⟨Z269,Z3833,Z269,Z269⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z5730,Z2055,Z2055⟩,⟨(R Z2848 u53 53),Z7041,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4418 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5209 u96 96),Z1390,Z1390⟩,⟨Z2238,(R Z5854 u114 114),Z2238,Z2238⟩,⟨(R u116 Z3106 116),(R Z7278 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z651,(R (R Z4771 u76 76) u96 96),Z651,Z651⟩,⟨Z1724,Z5443,Z1724,Z1724⟩,⟨(R u62 Z2356 62),Z6751,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,(R Z7741 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u53 53),Z4925,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,(R (R (R Z5624 u63 63) u96 96) u127 127),Z1931,Z1931⟩,⟨(R u116 Z2648 116),Z6911,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3876,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5055 u63 63) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2136,Z5753,Z2136,Z2136⟩,⟨Z2908,(R Z7118 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u90 Z485 90),Z4528,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5242 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2254,Z6075,Z2254,Z2254⟩,⟨(R u126 Z3202 126),(R (R Z7357 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,(R Z4816 u76 76),Z705,Z705⟩,⟨(R Z1762 u114 114),Z5478,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2393 126),(R Z6808 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u18 18),Z4968,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨(R u116 (R (R Z2715 u84 84) u114 114) 116),(R Z6972 u28 28),(R u116 (R (R Z2715 u84 84) u114 114) 116),(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4055,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5121 u84 84) u96 96) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5777 u114 114),Z2180,Z2180⟩,⟨(R u57 Z2948 57),Z7152,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z538,(R (R Z4645 u63 63) u127 127),Z538,Z538⟩,⟨Z1590,Z5268,Z1590,Z1590⟩,⟨Z2274,(R Z6515 u104 104),Z2274,Z2274⟩,⟨Z3339,(R Z7607 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4843 u76 76) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1805,(R Z5511 u96 96),Z1805,Z1805⟩,⟨Z2438,Z6836,Z2438,Z2438⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4871 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1846,Z1846⟩,⟨(R u57 Z2509 57),Z6860,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3789,Z194,Z194⟩,⟨(R u7 Z1145 7),(R (R Z5001 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5709,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z7013,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4252 u63 63) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1374,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨Z2223,(R (R Z5822 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,(R (R Z4738 u76 76) u96 96),Z628,Z628⟩,⟨(R u65 Z1692 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,Z6727,Z2332,Z2332⟩,⟨Z3412,Z7715,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5606 u96 96),Z1899,Z1899⟩,⟨Z2632,Z6890,Z2632,Z2632⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨Z1183,Z5021,Z1183,Z1183⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2852 117),Z7046,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z436,(R Z4459 u96 96),Z436,Z436⟩,⟨(R u90 Z1424 90),Z5223,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2242,Z2242⟩,⟨(R u116 Z3117 116),Z7328,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4777 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1735,Z5455,Z1735,Z1735⟩,⟨(R u62 Z2364 62),Z6755,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,(R Z7748 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),Z4930,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,(R Z5633 u96 96),Z1942,Z1942⟩,⟨Z2655,Z6920,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5066 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R u116 Z2917 116),(R Z7123 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z496,(R Z4566 u114 114),Z496,Z496⟩,⟨(R u62 Z1509 62),Z5248,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2258,Z6087,Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R Z7568 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4828 u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R (R Z5487 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2403,Z6814,Z2403,Z2403⟩,⟨Z3512,(R Z7787 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),Z4976,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1974 u104 104),Z5665,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4119 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5128 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2187 u122 122),(R (R Z5782 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2961 121),Z7157,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4652 u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5274,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2282,(R Z6567 u28 28),Z2282,Z2282⟩,⟨Z3353,Z7619,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4849 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1815,(R (R (R Z5520 u63 63) u96 96) u127 127),Z1815,Z1815⟩,⟨(R Z2451 u127 127),(R Z6842 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R Z4882 u63 63) u76 76) u127 127),(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1853,(R (R Z5586 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u121 Z2547 121),Z6865,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5006 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5714,Z2041,Z2041⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7023,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1378,Z1378⟩,⟨Z2228,(R (R Z5836 u63 63) u127 127),Z2228,Z2228⟩,⟨(R Z3069 u127 127),(R Z7260 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z635,(R (R (R Z4750 u63 63) u76 76) u127 127),Z635,Z635⟩,⟨(R u65 Z1700 65),(R Z5418 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2342 u125 125),Z6737,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3420,Z7727,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨(R u117 Z1905 117),(R (R Z5611 u96 96) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2637 u52 52),Z6894,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨Z1195,Z5033,Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R Z5741 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2864 117),Z7062,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z462,Z4471,Z462,Z462⟩,⟨Z1469,Z5233,Z1469,Z1469⟩,⟨Z2246,Z5979,Z2246,Z2246⟩,⟨(R u62 Z3181 62),Z7335,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨(R u126 Z2377 126),Z6760,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7753 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3727,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1064 117),Z4935,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,(R (R (R (R Z5642 u63 63) u96 96) u114 114) u127 127),Z1949,Z1949⟩,⟨Z2659,Z6926,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3979 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),(R Z5090 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,Z5765,Z2161,Z2161⟩,⟨(R u57 Z2939 57),(R Z7130 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z505,(R (R Z4588 u63 63) u127 127),Z505,Z505⟩,⟨(R u62 Z1520 62),Z5258,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2262,(R Z6151 u104 104),Z2262,Z2262⟩,⟨Z3318,(R Z7589 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4835 u76 76) u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1790,(R Z5496 u114 114),Z1790,Z1790⟩,⟨Z2423,Z6825,Z2423,Z2423⟩,⟨Z3521,Z7799,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,⟨Z1112,(R Z4980 u96 96),Z1112,Z1112⟩,⟨(R u7 Z1981 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2757 117),(R Z6982 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z334,(R (R (R Z4187 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨Z1352,(R Z5138 u84 84),Z1352,Z1352⟩,⟨Z2196,(R (R Z5795 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7166 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z555,(R (R (R Z4692 u63 63) u114 114) u127 127),Z555,Z555⟩,⟨(R (R Z1628 u28 28) u64 64),Z5282,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2292 u76 76),(R Z6679 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3372,(R (R Z7647 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),(R Z4856 u76 76),(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨Z2459,(R Z6847 u28 28),Z2459,Z2459⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z4887 u76 76),Z938,Z938⟩,⟨(R u116 Z1860 116),(R (R Z5592 u96 96) u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2566,Z6870,Z2566,Z2566⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5011 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5723,Z2048,Z2048⟩,⟨(R u126 Z2813 126),(R Z7030 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4367 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5190 u84 84),Z1386,Z1386⟩,⟨Z2234,Z5844,Z2234,Z2234⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7267 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z646,(R (R Z4759 u76 76) u84 84),Z646,Z646⟩,⟨Z1706,(R Z5433 u96 96),Z1706,Z1706⟩,⟨(R Z2347 u125 125),Z6741,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R (R Z7736 u28 28) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3692,Z35,Z35⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z4914 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1924,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1924,Z1924⟩,⟨(R u116 Z2644 116),Z6898,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1205,Z5040,Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7100,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4511 u63 63) u127 127),Z473,Z473⟩,⟨Z1485,(R Z5237 u96 96),Z1485,Z1485⟩,⟨Z2250,Z6035,Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z7342,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4811 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1756,Z5471,Z1756,Z1756⟩,⟨(R u126 Z2386 126),Z6772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7762 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3735,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,Z4954,Z1079,Z1079⟩,⟨Z1957,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1957,Z1957⟩,⟨(R u116 Z2700 116),Z6965,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4042 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,Z5772,Z2171,Z2171⟩,⟨(R u57 Z2943 57),Z7141,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z517,(R (R Z4618 u63 63) u127 127),Z517,Z517⟩,⟨Z1556,(R Z5262 u114 114),Z1556,Z1556⟩,⟨Z2269,(R Z6411 u28 28),Z2269,Z2269⟩,⟨Z3328,(R Z7593 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R Z4839 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1794,(R (R Z5507 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2429,Z6832,Z2429,Z2429⟩,⟨Z3531,(R Z7824 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z163,Z3775,Z163,Z163⟩,⟨(R Z1126 u94 94),(R Z4984 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5688,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6989,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4207,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5146 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2209,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2209,Z2209⟩,⟨(R u57 Z3020 57),Z7219,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4722,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5291 u63 63) u127 127),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨Z3378,(R (R Z7692 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),(R Z4861 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,Z5548,Z1825,Z1825⟩,⟨Z2481,(R Z6851 u104 104),Z2481,Z2481⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R (R Z5558 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u80 Z2499 80),Z6857,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R Z190 u84 84),Z3783,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z4991,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,Z7003,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z363 71),Z4243,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1370,Z1370⟩,⟨Z2220,(R (R Z5816 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,(R (R Z4731 u63 63) u127 127),Z621,Z621⟩,⟨(R u1 Z1674 1),(R Z5300 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2323,Z6724,Z2323,Z2323⟩,⟨Z3386,Z7708,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z4896 u76 76),Z958,Z958⟩,⟨(R Z1894 u53 53),(R Z5599 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨(R u71 Z1175 71),Z5018,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R Z5731 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2849 u53 53) u63 63),Z7042,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4419 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5215,Z1391,Z1391⟩,⟨Z2239,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2239,Z2239⟩,⟨(R u116 Z3114 116),(R Z7283 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z652,(R Z4773 u76 76),Z652,Z652⟩,⟨Z1726,Z5444,Z1726,Z1726⟩,⟨(R u62 Z2358 62),Z6752,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,(R Z7742 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1049 u53 53),Z4926,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1935,(R Z5625 u96 96),Z1935,Z1935⟩,⟨(R u116 Z2649 116),(R Z6912 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5056 u63 63) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2145,Z5754,Z2145,Z2145⟩,⟨(R u116 Z2909 116),Z7119,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4549 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5244 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2255,Z6077,Z2255,Z2255⟩,⟨(R u126 Z3207 126),Z7364,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4817 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),Z5479,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2394 126),Z6809,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,(R Z7771 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,Z4969,Z1100,Z1100⟩,⟨(R Z1971 u104 104),Z5660,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6973,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4082,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R (R Z5125 u84 84) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u122 122),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2955 121),(R Z7153 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4646 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1591,Z5269,Z1591,Z1591⟩,⟨Z2276,Z6519,Z2276,Z2276⟩,⟨Z3341,Z7608,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z788 80),(R Z4844 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1808,(R Z5512 u96 96),Z1808,Z1808⟩,⟨(R Z2448 u127 127),(R Z6839 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4873 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1847 116),(R (R Z5580 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2521 57),Z6862,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5710,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z7016,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z387,Z4316,Z387,Z387⟩,⟨Z1375,(R (R Z5172 u84 84) u114 114),Z1375,Z1375⟩,⟨Z2224,(R (R (R Z5827 u63 63) u114 114) u127 127),Z2224,Z2224⟩,⟨(R u121 Z3058 121),(R (R Z7252 u28 28) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z629,(R Z4739 u76 76),Z629,Z629⟩,⟨(R u65 Z1694 65),Z5310,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2334,Z6731,Z2334,Z2334⟩,⟨Z3413,Z7719,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4904 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1900 117),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2633,(R Z6891 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨Z1187,(R (R Z5028 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u57 Z2095 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2854 117),(R Z7048 u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z440,(R (R (R Z4466 u63 63) u96 96) u127 127),Z440,Z440⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5224,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2243,(R (R Z5867 u63 63) u127 127),Z2243,Z2243⟩,⟨(R Z3120 u122 122),Z7332,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z677,(R (R Z4778 u76 76) u114 114),Z677,Z677⟩,⟨Z1738,Z5456,Z1738,Z1738⟩,⟨(R u62 Z2365 62),Z6756,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3449,(R (R Z7749 u28 28) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3719,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1058 117),(R Z4931 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1943,(R Z5636 u96 96),Z1943,Z1943⟩,⟨Z2656,(R Z6922 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),(R Z3895 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5067 u84 84) u114 114),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2157,(R (R Z5760 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u116 Z2922 116),Z7124,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z499,Z4570,Z499,Z499⟩,⟨(R u62 Z1510 62),Z5251,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2259,Z6089,Z2259,Z2259⟩,⟨(R u126 Z3304 126),(R Z7578 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4831 u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,(R Z5488 u114 114),Z1779,Z1779⟩,⟨Z2405,Z6821,Z2405,Z2405⟩,⟨Z3515,Z7791,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨Z1975,(R Z5666 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R Z6977 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4135 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5129 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2188 u122 122),Z5786,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2962 121),(R Z7158 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,(R (R Z4671 u63 63) u127 127),Z545,Z545⟩,⟨(R (R Z1603 u96 96) u127 127),Z5275,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2285,(R Z6611 u104 104),Z2285,Z2285⟩,⟨Z3355,(R Z7623 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R Z4850 u76 76),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1816,(R (R Z5531 u63 63) u127 127),Z1816,Z1816⟩,⟨(R Z2452 u127 127),(R (R Z6843 u28 28) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4883 u76 76) u114 114),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5588 u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2548 121),Z6866,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5007,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2042,Z5715,Z2042,Z2042⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7024,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4358,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,(R (R Z5180 u84 84) u114 114),Z1379,Z1379⟩,⟨Z2230,(R (R Z5837 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3071,Z7261,Z3071,Z3071⟩⟩,⟨⟨Z638,(R (R Z4751 u76 76) u84 84),Z638,Z638⟩,⟨(R u65 Z1701 65),(R (R Z5430 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2344 u125 125),(R Z6738 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,(R Z7733 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4911 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u117 Z1911 117),(R Z5612 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2640 116),Z6895,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2876 u127 127),(R Z7097 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z464 u26 26),Z4472,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1470,(R (R Z5234 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2247,Z6015,Z2247,Z2247⟩,⟨(R u62 Z3182 62),(R Z7338 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z683,(R Z4801 u76 76),Z683,Z683⟩,⟨Z1749,(R (R Z5463 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2380 126),Z6761,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,(R (R Z7754 u28 28) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R Z4936 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1950,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1950,Z1950⟩,⟨Z2665,(R Z6927 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R Z4010 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2162,(R (R Z5767 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z512,Z4590,Z512,Z512⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨Z2264,Z6191,Z2264,Z2264⟩,⟨Z3319,(R Z7590 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4836 u76 76) u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1791,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1791,Z1791⟩,⟨(R Z2426 u63 63),(R Z6829 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3524,(R Z7808 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z3762,Z156,Z156⟩,⟨(R u82 Z1114 82),(R Z4981 u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1984 7),Z5673,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2758 117),Z6986,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5140 u84 84),Z1358,Z1358⟩,⟨Z2198,(R Z5796 u114 114),Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7167,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z561,Z4698,Z561,Z561⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5283,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2293 u76 76),Z6713,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3373,(R Z7688 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z4857 u76 76),Z811,Z811⟩,⟨Z1820,Z5539,Z1820,Z1820⟩,⟨(R Z2475 u64 64),Z6848,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R (R Z4888 u63 63) u76 76) u127 127),Z940,Z940⟩,⟨(R u116 Z1864 116),(R Z5595 u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2581 u52 52),(R Z6874 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5012,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R (R Z5724 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u126 Z2818 126),Z7033,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4368 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1387,Z1387⟩,⟨Z2235,(R (R Z5846 u63 63) u127 127),Z2235,Z2235⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7268,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4765 u76 76) u84 84),Z647,Z647⟩,⟨Z1712,(R Z5438 u96 96),Z1712,Z1712⟩,⟨Z2348,(R Z6743 u104 104),Z2348,Z2348⟩,⟨Z3428,(R Z7737 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R (R Z4920 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨Z1925,(R Z5618 u96 96),Z1925,Z1925⟩,⟨(R u116 Z2645 116),Z6900,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z297,Z3873,Z297,Z297⟩,⟨Z1207,(R (R Z5041 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u121 Z2126 121),Z5750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7102 u104 104),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4512 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1487,(R Z5239 u96 96),Z1487,Z1487⟩,⟨Z2251,Z6055,Z2251,Z2251⟩,⟨(R u62 Z3193 62),Z7349,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1759 u114 114),(R (R Z5472 u63 63) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u126 Z2388 126),Z6773,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7763 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z1084,(R (R Z4965 u63 63) u127 127),Z1084,Z1084⟩,⟨Z1959,Z5653,Z1959,Z1959⟩,⟨(R u116 Z2709 116),Z6967,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R (R Z5115 u84 84) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,(R (R Z5773 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u57 Z2945 57),Z7145,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,(R (R Z4619 u63 63) u127 127),Z518,Z518⟩,⟨Z1559,Z5265,Z1559,Z1559⟩,⟨Z2270,(R Z6493 u28 28),Z2270,Z2270⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R Z4840 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1796,(R (R Z5508 u63 63) u127 127),Z1796,Z1796⟩,⟨Z2431,Z6833,Z2431,Z2431⟩,⟨Z3534,Z7827,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z164,Z3776,Z164,Z164⟩,⟨Z1129,(R (R Z4985 u96 96) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6993 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4218,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,Z5808,Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z7223,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R (R Z4726 u63 63) u127 127),Z599,Z599⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨Z2316,Z6720,Z2316,Z2316⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4862 u76 76) u114 114),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1827,Z5549,Z1827,Z1827⟩,⟨(R u80 Z2484 80),Z6852,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4869 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R (R Z5565 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2501 u104 104),(R Z6858 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3784,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z4992,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z7005,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4249 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1372,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2221,(R Z5817 u114 114),Z2221,Z2221⟩,⟨(R u121 Z3046 121),Z7245,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R (R Z4732 u63 63) u127 127),Z625,Z625⟩,⟨(R u1 Z1675 1),(R Z5301 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2325,Z6725,Z2325,Z2325⟩,⟨Z3388,(R Z7713 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R (R (R Z4897 u63 63) u76 76) u127 127),Z961,Z961⟩,⟨(R Z1895 u53 53),(R Z5601 u96 96),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2629,Z6888,Z2629,Z2629⟩⟩,⟨⟨Z286,Z3839,Z286,Z286⟩,⟨Z1177,Z5019,Z1177,Z1177⟩,⟨(R u57 Z2086 57),(R Z5732 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2850 u63 63),(R Z7043 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4423 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5221 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2240,(R Z5860 u114 114),Z2240,Z2240⟩,⟨(R u116 Z3115 116),Z7287,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z657,(R Z4774 u76 76),Z657,Z657⟩,⟨Z1729,(R (R Z5453 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u62 Z2360 62),Z6753,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R (R Z7743 u28 28) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),Z4927,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1936,(R (R Z5626 u96 96) u114 114),Z1936,Z1936⟩,⟨Z2651,Z6913,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3878,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1231 u84 84),(R Z5063 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2147,(R Z5755 u114 114),Z2147,Z2147⟩,⟨(R u116 Z2911 116),Z7120,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4551 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5245 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2256,Z6079,Z2256,Z2256⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7371,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u114 114),(R (R Z5480 u63 63) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3508,Z7772,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u18 18),Z4970,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z1972 u104 104),(R (R Z5662 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 (R (R Z2718 u84 84) u114 114) 116),Z6974,(R u116 (R (R Z2718 u84 84) u114 114) 116),(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2185 u122 122),Z5780,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2956 121),Z7154,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4647 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1600 u96 96),Z5270,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2279,(R Z6533 u28 28),Z2279,Z2279⟩,⟨Z3351,(R Z7613 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z799 80),(R Z4846 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1813,(R (R Z5515 u96 96) u114 114),Z1813,Z1813⟩,⟨Z2449,(R Z6840 u28 28),Z2449,Z2449⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z4874 u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1848,Z5584,Z1848,Z1848⟩,⟨(R u57 Z2522 57),Z6863,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5004,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5711 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z7019,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4326,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5173 u84 84),Z1376,Z1376⟩,⟨Z2225,Z5830,Z2225,Z2225⟩,⟨(R u121 Z3059 121),(R Z7253 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z631,(R Z4741 u76 76),Z631,Z631⟩,⟨(R u65 Z1695 65),(R (R Z5311 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2336,Z6735,Z2336,Z2336⟩,⟨Z3415,(R Z7723 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z4906 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R Z5608 u96 96),Z1902,Z1902⟩,⟨(R Z2634 u52 52),Z6892,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1189,Z5029,Z1189,Z1189⟩,⟨(R u121 Z2112 121),(R Z5738 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2855 117),Z7056,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z453,(R (R (R Z4467 u63 63) u96 96) u127 127),Z453,Z453⟩,⟨Z1447,Z5225,Z1447,Z1447⟩,⟨Z2244,(R (R Z5868 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4781 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1739,Z5457,Z1739,Z1739⟩,⟨(R u62 Z2367 62),Z6757,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,(R Z7750 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,Z4932,Z1060,Z1060⟩,⟨Z1945,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1945,Z1945⟩,⟨Z2657,Z6923,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),(R Z3903 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨Z2159,Z5761,Z2159,Z2159⟩,⟨(R Z2928 u104 104),Z7125,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z500,Z4578,Z500,Z500⟩,⟨(R u62 Z1515 62),Z5255,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2260,Z6127,Z2260,Z2260⟩,⟨(R (R Z3315 u96 96) u127 127),Z7584,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4832 u76 76) u96 96) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z5491,Z1787,Z1787⟩,⟨Z2408,Z6822,Z2408,Z2408⟩,⟨Z3517,Z7793,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨(R u82 Z1108 82),(R (R Z4978 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1976 u104 104),Z5667,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2751 117),Z6978,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5132 u84 84) u114 114),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,(R (R Z5787 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u121 Z2963 121),(R Z7163 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R Z4682 u114 114),Z548,Z548⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5276 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2290 u76 76),Z6615,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3357,Z7627,Z3357,Z3357⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z4852 u76 76),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨Z1817,Z5532,Z1817,Z1817⟩,⟨(R Z2453 u127 127),(R Z6844 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z4884 u76 76),Z926,Z926⟩,⟨(R u116 Z1858 116),(R Z5589 u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5009,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,(R (R Z5716 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7026,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4365 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1384,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1384,Z1384⟩,⟨Z2232,(R Z5838 u114 114),Z2232,Z2232⟩,⟨(R (R Z3092 u52 52) u64 64),Z7265,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z641,(R (R (R Z4755 u76 76) u84 84) u96 96),Z641,Z641⟩,⟨(R u65 Z1703 65),(R Z5431 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2345 u125 125),Z6739,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R Z7734 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z4912 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u117 Z1914 117),(R Z5614 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2642 116),(R Z6896 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨Z1199,(R (R Z5035 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u121 Z2121 121),Z5744,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z7098,Z2878,Z2878⟩⟩,⟨⟨(R Z466 u26 26),Z4475,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1472,(R Z5235 u96 96),Z1472,Z1472⟩,⟨Z2248,Z6029,Z2248,Z2248⟩,⟨(R u62 Z3183 62),Z7339,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z685,(R Z4803 u76 76),Z685,Z685⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R u126 Z2382 126),Z6767,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7758 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3732,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1070,Z4952,Z1070,Z1070⟩,⟨Z1955,(R Z5650 u96 96),Z1955,Z1955⟩,⟨(R u116 Z2697 116),Z6929,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4014 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5103 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2164,(R Z5768 u114 114),Z2164,Z2164⟩,⟨(R u57 Z2941 57),(R Z7133 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,Z4610,Z514,Z514⟩,⟨Z1554,Z5260,Z1554,Z1554⟩,⟨Z2267,(R Z6215 u104 104),Z2267,Z2267⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1792,Z5500,Z1792,Z1792⟩,⟨(R Z2427 u63 63),Z6830,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3525,Z7814,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u82 Z1115 82),(R Z4982 u96 96),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1986 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2761 117),(R Z6987 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4194,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R Z5141 u84 84),Z1359,Z1359⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7216,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4707 u63 63) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5284 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2294 u76 76),Z6714,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3375,(R Z7689 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R Z5541 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2477 u16 16) u64 64),Z6849,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z4891 u76 76) u114 114),Z942,Z942⟩,⟨(R Z1866 u104 104),(R Z5596 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6878,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨(R u71 Z1171 71),Z5014,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5725,Z2053,Z2053⟩,⟨Z2825,Z7035,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1388,Z1388⟩,⟨Z2236,(R (R Z5851 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u116 Z3102 116),(R Z7273 u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z649,(R (R Z4766 u76 76) u84 84),Z649,Z649⟩,⟨Z1713,(R Z5440 u96 96),Z1713,Z1713⟩,⟨(R u62 Z2351 62),Z6744,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R Z7738 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z4923,Z1044,Z1044⟩,⟨Z1928,(R Z5622 u96 96),Z1928,Z1928⟩,⟨(R u116 Z2646 116),(R Z6907 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z298,Z3874,Z298,Z298⟩,⟨Z1212,(R (R (R Z5046 u63 63) u114 114) u127 127),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7103,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z483 90),Z4523,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1490,(R Z5240 u96 96),Z1490,Z1490⟩,⟨Z2252,Z6059,Z2252,Z2252⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7353 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4813 u76 76) u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1760,Z5474,Z1760,Z1760⟩,⟨(R u126 Z2390 126),Z6775,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3501,(R Z7765 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1090,(R Z4966 u96 96),Z1090,Z1090⟩,⟨Z1960,Z5654,Z1960,Z1960⟩,⟨(R u116 (R Z2713 u114 114) 116),Z6968,(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R Z5116 u84 84) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R Z5774 u114 114),Z2175,Z2175⟩,⟨(R u57 Z2946 57),Z7146,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R (R Z4620 u63 63) u127 127),Z519,Z519⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨Z2271,(R Z6495 u28 28),Z2271,Z2271⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R Z4841 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1797,(R Z5509 u96 96),Z1797,Z1797⟩,⟨Z2432,(R Z6834 u104 104),Z2432,Z2432⟩,Z3546⟩⟩,⟨⟨⟨Z166,Z3778,Z166,Z166⟩,⟨(R u7 Z1132 7),(R Z4986 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5693 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6995 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4227,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R Z5151 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2216,Z5809,Z2216,Z2216⟩,⟨(R u57 Z3022 57),Z7234,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R (R Z4727 u63 63) u127 127),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5295,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2318,(R Z6721 u28 28),Z2318,Z2318⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4863 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1829,(R (R Z5550 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u80 Z2487 80),Z6853,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41673 ok41673)
